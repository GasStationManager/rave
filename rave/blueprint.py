"""The state of a project as one document: what its roots are, which
interfaces are solved, open or refuted, and which contributions connect
them. It is derived from main and stored nowhere that matters: the same
main gives the same document. People read it as a page, agents as JSON."""

from __future__ import annotations

import json
import re
import time
from datetime import datetime
from pathlib import Path

from . import shell
from .shell import Hub, ShellError, core

SCHEMA = 3
BOTTOM = "False"
#: The files a published state consists of.
FILES = ("state.json", "README.md", "index.html")
#: Past this many nodes the diagram in `README.md` shows only what is needed.
DIAGRAM_NODES = 150
#: What a standing claim adds to the work of the interface it is on, in the
#: ranking, unless the project says otherwise (`claim_penalty`).
CLAIM_PENALTY = 1
#: After this many claims on an interface came to nothing, it needs a second look.
ATTENTION_AFTER = 3
#: How long a claim stands with nothing happening on its pull request,
#: unless the project says otherwise (`claim_ttl_hours` under `[coordination]`).
CLAIM_TTL_HOURS = 72


def path_of(iface: str) -> str:
    """Where an interface is declared, going by its name."""
    return iface.replace(".", "/") + ".lean"


def doc_of(source: str, iface: str) -> str:
    """The comment on the declaration of `iface`: the last `/-- -/` before
    the line that declares it, else the first in the file."""
    short = re.escape(iface.rsplit(".", 1)[-1])
    decl = re.search(rf"^.*\b(?:def|structure|abbrev|inductive|class)\s+(?:[\w.]*\.)?{short}\b", source, re.M)
    docs = [(m.end(), m.group(1)) for m in re.finditer(r"/--(.*?)-/", source, re.S)]
    before = [d for end, d in docs if decl is None or end <= decl.start()]
    found = before[-1] if before else (docs[0][1] if docs else "")
    return " ".join(found.split())


def claims(pulls: list[dict], names: list[str], now: float, ttl_hours: float,
           merged: set[int] = frozenset()) -> list[dict]:
    """Who says they are working on what. A claim is an open pull request
    with a line `Claims: <interface>` in its description or title; a draft
    is enough, and its number is the one the contribution will have. It
    lapses when nothing has happened on the pull request (a push, a comment,
    an edit) for `ttl_hours`. A pull request already on main claims nothing.
    Claims are advisory: this is read off text anyone can write, shown to
    whoever picks work, and used for nothing else."""
    out = []
    for p in sorted(pulls, key=lambda p: p.get("number", 0)):
        if p.get("number") in merged or p.get("state") == "closed":
            continue
        text = f"{p.get('title') or ''}\n{p.get('body') or ''}"
        named = re.findall(r"^[ \t>*-]*claims?:[ \t]*`?([\w.]+)`?[ \t]*\r?$", text, re.I | re.M)
        try:
            updated = datetime.fromisoformat(str(p.get("updated_at")).replace("Z", "+00:00")).timestamp()
        except ValueError:
            continue
        for name in dict.fromkeys(named):
            if name in names and isinstance(p.get("number"), int):
                out.append({"pr": p["number"], "author": str(p.get("user") or ""), "interface": name,
                            "draft": bool(p.get("draft")), "updated": p["updated_at"],
                            "expired": now - updated > ttl_hours * 3600})
    return out


def looks(pulls: list[dict], names: list[str]) -> list[dict]:
    """Who looked for a refutation and found none: a pull request, open or
    closed, with a line `Not refuted: <interface>` in its description. A
    worker on the task of refuting writes it when it gives up. Like a claim
    it is text anyone can write, and it moves an order and nothing else."""
    out = []
    for p in sorted(pulls, key=lambda p: p.get("number", 0)):
        named = re.findall(r"^[ \t>*-]*not refuted:[ \t]*`?([\w.]+)`?[ \t]*\r?$", str(p.get("body") or ""), re.I | re.M)
        for name in dict.fromkeys(named):
            if name in names and isinstance(p.get("number"), int):
                out.append({"pr": p["number"], "author": str(p.get("user") or ""), "interface": name})
    return out


SETTLED = ("solved", "verified", "refuted")


def _place(claimed: list[dict] | None, interfaces: list[dict]) -> None:
    """Put each claim with its interface. A claim on an interface that has
    been solved or refuted since (by someone else: a pull request on main
    claims nothing) is marked: nothing is left to fill for it."""
    by_name = {i["name"]: i for i in interfaces}
    for cl in claimed or []:
        i = by_name[cl["interface"]]
        if i["state"] in SETTLED:
            by = i["refuted_by"][:1] if i["state"] == "refuted" else [i["solved_by"]]
            cl["settled"] = {"state": i["state"], "by": by[0] if by else None}
        i["claims"].append({k: v for k, v in cl.items() if k != "interface"})


def note_claims(bot, s: dict) -> None:
    """Put claims in the ledger: each once, and once more each time it
    lapses (a lapsed claim stands again when something happens on its pull
    request). And each look for a refutation that found none, once."""
    def key(event, pr, interface, updated):
        return (event, pr, interface) + ((updated,) if event == "claim_expired" else ())
    seen = {key(e["event"], e["pr"], e["interface"], e.get("updated")) for e in bot.ledger()
            if e["event"] in ("claim", "claim_expired")}
    for c in s["claims"] or []:
        for event in ["claim"] + (["claim_expired"] if c["expired"] else []):
            if key(event, c["pr"], c["interface"], c["updated"]) not in seen:
                bot.record(event, pr=c["pr"], author=c["author"], interface=c["interface"], updated=c["updated"])
    # A claim whose interface someone else has solved or refuted: once, so that
    # its author is told where they will see it, on their pull request.
    seen = {(e["pr"], e["interface"]) for e in bot.ledger() if e["event"] == "claim_settled"}
    for c in s["claims"] or []:
        if c.get("settled") and (c["pr"], c["interface"]) not in seen:
            bot.record("claim_settled", pr=c["pr"], author=c["author"], interface=c["interface"], **c["settled"])
    seen = {(e["pr"], e["interface"]) for e in bot.ledger() if e["event"] == "looked"}
    for l in s.get("looks") or []:
        if (l["pr"], l["interface"]) not in seen:
            bot.record("looked", pr=l["pr"], author=l["author"], interface=l["interface"])


def state(bot, repository: str | None = None, pulls: list[dict] | None = None,
          now: float | None = None) -> dict:
    """The project on main, as the bot reads it. `pulls` is the pull
    requests as the hosting service lists them (number, title, body, user,
    draft, updated_at, state): the open ones, from which claims are read,
    and those closed lately, which may say that someone looked for a
    refutation. Without it the state says that claims were not read."""
    c = bot.contributions()
    main, files, cs = c["main"], c["files"], c["contributions"]
    at = {level: core({"op": "status", "roots": c["roots"], "contributions": cs, "level": level})
          for level in ("compiled", "verified")}
    solved = {w["iface"]: w["contrib"] for w in at["compiled"]["witnesses"]}
    verified = {w["iface"]: w["contrib"] for w in at["verified"]["witnesses"]}
    refuted, work, dead = at["compiled"]["refuted"], at["compiled"]["open"], set(at["compiled"]["dead"])

    names = list(c["roots"])
    declared = sorted((int(m.group(1)), m.group(2)) for f in files
                      if (m := re.fullmatch(r"Iface/P([1-9][0-9]*)/(\w+)\.lean", f)))
    names += [f"Iface.P{n}.{name}" for n, name in declared]
    for k in cs:
        names += [k["provides"], *k["requires"]]
    names = [n for n in dict.fromkeys(names) if n != BOTTOM]

    interfaces = []
    for name in names:
        path = path_of(name) if path_of(name) in files else None
        source = bot.hub.read(main, path).decode(errors="replace") if path else ""
        if path is None and name in c["roots"]:
            # A root need not be in the file its name suggests.
            short = re.escape(name.rsplit(".", 1)[-1])
            for f in files:
                if f.startswith("Spec/") and f.endswith(".lean"):
                    text = bot.hub.read(main, f).decode(errors="replace")
                    if re.search(rf"\b(?:def|structure|abbrev|inductive|class)\s+(?:[\w.]*\.)?{short}\b", text):
                        path, source = f, text
                        break
        m = re.fullmatch(r"Iface\.P([1-9][0-9]*)\.\w+", name)
        gives = [k for k in cs if k["provides"] == name]
        interfaces.append({
            "name": name, "root": name in c["roots"], "pr": int(m.group(1)) if m else None,
            "path": path, "doc": doc_of(source, name), "source": source,
            "state": ("verified" if name in verified else "solved" if name in solved else
                      "refuted" if name in refuted else "open" if name in work else "idle"),
            "solved_by": solved.get(name), "verified_by": verified.get(name),
            "fills": [k["id"] for k in gives if not k["requires"]],
            "plans": [k["id"] for k in gives if k["requires"]],
            # The contributions that lead from it to a contradiction: the one that
            # shows the contradiction first. More than one when what is refuted is
            # something that follows from this interface.
            "refuted_by": at["compiled"]["refutations"].get(name, []),
            "required_by": [k["id"] for k in cs if name in k["requires"] and k["provides"] != BOTTOM],
            "claims": [],
        })
    cfg = bot.hub.config(main)
    said = cfg.get("coordination") if isinstance(cfg.get("coordination"), dict) else {}
    ttl = said.get("claim_ttl_hours")
    if isinstance(ttl, bool) or not isinstance(ttl, (int, float)) or ttl <= 0:
        ttl = CLAIM_TTL_HOURS
    penalty = said.get("claim_penalty")
    if isinstance(penalty, bool) or not isinstance(penalty, int) or penalty < 0:
        penalty = CLAIM_PENALTY
    # A maintainer's estimates of the work to solve an interface directly.
    given = cfg.get("estimates") if isinstance(cfg.get("estimates"), dict) else {}
    estimates = {n: e for n, e in given.items()
                 if n in names and isinstance(e, int) and not isinstance(e, bool) and e >= 1}
    # And of the work to refute one directly: small means doubtful.
    given = cfg.get("doubts") if isinstance(cfg.get("doubts"), dict) else {}
    doubts = {n: e for n, e in given.items()
              if n in names and isinstance(e, int) and not isinstance(e, bool) and e >= 1}
    merged = {k["id"] for k in cs} | set(c["broken"]["removed"])
    claimed = None if pulls is None else claims(pulls, names, time.time() if now is None else now, ttl, merged)
    _place(claimed, interfaces)

    # What was tried and came to nothing, off the ledger: pull requests that
    # claimed an interface and are neither on main nor a standing claim now
    # (closed, lapsed, or claiming something else), and the gate's refusals
    # of those that claimed it. Known only where the open pull requests are.
    after = said.get("attention_after")
    if isinstance(after, bool) or not isinstance(after, int) or after < 1:
        after = ATTENTION_AFTER
    looked = None if pulls is None else looks(pulls, names)
    if claimed is not None:
        log = bot.ledger()
        lookers: dict[str, set[str]] = {}
        for l in [e for e in log if e["event"] == "looked"] + looked:
            lookers.setdefault(l["interface"], set()).add(l["author"])
        refusals: dict[int, int] = {}
        for e in log:
            if e["event"] == "gate" and not e.get("dry_run") and e["decision"]["decision"] != "accept":
                refusals[e["pr"]] = refusals.get(e["pr"], 0) + 1
        for i in interfaces:
            ever = sorted({e["pr"] for e in log if e["event"] == "claim" and e["interface"] == i["name"]}
                          | {cl["pr"] for cl in i["claims"]})
            standing_now = {cl["pr"] for cl in i["claims"] if not cl["expired"]}
            i["tried"] = {"dropped": [n for n in ever if n not in merged and n not in standing_now],
                          "refusals": sum(refusals.get(n, 0) for n in ever),
                          # who looked for a refutation of it and found none
                          "looked": sorted(lookers.get(i["name"], ()))}
    else:
        for i in interfaces:
            i["tried"] = None

    work, attention, doubtful = _rank(c["roots"], cs, interfaces, estimates, penalty, doubts, after)

    contributions = [{
        "id": k["id"], "author": bot.author_of(k["id"]),
        "kind": "refutation" if k["provides"] == BOTTOM else "plan" if k["requires"] else "fill",
        "provides": k["provides"], "requires": k["requires"], "imports": k["imports"],
        "verified": k["verified"], "dead": k["id"] in dead,
        "path": f"Contrib/P{k['id']}.lean",
    } for k in sorted(cs, key=lambda k: k["id"])]

    links = []
    for f in files:
        if (m := re.fullmatch(r"Link/R([1-9][0-9]*)\.lean", f)):
            text = bot.hub.read(main, f).decode(errors="replace")
            root = re.findall(r"^def term : (.+?) :=", text, re.M)
            links.append({"revision": int(m.group(1)), "root": root[-1] if root else None, "path": f,
                          "verified": f"verified/R{m.group(1)}.json" in files})
    return {
        "schema": SCHEMA, "repository": repository, "main": main, "roots": c["roots"],
        "interfaces": interfaces, "contributions": contributions, "work": work,
        "claims": claimed, "claim_ttl_hours": ttl, "claim_penalty": penalty, "estimates": estimates,
        "attention": attention, "attention_after": after,
        "doubts": doubts, "doubtful": doubtful, "looks": looked,
        "links": sorted(links, key=lambda l: l["revision"]),
        "broken": {"prs": c["broken"]["removed"], "modules": c["broken"]["modules"]},
        "unreadable": c["refused"], "alarm": at["compiled"]["alarm"],
    }


# ---- for people ------------------------------------------------------------

#: How a state is shown: a mark and a word, so that it never rests on colour.
SHOWN = {"verified": ("✔", "verified"), "solved": ("✓", "solved"), "open": ("○", "open"),
         "refuted": ("✗", "refuted"), "idle": ("·", "not needed")}


def _url(s: dict, path: str | None) -> str | None:
    return f"https://github.com/{s['repository']}/blob/{s['main']}/{path}" if s["repository"] and path else None


def _pr(s: dict, n: int) -> str:
    return f"[#{n}](https://github.com/{s['repository']}/pull/{n})" if s["repository"] else f"P{n}"


def _name(s: dict, i: dict) -> str:
    url = _url(s, i["path"])
    return f"[`{i['name']}`]({url})" if url else f"`{i['name']}`"


def _claims(s: dict, i: dict) -> str:
    return ", ".join(f"{_pr(s, c['pr'])} {_cell(c['author'])}" + (" (lapsed)" if c["expired"] else "")
                     for c in i["claims"])


def _refuted(s: dict, i: dict) -> str:
    by = i["refuted_by"]
    if not by:
        return ""
    return f" by {_pr(s, by[0])}" + (" through " + ", ".join(_pr(s, n) for n in by[1:]) if by[1:] else "")


def _doubtful(s: dict, by_name: dict, most: int = 5) -> str:
    """Where to look for a refutation, most doubtful first."""
    lines = ["**To test for a refutation**, the most doubtful first. The number is a guess at the work to "
             "refute the interface: less after claims on it were dropped, more after someone looked and "
             "found nothing, and no more than that of anything that follows from it. A refutation is a "
             "pull request like any other, with `term : <interface> → False`.", ""]
    for e in s["doubtful"][:most]:
        i = by_name[e["iface"]]
        where = "" if e["target"] == e["iface"] else f", by refuting {_name(s, by_name[e['target']])}, which follows from it"
        spare = f"; would spare {e['damage']} of work on what is needed beside it" if e["damage"] else ""
        looked = f"; looked at by {', '.join(_cell(a) for a in i['tried']['looked'])}" if i["tried"] and i["tried"]["looked"] else ""
        lines.append(f"- {_name(s, i)}: {e['doubt']}{where}{spare}{looked}")
    if len(s["doubtful"]) > most:
        lines.append(f"- and {len(s['doubtful']) - most} more in `state.json` (`doubtful`)")
    return "\n".join(lines)


def _cell(text: str) -> str:
    return text.replace("|", "\\|").replace("\n", " ")


def diagram(s: dict) -> str:
    """The project as a Mermaid flowchart: an interface points to each plan
    for it, and a plan to what it requires."""
    ifaces = s["interfaces"]
    plans = [k for k in s["contributions"] if k["kind"] == "plan"]
    cut = len(ifaces) + len(plans) > DIAGRAM_NODES
    if cut:
        ifaces = [i for i in ifaces if i["root"] or i["state"] == "open"]
        kept = {i["name"] for i in ifaces}
        plans = [k for k in plans if k["provides"] in kept and not k["dead"]]
    shown = {i["name"]: f"i{n}" for n, i in enumerate(ifaces)}
    lines = ["flowchart TD"]
    for i in ifaces:
        mark, word = SHOWN[i["state"]]
        by = f" by P{i['solved_by']}" if i["solved_by"] else ""
        live = [c for c in i["claims"] if not c["expired"]] if i["state"] == "open" else []
        by += ", claimed" if live else ""
        label = f"{'ROOT ' if i['root'] else ''}{i['name']}<br/>{mark} {word}{by}"
        lines.append(f'  {shown[i["name"]]}["{label}"]:::{i["state"]}')
    for k in plans:
        lines.append(f'  p{k["id"]}(("P{k["id"]}{" dead" if k["dead"] else ""}")):::plan')
        if k["provides"] in shown:
            lines.append(f'  {shown[k["provides"]]} --> p{k["id"]}')
        lines += [f'  p{k["id"]} --> {shown[r]}' for r in dict.fromkeys(k["requires"]) if r in shown]
    lines += [
        "  classDef verified fill:#0aac23,stroke:#0aac23,color:#ffffff",
        "  classDef solved fill:#ffffff,stroke:#0aac23,stroke-width:3px,color:#191919",
        "  classDef open fill:#fbb315,stroke:#fbb315,color:#0b0b0b",
        "  classDef refuted fill:#dc3c3d,stroke:#dc3c3d,color:#ffffff",
        "  classDef idle fill:#ffffff,stroke:#9c9c9c,stroke-dasharray:4 3,color:#666666",
        "  classDef plan fill:#ffffff,stroke:#666666,color:#191919",
    ]
    note = ("\n\nThe project is too large for one diagram: this one shows the roots, the open "
            "interfaces and the live plans for them. `index.html` shows everything.") if cut else ""
    return "```mermaid\n" + "\n".join(lines) + "\n```" + note


def _rank(roots: list[str], cs: list[dict], interfaces: list[dict], estimates: dict, penalty: int,
          doubts: dict, after: int) -> tuple[list[str], list[str] | None, list[dict]]:
    """The order to take the work in (the core's ranking), written into
    `interfaces`: standing claims and estimates move it, and nothing else
    reads them. Returns the work list, what on it needs a second look
    (`None` where claims were not read), and the list for refuters."""
    standing = {i["name"]: sum(1 for cl in i["claims"] if not cl["expired"]) for i in interfaces}
    tried = {i["name"]: i["tried"] for i in interfaces if i["tried"]}
    ranked = core({"op": "rank", "roots": roots, "level": "compiled",
                   # In the order of their numbers, whatever order they were read in: the
                   # same project and the same claims give the same list.
                   "contributions": sorted(cs, key=lambda k: k["id"]),
                   "estimates": sorted(estimates.items()), "penalty": penalty,
                   "claims": sorted((n, k) for n, k in standing.items() if k),
                   # What is recorded of doubt: a maintainer's figures, claims that came to
                   # nothing, and contributors who looked for a refutation and found none.
                   "doubts": sorted(doubts.items()),
                   "dropped": sorted((n, len(x["dropped"])) for n, x in tried.items() if x["dropped"]),
                   "looks": sorted((n, len(x["looked"])) for n, x in tried.items() if x["looked"])})
    entries = {e["iface"]: (at_, e) for at_, e in enumerate(ranked["entries"], 1)}
    for i in interfaces:
        at_, e = entries.get(i["name"], (None, {}))
        i.update(number=ranked["numbers"].get(i["name"]), rank=at_, direct=e.get("direct"),
                 score=e.get("score"), via=e.get("via"),
                 doubt=ranked["doubts"].get(i["name"]), doubt_direct=ranked["doubt_direct"].get(i["name"]))
    work = [e["iface"] for e in ranked["entries"]]
    attention = None
    if all(i["tried"] is not None for i in interfaces):
        by_name = {i["name"]: i for i in interfaces}
        attention = [n for n in work if len(by_name[n]["tried"]["dropped"]) >= after]
    return work, attention, ranked["doubtful"]


def refresh(s: dict, pulls: list[dict], now: float | None = None) -> dict:
    """A published state, brought up to the pull requests as they are now.

    The state on the project's page is of the right main but only as fresh
    as the last job that wrote it: a claim opened since is on a pull request
    and not on the page. What depends on the pull requests is worked out
    again here (claims, what was tried, the order of the work, the list for
    refuters), from `s` and `pulls` alone: `s` stands in for the ledger,
    which had every claim `s` shows when `s` was written. The result is what
    the project's own job would write now."""
    s = json.loads(json.dumps(s))
    names = [i["name"] for i in s["interfaces"]]
    merged = {k["id"] for k in s["contributions"]} | set(s["broken"]["prs"])
    claimed = claims(pulls, names, time.time() if now is None else now, s["claim_ttl_hours"], merged)
    looked = looks(pulls, names)
    before = {}
    for i in s["interfaces"]:
        before[i["name"]] = set((i.get("tried") or {}).get("dropped", [])) | {cl["pr"] for cl in i["claims"]}
        i["claims"] = []
    _place(claimed, s["interfaces"])
    for i in s["interfaces"]:
        was = i.get("tried") or {"dropped": [], "refusals": 0, "looked": []}
        ever = before[i["name"]] | {cl["pr"] for cl in i["claims"]}
        standing = {cl["pr"] for cl in i["claims"] if not cl["expired"]}
        i["tried"] = {"dropped": sorted(n for n in ever if n not in merged and n not in standing),
                      "refusals": was["refusals"],
                      "looked": sorted(set(was["looked"]) | {l["author"] for l in looked
                                                             if l["interface"] == i["name"]})}
    cs = [{k: c[k] for k in ("id", "provides", "requires", "imports", "verified")} for c in s["contributions"]]
    work, attention, doubtful = _rank(s["roots"], cs, s["interfaces"], s["estimates"], s["claim_penalty"],
                                      s["doubts"], s["attention_after"])
    s.update(claims=claimed, looks=looked, work=work, attention=attention, doubtful=doubtful)
    return s


def markdown(s: dict) -> str:
    """The state as a page the hosting service renders as it is."""
    by_name = {i["name"]: i for i in s["interfaces"]}
    by_id = {k["id"]: k for k in s["contributions"]}
    roots = [by_name[r] for r in s["roots"] if r in by_name]
    count = lambda st: sum(1 for i in s["interfaces"] if i["state"] == st)
    title = s["repository"] or "the project"
    out = [f"# Blueprint of {title}", "",
           f"Main at `{s['main'][:12]}`. Written by the rave bot from main; do not edit. "
           "The same data for programs is in [`state.json`](state.json), and "
           "[`index.html`](index.html) is this page with a diagram to click through.", ""]
    if s["alarm"]:
        out += ["> **ALARM.** `False` is derivable from the merged contributions. Nothing below can be relied on.", ""]
    done = sum(1 for r in roots if r["state"] in ("solved", "verified"))
    out += [f"**{done} of {len(roots)} roots solved** ({sum(1 for r in roots if r['state'] == 'verified')} verified). "
            f"Interfaces: {count('verified')} verified, {count('solved')} solved, {count('open')} open, "
            f"{count('refuted')} refuted, {count('idle')} not needed. "
            f"{len(s['contributions'])} contributions.", ""]

    out += ["## Open: what can be worked on", ""]
    if s["work"]:
        out += ["Each of these is needed for a root and has no solution yet. A solution is a pull request "
                "adding `Contrib/P<n>.lean` with a term of the interface's type, either directly or from "
                "new, smaller interfaces it declares.", "",
                "The list is in the order to take it. *To a root* is the least work left, in interfaces "
                "still to solve, on a way to a root that solves this one directly; a standing claim counts "
                f"as {s['claim_penalty']} more, so that the next to come looks elsewhere first. An entry "
                "without a number has a plan that leads somewhere: it is ranked through what the plan needs."
                + (f" ⚠ marks an interface that {s['attention_after']} or more claims were dropped on: it may be "
                   "too large for one contribution and want a plan, or it may ask for something that cannot be had."
                   if s["attention"] else ""), "",
                "| | interface | what it asks for | to a root | needed by | plans so far | claimed by |",
                "|---|---|---|---|---|---|---|"]
        for name in s["work"]:
            i = by_name[name]
            need = "a root" if i["root"] else ", ".join(_pr(s, n) for n in i["required_by"] if not by_id[n]["dead"])
            plans = ", ".join(_pr(s, n) + (" (dead)" if by_id[n]["dead"] else "") for n in i["plans"]) or "none"
            score = "" if i["score"] is None else str(i["score"])
            if name in (s["attention"] or []):
                score += f" ⚠ {len(i['tried']['dropped'])} claims dropped"
            out.append(f"| {i['rank']} | {_name(s, i)} | {_cell(i['doc']) or '(no comment)'} | {score} | {need} "
                       f"| {plans} | {_claims(s, i)} |")
        out += ["", "**To work on one**, say so first: open a draft pull request whose description has the line "
                "`Claims: <interface>`. Its number `n` is the one your contribution will have, so your file is "
                "`Contrib/P<n>.lean`. Push it, mark the pull request ready for review, and the gate decides. "
                f"A claim blocks nobody, and lapses after {s['claim_ttl_hours']} hours with nothing happening "
                "on the pull request. With rave at hand, `python3 -m rave claim <interface>` in a clone "
                "does the first step and writes the file to start from, `check` runs the gate there, and "
                "`send` pushes and marks ready."
                + ("" if s["claims"] is not None else " (Claims were not read for this page.)")]
        out += ["", _doubtful(s, by_name)]
    else:
        out.append("Nothing is open.")
    out += ["", "## Diagram", "",
            "A box is an interface, a circle a plan. An interface is solved by any one fill or plan; "
            "a plan needs everything it points to.", "", diagram(s), ""]

    out += ["## Roots", "", "| root | state | how |", "|---|---|---|"]
    links = {l["root"]: l for l in s["links"]}
    for r in roots:
        how = f"by {_pr(s, r['solved_by'])}" if r["solved_by"] else _refuted(s, r).strip() if r["state"] == "refuted" else ""
        if r["name"] in links:
            l = links[r["name"]]
            how += f", linked as R{l['revision']}" + (" and judged" if l["verified"] else "")
        out.append(f"| {_name(s, r)} | {' '.join(SHOWN[r['state']])} | {how} |")

    rest = [i for i in s["interfaces"] if not i["root"]]
    if rest:
        out += ["", "## Interfaces", "", "| interface | state | solved by | plans | required by |", "|---|---|---|---|---|"]
        for i in rest:
            out.append(f"| {_name(s, i)} | {' '.join(SHOWN[i['state']])}{_refuted(s, i) if i['state'] == 'refuted' else ''} | "
                       f"{_pr(s, i['solved_by']) if i['solved_by'] else ''} | "
                       f"{', '.join(_pr(s, n) for n in i['plans'])} | "
                       f"{', '.join(_pr(s, n) for n in i['required_by'])} |")
    if s["contributions"]:
        out += ["", "## Contributions", "", "| | from | kind | provides | requires | |", "|---|---|---|---|---|---|"]
        for k in s["contributions"]:
            notes = [w for w, yes in (("verified", k["verified"]), ("dead", k["dead"])) if yes]
            out.append(f"| {_pr(s, k['id'])} | {k['author'] or ''} | {k['kind']} | `{k['provides']}` | "
                       f"{', '.join(f'`{r}`' for r in k['requires'])} | {', '.join(notes)} |")
    if s["broken"]["prs"]:
        out += ["", "## Broken", "", "These no longer build and count for nothing: "
                + ", ".join(_pr(s, n) for n in s["broken"]["prs"]) + "."]
    return "\n".join(out) + "\n"


def page(s: dict) -> str:
    """The state as one HTML file with nothing to fetch."""
    template = (Path(__file__).parent / "blueprint.html").read_text()
    data = json.dumps(s, sort_keys=True).replace("</", "<\\/")
    return template.replace("/*STATE*/null", data)


def render(s: dict) -> dict[str, str]:
    """The files of a published state."""
    return {"state.json": json.dumps(s, indent=1, sort_keys=True) + "\n",
            "README.md": markdown(s), "index.html": page(s)}


def write(s: dict, dir: Path) -> None:
    dir.mkdir(parents=True, exist_ok=True)
    for name, text in render(s).items():
        (dir / name).write_text(text)


def publish(hub: Hub, s: dict, ref: str = "refs/heads/rave-state", attempts: int = 5,
            main: str = "refs/heads/main") -> str | None:
    """Put the state on a branch of its own, which holds only these files
    and shares no history with main. The branch is moved only forward along
    main: a state for a main that the branch's state already includes is not
    written. Returns the commit, or `None` if nothing was to be written."""
    files = {name: text.encode() for name, text in render(s).items()}
    for _ in range(attempts):
        tip = Hub.rev(hub, ref) if _fetch(hub, ref) else None
        if tip:
            held = {n: hub.read(tip, n) for n in hub.files(tip) if n in files}
            if held == files:
                return None
            try:
                old = json.loads(held.get("state.json", b"{}")).get("main")
            except ValueError:
                old = None
            if old and old != s["main"] and _includes(hub, old, s["main"], main):
                return None
        tree = hub.edit_tree(None, files, [])
        commit = hub.commit_tree(tree, [tip] if tip else [], f"state of {s['main'][:12]}")
        if hub.cas(ref, commit, tip or _absent(hub)):
            return commit
    raise ShellError(f"the state could not be put on {ref} in {attempts} attempts")


def _includes(hub: Hub, newer: str, older: str, main: str) -> bool:
    """Whether the commit `newer` has `older` in its history. `newer` was
    read off the published state, and is a main this clone may not have
    seen: a job that started before a merge reads the state another job
    wrote after it. Git answers "unknown commit" then, which must not be
    taken for "not newer", so main is fetched and git is asked again."""
    asked = lambda: hub.git("merge-base", "--is-ancestor", older, newer, check=False).returncode
    rc = asked()
    if rc not in (0, 1) and hasattr(hub, "remote"):
        hub.git("fetch", "--quiet", "--no-tags", hub.remote, f"+{main}:refs/rave/main-now", check=False)
        rc = asked()
    return rc == 0


def _fetch(hub: Hub, ref: str) -> bool:
    if hasattr(hub, "fetch"):
        return hub.fetch(ref)
    return hub.git("rev-parse", "--verify", "--quiet", ref, check=False).returncode == 0


def _absent(hub: Hub) -> str:
    return "" if hasattr(hub, "fetch") else "0" * 40
