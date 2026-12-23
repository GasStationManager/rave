"""The gate's decision on a pull request, as the comment the bot leaves there:
a sentence for people and the record itself for programs."""

import json
import os
import sys


def report(path: str) -> str:
    try:
        r = json.load(open(path))
    except ValueError:
        return "**rave**: the gate could not decide. This is the gate's failure, not the pull request's; see the job's log."
    if r["decision"] == "accept":
        merged = f", merged as `{r['commit'][:12]}`" if r.get("commit") else ""
        line = f"**rave**: accepted{merged}."
    elif r["decision"] == "held":
        why = {"check_missing": "the check `{check}` has not run for this commit",
               "check_running": "the check `{check}` is still running",
               "check_failed": "the check `{check}` did not succeed ({conclusion})",
               "label": "the label `{label}` holds it"}
        reasons = "; ".join(why.get(x.get("code"), "{code}").format(**x) for x in r.get("reasons", []))
        line = (f"**rave**: accepted by the gate, and held: {reasons}. This project merges only when its checks "
                "have succeeded for the commit and no label holds the pull request; nothing is asked of the "
                "contribution itself. It is merged when that is so.")
    else:
        line = f"**rave**: refused, `{r.get('code')}`: {r.get('detail', '')}".rstrip(": ") + "."
    errors = (r.get("build") or {}).get("errors") or []
    if errors:
        shown = "\n\n".join(errors).replace("```", "` ` `")
        line += f"\n\nThe first error{'s' if len(errors) > 1 else ''} of the build:\n\n```\n{shown}\n```\n\n"
    where = os.environ.get("RAVE_STATE_URL")
    if where:
        line += f" What is solved and what is open: [the project's state]({where})."
    record = json.dumps(r, indent=2, sort_keys=True).replace("```", "` ` `")
    return f"{line}\n\n<details><summary>record</summary>\n\n```json\n{record}\n```\n\n</details>\n"


REVISE = ("Files on main are never edited. To put it right, open a new pull request with the "
          "contribution corrected; it is gated like any other.")


def notices(path: str) -> dict[int, str]:
    """What to tell on which pull request, given the ledger entries a run
    made: that a merged contribution no longer builds, or was removed."""
    try:
        with open(path) as f:
            entries = json.load(f)
    except (OSError, ValueError):
        return {}
    out: dict[int, list[str]] = {}
    for e in entries:
        if e.get("event") == "broken":
            log = (e.get("log_tail") or "").replace("```", "` ` `")[-1500:]
            mods = ", ".join(f"`{m}`" for m in e.get("modules", []))
            head = f"**rave**: this contribution no longer builds on main ({mods}, at `{e['at'][:12]}`). "
            if e.get("imports"):
                on = ", ".join(f"#{n}" for n in e["imports"])
                why = f"It imports {on}, which no longer builds. "
            else:
                why = ("It built when it was merged, so its build depends on something that has changed "
                       "since: the machine it runs on, or the time. ")
            out.setdefault(e["pr"], []).append(
                head + why + "Until it builds again it counts for nothing, and a maintainer may remove it.\n\n"
                f"{REVISE}\n\n<details><summary>end of the build log</summary>\n\n```\n{log}\n```\n\n</details>\n")
        elif e.get("event") == "claim_settled":
            by = f", by #{e['by']}" if e.get("by") else ""
            what = ("It cannot be solved, so nothing is left to do for it."
                    if e.get("state") == "refuted" else
                    "Nothing is left to fill for it. A second solution is still a contribution, "
                    "and is gated like any other.")
            out.setdefault(e["pr"], []).append(
                f"**rave**: `{e['interface']}`, which this pull request claims, is {e.get('state')} now{by}. "
                f"{what} To drop the claim, close this pull request.\n")
        elif e.get("event") == "excised":
            for n in e.get("removed", []):
                why = "" if n == e.get("pr") or e.get("pr") is None else f" with P{e['pr']}, which it imports"
                out.setdefault(n, []).append(
                    f"**rave**: this contribution was removed from main{why} "
                    f"(`{e['commit'][:12]}`): {e.get('reason', '')}\n\n{REVISE}\n")
    return {n: "\n".join(texts) for n, texts in out.items()}


if __name__ == "__main__":
    if sys.argv[1] == "--notices":
        for n, text in notices(sys.argv[2]).items():
            open(f"{sys.argv[3]}/{n}.md", "w").write(text)
    else:
        print(report(sys.argv[1]))
