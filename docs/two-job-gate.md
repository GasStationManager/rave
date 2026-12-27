# The gate as two jobs

A proposal, not built. Today one job builds contributed code and pushes to
main. Its only protection is the sandbox (DESIGN §6.3): code that got out of
it, through a fault in the kernel or in `bwrap`, would run as the job's user
and find a token that can write to the repository. Limits do not change
that. This describes the split that would, what it costs, and what it leaves
as it is.

## The jobs

**Judge.** Permission `contents: read` and nothing else; checkout with
`persist-credentials: false`. It does everything that runs or loads
contributed code: builds main if no build of it is kept, builds the merged
tree, probes it. It ends by writing one file, `result.json`, as an artifact
of the run.

**Act.** `needs: judge`, permissions `contents: write` and
`pull-requests: write`. It builds nothing, probes nothing and installs no
project dependency. It needs `rave-core`, git and Python. It takes the
judge's file as a claim about one commit, decides with its own core, and
merges, writes the ledger and comments.

The two run on different machines, so what gets out of the sandbox in the
first has a token that can read a repository, and the machine goes away. For
a public repository that token opens nothing that is not open. For a private
one it can read the repository.

## What crosses

One file, written by a job that must be taken to be lost:

    {"version": 1, "pr": 7, "head": "<sha>", "base": "<sha>", "tree": "<sha>",
     "config_sha256": "…", "need": ["Contrib.P7"],
     "build": {"ok": true, "seconds": 4.1, "errors": [], "log_tail": ""},
     "tampered": [], "probes": [ … ], "missing": []}

`probes` are the lines of `rave-probe` for the modules in `need`, which the
core reads today; `missing` lists modules of main that do not build.

No compiled file crosses, and no git object. The act job never opens an
`.olean`. Nothing of the first job is used as a path, a ref, a command or a
workflow expression: the file is downloaded to a fixed place, read by one
program, and the pull request's number and author come from the event, or
from the service for a run by hand.

## What the act job does with it

1. Read at most 8 MB, as strict JSON: the keys above and no others, the
   types above, bounded lists and strings, ids of 40 hexadecimal digits. Any
   failure is an error of the gate (exit 2), never a refusal: it says
   something of the job and nothing of the contribution.
2. Fetch main and the pull request itself. `pr` must be the event's, `head`
   the pull request's head. If main is no longer `base`, the result is of no
   use: record `raced` and start a new run (below).
3. Compute the merge with its own git and compare the tree with `tree`.
   Compute the changed files, the manifest's files and the configuration
   from its own objects, as `Bot.observe` does. Compare `config_sha256`.
4. Ask its own core what is needed (`need_build`, with the modules). `need`
   must be that list. Then give the core its own request with `build_ok`,
   `probes` and `tampered` from the file, and take the core's decision. The
   judge's file holds no decision, so there is none to believe.
5. Holds, the commit, the compare-and-swap push and the ledger entry are as
   today. The entry also gets the digest of `result.json` and the run's id.
6. Text from the file (`errors`, `log_tail`) reaches a comment and the
   ledger. It is cut to length, control characters are removed, and it is
   put in a code block longer than any run of backquotes in it, so that it
   can mention nobody and draw nothing.

So a judge's file, however it was made, can bring about one thing: that main
takes the pull request's own tree, for a pull request that adds files in the
three directories the scope rule allows.

## What this protects and what it does not

It protects the token: main's history, the ledger, the workflow, the
specification, and whatever else the token can write.

It does not protect the verdict. Whether the files build, and what the probe
saw in them, is known only from the machine that ran them. Code that gets
out of the sandbox there can write `"ok": true` for a contribution that does
not build or depends on `sorry`. The act job would merge it. Today it would
too. It is found when main is next built (it is then `broken`, DESIGN §6.8)
or when a link is judged, which reads the exported term and not the probe's
word. A third job, on a clean machine, that builds again before the push
would not help: it runs the same code.

## What has to change

- **`rave submit`** is one loop: observe, build, decide, push, and again if
  main moved. It becomes two commands, for example `rave judge --out FILE`
  and `rave act --result FILE`, with `Bot.observe` and the core's request
  shared. The one-process `submit` stays, for local use and the tests.
- **The state page.** After a merge the job writes `rave-state`, and that
  builds and probes main, so it cannot be done by the act job. It needs the
  same treatment: a judge that builds main and hands over its manifests, and
  an act that computes the status with the core and pushes. The `claim` job
  is that pair too, unless it reuses the manifests published last. This is
  about half the work.
- **`link`** builds main from nothing, exports, judges, generates a program
  and commits `Link/R*`. The commit is the only step that needs the token.
  Its records would cross as files, and the act job can check their names,
  sizes and that they are the ones a link makes; it cannot judge again
  without Lean. It has to trust them. A link's verdict is worth more than a
  gate's, and the strong judge runs in a sandbox of its own; the owner may
  want links in a third job that has built nothing contributed by the time
  it judges.
- **`excise`** rebuilds what is left before it commits. That build moves to
  a judge.
- **The composite action.** An action is steps of one job. A split needs
  either two uses of the action in the project's workflow
  (`command: judge`, `command: act`) or a reusable workflow. Each project
  has to copy the new `rave.yml`; `@v0` alone cannot bring the split to a
  project that has the old one, and the old one should go on working.
- **The events that need no build** (a refusal by scope, a draft, an answer
  already in the ledger) would each start two jobs. The first can say that
  there is nothing to do and the second be skipped.
- **Caches.** The judge restores and saves builds of main as now, checked by
  digest, though the digests are in the same cache. The act job must restore
  none of these, nor a toolchain or a build of rave that a judge could have
  written. It needs `rave-core` from somewhere else: built in the act job
  (which then installs Lean), or a released binary with a
  digest. A cache the scheduled run writes has the same fault if that run
  builds contributed code, and it does.
- **The race.** When main moves between the jobs, all of the judge's work is
  lost. That happens now too, and the window grows by the time the second
  job takes to start. With merges every few minutes this is rare; with
  many at once each merge sends the others round again. Either all act jobs
  share one concurrency group and a loser asks for a new run (the act job
  would need `actions: write` for that), or judge and act together do, which
  makes the gate serial.
- **Dependencies** (`deps`) are needed by the judge only.

## Cost

One more machine for each accepted pull request. A job takes about 40 to 50
seconds now, most of it setting up (DESIGN §6.7); a second one that builds
nothing should take less. This was not measured. In code: a schema and its validation, two commands, the state and
excise pairs, the action and the example workflow, tests that hand the act
job forged files. The parts that decide (`rave-core`) do not change.

## Smaller steps

- Do the gate only, and leave `link` and `excise`, which a maintainer starts
  by hand, in one job. But they build main, which holds merged contributed
  code, with the token beside it, and so does the state page after each
  merge: until that moves too, an attacker has only to be merged first.
  The gate alone is therefore not worth releasing as the fix.
- Take the token out of the environment and off the disk while anything
  contributed runs. In one job this helps little: the runner's own process
  holds it, and the job's user can read that process, or become root.
- An approval before a first-time account's pull request runs. It needs no
  split and stops the cheapest attempts. GitHub's own setting for approving
  runs from forks does not apply to `pull_request_target`; it would have to
  be a protected environment on the job, or a label the gate asks for.

## For the owner to decide

1. Whether a verdict that can be forged by an escape is acceptable once the
   token is safe. If it is not, the split is not enough.
2. Whether links are to be judged on a machine of their own.
3. Serial gates, or lost work and `actions: write`, when main moves.
4. Where the act job gets `rave-core`.
