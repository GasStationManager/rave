"""The gate's decision on a pull request, as the comment the bot leaves there:
a sentence for people and the record itself for programs."""

import json
import sys


def report(path: str) -> str:
    try:
        r = json.load(open(path))
    except ValueError:
        return "**rave**: the gate could not decide. This is the gate's failure, not the pull request's; see the job's log."
    if r["decision"] == "accept":
        merged = f", merged as `{r['commit'][:12]}`" if r.get("commit") else ""
        line = f"**rave**: accepted{merged}."
    else:
        line = f"**rave**: refused, `{r.get('code')}`: {r.get('detail', '')}".rstrip(": ") + "."
    record = json.dumps(r, indent=2, sort_keys=True).replace("```", "` ` `")
    return f"{line}\n\n<details><summary>record</summary>\n\n```json\n{record}\n```\n\n</details>\n"


if __name__ == "__main__":
    print(report(sys.argv[1]))
