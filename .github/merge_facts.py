"""What GitHub has for a pull request at a commit, for a project that holds
merges (`[merge]` in rave.toml): the check runs GitHub Actions made for that
commit, oldest first, and the pull request's labels. Printed as JSON for
`rave submit --merge-facts`. It reads and reports; the core decides.

Only check runs made by GitHub Actions count: a check of that name made by
another app is not the project's job."""

import json
import os
import subprocess
import sys


def gh(path: str, query: str) -> list:
    r = subprocess.run(["gh", "api", "--paginate", path, "--jq", query], capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit(f"gh api {path}: {r.stderr.strip()[-400:]}")
    return [json.loads(line) for line in r.stdout.splitlines() if line.strip()]


def main() -> None:
    repo, pr, head = os.environ["GITHUB_REPOSITORY"], os.environ["RAVE_PR"], os.environ["RAVE_HEAD"]
    runs = gh(f"repos/{repo}/commits/{head}/check-runs?per_page=100",
              '.check_runs[] | select(.app.slug == "github-actions") | {id, name, status, conclusion} | tojson')
    labels = gh(f"repos/{repo}/issues/{pr}/labels?per_page=100", ".[] | .name | tojson")
    print(json.dumps({
        "checks": [{"name": r["name"], "status": r["status"], "conclusion": r["conclusion"]}
                   for r in sorted(runs, key=lambda r: r["id"])],
        "labels": labels}))


if __name__ == "__main__":
    main()
