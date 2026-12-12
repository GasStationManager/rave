"""The order of the work list, on projects small enough to read: the
cases the design document describes. The properties are checked on
generated projects by the core's self-check."""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from rave.shell import core  # noqa: E402


def c(id: int, provides: str, *requires: str) -> dict:
    return {"id": id, "provides": provides, "requires": list(requires), "imports": [], "verified": False}


def rank(roots, cs, estimates=(), claims=(), penalty=1) -> dict:
    r = core({"op": "rank", "roots": roots, "contributions": cs, "estimates": list(estimates),
              "claims": list(claims), "penalty": penalty})
    r["order"] = [e["iface"] for e in r["entries"]]
    r["scores"] = {e["iface"]: e["score"] for e in r["entries"]}
    return r


# R needs A, B and C; S needs D.
TWO = [c(1, "R", "A", "B", "C"), c(2, "S", "D")]


class Rank(unittest.TestCase):
    def test_nearest_root_first(self):
        r = rank(["R", "S"], TWO)
        # D alone solves a root; A, B and C are three to go. A root with a
        # plan is ranked through the plan, and comes last itself.
        self.assertEqual(r["order"], ["D", "A", "B", "C", "R", "S"])
        self.assertEqual(r["scores"], {"D": 1, "A": 3, "B": 3, "C": 3, "R": None, "S": None})
        self.assertEqual(r["numbers"], {"R": 3, "S": 1, "A": 1, "B": 1, "C": 1, "D": 1})
        self.assertEqual({e["iface"]: e["via"] for e in r["entries"] if e["via"]}, {"R": 1, "S": 2})

    def test_a_claim_sends_the_next_one_elsewhere(self):
        # Among the three that R needs, the claimed one is taken last.
        r = rank(["R", "S"], TWO, claims=[["A", 1]])
        self.assertEqual(r["order"], ["D", "B", "C", "A", "R", "S"])
        self.assertEqual((r["numbers"]["A"], r["numbers"]["R"]), (2, 4))
        # With D claimed, the way through R is still longer: D stays first.
        self.assertEqual(rank(["R", "S"], TWO, claims=[["D", 1]])["order"][0], "D")
        # Claimed three times over, it is not: a claim is a price, not a lock.
        r = rank(["R", "S"], TWO, claims=[["D", 3]])
        self.assertEqual(r["order"], ["A", "B", "C", "D", "R", "S"])
        self.assertEqual(rank(["R", "S"], TWO, claims=[["D", 3]], penalty=0)["order"][0], "D")

    def test_the_cheaper_plan(self):
        # A second plan for R, from E alone: R is one away, through it.
        cs = TWO + [c(3, "R", "E")]
        r = rank(["R"], cs)
        self.assertEqual((r["numbers"]["R"], r["order"]), (1, ["E", "A", "B", "C", "R"]))
        self.assertEqual(r["entries"][-1]["via"], 3)
        # Once A and B are filled the first plan is as near.
        r = rank(["R"], cs + [c(4, "A"), c(5, "B")])
        self.assertEqual((r["order"], r["scores"]["C"], r["scores"]["E"]), (["C", "E", "R"], 1, 1))

    def test_estimates(self):
        # The maintainers say B is large: the plan through it costs more, and D's root comes first anyway.
        r = rank(["R", "S"], TWO, estimates=[["B", 7]])
        self.assertEqual((r["numbers"]["R"], r["scores"]["A"], r["scores"]["B"]), (9, 9, 9))
        # An estimate on an interface with a plan prices solving it directly.
        r = rank(["R", "S"], TWO, estimates=[["R", 2]])
        self.assertEqual((r["numbers"]["R"], r["scores"]["R"]), (2, 2))
        self.assertEqual(r["order"], ["D", "R", "A", "B", "C", "S"])

    def test_plans_in_a_circle(self):
        # X from Y and Y from X: neither plan leads anywhere, so both are solved directly.
        r = rank(["X"], [c(1, "X", "Y"), c(2, "Y", "X")])
        self.assertEqual((r["order"], r["numbers"], sorted(r["leaves"])), (["X", "Y"], {"X": 1, "Y": 1}, ["X", "Y"]))
        # W waits for that circle and is no part of it: it is ranked through its plan.
        r = rank(["W"], [c(1, "X", "Y"), c(2, "Y", "X"), c(3, "W", "X", "Z")])
        self.assertEqual((r["numbers"]["W"], r["scores"]["W"], r["scores"]["Z"]), (2, None, 2))
        # A plan that requires what it provides is no plan: what else it requires is not work.
        r = rank(["R", "S"], TWO + [c(9, "D", "D", "Junk")])
        self.assertEqual(r["order"], ["D", "A", "B", "C", "R", "S"])
        self.assertNotIn("Junk", r["order"])

    def test_refuted_and_solved(self):
        # B is refuted: the plan through it is dead, and R is to be solved some other way.
        r = rank(["R", "S"], TWO + [c(3, "False", "B")])
        self.assertEqual((r["order"], r["numbers"]["B"], r["numbers"]["R"]), (["R", "D", "S"], None, 1))
        # D is filled: S is solved, and nothing of it is left on the list.
        r = rank(["R", "S"], TWO + [c(3, "D")])
        self.assertEqual((r["order"], r["numbers"]["S"], r["numbers"]["D"]), (["A", "B", "C", "R"], 0, 0))

    def test_a_refutation_passes_back(self):
        status = lambda roots, cs: core({"op": "status", "roots": roots, "contributions": cs})
        # N follows from A, and N is refuted: so is A, with no refutation of its own.
        # The plan for R that needs A is dead, and B, which only it needed, is no work.
        cs = [c(1, "R", "A", "B"), c(2, "N", "A"), c(3, "False", "N")]
        s = status(["R"], cs)
        self.assertEqual((s["refuted"], s["refutations"]), (["A", "N"], {"A": [3, 2], "N": [3]}))
        # (P2 is dead as a plan too: it can never be used to solve N.)
        self.assertEqual((s["dead"], s["open"], s["alarm"]), ([1, 2], ["R"], False))
        r = rank(["R"], cs)
        self.assertEqual((r["order"], r["numbers"]["A"], r["numbers"]["R"]), (["R"], None, 1))
        # Through several steps, and not before the last is there.
        chain = [c(1, "N1", "A"), c(2, "N2", "N1"), c(3, "N3", "N2")]
        self.assertEqual(status(["A"], chain)["refuted"], [])
        s = status(["A"], chain + [c(4, "False", "N3")])
        self.assertEqual(s["refutations"]["A"], [4, 3, 2, 1])
        self.assertEqual((s["refuted"], s["open"]), (["A", "N1", "N2", "N3"], []))
        # What needs something else as well passes nothing back while that is open:
        # N follows from A and X together. Once X is solved, it follows from A.
        cs = [c(1, "N", "A", "X"), c(2, "False", "N")]
        self.assertEqual(status(["A"], cs)["refuted"], ["N"])
        s = status(["A"], cs + [c(3, "X")])
        self.assertEqual((s["refuted"], s["refutations"]["A"], s["alarm"]), (["A", "N"], [2, 1, 3], False))
        # Refuting what an interface is solved FROM says nothing of the interface:
        # a plan is one way to solve it, and there may be others.
        s = status(["R"], [c(1, "R", "A"), c(2, "False", "A")])
        self.assertEqual((s["refuted"], s["dead"], s["open"]), (["A"], [1], ["R"]))
        # If a contradiction follows from nothing, the alarm is on and everything is refuted.
        s = status(["R", "Q"], [c(1, "A"), c(2, "False", "A")])
        self.assertEqual((s["alarm"], s["refuted"], s["open"]), (True, ["R", "Q", "A"], []))


if __name__ == "__main__":
    unittest.main()
