#!/usr/bin/env python3
"""generate.py — emit the Challenge and the Solution of the construction-level package.

One source of truth: the proposition list in props_a.py and props_b.py.  The statement and
the docstring of every proposition are emitted byte-identically into both files; the only
difference is the proof, which is a single sorry in the Challenge.
"""

from __future__ import annotations

import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from props_a import PROPS_A
from props_b import PROPS_B

HERE = os.path.dirname(os.path.abspath(__file__))
BT = chr(96)

HEADER_CHALLENGE = """/- IspAudit2/Challenge.lean — the construction-level consequences of the audit, stated
   for the Palomar Comparator.

   These are the audit's own statements about the audited construction itself.  Each one
   takes the audited construction's hypotheses as explicit hypotheses and concludes
   something about the construction's operators, its dimension bookkeeping or its limit
   sequence.  The companion file @BT@IspAudit2/Solution.lean@BT@ states the same propositions
   with the same types and proves them.

   This file imports Mathlib only, and so does the Solution.  The audited development is
   not imported: the construction's hypotheses are spelled out here, and each of them is
   attributed to the audited paper and to the audited artefact in the README.

   The propositions are grouped as the audited construction groups them: the Fibers step,
   the Reach step, the Limit step, and the transfer between the audited paper's operator
   and the audited construction's operator. -/"""

HEADER_SOLUTION = """/- IspAudit2/Solution.lean — the construction-level consequences of the audit, proved.

   The statements and docstrings are byte-identical to those in @BT@IspAudit2/Challenge.lean@BT@;
   the proofs are ours.  The file imports Mathlib only, and so does the Challenge.

   Every proposition is a statement about the audited construction: its hypotheses are
   spelled out in the statement, so that the reader can check the consequence without
   taking the audited development on trust. -/"""

PREAMBLE = """
module

public import Mathlib

open Polynomial Module Filter Topology
open scoped InnerProductSpace BigOperators

@[expose] public section

noncomputable section

namespace IspAudit2
"""

GROUPS = [
    ("Fibers", """
section Fibers

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
""", PROPS_A[:4]),
    ("Reach", """
section Reach
""", PROPS_A[4:]),
    ("Limit", """
section Limit
""", PROPS_B[:4]),
    ("Control", """
section Control

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
""", PROPS_B[4:]),
]


def render_prop(prop, is_challenge):
    name, doc, stmt, proof = prop
    doc = doc.replace("@BT@", BT)
    stmt = stmt.replace("@BT@", BT)
    proof = proof.replace("@BT@", BT)
    out = ["/--"]
    for line in doc.split("\n"):
        out.append(("  " + line).rstrip())
    out.append("-/")
    out.append(stmt + " :=")
    out.append("  by sorry" if is_challenge else proof)
    out.append("")
    return out


def render_file(header, is_challenge):
    out = [header.replace("@BT@", BT), PREAMBLE.rstrip("\n"), ""]
    for title, section_head, props in GROUPS:
        out.append(section_head.rstrip("\n"))
        out.append("")
        for prop in props:
            out.extend(render_prop(prop, is_challenge))
        out.append("end %s" % title)
        out.append("")
    out.append("end IspAudit2")
    out.append("")
    return "\n".join(out)


def main():
    challenge = render_file(HEADER_CHALLENGE, True)
    solution = render_file(HEADER_SOLUTION, False)
    os.makedirs(os.path.join(HERE, "IspAudit2"), exist_ok=True)
    with open(os.path.join(HERE, "IspAudit2", "Challenge.lean"), "w", encoding="utf-8") as fh:
        fh.write(challenge)
    with open(os.path.join(HERE, "IspAudit2", "Solution.lean"), "w", encoding="utf-8") as fh:
        fh.write(solution)
    names = []
    for _, _, props in GROUPS:
        for prop in props:
            names.append("IspAudit2.%s" % prop[0])
    config = {
        "challenge_module": "IspAudit2.Challenge",
        "solution_module": "IspAudit2.Solution",
        "theorem_names": names,
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    with open(os.path.join(HERE, "comparator.json"), "w", encoding="utf-8") as fh:
        json.dump(config, fh, indent=2, ensure_ascii=False)
        fh.write("\n")
    print("wrote Challenge.lean (%d lines), Solution.lean (%d lines), %d theorems"
          % (challenge.count("\n"), solution.count("\n"), len(names)))
    for _, _, props in GROUPS:
        for prop in props:
            print("   ", prop[0])


if __name__ == "__main__":
    main()
