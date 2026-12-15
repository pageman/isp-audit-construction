#!/usr/bin/env python3
"""make_metadata.py — emit formalization.yaml for the construction-level package.

The list of declarations and their sources is generated from the same table of propositions
that generate.py uses, so the metadata cannot drift from the Lean files.
"""

from __future__ import annotations

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from props_a import PROPS_A
from props_b import PROPS_B

HERE = os.path.dirname(os.path.abspath(__file__))

ALL = PROPS_A + PROPS_B

# proposition -> (the place in the audited paper, the place in the audited artifact)
SOURCES = {
    "fibers_mean_sq": (
        "paper section 4, the Fibers step: the mean of the squared norms, inequality (3) applied level by level",
        "artifact Tower.pyth",
    ),
    "fibers_chebyshev": (
        "paper section 4, the Fibers step: by Chebyshev, at most a quarter of the sign strings are bad",
        "artifact Tower.pyth, used as the mean-square estimate",
    ),
    "fibers_good_estimate": (
        "paper section 4, the Fibers step: the estimate for a good sign string",
        "artifact Tower.Vm_V and Tower.Vp_V, the retraction of the embedding",
    ),
    "fibers_paper_step": (
        "paper section 4, the Fibers step at the paper's constants: 7/8 - sqrt(2)/4 > 1/2 and the bound 5/4",
        "artifact Tower.Vm_V with the embedding's norm sqrt 2",
    ),
    "reach_dim_needed": (
        "paper section 4: using Q - d^2 >= d^2 + d",
        "artifact IspMinimal.qual_reach, whose hypothesis is 2 * q <= d",
    ),
    "reach_dimension_growth": (
        "paper section 4: the dimension of the next block, Q = q D",
        "artifact IspMinimal.lemma2, IsBlock S (q * (d + 1))",
    ),
    "reach_second_level": (
        "paper section 4: the base level has dimension one, the next block has dimension Q = q D",
        "artifact IspMinimal.lemma2 and Level.baseLevel",
    ),
    "reach_announcement_permits_failure": (
        "paper section 3 against paper section 4: Lemma 3.2 announces D >= 3, the proof needs D >= 2d + 1",
        "artifact IspMinimal.lemma2 (2 <= d) against IspMinimal.qual_reach (2 * q <= d)",
    ),
    "reach_requirement_sustains_growth": (
        "paper section 4: the recursion with the bound the proof needs",
        "artifact IspMinimal.lemma2 with IspMinimal.qual_reach's hypothesis",
    ),
    "limit_delta_lower_bound": (
        "paper section 4 against the artifact's Limit step: mu/4 <= delta_N against mu/4 <= 2 delta_N",
        "artifact DEVIATIONS.md, the factor two the formalization pays",
    ),
    "limit_artefact_contradiction": (
        "paper section 4, the Limit step: delta_N -> 0 contradicts mu/4 <= 2 delta_N",
        "artifact IspMinimal.proj_tendsto",
    ),
    "limit_paper_contradiction": (
        "paper section 4, the Limit step: delta_N -> 0 contradicts mu/4 <= delta_N",
        "artifact IspMinimal.proj_tendsto",
    ),
    "limit_contradiction_thresholds": (
        "paper section 4, the Limit step: the two constants and the thresholds they need",
        "artifact DEVIATIONS.md against IspMinimal.proj_tendsto",
    ),
    "transfer_interface_extends": (
        "paper section 4, estimate (4) on the interface",
        "artifact Tower.inter and Tower.aeval_le",
    ),
    "transfer_exact_on_dense_union": (
        "paper section 1: the paper's operator is pinned by an exact identity on the dense union",
        "artifact Minimal/Limit.lean, the strong limit of the stages",
    ),
    "transfer_vanishing_error_suffices": (
        "paper section 4, estimate (4): the error against the limit operator tends to zero",
        "artifact Tower.inter and IspMinimal.proj_tendsto",
    ),
    "transfer_error_alone_does_not_suffice": (
        "paper section 1 against section 4: an approximate identity does not entail an exact one",
        "artifact Tower.inter, which is an estimate and not an identity",
    ),
}

HEAD = """# yaml-language-server: $schema=https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/formalization.schema.json
version: "v0.4"

project:
  name: "Consequences for an audited invariant-subspace construction"
  description: >-
    Seventeen propositions about the audited construction itself. The audit of a claimed
    counterexample to the invariant subspace problem on l2 (a Mathur-Gupta preprint,
    arXiv:2612.12033) and of the Lean 4 artifact that accompanies it (anthropics/formal-math,
    isp-hilbert-spaces) produced, in a first package, ten scalar certificates. The registry's
    editorial review of that package held that those declarations establish scalar bounds and
    generic counterexamples but do not establish a consequence for the audited construction
    substantial enough for a serious research note. This package states what the audit has to
    say about the construction instead: the Fibers step as an operator estimate on the sign
    strings, with the Chebyshev count that keeps half of them; the dimension bookkeeping of
    the construction, with the gap between the bound the lemma announces and the bound the
    Reach argument consumes, at every level of the recursion; the Limit step as a statement
    about the sequence delta_N, with the factor two the artifact's formalization pays shown to
    cost a factor two in the threshold and nothing else; and the transfer between the audited
    paper's operator and the audited construction's operator, with the exact criterion under
    which that transfer holds and a counterexample showing that a dense union and compatible
    stages are not enough. Every hypothesis of the audited construction that a proposition uses
    is written out in the statement itself, and each is attributed to its place in the audited
    paper and in the audited artifact in README.md. These are audit propositions. They neither
    assert nor deny the audited theorem, and they do not formalize it.
  authors:
    - "Paul Pajo"
  responsible_maintainers:
    - "Paul Pajo"
  license: "CC-BY-SA-4.0"

repository:
  role: "substantive-development"

sources:
  - title: "A bounded operator on l2 without non-trivial closed invariant subspaces (the audited paper)"
    authors:
      - "Mathur"
      - "Gupta"
    id: "arXiv:2612.12033"
    type: "article"
    location: "sections 1, 3 and 4"
    relationship: "background"
    note: >-
      The paper under audit. These propositions are consequences about the construction the
      paper sets up: its Fibers step, its dimension bookkeeping, its Limit step and the
      identity by which its operator is pinned. The paper's theorem itself is not formalized
      here and is neither asserted nor denied.
    author_endorsement: "not-contacted"
  - title: "anthropics/formal-math, isp-hilbert-spaces (the audited Lean 4 artifact)"
    id: "https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces"
    type: "other"
    location: "Minimal/Lemma2.lean, Minimal/Lemma2Reach.lean, Minimal/Limit.lean, Minimal/Tower.lean"
    relationship: "background"
    license: "Apache-2.0"
    note: >-
      The Lean 4 development under audit. It is referenced as the subject of the audit, not
      as a dependency: no file of it is imported here, and the audited artifact is not
      redistributed in this repository. Each hypothesis these propositions use is written out
      in the statement, and its correspondence with the artifact is recorded in README.md.
    author_endorsement: "not-contacted"
  - title: "The construction-level propositions of this package (IspAudit2)"
    authors:
      - "Paul Pajo"
    id: "https://github.com/pageman/isp-audit-construction/tree/804923c6666c8e657eb85bcc395e9dd0a9b7465a/IspAudit2"
    type: "original-proof"
    relationship: "other"
    note: >-
      The seventeen propositions and their proofs are first presented by this formalization: no
      earlier formalization states them. They are audit statements about the audited
      construction, not claims of new mathematics, and they neither assert nor deny the
      audited theorem. Several of them restate, at the level of the construction's own objects,
      facts that the first package of this audit already certified; those are re-derived here,
      independently, without importing that package or the audited artifact.
    author_endorsement: "not-contacted"

related_formalizations:
  - id: "https://github.com/pageman/isp-audit-palomar/tree/96aacc76a6d683534762c29065c3b1885152d540"
    relationship: "builds-on"
    note: >-
      The first package of the same audit: ten scalar certificates, submitted to this registry
      on 14 December 2026, verified by the registry's own run, then reviewed and not registered.
      It is not replaced and not retracted; the ten certificates remain a citable part of the
      audit. This package does not import it -- the Challenge imports Mathlib only -- and it
      restates some of its facts at the level of the construction's own objects, and adds the
      consequences about the construction that the first package does not reach.

classification:
  arxiv:
    - "math.FA"
  msc2020:
    - "47A05"

automation:
  methods:
    - method: "agent"
      models:
        - "MiniMax (M3)"
        - "Google Gemini (Neon)"
      framework: "MCode (MiniMax Code)"
      tool_setup: >-
        A Lean 4 toolchain (leanprover/lean4:v4.37.0-rc2) with Mathlib pinned at
        bcc06535f883616dc5bbe0d6717b96c876d316f6, the Lean kernel and the Palomar
        Comparator (lake comparator) for the mechanical check, and GitHub Actions running
        Palomar's own reusable preflight workflow (PalomarRegistry/PalomarSubmission at
        e54accd4d2753bddebc7a485cad6f6ca73ec6df5).
      prompting_notes: >-
        The propositions were written against the audited paper and the audited artifact by
        an AI system under human supervision, transcribed into the Challenge/Solution pair,
        and then checked mechanically; every statement was read against the audited material
        by the human author.
      cost:
        wall_time: "not separately metered"
      notes: >-
        The AI systems named above produced the statements, the proofs and the first drafts of
        the prose. They are not contributors and they are not the author of the mathematics;
        the human author is responsible for every statement, proof and claim here.
  spend_usd: "not separately metered"
  notes: >-
    A static checker, check_package.py, accompanies the project and verifies the local
    invariants (statement identity between the two files, the absence of unresolved sorries
    in the proof development, the Challenge's import closure, the Comparator configuration,
    the module headers and the licence and manifest pins). It cannot replace the kernel check;
    that is Palomar's preflight.
"""

FIDELITY = """
fidelity:
  divergences: >-
    Every hypothesis of the audited construction that a proposition uses is written out in the
    statement, because a Challenge that named the audited artifact's definitions could not be
    audited independently of that artifact. The propositions are therefore stated about the
    construction's operators, its dimension recursion and its limit sequence, and not about
    the artifact's data structures. The dimension of a block is taken as data, with the
    correspondence recorded in README.md: the artifact derives finrank K = q from IsBlock t q
    by its own lemma IsBlock.finrank_eq, and the new block's dimension q (d + 1) is the
    statement of Lemma 3.2. Two propositions are negative controls, and the rest are
    consequences; none of them is claimed to be new mathematics.
  claims: >-
    The propositions are consequences of hypotheses that are stated in the audited material.
    What this submission adds is the certificate form: the hypotheses written out explicitly
    and the consequences checked mechanically, in a vocabulary in which they can be checked
    independently of the audited artifact. Where mathematical novelty remains is unknown, and
    this submission does not claim it.
"""

REVIEW = """
review:
  status: "not-yet-reviewed"
  reviewers: []
  notes: >-
    Every statement was read against the audited paper and the audited artifact by the human
    author, and the whole pair is checked mechanically by the Lean kernel and by Palomar's
    Comparator. No human has reviewed the mathematics. This is a new submission; the registry's
    editorial review of 14 December 2026 was of the earlier package, whose ten declarations
    were held to be scalar bounds and generic counterexamples, and which was therefore not
    registered. This package states the consequences about the construction that that review
    asked for, and it does not presume the outcome of its own review.
"""

TAIL = """
acknowledgements: >-
  Built on Mathlib (Apache-2.0) and the Lean 4 toolchain. The audited paper and the audited
  artifact are the subject of the audit, not dependencies: neither is imported or
  redistributed here. The AI systems MiniMax (M3) and Google Gemini (Neon) produced the
  statements, the proofs and the first drafts under human supervision; they are not
  contributors.
"""


def main():
    out = [HEAD]
    out.append("""
status:
  scope: >-
    Seventeen propositions about the audited construction, in the four groups the
    construction itself has: the Fibers step, the Reach step, the Limit step, and the
    transfer between the audited paper's operator and the audited construction's operator.
    Their statements use Mathlib's vocabulary only, because the registry requires the
    Challenge to import nothing outside Lean core and the allow-listed canonical
    repositories; each hypothesis of the audited construction is therefore written out in
    the statement, and its correspondence with the audited material is recorded in
    README.md.
  sorry_count: 0
  sorry_in_definitions: 0
  axioms:
    - "propext"
    - "Quot.sound"
    - "Classical.choice"
  main_results:
""")
    for prop in ALL:
        out.append("""    - declaration: "IspAudit2.%s"
      file: "IspAudit2/Solution.lean"
      sorry_count: 0
      axioms: ["propext", "Quot.sound", "Classical.choice"]
      comparator_config: "comparator.json"
""" % prop[0])
    out.append(FIDELITY)
    out.append(REVIEW)
    out.append("""
alignment:
  namespace: "IspAudit2"
  statements:
""")
    for prop in ALL:
        paper, artifact = SOURCES[prop[0]]
        out.append("""    - source: "%s"
      lean: "IspAudit2.%s"
      module: "IspAudit2.Solution"
      status: "proved"
""" % (paper.replace('"', "'"), prop[0]))
    out.append(TAIL)
    text = "".join(out)
    with open(os.path.join(HERE, "formalization.yaml"), "w", encoding="utf-8") as fh:
        fh.write(text)
    print("wrote formalization.yaml (%d propositions, %d bytes)" % (len(ALL), len(text)))


if __name__ == "__main__":
    main()
