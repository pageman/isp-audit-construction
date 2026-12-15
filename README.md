# isp-audit-construction

Seventeen propositions about the audited construction itself, stated in Mathlib's vocabulary,
proved in Lean 4, and offered to the [Palomar](https://palomar-registry.org) registry as a
Challenge/Solution pair.

This is the **second** package of the audit of a claimed counterexample to the invariant
subspace problem on l2. The first package, pageman/isp-audit-palomar, submitted at commit
96aacc76a6d683534762c29065c3b1885152d540, carried ten scalar certificates; the registry's
editorial review of 14 December 2026 held that those declarations "establish scalar bounds and
generic counterexamples, but do not establish a consequence for the audited construction
substantial enough for a serious research note", and rejected the submission. This package is
the response to that reading: it states what the audit has to say **about the construction's
operators, its dimension bookkeeping and its limit sequence**.

## What is audited

* **The paper** — Mathur and Gupta, *A bounded operator on l2 without non-trivial closed
  invariant subspaces*, arXiv:2612.12033.
* **The artifact** — Anthropic's Lean 4 formalization anthropics/formal-math, directory
  isp-hilbert-spaces, at commit 6bb031d7ecd6f25331359cd20e5d4333f389da9b (Apache-2.0).
* **The audit** — the formalization-audit-isp bundle, and the paper *Auditing AI-generated
  Lean 4 formalizations*, Zenodo record
  [10.5281/zenodo.25217583](https://doi.org/10.5281/zenodo.25217583).

## The propositions

The audited construction has four steps; so does this package.

| # | declaration | what it establishes, about the construction |
|---|---|---|
| 1 | IspAudit2.fibers_mean_sq | the Fibers step's mean-square estimate, measured from a: the mean of the squared deviations is at most 2^k times the squared deviation of v from a |
| 2 | IspAudit2.fibers_chebyshev | at most 2^k (delta / epsilon)^2 of the sign strings move v by epsilon or more |
| 3 | IspAudit2.fibers_good_estimate | a sign string within epsilon of a sends v to a vector of norm at most \|a\| + epsilon whose fibre retraction has norm at least \|a\| - sqrt 2 epsilon |
| 4 | IspAudit2.fibers_paper_step | at the paper's constants: the retraction still has norm greater than 1/2, and the sign string has norm at most 5/4 |
| 5 | IspAudit2.reach_dim_needed | the inequality the Reach argument needs, Q - q^2 >= q^2 + q with Q = q (d + 1), is exactly 2q <= d |
| 6 | IspAudit2.reach_dimension_growth | under the bound the lemma announces, the construction's dimensions grow at least like 3^n |
| 7 | IspAudit2.reach_second_level | the base level has dimension one, so the second level has dimension at least three — and 2 * 3 <= d is what the next step needs |
| 8 | IspAudit2.reach_announcement_permits_failure | the announced bound 2 <= d permits a failure of the needed bound at every level from the second on |
| 9 | IspAudit2.reach_requirement_sustains_growth | under the needed bound the construction still grows at least like 3^n, and each block is strictly larger |
| 10 | IspAudit2.limit_delta_lower_bound | the artifact's constant: mu / 4 <= 2 delta_N forces delta_N >= mu / 8 |
| 11 | IspAudit2.limit_artefact_contradiction | the artifact's Limit step still contradicts: mu > 0, delta_N -> 0 and mu / 4 <= 2 delta_N cannot hold together |
| 12 | IspAudit2.limit_paper_contradiction | the paper's Limit step contradicts: mu > 0, delta_N -> 0 and mu / 4 <= delta_N cannot hold together |
| 13 | IspAudit2.limit_contradiction_thresholds | the two constants differ by a factor two in the threshold (delta_N < mu / 8 against delta_N < mu / 4) and by nothing else |
| 14 | IspAudit2.transfer_interface_extends | the interface estimate, known on the dense union, holds on the whole space |
| 15 | IspAudit2.transfer_exact_on_dense_union | if the two operators agree exactly on the dense union, they agree everywhere |
| 16 | IspAudit2.transfer_vanishing_error_suffices | if the interface error tends to zero and the stages tend to a limit operator, the paper's operator is that limit |
| 17 | IspAudit2.transfer_error_alone_does_not_suffice | the negative control: a dense union and compatible stages do **not** repair the transfer; only a vanishing error does |

## Why the statements use Mathlib's vocabulary only

Palomar decides what a Challenge may depend on **mechanically**, not by policy prose. Its
verifier computes the Challenge's transitive source closure and requires every file in it to be
Lean core, or a file of an allow-listed canonical repository — mathlib4, Tau Ceti, CSLib — at
the pinned revision, whose bytes the verifier checks itself. A file of the submitted project that
the Challenge imports is not in that set: the verifier refuses it with
challenge.untrusted_imports.

A Challenge whose statements named the audited artifact's definitions would therefore pull the
artifact's own code into the trust boundary of the statement. So every hypothesis of the
audited construction that a proposition uses is written out **in the statement itself**, and each
one is attributed below to the place it comes from. The Challenge and the Solution each carry
the whole of the development, and import Mathlib only.

## The fidelity disclosure: what each hypothesis is, and where it comes from

This is the part the first submission did not do well, and it is the part a reader has to be
able to check. Each proposition's hypotheses are the audited construction's own; the table below
says which ones, and where in the audited material each is stated.

| hypothesis in the statements | the audited paper | the audited artifact |
|---|---|---|
| the mean of the squared norms of the sign strings is at most the squared norm | inequality (3), applied level by level | Tower.pyth |
| the sign string fixes a | the Fibers step, section 4 of the paper's proof | Tower.Vm_V, Tower.Vp_V |
| the fibre retraction has norm at most sqrt 2 and fixes a | V^-_n is the retraction of the embedding b -> ([b]_0 + [b]_(D-1)) / sqrt 2 | Tower.Vm_V with the embedding's norm |
| Q = q (d + 1) | Lemma 3.2: the new block has dimension Q = q D | IspMinimal.lemma2, IsBlock S (q * (d + 1)) |
| 2 <= d is what the lemma announces | Lemma 3.2: "There are D >= 3" | lemma2, 2 <= d |
| 2q <= d is what the proof consumes | section 4 of the proof: "using Q - d^2 >= d^2 + d" | IspMinimal.qual_reach, whose hypothesis is 2 * q <= d |
| delta_N = \|xi - v\| + \|zeta - w\| tends to zero | the Limit step, section 4 of the proof | IspMinimal.proj_tendsto |
| mu / 4 <= 2 delta_N | the Limit step, with the factor two that the artifact's formalization pays | the deviation note in DEVIATIONS.md |
| the interface estimate on the dense union | (4), the estimate on the interface | Tower.inter, Tower.aeval_le |
| the exact identity on the dense union | the audited paper's own hypothesis for its operator | the artifact's T is the strong limit of the stages |

Two consequences are worth spelling out, because they are the ones a reader might otherwise
take for more than they are.

* The dimension bookkeeping in propositions 5 to 9 is the *bookkeeping*: the audited artifact
  derives finrank K = q from IsBlock t q by its own lemma IsBlock.finrank_eq, and the audited
  construction's new block has dimension q (d + 1) by the statement of Lemma 3.2. Here the
  dimension is taken as data, with the correspondence stated above; the propositions are about
  the recursion, not about the artifact's proof of the recursion.
* Propositions 14 to 17 are about the *transfer* between the audited paper's operator and the
  audited construction's operator. The paper's operator is pinned by an exact identity on the
  dense union of the levels; the artifact's operator is pinned only up to an estimate. That
  the two are the same operator is therefore an **assumption** in the paper, and proposition 15
  says what follows from it, proposition 16 says what would replace it, and proposition 17 says
  that neither the dense union nor stage compatibility is enough on its own.

## What these propositions do not do

* They do not assert or deny the audited theorem. They are consequences *about the
  construction*, in the construction's own vocabulary, and the audited construction itself is
  neither imported nor formalized here.
* They are not claimed to be new mathematics. What they contribute is the certificate form:
  the construction's hypotheses written out explicitly, and the consequences checked
  mechanically, in a vocabulary in which they can be checked independently of the artifact.
* They do not repair the audited paper's gap. Proposition 8 records where the gap is and that
  the announced bound permits it; it does not close it.

## The relation to the first submission

The first package, pageman/isp-audit-palomar, carried ten scalar certificates and was rejected
on 14 December 2026 on the ground that it established scalar bounds and generic
counterexamples rather than consequences for the construction. This package does not replace
it and does not retract it: both stand, and the ten scalar certificates remain a citable part
of the audit. This package adds what the first one lacked.

The registry's review also noted that the first package's metadata called all ten propositions
new, when one restated a bound the artifact already proves and another restated the audited
paper's own numerical leaf. Nothing here is claimed to be new for that reason either: the
propositions are consequences of hypotheses that are stated in the audited material, and
formalization.yaml says what they contribute and what remains unknown.

## What is in this repository

* IspAudit2/Challenge.lean — the seventeen propositions, with the proofs replaced by sorry.
* IspAudit2/Solution.lean — the same seventeen propositions, proved.
* comparator.json — the Comparator configuration Palomar judges against.
* formalization.yaml — the self-reporting metadata standard.
* generate.py, props_a.py, props_b.py — the script that emits both Lean files from one table of
  propositions, so that their statements and docstrings are identical by construction.
* check_package.py — the static checker for this project's local invariants.
* LICENSE, NOTICE — the licence of this material and these credits.

## Third-party material, and what is *not* here

* Mathlib (https://github.com/leanprover-community/mathlib4), Apache-2.0, is a dependency
  pinned in lakefile.toml and lake-manifest.json. It is not redistributed here.
* The Lean 4 toolchain (https://github.com/leanprover/lean4), Apache-2.0.
* The audited paper and the audited artifact are **not** included and **not** redistributed.
  They are the subject of the audit.

## AI systems

The propositions, their transcription into this project, the proofs and the first drafts of the
prose were produced with the assistance of the AI systems MiniMax (M3) and Google Gemini
(Neon), under human supervision. The AI systems are not contributors and are not the author of
the mathematics. The human author is responsible for every statement, proof and claim.
