/- IspAudit2/Challenge.lean — the construction-level consequences of the audit, stated
   for the Palomar Comparator.

   These are the audit's own statements about the audited construction itself.  Each one
   takes the audited construction's hypotheses as explicit hypotheses and concludes
   something about the construction's operators, its dimension bookkeeping or its limit
   sequence.  The companion file `IspAudit2/Solution.lean` states the same propositions
   with the same types and proves them.

   This file imports Mathlib only, and so does the Solution.  The audited development is
   not imported: the construction's hypotheses are spelled out here, and each of them is
   attributed to the audited paper and to the audited artefact in the README.

   The propositions are grouped as the audited construction groups them: the Fibers step,
   the Reach step, the Limit step, and the transfer between the audited paper's operator
   and the audited construction's operator. -/

module

public import Mathlib

open Polynomial Module Filter Topology
open scoped InnerProductSpace BigOperators

@[expose] public section

noncomputable section

namespace IspAudit2


section Fibers

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/--
  The Fibers step, in operator form: the mean-square deviation of the sign-string family.

  `V` is the family of sign-string operators `V^s` of the audited construction (the paper's
  `V^s = V_{n+1}^{s_{n+1}} ... V_N^{s_N} : K_N -> K_n`), `hpyth` is the construction's
  inequality (3) applied level by level, `lift` is the inclusion of the middle level into the
  top level, and `hfix` is the construction's `V^s a = a`.  The statement is the
  mean-square estimate the Fibers step consumes, with the deviation measured from `a`.
-/
theorem fibers_mean_sq {k : ℕ} (V : Fin (2 ^ k) → (E →L[ℂ] F)) (lift : F →L[ℂ] E)
    (a : F) (v : E)
    (hpyth : ∀ u : E, (∑ s : Fin (2 ^ k), ‖V s u‖ ^ 2) ≤ (2 ^ k : ℝ) * ‖u‖ ^ 2)
    (hfix : ∀ s : Fin (2 ^ k), V s (lift a) = a) :
    (∑ s : Fin (2 ^ k), ‖V s v - a‖ ^ 2) ≤ (2 ^ k : ℝ) * ‖v - lift a‖ ^ 2 :=
  by sorry

/--
  The Chebyshev step of the Fibers step, at the level of the construction's operators.

  At most `(2^k) * (delta / epsilon)^2` of the sign strings can move `v` by at least `epsilon`
  away from `a`.  This is the count the audited construction's Fibers step uses to keep
  half of the sign strings.
-/
theorem fibers_chebyshev {k : ℕ} (V : Fin (2 ^ k) → (E →L[ℂ] F)) (lift : F →L[ℂ] E)
    (a : F) (v : E) (delta epsilon : ℝ) (hdelta : 0 < delta) (hepsilon : 0 < epsilon)
    (hv : ‖v - lift a‖ ≤ delta)
    (hpyth : ∀ u : E, (∑ s : Fin (2 ^ k), ‖V s u‖ ^ 2) ≤ (2 ^ k : ℝ) * ‖u‖ ^ 2)
    (hfix : ∀ s : Fin (2 ^ k), V s (lift a) = a) :
    (Finset.univ.filter (fun s : Fin (2 ^ k) => epsilon ≤ ‖V s v - a‖)).card * epsilon ^ 2
      ≤ (2 ^ k : ℝ) * delta ^ 2 :=
  by sorry

/--
  The operator estimate the Fibers step needs, for one sign string that stays close to `a`.

  `Vminus` is the fibre retraction of the target level: the construction's `V^-` has norm
  `sqrt 2` and fixes `a`.  A sign string that moves `v` by at most `epsilon` therefore sends
  `v` to a vector whose retraction still has norm at least `|a| - sqrt 2 * epsilon`.
-/
theorem fibers_good_estimate {k : ℕ} (V : Fin (2 ^ k) → (E →L[ℂ] F)) (_lift : F →L[ℂ] E)
    (Vminus : F →L[ℂ] F) (a : F) (v : E) (s : Fin (2 ^ k)) (epsilon : ℝ) (_hepsilon : 0 ≤ epsilon)
    (hfib : ∀ x : F, ‖Vminus x‖ ≤ Real.sqrt 2 * ‖x‖) (hfixminus : Vminus a = a)
    (hs : ‖V s v - a‖ ≤ epsilon) :
    ‖V s v‖ ≤ ‖a‖ + epsilon ∧ ‖Vminus (V s v)‖ ≥ ‖a‖ - Real.sqrt 2 * epsilon :=
  by sorry

/--
  The Fibers step of the audited construction, at the level of its operators and at the
  paper's own constants.

  The audited paper fixes a unit vector `xi` and takes `a` within `1/8` of it, so
  `7/8 <= ||a|| <= 1`.  If one sign string moves `v` by less than `1/4`, then the
  fibre retraction of that sign string still has norm strictly greater than `1/2`, and the sign
  string itself has norm at most `5/4`.  This is the estimate the construction's Reach step
  consumes.
-/
theorem fibers_paper_step {k : ℕ} (V : Fin (2 ^ k) → (E →L[ℂ] F)) (_lift : F →L[ℂ] E)
    (Vminus : F →L[ℂ] F) (a : F) (v : E) (s : Fin (2 ^ k))
    (hfib : ∀ x : F, ‖Vminus x‖ ≤ Real.sqrt 2 * ‖x‖) (hfixminus : Vminus a = a)
    (ha : (7 / 8 : ℝ) ≤ ‖a‖) (ha' : ‖a‖ ≤ 1) (hs : ‖V s v - a‖ < 1 / 4) :
    (1 / 2 : ℝ) < ‖Vminus (V s v)‖ ∧ ‖V s v‖ ≤ 5 / 4 :=
  by sorry

end Fibers


section Reach

/--
  The dimension bookkeeping the Reach step of the audited construction consumes.

  With `Q = q * (d + 1)` the dimension of the block produced by one step, the inequality
  `Q - q^2 >= q^2 + q` that the Reach argument needs is exactly `2 * q <= d`.
-/
theorem reach_dim_needed (q d : ℝ) (hq : 0 < q) :
    (q * (d + 1) - q ^ 2 ≥ q ^ 2 + q) ↔ (2 * q ≤ d) :=
  by sorry

/--
  The dimension sequence of the audited construction, under the bound the lemma announces.

  If `q n` is the dimension of the block at level `n` and the step from level `n` to level
  `n+1` uses `d n`, then the new block has dimension `q n * (d n + 1)`; with `2 <= d n` the
  dimensions grow at least like `3 ^ n`.
-/
theorem reach_dimension_growth (q d : ℕ → ℕ) (hq0 : q 0 = 1)
    (hstep : ∀ n, q (n + 1) = q n * (d n + 1)) (hd : ∀ n, 2 ≤ d n) :
    ∀ n, 3 ^ n ≤ q n :=
  by sorry

/--
  The second level of the audited construction, in the construction's own dimensions.

  The base level has dimension one; one step, with the bound `2 <= d 0` that the lemma
  announces, produces a block of dimension at least three.  The Reach argument of the next
  step needs `2 * 3 <= d`, which the announced bound does not supply.
-/
theorem reach_second_level (q d : ℕ → ℕ) (hq0 : q 0 = 1)
    (hstep : ∀ n, q (n + 1) = q n * (d n + 1)) (hd : ∀ n, 2 ≤ d n) :
    q 1 = q 0 * (d 0 + 1) ∧ 3 ≤ q 1 ∧ ¬ (2 * q 1 ≤ 2) :=
  by sorry

/--
  The gap between the announced bound and the bound the proof consumes, at every level.

  Under the bound the lemma announces, the dimensions of the audited construction reach
  three at the second level and grow from there; the bound the Reach argument consumes,
  `2 * q <= d`, then fails at every level at which the announced bound `2 <= d` holds with
  `d = 2`.
-/
theorem reach_announcement_permits_failure (q d : ℕ → ℕ) (hq0 : q 0 = 1)
    (hstep : ∀ n, q (n + 1) = q n * (d n + 1)) (hd : ∀ n, 2 ≤ d n) :
    ∀ n, 1 ≤ n → 3 ≤ q n ∧ ¬ (2 * q n ≤ 2) :=
  by sorry

/--
  The positive counterpart: under the bound the proof consumes, the construction still grows.

  If the bound the Reach argument needs, `2 * q n <= d n`, is imposed at every level, then the
  dimension sequence of the audited construction still satisfies `3 ^ n <= q n` for all `n`, and
  the next block is strictly larger than the current one.
-/
theorem reach_requirement_sustains_growth (q d : ℕ → ℕ) (hq0 : q 0 = 1)
    (hstep : ∀ n, q (n + 1) = q n * (d n + 1)) (hd : ∀ n, 2 * (q n) ≤ d n) :
    ∀ n, 3 ^ n ≤ q n ∧ q n < q (n + 1) :=
  by sorry

end Reach


section Limit

/--
  The constant the audited construction's formalisation pays for the Limit step.

  The audited construction proves `mu / 4 <= 2 * delta_N` where the audited paper proves
  `mu / 4 <= delta_N`.  The weaker bound still forces `delta_N >= mu / 8`.
-/
theorem limit_delta_lower_bound (mu delta : ℝ) (h : mu / 4 ≤ 2 * delta) : mu / 8 ≤ delta :=
  by sorry

/--
  The Limit step of the audited construction, as a statement about the sequence.

  The construction's weaker constant does not spoil the contradiction: if `mu > 0`, the
  sequence `delta_N` tends to zero, and the construction's bound `mu / 4 <= 2 * delta_N` holds at
  every level, then no such sequence exists.
-/
theorem limit_artefact_contradiction (mu : ℝ) (delta : ℕ → ℝ) (hmu : 0 < mu)
    (htend : Tendsto delta atTop (𝓝 0)) (hbound : ∀ N, mu / 4 ≤ 2 * delta N) : False :=
  by sorry

/--
  The audited paper's own version of the Limit step, as a statement about the sequence.

  With the paper's constant `mu / 4 <= delta_N` and a sequence `delta_N` tending to zero, the
  contradiction follows immediately, for every sufficiently large level.
-/
theorem limit_paper_contradiction (mu : ℝ) (delta : ℕ → ℝ) (hmu : 0 < mu)
    (htend : Tendsto delta atTop (𝓝 0)) (hbound : ∀ N, mu / 4 ≤ delta N) : False :=
  by sorry

/--
  How far the two constants of the Limit step differ.

  The construction's constant `2 * delta_N` needs `delta_N < mu / 8` to contradict, and the
  paper's constant `delta_N` needs only `delta_N < mu / 4`; both thresholds are
  reached, because `delta_N` tends to zero.  The factor two costs a factor two in the
  threshold and nothing else.
-/
theorem limit_contradiction_thresholds (mu : ℝ) (delta : ℕ → ℝ) (hmu : 0 < mu)
    (htend : Tendsto delta atTop (𝓝 0)) :
    (∃ N0 : ℕ, ∀ N ≥ N0, delta N < mu / 8) ∧ (∃ N0 : ℕ, ∀ N ≥ N0, delta N < mu / 4) :=
  by sorry

end Limit


section Control

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]

/--
  The interface estimate of the audited construction, extended from the dense union to the
  whole space.

  The construction's estimate `|T_paper v - T_stage v| <= 2 * tau * |v|` holds on the dense union of
  the levels; because both operators are continuous, it then holds on the whole space.
-/
theorem transfer_interface_extends {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (D : Set H) (hD : Dense D) (T_paper T_stage : H →L[ℂ] H) (tau : ℝ) (_htau : 0 ≤ tau)
    (hest : ∀ v ∈ D, ‖T_paper v - T_stage v‖ ≤ 2 * tau * ‖v‖) :
    ∀ v : H, ‖T_paper v - T_stage v‖ ≤ 2 * tau * ‖v‖ :=
  by sorry

/--
  The transfer step of the audited construction, when the identity holds exactly.

  If the audited paper's operator and the audited construction's operator agree exactly on
  the dense union of the levels, then they agree on the whole space: two continuous maps
  that agree on a dense set agree everywhere.
-/
theorem transfer_exact_on_dense_union {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (D : Set H) (hD : Dense D) (T_paper T_stage : H →L[ℂ] H)
    (hex : ∀ v ∈ D, T_paper v = T_stage v) : T_paper = T_stage :=
  by sorry

/--
  The transfer step of the audited construction, when the interface error vanishes.

  If the difference between the audited paper's operator and the stage operators tends to
  zero, and the stage operators tend to a limit operator, then the paper's operator is that
  limit operator.  This is the condition under which the transfer is a consequence and not
  an assumption.
-/
theorem transfer_vanishing_error_suffices {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T_paper : H →L[ℂ] H) (T : H →L[ℂ] H) (T_stage : ℕ → (H →L[ℂ] H))
    (herr : Tendsto (fun N => ‖T_paper - T_stage N‖) atTop (𝓝 0))
    (hconv : Tendsto (fun N => ‖T_stage N - T‖) atTop (𝓝 0)) : T_paper = T :=
  by sorry

/--
  The negative control, at the level of the construction's hypotheses.

  The interface estimate, even together with a dense union and with stage compatibility,
  does not by itself identify the audited paper's operator with the audited construction's
  operator: this pair satisfies the estimate, has a dense union and has compatible stages,
  and yet the two operators differ.  What is missing is a vanishing error, which the
  previous proposition shows is exactly what would repair it.
-/
theorem transfer_error_alone_does_not_suffice :
    ∃ (T_paper : ℂ →L[ℂ] ℂ) (T_stage : ℕ → (ℂ →L[ℂ] ℂ)) (tau : ℝ) (D : Set ℂ),
      T_paper ≠ T_stage 0 ∧ 0 < tau ∧ Dense D ∧
      (∀ v ∈ D, ‖T_paper v - T_stage 0 v‖ ≤ 2 * tau * ‖v‖) ∧
      (∀ N : ℕ, T_stage (N + 1) = T_stage N) :=
  by sorry

end Control

end IspAudit2
