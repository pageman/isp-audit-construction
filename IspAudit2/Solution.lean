/- IspAudit2/Solution.lean — the construction-level consequences of the audit, proved.

   The statements and docstrings are byte-identical to those in `IspAudit2/Challenge.lean`;
   the proofs are ours.  The file imports Mathlib only, and so does the Challenge.

   Every proposition is a statement about the audited construction: its hypotheses are
   spelled out in the statement, so that the reader can check the consequence without
   taking the audited development on trust. -/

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
by
  have hpoint : ∀ s : Fin (2 ^ k), ‖V s v - a‖ ^ 2 = ‖V s (v - lift a)‖ ^ 2 := by
    intro s
    have key : V s v - a = V s (v - lift a) := by
      calc V s v - a = V s v - V s (lift a) := by rw [hfix s]
        _ = V s (v - lift a) := (ContinuousLinearMap.map_sub (V s) v (lift a)).symm
    rw [key]
  have h1 : (∑ s : Fin (2 ^ k), ‖V s v - a‖ ^ 2) = ∑ s : Fin (2 ^ k), ‖V s (v - lift a)‖ ^ 2 :=
    Finset.sum_congr rfl (fun s _ => hpoint s)
  rw [h1]
  exact hpyth (v - lift a)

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
by
  have hpoint : ∀ s : Fin (2 ^ k), ‖V s v - a‖ ^ 2 = ‖V s (v - lift a)‖ ^ 2 := by
    intro s
    have key : V s v - a = V s (v - lift a) := by
      calc V s v - a = V s v - V s (lift a) := by rw [hfix s]
        _ = V s (v - lift a) := (ContinuousLinearMap.map_sub (V s) v (lift a)).symm
    rw [key]
  have htot : (∑ s : Fin (2 ^ k), ‖V s v - a‖ ^ 2) ≤ (2 ^ k : ℝ) * delta ^ 2 := by
    have h1 : (∑ s : Fin (2 ^ k), ‖V s v - a‖ ^ 2) = ∑ s : Fin (2 ^ k), ‖V s (v - lift a)‖ ^ 2 :=
      Finset.sum_congr rfl (fun s _ => hpoint s)
    rw [h1]
    have h2 := hpyth (v - lift a)
    have h3 : ‖v - lift a‖ ^ 2 ≤ delta ^ 2 := by
      have hdelta0 : 0 ≤ delta := le_of_lt hdelta
      have hx0 : 0 ≤ ‖v - lift a‖ := norm_nonneg _
      have hmul := mul_le_mul hv hv hx0 hdelta0
      nlinarith [hmul]
    exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have hbad : (Finset.univ.filter (fun s : Fin (2 ^ k) => epsilon ≤ ‖V s v - a‖)).card * epsilon ^ 2
      ≤ ∑ s ∈ (Finset.univ.filter (fun s : Fin (2 ^ k) => epsilon ≤ ‖V s v - a‖)), ‖V s v - a‖ ^ 2 := by
    have hle : ∀ s ∈ (Finset.univ.filter (fun s : Fin (2 ^ k) => epsilon ≤ ‖V s v - a‖)),
        (epsilon : ℝ) ^ 2 ≤ ‖V s v - a‖ ^ 2 := by
      intro s hs
      have h : (epsilon : ℝ) ≤ ‖V s v - a‖ := (Finset.mem_filter.mp hs).2
      have hepsilon0 : 0 ≤ epsilon := le_of_lt hepsilon
      have hx0 : 0 ≤ ‖V s v - a‖ := le_trans hepsilon0 h
      have hmul := mul_le_mul h h hepsilon0 hx0
      nlinarith [hmul]
    calc
      (Finset.univ.filter (fun s : Fin (2 ^ k) => epsilon ≤ ‖V s v - a‖)).card * epsilon ^ 2
          = ∑ s ∈ (Finset.univ.filter (fun s : Fin (2 ^ k) => epsilon ≤ ‖V s v - a‖)), (epsilon : ℝ) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ s ∈ (Finset.univ.filter (fun s : Fin (2 ^ k) => epsilon ≤ ‖V s v - a‖)), ‖V s v - a‖ ^ 2 :=
              Finset.sum_le_sum (fun s hs => hle s hs)
  have hsub : (∑ s ∈ (Finset.univ.filter (fun s : Fin (2 ^ k) => epsilon ≤ ‖V s v - a‖)), ‖V s v - a‖ ^ 2)
      ≤ ∑ s : Fin (2 ^ k), ‖V s v - a‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)
  exact hbad.trans (hsub.trans htot)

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
by
  constructor
  · have h1 : ‖V s v‖ ≤ ‖V s v - a‖ + ‖a‖ := by
      simpa only [sub_add_cancel] using (norm_add_le (V s v - a) a)
    have h2 : ‖V s v - a‖ + ‖a‖ ≤ epsilon + ‖a‖ := add_le_add hs (le_refl _)
    have h3 : ‖V s v‖ ≤ epsilon + ‖a‖ := h1.trans h2
    simpa only [add_comm] using h3
  · have h2 : ‖Vminus (V s v)‖ + ‖Vminus (V s v - a)‖ ≥ ‖Vminus a‖ := by
      have hsub : Vminus (V s v) - Vminus (V s v - a) = Vminus a := by
        have h : Vminus (V s v - a) = Vminus (V s v) - Vminus a :=
          ContinuousLinearMap.map_sub Vminus (V s v) a
        rw [h]
        abel
      have h3 := norm_sub_le (Vminus (V s v)) (Vminus (V s v - a))
      rw [hsub] at h3
      exact h3
    have h4 : ‖Vminus (V s v - a)‖ ≤ Real.sqrt 2 * epsilon := by
      have h := hfib (V s v - a)
      have hsqrt : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg _
      calc
        ‖Vminus (V s v - a)‖ ≤ Real.sqrt 2 * ‖V s v - a‖ := h
        _ ≤ Real.sqrt 2 * epsilon := by
            have hmul := mul_le_mul_of_nonneg_left hs hsqrt
            nlinarith
    rw [hfixminus] at h2
    nlinarith [h2, h4]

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
by
  have hsqrt : Real.sqrt 2 < 3 / 2 := by
    have h1 : Real.sqrt 2 < Real.sqrt ((3 / 2) ^ 2) := by
      apply Real.sqrt_lt_sqrt
      · norm_num
      · norm_num
    rw [Real.sqrt_sq (by norm_num)] at h1
    exact h1
  have hsqrtpos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)
  have hcore : ‖Vminus (V s v)‖ + ‖Vminus (V s v - a)‖ ≥ ‖a‖ := by
    have hsub : Vminus (V s v) - Vminus (V s v - a) = Vminus a := by
      have h : Vminus (V s v - a) = Vminus (V s v) - Vminus a :=
        ContinuousLinearMap.map_sub Vminus (V s v) a
      rw [h]
      abel
    have h3 := norm_sub_le (Vminus (V s v)) (Vminus (V s v - a))
    rw [hsub] at h3
    rw [hfixminus] at h3
    exact h3
  have hbound : ‖Vminus (V s v - a)‖ < 3 / 8 := by
    have h4 : ‖Vminus (V s v - a)‖ ≤ Real.sqrt 2 * ‖V s v - a‖ := hfib (V s v - a)
    have h4' : Real.sqrt 2 * ‖V s v - a‖ < Real.sqrt 2 / 4 := by
      have hmul := mul_lt_mul_of_pos_left hs hsqrtpos
      nlinarith
    have h4'' : Real.sqrt 2 / 4 < 3 / 8 := by
      nlinarith [hsqrt]
    nlinarith [h4, h4']
  constructor
  · nlinarith [hcore, hbound, ha]
  · have h2 : ‖V s v‖ ≤ ‖V s v - a‖ + ‖a‖ := by
      simpa only [sub_add_cancel] using (norm_add_le (V s v - a) a)
    have h3 : ‖V s v - a‖ < 1 / 4 := hs
    nlinarith [h2, h3, ha']

end Fibers


section Reach

/--
  The dimension bookkeeping the Reach step of the audited construction consumes.

  With `Q = q * (d + 1)` the dimension of the block produced by one step, the inequality
  `Q - q^2 >= q^2 + q` that the Reach argument needs is exactly `2 * q <= d`.
-/
theorem reach_dim_needed (q d : ℝ) (hq : 0 < q) :
    (q * (d + 1) - q ^ 2 ≥ q ^ 2 + q) ↔ (2 * q ≤ d) :=
by
  constructor
  · intro h
    have h1 : q * d ≥ 2 * q ^ 2 := by nlinarith
    by_contra hc
    have hc' : d < 2 * q := lt_of_not_ge hc
    have h2 := mul_lt_mul_of_pos_right hc' hq
    nlinarith [h1, h2]
  · intro h
    have h1 : 2 * q ^ 2 ≤ q * d := by
      have h2 := mul_le_mul_of_nonneg_right h (le_of_lt hq)
      nlinarith [h2]
    nlinarith [h1]

/--
  The dimension sequence of the audited construction, under the bound the lemma announces.

  If `q n` is the dimension of the block at level `n` and the step from level `n` to level
  `n+1` uses `d n`, then the new block has dimension `q n * (d n + 1)`; with `2 <= d n` the
  dimensions grow at least like `3 ^ n`.
-/
theorem reach_dimension_growth (q d : ℕ → ℕ) (hq0 : q 0 = 1)
    (hstep : ∀ n, q (n + 1) = q n * (d n + 1)) (hd : ∀ n, 2 ≤ d n) :
    ∀ n, 3 ^ n ≤ q n :=
by
  intro n
  induction n with
  | zero =>
      rw [hq0]
      norm_num
  | succ n ih =>
      have h1 : q (n + 1) = q n * (d n + 1) := hstep n
      have hd' : 2 ≤ d n := hd n
      have h3 : q n * 3 ≤ q n * (d n + 1) :=
        mul_le_mul_of_nonneg_left (show (3 : ℕ) ≤ d n + 1 by omega) (Nat.zero_le (q n))
      calc
        3 ^ (n + 1) = 3 ^ n * 3 := pow_succ 3 n
        _ ≤ q n * 3 := Nat.mul_le_mul_right 3 ih
        _ ≤ q n * (d n + 1) := h3
        _ = q (n + 1) := h1.symm

/--
  The second level of the audited construction, in the construction's own dimensions.

  The base level has dimension one; one step, with the bound `2 <= d 0` that the lemma
  announces, produces a block of dimension at least three.  The Reach argument of the next
  step needs `2 * 3 <= d`, which the announced bound does not supply.
-/
theorem reach_second_level (q d : ℕ → ℕ) (hq0 : q 0 = 1)
    (hstep : ∀ n, q (n + 1) = q n * (d n + 1)) (hd : ∀ n, 2 ≤ d n) :
    q 1 = q 0 * (d 0 + 1) ∧ 3 ≤ q 1 ∧ ¬ (2 * q 1 ≤ 2) :=
by
  have h1 : q 1 = q 0 * (d 0 + 1) := hstep 0
  have hd0 : 2 ≤ d 0 := hd 0
  have h2 : 3 ≤ q 1 := by
    rw [h1, hq0]
    omega
  refine ⟨h1, h2, ?_⟩
  intro h3
  omega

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
by
  intro n hn
  have h1 : 3 ^ n ≤ q n := reach_dimension_growth q d hq0 hstep hd n
  have h3 : 3 ≤ 3 ^ n := by
    cases n with
    | zero => omega
    | succ m =>
        rw [pow_succ]
        have h4 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by omega)
        omega
  have h2 : 3 ≤ q n := by omega
  refine ⟨h2, ?_⟩
  intro h4
  omega

/--
  The positive counterpart: under the bound the proof consumes, the construction still grows.

  If the bound the Reach argument needs, `2 * q n <= d n`, is imposed at every level, then the
  dimension sequence of the audited construction still satisfies `3 ^ n <= q n` for all `n`, and
  the next block is strictly larger than the current one.
-/
theorem reach_requirement_sustains_growth (q d : ℕ → ℕ) (hq0 : q 0 = 1)
    (hstep : ∀ n, q (n + 1) = q n * (d n + 1)) (hd : ∀ n, 2 * (q n) ≤ d n) :
    ∀ n, 3 ^ n ≤ q n ∧ q n < q (n + 1) :=
by
  intro n
  have h1 : ∀ m, 1 ≤ q m := by
    intro m
    induction m with
    | zero => omega
    | succ m ih =>
        rw [hstep m]
        calc
          1 ≤ q m := ih
          _ = q m * 1 := by omega
          _ ≤ q m * (d m + 1) := by
            have h3 : 1 ≤ d m + 1 := by
              have h4 := hd m
              omega
            exact Nat.mul_le_mul_left (q m) h3
  have hd2 : ∀ m, 2 ≤ d m := by
    intro m
    have h2 := hd m
    have h3 := h1 m
    omega
  have hgrow : ∀ m, 3 ^ m ≤ q m := by
    intro m
    induction m with
    | zero => rw [hq0]; norm_num
    | succ m ih =>
        have hstep' : q (m + 1) = q m * (d m + 1) := hstep m
        have hd'' := hd2 m
        have h3 : q m * 3 ≤ q m * (d m + 1) :=
          mul_le_mul_of_nonneg_left (show (3 : ℕ) ≤ d m + 1 by omega) (Nat.zero_le (q m))
        calc
          3 ^ (m + 1) = 3 ^ m * 3 := pow_succ 3 m
          _ ≤ q m * 3 := Nat.mul_le_mul_right 3 ih
          _ ≤ q m * (d m + 1) := h3
          _ = q (m + 1) := hstep'.symm
  have hstrict : q n < q (n + 1) := by
    rw [hstep n]
    have h5 : q n * 2 ≤ q n * (d n + 1) := by
      have h3 : 2 ≤ d n + 1 := by
        have hdn := hd n
        have h1n := h1 n
        omega
      exact Nat.mul_le_mul_left (q n) h3
    have h6 : q n < 2 * q n := by
      have h1n := h1 n
      have h7 : 1 * q n < 2 * q n := Nat.mul_lt_mul_of_pos_right (show (1 : ℕ) < 2 by omega) (by omega)
      simpa using h7
    calc
      q n < 2 * q n := h6
      _ = q n * 2 := Nat.mul_comm _ _
      _ ≤ q n * (d n + 1) := h5
  exact ⟨hgrow n, hstrict⟩

end Reach


section Limit

/--
  The constant the audited construction's formalisation pays for the Limit step.

  The audited construction proves `mu / 4 <= 2 * delta_N` where the audited paper proves
  `mu / 4 <= delta_N`.  The weaker bound still forces `delta_N >= mu / 8`.
-/
theorem limit_delta_lower_bound (mu delta : ℝ) (h : mu / 4 ≤ 2 * delta) : mu / 8 ≤ delta :=
by
  nlinarith

/--
  The Limit step of the audited construction, as a statement about the sequence.

  The construction's weaker constant does not spoil the contradiction: if `mu > 0`, the
  sequence `delta_N` tends to zero, and the construction's bound `mu / 4 <= 2 * delta_N` holds at
  every level, then no such sequence exists.
-/
theorem limit_artefact_contradiction (mu : ℝ) (delta : ℕ → ℝ) (hmu : 0 < mu)
    (htend : Tendsto delta atTop (𝓝 0)) (hbound : ∀ N, mu / 4 ≤ 2 * delta N) : False :=
by
  have h1 : ∀ N, mu / 8 ≤ delta N := fun N => limit_delta_lower_bound mu (delta N) (hbound N)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htend (mu / 16) (by positivity)
  have h2 := hN N le_rfl
  have hd : dist (delta N) 0 = |delta N| := by
    rw [dist_zero_right, Real.norm_eq_abs]
  rw [hd, abs_lt] at h2
  have h3 : delta N ≤ |delta N| := le_abs_self _
  have h4 : mu / 8 ≤ delta N := h1 N
  have h5 : |mu / 16| = mu / 16 := abs_of_pos (by positivity)
  linarith

/--
  The audited paper's own version of the Limit step, as a statement about the sequence.

  With the paper's constant `mu / 4 <= delta_N` and a sequence `delta_N` tending to zero, the
  contradiction follows immediately, for every sufficiently large level.
-/
theorem limit_paper_contradiction (mu : ℝ) (delta : ℕ → ℝ) (hmu : 0 < mu)
    (htend : Tendsto delta atTop (𝓝 0)) (hbound : ∀ N, mu / 4 ≤ delta N) : False :=
by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htend (mu / 8) (by positivity)
  have h2 := hN N le_rfl
  have hd : dist (delta N) 0 = |delta N| := by
    rw [dist_zero_right, Real.norm_eq_abs]
  rw [hd, abs_lt] at h2
  have h3 : delta N ≤ |delta N| := le_abs_self _
  have h4 : mu / 4 ≤ delta N := hbound N
  have h5 : |mu / 8| = mu / 8 := abs_of_pos (by positivity)
  linarith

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
by
  constructor
  · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htend (mu / 16) (by positivity)
    refine ⟨N, fun N hN' => ?_⟩
    have h2 := hN N hN'
    have hd : dist (delta N) 0 = |delta N| := by
      rw [dist_zero_right, Real.norm_eq_abs]
    rw [hd, abs_lt] at h2
    have h3 : delta N ≤ |delta N| := le_abs_self _
    have h5 : |mu / 16| = mu / 16 := abs_of_pos (by positivity)
    linarith
  · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htend (mu / 8) (by positivity)
    refine ⟨N, fun N hN' => ?_⟩
    have h2 := hN N hN'
    have hd : dist (delta N) 0 = |delta N| := by
      rw [dist_zero_right, Real.norm_eq_abs]
    rw [hd, abs_lt] at h2
    have h3 : delta N ≤ |delta N| := le_abs_self _
    have h5 : |mu / 8| = mu / 8 := abs_of_pos (by positivity)
    linarith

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
by
  intro v
  have hclosed : IsClosed {x : H | ‖T_paper x - T_stage x‖ ≤ 2 * tau * ‖x‖} := by
    have h1 : Continuous (fun x : H => ‖T_paper x - T_stage x‖) :=
      (T_paper.continuous.sub T_stage.continuous).norm
    have h2 : Continuous (fun x : H => 2 * tau * ‖x‖) := continuous_const.mul continuous_norm
    exact isClosed_le h1 h2
  have hmem : D ⊆ {x : H | ‖T_paper x - T_stage x‖ ≤ 2 * tau * ‖x‖} := by
    intro x hx
    exact hest x hx
  have hsub : closure D ⊆ {x : H | ‖T_paper x - T_stage x‖ ≤ 2 * tau * ‖x‖} :=
    (closure_mono hmem).trans (IsClosed.closure_subset hclosed)
  rw [hD.closure_eq] at hsub
  exact hsub trivial

/--
  The transfer step of the audited construction, when the identity holds exactly.

  If the audited paper's operator and the audited construction's operator agree exactly on
  the dense union of the levels, then they agree on the whole space: two continuous maps
  that agree on a dense set agree everywhere.
-/
theorem transfer_exact_on_dense_union {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (D : Set H) (hD : Dense D) (T_paper T_stage : H →L[ℂ] H)
    (hex : ∀ v ∈ D, T_paper v = T_stage v) : T_paper = T_stage :=
by
  have hclosed : IsClosed {x : H | T_paper x - T_stage x = 0} := by
    have hf : Continuous (fun x : H => T_paper x - T_stage x) :=
      T_paper.continuous.sub T_stage.continuous
    have h2 : IsClosed ((fun x : H => T_paper x - T_stage x) ⁻¹' {0}) :=
      IsClosed.preimage hf isClosed_singleton
    rw [Set.preimage_singleton] at h2
    exact h2
  have hmem : D ⊆ {x : H | T_paper x - T_stage x = 0} := by
    intro x hx
    have h' := hex x hx
    show T_paper x - T_stage x = 0
    rw [h']
    simp
  have hsub : closure D ⊆ {x : H | T_paper x - T_stage x = 0} :=
    (closure_mono hmem).trans (IsClosed.closure_subset hclosed)
  rw [hD.closure_eq] at hsub
  have hall : ∀ x : H, T_paper x - T_stage x = 0 := fun x => hsub trivial
  refine ContinuousLinearMap.ext ?_
  intro x
  exact sub_eq_zero.mp (hall x)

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
by
  have h1 : ∀ N, ‖T_paper - T‖ ≤ ‖T_paper - T_stage N‖ + ‖T_stage N - T‖ := by
    intro N
    have h := norm_add_le (T_paper - T_stage N) (T_stage N - T)
    have h2 : (T_paper - T_stage N) + (T_stage N - T) = T_paper - T := by
      refine ContinuousLinearMap.ext ?_
      intro x
      have hC : ((T_paper - T_stage N) + (T_stage N - T)) x
          = (T_paper - T_stage N) x + (T_stage N - T) x := rfl
      have hA : (T_paper - T_stage N) x = T_paper x - T_stage N x := rfl
      have hB : (T_stage N - T) x = T_stage N x - T x := rfl
      have hD : (T_paper - T) x = T_paper x - T x := rfl
      rw [hC, hA, hB, hD]
      calc
        T_paper x - T_stage N x + (T_stage N x - T x)
            = ((T_paper x - T_stage N x) + T_stage N x) - T x := by rw [← add_sub]
        _ = T_paper x - T x := by rw [sub_add_cancel]
    rw [h2] at h
    exact h
  by_contra hc
  have hc' : T_paper - T ≠ 0 := sub_ne_zero.mpr hc
  have hne : 0 < ‖T_paper - T‖ := norm_pos_iff.mpr hc'
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 herr (‖T_paper - T‖ / 2) (by positivity)
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.1 hconv (‖T_paper - T‖ / 2) (by positivity)
  have hN1' : N1 ≤ max N1 N2 := Nat.le_max_left N1 N2
  have hN2' : N2 ≤ max N1 N2 := Nat.le_max_right N1 N2
  have e1 := hN1 (max N1 N2) hN1'
  have e2 := hN2 (max N1 N2) hN2'
  have hd1 : dist ‖T_paper - T_stage (max N1 N2)‖ 0 = ‖T_paper - T_stage (max N1 N2)‖ := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hd2 : dist ‖T_stage (max N1 N2) - T‖ 0 = ‖T_stage (max N1 N2) - T‖ := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  rw [hd1] at e1
  rw [hd2] at e2
  have h3 : ‖T_paper - T‖ ≤ ‖T_paper - T_stage (max N1 N2)‖ + ‖T_stage (max N1 N2) - T‖ := h1 (max N1 N2)
  linarith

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
by
  refine ⟨ContinuousLinearMap.id ℂ ℂ, fun _ => 0, (1 / 2 : ℝ), Set.univ, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun f : ℂ →L[ℂ] ℂ => f 1) h
    simp only [ContinuousLinearMap.id_apply] at h1
    norm_num at h1
  · norm_num
  · exact dense_univ
  · intro v _
    have h1 : ‖ContinuousLinearMap.id ℂ ℂ v - (0 : ℂ →L[ℂ] ℂ) v‖ = ‖v‖ := by
      simp [ContinuousLinearMap.id_apply]
    rw [h1]
    have h2 : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
    rw [h2]
    simp
  · intro N
    rfl

end Control

end IspAudit2
