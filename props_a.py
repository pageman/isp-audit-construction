# props_a.py — the Fibers and Reach groups of the construction-level package.
# Each entry is (name, docstring, statement, proof); the statement and the docstring are
# emitted byte-identically into the Challenge and into the Solution.  @BT@ stands for a
# backtick and is turned into one by the generator.
#
# The Fibers step is modelled with three objects, as the audited paper has them:
#   E  = K_N   the top level, where v lives;
#   F  = K_n   the middle level, where the sign-string operators land and where a lives
#               (the paper's a belongs to K_{n-1}, which the paper identifies with a
#               subspace of K_n);
#   lift : F -> E   the inclusion of the middle level into the top level, through which
#               the paper applies the sign-string operators to a;
# and the fibre retraction Vminus : F -> F, the paper's V^-_n : K_n -> K_{n-1} read as an
# endomorphism of K_n through the same identification.
#
# The paper's own hypotheses on a, at the Fibers step, are 7/8 <= ||a|| <= 1 (paper.tex,
# proof of the theorem: a is within 1/8 of a unit vector).

PROPS_A = [
(
"fibers_mean_sq",
"""The Fibers step, in operator form: the mean-square deviation of the sign-string family.

@BT@V@BT@ is the family of sign-string operators @BT@V^s@BT@ of the audited construction (the paper's
@BT@V^s = V_{n+1}^{s_{n+1}} ... V_N^{s_N} : K_N -> K_n@BT@), @BT@hpyth@BT@ is the construction's
inequality (3) applied level by level, @BT@lift@BT@ is the inclusion of the middle level into the
top level, and @BT@hfix@BT@ is the construction's @BT@V^s a = a@BT@.  The statement is the
mean-square estimate the Fibers step consumes, with the deviation measured from @BT@a@BT@.""",
"""theorem fibers_mean_sq {k : ℕ} (V : Fin (2 ^ k) → (E →L[ℂ] F)) (lift : F →L[ℂ] E)
    (a : F) (v : E)
    (hpyth : ∀ u : E, (∑ s : Fin (2 ^ k), ‖V s u‖ ^ 2) ≤ (2 ^ k : ℝ) * ‖u‖ ^ 2)
    (hfix : ∀ s : Fin (2 ^ k), V s (lift a) = a) :
    (∑ s : Fin (2 ^ k), ‖V s v - a‖ ^ 2) ≤ (2 ^ k : ℝ) * ‖v - lift a‖ ^ 2""",
"""by
  have hpoint : ∀ s : Fin (2 ^ k), ‖V s v - a‖ ^ 2 = ‖V s (v - lift a)‖ ^ 2 := by
    intro s
    have key : V s v - a = V s (v - lift a) := by
      calc V s v - a = V s v - V s (lift a) := by rw [hfix s]
        _ = V s (v - lift a) := (ContinuousLinearMap.map_sub (V s) v (lift a)).symm
    rw [key]
  have h1 : (∑ s : Fin (2 ^ k), ‖V s v - a‖ ^ 2) = ∑ s : Fin (2 ^ k), ‖V s (v - lift a)‖ ^ 2 :=
    Finset.sum_congr rfl (fun s _ => hpoint s)
  rw [h1]
  exact hpyth (v - lift a)"""
),
(
"fibers_chebyshev",
"""The Chebyshev step of the Fibers step, at the level of the construction's operators.

At most @BT@(2^k) * (delta / epsilon)^2@BT@ of the sign strings can move @BT@v@BT@ by at least @BT@epsilon@BT@
away from @BT@a@BT@.  This is the count the audited construction's Fibers step uses to keep
half of the sign strings.""",
"""theorem fibers_chebyshev {k : ℕ} (V : Fin (2 ^ k) → (E →L[ℂ] F)) (lift : F →L[ℂ] E)
    (a : F) (v : E) (delta epsilon : ℝ) (hdelta : 0 < delta) (hepsilon : 0 < epsilon)
    (hv : ‖v - lift a‖ ≤ delta)
    (hpyth : ∀ u : E, (∑ s : Fin (2 ^ k), ‖V s u‖ ^ 2) ≤ (2 ^ k : ℝ) * ‖u‖ ^ 2)
    (hfix : ∀ s : Fin (2 ^ k), V s (lift a) = a) :
    (Finset.univ.filter (fun s : Fin (2 ^ k) => epsilon ≤ ‖V s v - a‖)).card * epsilon ^ 2
      ≤ (2 ^ k : ℝ) * delta ^ 2""",
"""by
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
  exact hbad.trans (hsub.trans htot)"""
),
(
"fibers_good_estimate",
"""The operator estimate the Fibers step needs, for one sign string that stays close to @BT@a@BT@.

@BT@Vminus@BT@ is the fibre retraction of the target level: the construction's @BT@V^-@BT@ has norm
@BT@sqrt 2@BT@ and fixes @BT@a@BT@.  A sign string that moves @BT@v@BT@ by at most @BT@epsilon@BT@ therefore sends
@BT@v@BT@ to a vector whose retraction still has norm at least @BT@|a| - sqrt 2 * epsilon@BT@.""",
"""theorem fibers_good_estimate {k : ℕ} (V : Fin (2 ^ k) → (E →L[ℂ] F)) (_lift : F →L[ℂ] E)
    (Vminus : F →L[ℂ] F) (a : F) (v : E) (s : Fin (2 ^ k)) (epsilon : ℝ) (_hepsilon : 0 ≤ epsilon)
    (hfib : ∀ x : F, ‖Vminus x‖ ≤ Real.sqrt 2 * ‖x‖) (hfixminus : Vminus a = a)
    (hs : ‖V s v - a‖ ≤ epsilon) :
    ‖V s v‖ ≤ ‖a‖ + epsilon ∧ ‖Vminus (V s v)‖ ≥ ‖a‖ - Real.sqrt 2 * epsilon""",
"""by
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
    nlinarith [h2, h4]"""
),
(
"fibers_paper_step",
"""The Fibers step of the audited construction, at the level of its operators and at the
paper's own constants.

The audited paper fixes a unit vector @BT@xi@BT@ and takes @BT@a@BT@ within @BT@1/8@BT@ of it, so
@BT@7/8 <= ||a|| <= 1@BT@.  If one sign string moves @BT@v@BT@ by less than @BT@1/4@BT@, then the
fibre retraction of that sign string still has norm strictly greater than @BT@1/2@BT@, and the sign
string itself has norm at most @BT@5/4@BT@.  This is the estimate the construction's Reach step
consumes.""",
"""theorem fibers_paper_step {k : ℕ} (V : Fin (2 ^ k) → (E →L[ℂ] F)) (_lift : F →L[ℂ] E)
    (Vminus : F →L[ℂ] F) (a : F) (v : E) (s : Fin (2 ^ k))
    (hfib : ∀ x : F, ‖Vminus x‖ ≤ Real.sqrt 2 * ‖x‖) (hfixminus : Vminus a = a)
    (ha : (7 / 8 : ℝ) ≤ ‖a‖) (ha' : ‖a‖ ≤ 1) (hs : ‖V s v - a‖ < 1 / 4) :
    (1 / 2 : ℝ) < ‖Vminus (V s v)‖ ∧ ‖V s v‖ ≤ 5 / 4""",
"""by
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
    nlinarith [h2, h3, ha']"""
),
(
"reach_dim_needed",
"""The dimension bookkeeping the Reach step of the audited construction consumes.

With @BT@Q = q * (d + 1)@BT@ the dimension of the block produced by one step, the inequality
@BT@Q - q^2 >= q^2 + q@BT@ that the Reach argument needs is exactly @BT@2 * q <= d@BT@.""",
"""theorem reach_dim_needed (q d : ℝ) (hq : 0 < q) :
    (q * (d + 1) - q ^ 2 ≥ q ^ 2 + q) ↔ (2 * q ≤ d)""",
"""by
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
    nlinarith [h1]"""
),
(
"reach_dimension_growth",
"""The dimension sequence of the audited construction, under the bound the lemma announces.

If @BT@q n@BT@ is the dimension of the block at level @BT@n@BT@ and the step from level @BT@n@BT@ to level
@BT@n+1@BT@ uses @BT@d n@BT@, then the new block has dimension @BT@q n * (d n + 1)@BT@; with @BT@2 <= d n@BT@ the
dimensions grow at least like @BT@3 ^ n@BT@.""",
"""theorem reach_dimension_growth (q d : ℕ → ℕ) (hq0 : q 0 = 1)
    (hstep : ∀ n, q (n + 1) = q n * (d n + 1)) (hd : ∀ n, 2 ≤ d n) :
    ∀ n, 3 ^ n ≤ q n""",
"""by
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
        _ = q (n + 1) := h1.symm"""
),
(
"reach_second_level",
"""The second level of the audited construction, in the construction's own dimensions.

The base level has dimension one; one step, with the bound @BT@2 <= d 0@BT@ that the lemma
announces, produces a block of dimension at least three.  The Reach argument of the next
step needs @BT@2 * 3 <= d@BT@, which the announced bound does not supply.""",
"""theorem reach_second_level (q d : ℕ → ℕ) (hq0 : q 0 = 1)
    (hstep : ∀ n, q (n + 1) = q n * (d n + 1)) (hd : ∀ n, 2 ≤ d n) :
    q 1 = q 0 * (d 0 + 1) ∧ 3 ≤ q 1 ∧ ¬ (2 * q 1 ≤ 2)""",
"""by
  have h1 : q 1 = q 0 * (d 0 + 1) := hstep 0
  have hd0 : 2 ≤ d 0 := hd 0
  have h2 : 3 ≤ q 1 := by
    rw [h1, hq0]
    omega
  refine ⟨h1, h2, ?_⟩
  intro h3
  omega"""
),
(
"reach_announcement_permits_failure",
"""The gap between the announced bound and the bound the proof consumes, at every level.

Under the bound the lemma announces, the dimensions of the audited construction reach
three at the second level and grow from there; the bound the Reach argument consumes,
@BT@2 * q <= d@BT@, then fails at every level at which the announced bound @BT@2 <= d@BT@ holds with
@BT@d = 2@BT@.""",
"""theorem reach_announcement_permits_failure (q d : ℕ → ℕ) (hq0 : q 0 = 1)
    (hstep : ∀ n, q (n + 1) = q n * (d n + 1)) (hd : ∀ n, 2 ≤ d n) :
    ∀ n, 1 ≤ n → 3 ≤ q n ∧ ¬ (2 * q n ≤ 2)""",
"""by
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
  omega"""
),
(
"reach_requirement_sustains_growth",
"""The positive counterpart: under the bound the proof consumes, the construction still grows.

If the bound the Reach argument needs, @BT@2 * q n <= d n@BT@, is imposed at every level, then the
dimension sequence of the audited construction still satisfies @BT@3 ^ n <= q n@BT@ for all @BT@n@BT@, and
the next block is strictly larger than the current one.""",
"""theorem reach_requirement_sustains_growth (q d : ℕ → ℕ) (hq0 : q 0 = 1)
    (hstep : ∀ n, q (n + 1) = q n * (d n + 1)) (hd : ∀ n, 2 * (q n) ≤ d n) :
    ∀ n, 3 ^ n ≤ q n ∧ q n < q (n + 1)""",
"""by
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
  exact ⟨hgrow n, hstrict⟩"""
),
]
