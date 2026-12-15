# props_b.py — the Limit and operator-control groups.

PROPS_B = [
(
"limit_delta_lower_bound",
"""The constant the audited construction's formalisation pays for the Limit step.

The audited construction proves @BT@mu / 4 <= 2 * delta_N@BT@ where the audited paper proves
@BT@mu / 4 <= delta_N@BT@.  The weaker bound still forces @BT@delta_N >= mu / 8@BT@.""",
"""theorem limit_delta_lower_bound (mu delta : ℝ) (h : mu / 4 ≤ 2 * delta) : mu / 8 ≤ delta""",
"""by
  nlinarith"""
),
(
"limit_artefact_contradiction",
"""The Limit step of the audited construction, as a statement about the sequence.

The construction's weaker constant does not spoil the contradiction: if @BT@mu > 0@BT@, the
sequence @BT@delta_N@BT@ tends to zero, and the construction's bound @BT@mu / 4 <= 2 * delta_N@BT@ holds at
every level, then no such sequence exists.""",
"""theorem limit_artefact_contradiction (mu : ℝ) (delta : ℕ → ℝ) (hmu : 0 < mu)
    (htend : Tendsto delta atTop (𝓝 0)) (hbound : ∀ N, mu / 4 ≤ 2 * delta N) : False""",
"""by
  have h1 : ∀ N, mu / 8 ≤ delta N := fun N => limit_delta_lower_bound mu (delta N) (hbound N)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htend (mu / 16) (by positivity)
  have h2 := hN N le_rfl
  have hd : dist (delta N) 0 = |delta N| := by
    rw [dist_zero_right, Real.norm_eq_abs]
  rw [hd, abs_lt] at h2
  have h3 : delta N ≤ |delta N| := le_abs_self _
  have h4 : mu / 8 ≤ delta N := h1 N
  have h5 : |mu / 16| = mu / 16 := abs_of_pos (by positivity)
  linarith"""
),
(
"limit_paper_contradiction",
"""The audited paper's own version of the Limit step, as a statement about the sequence.

With the paper's constant @BT@mu / 4 <= delta_N@BT@ and a sequence @BT@delta_N@BT@ tending to zero, the
contradiction follows immediately, for every sufficiently large level.""",
"""theorem limit_paper_contradiction (mu : ℝ) (delta : ℕ → ℝ) (hmu : 0 < mu)
    (htend : Tendsto delta atTop (𝓝 0)) (hbound : ∀ N, mu / 4 ≤ delta N) : False""",
"""by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htend (mu / 8) (by positivity)
  have h2 := hN N le_rfl
  have hd : dist (delta N) 0 = |delta N| := by
    rw [dist_zero_right, Real.norm_eq_abs]
  rw [hd, abs_lt] at h2
  have h3 : delta N ≤ |delta N| := le_abs_self _
  have h4 : mu / 4 ≤ delta N := hbound N
  have h5 : |mu / 8| = mu / 8 := abs_of_pos (by positivity)
  linarith"""
),
(
"limit_contradiction_thresholds",
"""How far the two constants of the Limit step differ.

The construction's constant @BT@2 * delta_N@BT@ needs @BT@delta_N < mu / 8@BT@ to contradict, and the
paper's constant @BT@delta_N@BT@ needs only @BT@delta_N < mu / 4@BT@; both thresholds are
reached, because @BT@delta_N@BT@ tends to zero.  The factor two costs a factor two in the
threshold and nothing else.""",
"""theorem limit_contradiction_thresholds (mu : ℝ) (delta : ℕ → ℝ) (hmu : 0 < mu)
    (htend : Tendsto delta atTop (𝓝 0)) :
    (∃ N0 : ℕ, ∀ N ≥ N0, delta N < mu / 8) ∧ (∃ N0 : ℕ, ∀ N ≥ N0, delta N < mu / 4)""",
"""by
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
    linarith"""
),
(
"transfer_interface_extends",
"""The interface estimate of the audited construction, extended from the dense union to the
whole space.

The construction's estimate @BT@|T_paper v - T_stage v| <= 2 * tau * |v|@BT@ holds on the dense union of
the levels; because both operators are continuous, it then holds on the whole space.""",
"""theorem transfer_interface_extends {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (D : Set H) (hD : Dense D) (T_paper T_stage : H →L[ℂ] H) (tau : ℝ) (_htau : 0 ≤ tau)
    (hest : ∀ v ∈ D, ‖T_paper v - T_stage v‖ ≤ 2 * tau * ‖v‖) :
    ∀ v : H, ‖T_paper v - T_stage v‖ ≤ 2 * tau * ‖v‖""",
"""by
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
  exact hsub trivial"""
),
(
"transfer_exact_on_dense_union",
"""The transfer step of the audited construction, when the identity holds exactly.

If the audited paper's operator and the audited construction's operator agree exactly on
the dense union of the levels, then they agree on the whole space: two continuous maps
that agree on a dense set agree everywhere.""",
"""theorem transfer_exact_on_dense_union {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (D : Set H) (hD : Dense D) (T_paper T_stage : H →L[ℂ] H)
    (hex : ∀ v ∈ D, T_paper v = T_stage v) : T_paper = T_stage""",
"""by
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
  exact sub_eq_zero.mp (hall x)"""
),
(
"transfer_vanishing_error_suffices",
"""The transfer step of the audited construction, when the interface error vanishes.

If the difference between the audited paper's operator and the stage operators tends to
zero, and the stage operators tend to a limit operator, then the paper's operator is that
limit operator.  This is the condition under which the transfer is a consequence and not
an assumption.""",
"""theorem transfer_vanishing_error_suffices {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T_paper : H →L[ℂ] H) (T : H →L[ℂ] H) (T_stage : ℕ → (H →L[ℂ] H))
    (herr : Tendsto (fun N => ‖T_paper - T_stage N‖) atTop (𝓝 0))
    (hconv : Tendsto (fun N => ‖T_stage N - T‖) atTop (𝓝 0)) : T_paper = T""",
"""by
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
  linarith"""
),
(
"transfer_error_alone_does_not_suffice",
"""The negative control, at the level of the construction's hypotheses.

The interface estimate, even together with a dense union and with stage compatibility,
does not by itself identify the audited paper's operator with the audited construction's
operator: this pair satisfies the estimate, has a dense union and has compatible stages,
and yet the two operators differ.  What is missing is a vanishing error, which the
previous proposition shows is exactly what would repair it.""",
"""theorem transfer_error_alone_does_not_suffice :
    ∃ (T_paper : ℂ →L[ℂ] ℂ) (T_stage : ℕ → (ℂ →L[ℂ] ℂ)) (tau : ℝ) (D : Set ℂ),
      T_paper ≠ T_stage 0 ∧ 0 < tau ∧ Dense D ∧
      (∀ v ∈ D, ‖T_paper v - T_stage 0 v‖ ≤ 2 * tau * ‖v‖) ∧
      (∀ N : ℕ, T_stage (N + 1) = T_stage N)""",
"""by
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
    rfl"""
),
]
