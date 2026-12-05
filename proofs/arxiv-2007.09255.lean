import OMAStatements.S_arxiv_2007_09255

open OMA.S_arxiv_2007_09255

private theorem univalentQuadratic (μ : ℝ) (hμ : 1 < μ) : univalent 2 μ := by
  have hden : 0 < 2 + μ := by linarith
  have harg : 0 < Real.pi / (2 + μ) := div_pos Real.pi_pos hden
  have harg' : Real.pi / (2 + μ) < Real.pi :=
    (div_lt_iff₀ hden).2 (by nlinarith [Real.pi_pos])
  have hs : Real.sin (Real.pi / (2 + μ)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi harg harg').ne'
  have hsym : Real.pi * (1 + μ) / (2 + μ) = Real.pi - Real.pi / (2 + μ) := by
    field_simp
    <;> ring
  have hinterval : Finset.Icc (2 : ℕ) 2 = {2} := by decide
  have hprod : Finset.Icc (1 : ℕ) (2 - 1) = {1} := by decide
  have heval (z : ℂ) : (generalizedSuffridge 2 μ).eval z = z + z ^ 2 / 2 := by
    unfold generalizedSuffridge
    rw [if_neg (by linarith : μ ≠ -1), hinterval, Finset.sum_singleton]
    simp only [hprod, Finset.prod_singleton, Nat.cast_one, Nat.cast_ofNat,
      mul_one, hsym, Real.sin_pi_sub, div_self hs, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
    push_cast
    ring
  constructor
  · right
    intro j hj
    have : j = 1 := by have := Finset.mem_Ico.mp hj; omega
    subst j
    simpa using And.intro hden.ne' hs
  · intro z hz w hw heq
    change (generalizedSuffridge 2 μ).eval z = (generalizedSuffridge 2 μ).eval w at heq
    rw [heval, heval] at heq
    have hfactor : (z - w) * (2 + z + w) = 0 := by linear_combination 2 * heq
    rcases mul_eq_zero.mp hfactor with h | h
    · exact sub_eq_zero.mp h
    · have hzw : z + w = (-2 : ℂ) := by linear_combination h
      have hnorm := norm_add_le z w
      have htwo : ‖(-2 : ℂ)‖ = 2 := by norm_num
      rw [hzw, htwo] at hnorm
      change ‖z‖ < 1 at hz
      change ‖w‖ < 1 at hw
      linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2007_09255.main) := by
  intro h
  obtain ⟨a, ha, hinside, hmax⟩ := h 2 (by decide)
  have hr := hmax a 2 le_rfl (by norm_num) (by
    intro μ hμ
    by_cases hμ' : μ ≤ 1
    · exact (hinside μ ⟨hμ.1, hμ'⟩).1
    · exact univalentQuadratic μ (lt_of_not_ge hμ'))
  norm_num at hr
