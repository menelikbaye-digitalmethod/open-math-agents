import OMAStatements.S_mo_333003
import Mathlib

open Polynomial

/-- The admissible sum `exp (i*t) - 1` vanishes at all integral multiples of `2π`.
A finite isolation output cannot cover this family of distinct real zeros. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_333003.main) := by
  classical
  intro h
  let η : Fin 2 → ℂ := fun k => if k = 0 then 0 else Complex.I
  let f : Fin 2 → Polynomial ℂ := fun k => if k = 0 then -1 else 1
  have hη : Function.Injective η := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [η, Complex.I_ne_zero, Ne.symm Complex.I_ne_zero]
  have ha : ∀ k, IsAlgebraic ℚ (η k) := by
    have hI : IsAlgebraic ℚ Complex.I := by
      refine ⟨X ^ 2 + 1, ?_, ?_⟩
      · intro he
        have he0 := congrArg (fun p : ℚ[X] => p.eval 0) he
        norm_num at he0
      · simp [pow_two]
    intro k
    simp only [η]
    split_ifs <;> first | exact isAlgebraic_zero | exact hI
  have hf : ∀ k j, IsAlgebraic ℚ ((f k).coeff j) := by
    intro k j
    have hneg : IsAlgebraic ℚ (-1 : ℂ) :=
      isAlgebraic_iff_isIntegral.mpr (isIntegral_one.neg)
    rcases j with _ | j <;> by_cases hk : k = 0 <;>
      simp [f, hk, coeff_one, isAlgebraic_zero, isAlgebraic_one, hneg]
  let F : ℝ → ℂ := fun t => ∑ k, (f k).eval (t : ℂ) * Complex.exp (η k * (t : ℂ))
  have heval (t : ℝ) : F t = -1 + Complex.exp ((t : ℂ) * Complex.I) := by
    simp [F, Fin.sum_univ_two, f, η, mul_comm Complex.I]
  obtain ⟨intervals, hcover, hisol⟩ := h 2 η f hη ha hf (by
    refine ⟨Real.pi, ?_⟩
    change F Real.pi ≠ 0
    rw [heval, Complex.exp_pi_mul_I]
    norm_num)
  let root : ℤ → ℝ := fun n => n * (2 * Real.pi)
  have hr (n : ℤ) : F (root n) = 0 := by
    rw [heval]
    have he : (↑(root n) : ℂ) * Complex.I = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      simp [root, mul_assoc]
    rw [he, Complex.exp_int_mul_two_pi_mul_I]
    norm_num
  have hi : Function.Injective root := by
    intro a b hab
    have hab' : (a : ℝ) = (b : ℝ) := mul_right_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) hab
    exact_mod_cast hab'
  let S : ℚ × ℚ → Set ℝ := fun p => {x | F x = 0 ∧ (p.1 : ℝ) < x ∧ x < (p.2 : ℝ)}
  have hfin : (⋃ p ∈ (intervals : Set (ℚ × ℚ)), S p).Finite := by
    apply intervals.finite_toSet.biUnion
    intro p hp
    obtain ⟨x, hx, hu⟩ := hisol p hp
    apply Set.Subsingleton.finite
    intro y hy z hz
    exact (hu y hy).trans (hu z hz).symm
  apply (Set.infinite_range_of_injective hi) (hfin.subset ?_)
  rintro _ ⟨n, rfl⟩
  obtain ⟨p, hp, hl, hu⟩ := hcover (root n) (hr n)
  exact Set.mem_iUnion₂.mpr ⟨p, hp, hr n, hl, hu⟩
