import OMAStatements.S_mo_298292
import Mathlib
open OMA.S_mo_298292 Polynomial
private def L : V →ₗ[ℂ] V where
  toFun a := ![a 0, a 2, a 2+a 3-a 0-a 1, a 2+2*a 3-2*a 0-4*a 1]
  map_add' a b := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r a := by ext i; fin_cases i <;> simp <;> ring
private noncomputable def T : V ≃ₗ[ℂ] V := LinearEquiv.ofBijective L (by
  rw [Function.Bijective, ← LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L) rfl, and_self]
  intro a b h
  have hh := congrFun h
  have h0 := hh 0; have h1 := hh 1; have h2 := hh 2; have h3 := hh 3
  simp [L] at h0 h1 h2 h3
  ext i; fin_cases i
  · exact h0
  · change a 1 = b 1; linear_combination h2 - h3/2 - h1/2
  · exact h1
  · change a 3 = b 3; linear_combination h0 - 3*h1/2 + 2*h2 - h3/2)
theorem OMA.solution : type_of% @OMA.S_mo_298292.main := by
  let s : Fin 3 → ℂ := fun i => (i.val : ℂ)
  refine ⟨s, 1/4, by norm_num, by norm_num, ?_, T, ?_, ?_⟩
  · intro n p q hp hq hn
    generalize hk : (matchSet s p q).card = k
    cases n with
    | succ n =>
      have h : k ≤ 3 := by rw [← hk]; simpa using (Finset.card_le_univ (matchSet s p q))
      have hc : (k : ℚ) ≤ 3 := by exact_mod_cast h
      push_cast
      linarith [Nat.cast_nonneg (α := ℚ) n]
    | zero =>
      have P := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)
      have Q := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hq)
      have nz : p.coeff 0 ≠ 0 ∨ q.coeff 0 ≠ 0 := by contrapose! hn; exact ⟨by simpa [hn.1] using P, by simpa [hn.2] using Q⟩
      have h : k ≤ 1 := by
        rw [← hk]
        apply Finset.card_le_one.mpr
        intro i hi j hj
        have get (i : Fin 3) (hi : i ∈ matchSet s p q) : q.coeff 0 = (i.val : ℂ)*p.coeff 0 := by
          unfold matchSet at hi
          have A := (Finset.mem_filter.mp hi).2
          rw [P,Q,eval_C,eval_C] at A
          exact A
        have A := get i hi; have B := get j hj
        by_cases z : p.coeff 0 = 0
        · simp [z] at A; exact False.elim ((nz.resolve_left (not_not_intro z)) A)
        · apply Fin.ext; exact_mod_cast (mul_right_cancel₀ z (A.symm.trans B))
      have hc : (k : ℚ) ≤ 1 := by exact_mod_cast h
      norm_num
      linarith
  · intro i a; fin_cases i <;> simp [s,Pres,T,L] <;> constructor <;> intro h <;> linear_combination h
  · norm_num [Fin.sum_univ_succ]
