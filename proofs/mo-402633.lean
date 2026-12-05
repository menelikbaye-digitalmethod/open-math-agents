import OMAStatements.S_mo_402633
import Mathlib

namespace OMA.W258

open MvPolynomial

noncomputable def av : Fin 4 → ℚ := ![-1, 2, -2, 17]

noncomputable def Tq : Fin 4 → MvPolynomial (Bool × Fin 4) ℚ := fun i =>
  X (true, i) ^ 2 - C (av i) * X (false, i) ^ 2

lemma Tq_hom (i : Fin 4) : (Tq i).IsHomogeneous 2 := by
  unfold Tq
  refine IsHomogeneous.sub (isHomogeneous_X_pow _ _) ?_
  simpa using (isHomogeneous_C (Bool × Fin 4) (av i)).mul (isHomogeneous_X_pow (false, i) 2)

lemma solv (K : Type) [Field K] [Algebra ℚ K] (j : Fin 4) (s : K)
    (hs : s ^ 2 = algebraMap ℚ K (av j)) : OMA.S_mo_402633.Solvable Tq K := by
  classical
  refine ⟨fun v => if v.2 = j then (if v.1 then s else 1) else 0, ?_, ?_⟩
  · intro h
    have := congrFun h (false, j)
    simp at this
  · intro i
    simp only [Tq, map_sub, map_mul, map_pow, aeval_X, aeval_C]
    by_cases hij : i = j
    · subst hij; simp [hs]
    · simp [hij]

lemma not_solv : ¬ OMA.S_mo_402633.Solvable Tq ℚ := by
  rintro ⟨x, hx0, hx⟩
  obtain ⟨⟨b, i⟩, hv⟩ := Function.ne_iff.mp hx0
  have he : x (true, i) ^ 2 = av i * x (false, i) ^ 2 := by
    have := hx i
    simp only [Tq, map_sub, map_mul, map_pow, aeval_X, aeval_C] at this
    simpa [sub_eq_zero] using this
  have hf : x (false, i) ≠ 0 := by
    intro h0
    rw [h0] at he
    have ht : x (true, i) = 0 := by simpa using he
    cases b
    · exact hv h0
    · exact hv ht
  set q := x (true, i) / x (false, i) with hq
  have hq2 : q ^ 2 = av i := by
    rw [hq, div_pow, he]; field_simp
  have key : ∀ n : ℕ, Irrational (Real.sqrt n) → (q ^ 2 = n) → False := by
    intro n hirr hqn
    apply hirr
    refine ⟨|q|, ?_⟩
    push_cast
    rw [← Real.sqrt_sq_eq_abs]
    congr 1
    exact_mod_cast hqn
  fin_cases i <;> simp [av] at hq2
  · nlinarith [sq_nonneg q]
  · exact key 2 (by simpa using irrational_sqrt_two) (by exact_mod_cast hq2)
  · nlinarith [sq_nonneg q]
  · exact key 17 ((by norm_num : Nat.Prime 17).irrational_sqrt) (by exact_mod_cast hq2)

lemma hens {p : ℕ} [Fact p.Prime] (c a : ℤ)
    (h : ‖((a ^ 2 - c : ℤ) : ℤ_[p])‖ < ‖((2 * a : ℤ) : ℤ_[p])‖ ^ 2) :
    ∃ z : ℚ_[p], z ^ 2 = c := by
  obtain ⟨z, hz, -⟩ := hensels_lemma (F := (Polynomial.X ^ 2 - Polynomial.C c : Polynomial ℤ))
    (a := (a : ℤ_[p])) (by simpa [Polynomial.derivative_X_pow, map_ofNat] using h)
  refine ⟨(z : ℚ_[p]), ?_⟩
  simp [sub_eq_zero] at hz
  have := congrArg (fun w : ℤ_[p] => (w : ℚ_[p])) hz
  simpa using this

lemma padic_solv (p : ℕ) [hp : Fact p.Prime] : OMA.S_mo_402633.Solvable Tq (Padic p) := by
  by_cases h2 : p = 2
  · subst h2
    obtain ⟨z, hz⟩ := hens (p := 2) 17 1 (by
      have e1 : ((1 ^ 2 - 17 : ℤ) : ℤ_[2]) = -((2 : ℕ) : ℤ_[2]) ^ 4 := by push_cast; ring
      have e2 : ((2 * 1 : ℤ) : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) := by push_cast; ring
      rw [e1, e2, norm_neg, norm_pow, PadicInt.norm_p]
      norm_num)
    exact solv _ 3 z (by rw [hz]; simp [av])
  · have hodd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left h2
    have hcard : Fintype.card (ZMod p) = p := ZMod.card p
    have hsq : ∃ j : Fin 4, ∃ c : ℤ, av j = c ∧ 0 < c.natAbs ∧ c.natAbs ≤ 2 ∧ IsSquare (c : ZMod p) := by
      have : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
      rcases this with h | h | h | h
      · refine ⟨0, -1, by simp [av], by decide, by decide, ?_⟩
        have := (FiniteField.isSquare_neg_one_iff (F := ZMod p)).mpr (by rw [hcard]; omega)
        simpa using this
      · refine ⟨2, -2, by simp [av], by decide, by decide, ?_⟩
        have := (FiniteField.isSquare_neg_two_iff (F := ZMod p)).mpr (by rw [hcard]; omega)
        simpa using this
      · refine ⟨0, -1, by simp [av], by decide, by decide, ?_⟩
        have := (FiniteField.isSquare_neg_one_iff (F := ZMod p)).mpr (by rw [hcard]; omega)
        simpa using this
      · refine ⟨1, 2, by simp [av], by decide, by decide, ?_⟩
        have := (FiniteField.isSquare_two_iff (F := ZMod p)).mpr (by rw [hcard]; omega)
        simpa using this
    obtain ⟨j, c, hjc, hc1, hc2, r, hr⟩ := hsq
    have hc : ¬ (p : ℤ) ∣ c := by
      intro hd
      have := Nat.le_of_dvd hc1 (Int.natCast_dvd.mp hd)
      have := hp.out.two_le
      omega
    have hr0 : r ≠ 0 := by
      rintro rfl
      apply hc
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using hr
    obtain ⟨z, hz⟩ := hens (p := p) c (r.val : ℤ) (by
      have h1 : ‖(((r.val : ℤ) ^ 2 - c : ℤ) : ℤ_[p])‖ < 1 := by
        rw [PadicInt.norm_int_lt_one_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val, hr]; ring
      have h2' : ‖((2 * (r.val : ℤ) : ℤ) : ℤ_[p])‖ = 1 := by
        refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp ?_)
        rw [PadicInt.norm_int_lt_one_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val]
        have h2ne : (2 : ZMod p) ≠ 0 := by
          intro h0
          have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
          rw [ZMod.natCast_eq_zero_iff] at this
          have := Nat.le_of_dvd (by norm_num) this
          have := hp.out.two_le
          omega
        exact mul_ne_zero h2ne hr0
      rw [h2']; simpa using h1)
    exact solv _ j z (by rw [hz, hjc]; simp)

end OMA.W258

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_402633.main) := by
  intro h
  apply OMA.W258.not_solv
  refine h (Bool × Fin 4) (Fin 4) OMA.W258.Tq OMA.W258.Tq_hom ?_ ?_
  · exact OMA.W258.solv ℝ 1 (Real.sqrt 2) (by simp [OMA.W258.av])
  · intro p _
    exact OMA.W258.padic_solv p

