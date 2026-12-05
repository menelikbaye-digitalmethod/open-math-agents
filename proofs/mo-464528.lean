import OMAStatements.S_mo_464528
import Mathlib

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_464528.main := by
  intro p hp hbound
  obtain ⟨B, hB⟩ := hbound
  classical
  let R := ℤ_[p]
  let N := B 1 1 + 1
  let a : ℕ → (Fin 2 → R) := fun i => ![0, (i : R)]
  let F : MvPolynomial (Fin 2) R := X 0
  let H : MvPolynomial (Fin 2) R := ∏ i ∈ Finset.range N, (X 1 - C (i : R))
  let G := F + C (p : R) * H
  have hp0 : (p : R) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hpu : ¬ IsUnit (p : R) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_p]
    have hh : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    exact ne_of_lt (inv_lt_one_of_one_lt₀ hh)
  have hc (m : Fin 2 →₀ ℕ) : coeff m G = coeff m F + (p : R) * coeff m H := by
    simp [G]
  have hH : coeff (Finsupp.single 0 1) H = 0 := by
    by_contra hn
    have hv : (0 : Fin 2) ∈ H.vars := (mem_vars 0).mpr
      ⟨Finsupp.single 0 1, mem_support_iff.mpr hn, by simp⟩
    have hv' := vars_prod (fun i : ℕ => (X (1 : Fin 2) - C (i : R))) hv
    obtain ⟨i, hi, hv''⟩ := Finset.mem_biUnion.mp hv'
    have hv''' := vars_sub_subset (X (1 : Fin 2) : MvPolynomial (Fin 2) R) hv''
    simpa using hv'''
  have hd : OMA.S_mo_464528.degreeAtUnitNorm p F 1 := by
    constructor
    · exact ⟨Finsupp.single 0 1, by simp [F], by simp⟩
    · intro m hm
      by_cases h : m = Finsupp.single 0 1
      · simp [h]
      · simp [F, coeff_X, Ne.symm h] at hm
  have hg : OMA.S_mo_464528.degreeAtUnitNorm p G 1 := by
    constructor
    · exact ⟨Finsupp.single 0 1, by simp [hc, F, hH], by simp⟩
    · intro m hm
      by_cases h : m = Finsupp.single 0 1
      · simp [h]
      · have hz : coeff m F = 0 := by simp [F, coeff_X, Ne.symm h]
        rw [hc, hz, zero_add] at hm
        exact (hpu (isUnit_of_mul_isUnit_left hm)).elim
  let s : Finset (Fin 2 → R) := (Finset.range N).image a
  have hs_card : s.card = N := by
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro i j hij
    simpa [a] using congrFun hij 1
  have hs_zero : ∀ z : Fin 2 → R, z ∈ s ↔
      eval z F = 0 ∧ eval z G = 0 := by
    intro z
    have evF : eval z F = z 0 := by simp [F]
    have evG : eval z G = z 0 + (p : R) * ∏ i ∈ Finset.range N, (z 1 - (i : R)) := by
      simp [G, F, H, map_prod]
    rw [evF, evG, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      constructor
      · simp [a]
      · have hz : (∏ j ∈ Finset.range N, (a i 1 - (j : R))) = 0 :=
          Finset.prod_eq_zero hi (by simp [a])
        simp [a, show (∏ j ∈ Finset.range N, ((i : R) - (j : R))) = 0 by simpa [a] using hz]
    · rintro ⟨h0, h⟩
      rw [h0, zero_add, mul_eq_zero] at h
      obtain ⟨i, hi, he⟩ := Finset.prod_eq_zero_iff.mp (h.resolve_left hp0)
      refine ⟨i, hi, ?_⟩
      ext j
      fin_cases j
      · simpa [a] using h0.symm
      · simpa [a] using (sub_eq_zero.mp he).symm
  have hle := hB F G 1 1 hd hg s hs_zero
  rw [hs_card] at hle
  exact (Nat.not_succ_le_self (B 1 1)) (by simpa [N] using hle)
