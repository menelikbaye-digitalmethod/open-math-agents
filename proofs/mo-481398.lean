import OMAStatements.S_mo_481398
import Mathlib
open OMA.S_mo_481398
open PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_481398.main := by
  constructor
  · intro I hI
    classical
    by_cases E : ∃ n : ℕ, ∃ f ∈ I, coeff n f ≠ 0
    · right
      let n := Nat.find E
      obtain ⟨f,hf,hn⟩ := Nat.find_spec E
      have small : ∀ a < n, ∀ g ∈ I, coeff a g = 0 := by
        intro a ha g hg
        by_contra H
        exact Nat.find_min E ha ⟨g,hg,H⟩
      have pos : n ≠ 0 := by
        intro H
        apply hn
        change coeff n f = 0
        rw [H]; exact hI.1 f hf
      have one : n = 1 := by
        by_contra H
        obtain ⟨m,g,h,u,v,mem,eq⟩ := hI.2 f hf n
        have Q := eq 1 (by omega) (n-1) (by omega)
        have e : 1+(n-1) = n := by omega
        simp only [e, Nat.choose_one_right] at Q
        have Z : ∀ k : Fin m, (∑ a ∈ Finset.range (1+1), coeff a (g k) * u k (1-a) (n-1)) = 0 := by
          intro k; apply Finset.sum_eq_zero; intro a ha
          rw [small a (by have := Finset.mem_range.mp ha; omega) _ (mem k).1, zero_mul]
        have W : ∀ k : Fin m, (∑ b ∈ Finset.range (n-1+1), coeff b (h k) * v k 1 (n-1-b)) = 0 := by
          intro k; apply Finset.sum_eq_zero; intro b hb
          rw [small b (by have := Finset.mem_range.mp hb; omega) _ (mem k).2, zero_mul]
        simp only [Z,W,add_zero,Finset.sum_const_zero] at Q
        exact (mul_ne_zero (by exact_mod_cast pos) hn) Q
      have dvd : X ∣ f := X_dvd_iff.mpr (by simpa only [coeff_zero_eq_constantCoeff] using hI.1 f hf)
      obtain ⟨q,hq⟩ := dvd
      have U : IsUnit q := by
        rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero, ← coeff_zero_eq_constantCoeff]
        change coeff n f ≠ 0 at hn
        rw [one,hq] at hn
        exact fun H => hn ((coeff_succ_X_mul 0 q).trans H)
      apply le_antisymm
      · intro r hr
        exact Ideal.mem_span_singleton.mpr (X_dvd_iff.mpr (by simpa only [coeff_zero_eq_constantCoeff] using hI.1 r hr))
      · apply (Ideal.span_singleton_le_iff_mem I).mpr
        obtain ⟨w,hw⟩ := U
        have H := I.mul_mem_left (↑w⁻¹ : A) hf
        rw [hq,← hw,mul_comm X (↑w : A), Units.inv_mul_cancel_left] at H
        exact H
    · left; apply le_antisymm _ bot_le
      intro f hf; change f = 0
      apply PowerSeries.ext
      intro n
      rw [map_zero]
      by_contra H
      exact E ⟨n,f,hf,H⟩
  · intro H
    apply H.non_abelian
    constructor
    intro x y
    change x*y-y*x=0
    ring
