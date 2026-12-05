import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R1_H1_R1
import Mathlib

/-!
# Extending a finite progression-free set without losing reciprocal mass

Step H2 of reduction R42.H1.R1.H1.R1 of Erdős 142 (reduction by @bennybuoy): for k ≥ 3 and a
finite k-progression-free P there is D > 0 such that every finite k-progression-free S admits a
k-progression-free T ⊇ P with Σ_{x ∈ S} 1/x ≤ D Σ_{x ∈ T} 1/x. Elementary.

Proof. let m exceed every element of P and put T = P ∪ ((2m+1) S + 2m), D = 4m + 1. Since (2m+1) x
+ 2m ≤ (4m+1) x for x ≥ 1, the sum bound holds termwise. A progression in T that starts in the
copy of S stays above 2m, so lies in the copy and pulls back to a progression in S. One that
starts in P: if its second term were in the copy, so would be the third, and the common difference
would be a multiple of 2m+1, which is impossible for a first term below m; after that two
consecutive terms in P force the difference below m, so the next term is below 2m and again in P.
So it lies in P.
-/

/-
Borrowed code: the lemma `xl.Dp` below (a set is progression-free exactly when there are no a and
d > 0 with a + i d in the set for all i < k) is taken unchanged from the merged proof of step
lower.R1.H2.R1.H2 in this repository (first submitted by @adammcarter, current shorter version by
@weizj99). Everything after it is new.
-/

section
namespace xl
open Erdos142 Finset
theorem Dp {k : ℕ} (hk : 2 ≤ k) (S : Set ℕ) :
    S.IsAPOfLengthFree k ↔ ∀ a d : ℕ, 0 < d → ¬ (∀ i < k, a + i * d ∈ S) := by
  constructor
  · intro h a d hd yW
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro i j hij
      have : i * d = j * d := by simpa using hij
      exact Nat.eq_of_mul_eq_mul_right hd this
    have E0 : Set.IsAPOfLength (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) (k : ℕ∞) := by
      refine ⟨a, d, ?_, ?_⟩
      · show Set.encard _ = _
        rw [Set.encard_coe_eq_coe_finsetCard, card_image_of_injective _ hinj, card_range]
      · ext x
        simp [smul_eq_mul]
    have uI : (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) ⊆ S := by
      intro x hx
      simp only [coe_image, coe_range, Set.mem_image, Set.mem_Iio] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact yW i hi
    have := h _ uI E0
    have : k ≤ 1 := by exact_mod_cast this
    omega
  · intro h t ht E0
    exfalso
    obtain ⟨a, d, fE, heq⟩ := E0
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      have : t = {a} := by
        rw [heq]
        ext x
        simp only [smul_zero, add_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨n, -, rfl⟩
          rfl
        · rintro rfl
          exact ⟨0, by exact_mod_cast (by omega : 0 < k), rfl⟩
      rw [this] at fE
      simp at fE
      have : k = 1 := by exact_mod_cast fE.symm
      omega
    · apply h a d hd
      intro i hi
      apply ht
      rw [heq]
      exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩
end xl
end

namespace OMAExt

open Erdos142

/-- Every finite progression-free set `P` extends to progression-free sets whose reciprocal sums
dominate, up to a constant depending only on `P`, the reciprocal sum of any progression-free `S`:
add the copy `(2m+1) S + 2m` of `S`, where `m` exceeds every element of `P`. -/
theorem ext (k : ℕ) (hk : 3 ≤ k) (P : Finset ℕ) (hP : (P : Set ℕ).IsAPOfLengthFree k) :
    ∃ D : ℝ, 0 < D ∧ ∀ S : Finset ℕ, (S : Set ℕ).IsAPOfLengthFree k →
      ∃ T : Finset ℕ, P ⊆ T ∧ (T : Set ℕ).IsAPOfLengthFree k ∧
        (∑ x ∈ S, (x : ℝ)⁻¹) ≤ D * ∑ x ∈ T, (x : ℝ)⁻¹ := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ p ∈ P, p < m :=
    ⟨P.sup id + 1, fun p hp => Nat.lt_succ_of_le (Finset.le_sup (f := id) hp)⟩
  have hk2 : 2 ≤ k := by omega
  rw [xl.Dp hk2] at hP
  refine ⟨((4 * m + 1 : ℕ) : ℝ), by positivity, fun S hS => ?_⟩
  rw [xl.Dp hk2] at hS
  have hinj : Function.Injective (fun x : ℕ => (2 * m + 1) * x + 2 * m) := by
    intro x y hxy
    have h : (2 * m + 1) * x = (2 * m + 1) * y := by simpa using hxy
    exact Nat.eq_of_mul_eq_mul_left (by omega) h
  refine ⟨P ∪ S.image (fun x : ℕ => (2 * m + 1) * x + 2 * m), Finset.subset_union_left, ?_, ?_⟩
  · rw [xl.Dp hk2]
    intro a d hd h
    have h' : ∀ i < k, a + i * d ∈ P ∨ ∃ x ∈ S, (2 * m + 1) * x + 2 * m = a + i * d := by
      intro i hi
      have hh := h i hi
      rw [Finset.mem_coe, Finset.mem_union, Finset.mem_image] at hh
      exact hh
    have h0 := h' 0 (by omega)
    have h1 := h' 1 (by omega)
    have h2 := h' 2 (by omega)
    simp only [zero_mul, add_zero, one_mul] at h0 h1
    rcases h0 with h0 | ⟨x0, hx0, e0⟩
    · have hm0 := hm a h0
      have hb1 : a + d ∈ P := by
        rcases h1 with h1 | ⟨x1, hx1, e1⟩
        · exact h1
        · exfalso
          rcases h2 with h2 | ⟨x2, hx2, e2⟩
          · have := hm _ h2
            omega
          · have e4 : (2 * m + 1) * (2 * x1 + 1) = 2 * ((2 * m + 1) * x1) + (2 * m + 1) := by ring
            have e3 : (2 * m + 1) * (2 * x1) = 2 * ((2 * m + 1) * x1) := by ring
            rcases Nat.lt_or_ge (2 * x1) x2 with hlt | hge
            · have h5 : (2 * m + 1) * (2 * x1 + 1) ≤ (2 * m + 1) * x2 :=
                Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hlt)
              omega
            · have h5 : (2 * m + 1) * x2 ≤ (2 * m + 1) * (2 * x1) := Nat.mul_le_mul_left _ hge
              omega
      have hall : ∀ n, n + 1 < k → a + n * d ∈ P ∧ a + (n + 1) * d ∈ P := by
        intro n
        induction n with
        | zero =>
          intro _
          simpa using ⟨h0, hb1⟩
        | succ n ih =>
          intro hn
          obtain ⟨p1, p2⟩ := ih (by omega)
          refine ⟨p2, ?_⟩
          rcases h' (n + 1 + 1) hn with h3 | ⟨x3, hx3, e3⟩
          · exact h3
          · exfalso
            have q1 := hm _ p1
            have q2 := hm _ p2
            have r1 : (n + 1) * d = n * d + d := by ring
            have r2 : (n + 1 + 1) * d = n * d + d + d := by ring
            omega
      apply hP a d hd
      intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simpa using h0
      · obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
        exact (hall n hi).2
    · have hc1 : ∃ x1 ∈ S, (2 * m + 1) * x1 + 2 * m = a + d := by
        rcases h1 with h1 | h1
        · have := hm _ h1
          omega
        · exact h1
      obtain ⟨x1, hx1, e1⟩ := hc1
      have hlt : x0 < x1 := by
        by_contra hge
        have h5 : (2 * m + 1) * x1 ≤ (2 * m + 1) * x0 := Nat.mul_le_mul_left _ (not_lt.mp hge)
        omega
      obtain ⟨e, rfl⟩ : ∃ e, x1 = x0 + e := ⟨x1 - x0, by omega⟩
      have he : 0 < e := by omega
      have hd' : d = (2 * m + 1) * e := by
        have h5 : (2 * m + 1) * (x0 + e) = (2 * m + 1) * x0 + (2 * m + 1) * e := Nat.mul_add _ _ _
        omega
      subst hd'
      apply hS x0 e he
      intro i hi
      rcases h' i hi with h3 | ⟨x3, hx3, e3⟩
      · have := hm _ h3
        omega
      · have h6 : x3 = x0 + i * e := by
          apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 * m + 1 by omega)
          have r : i * ((2 * m + 1) * e) = (2 * m + 1) * (i * e) := by ring
          rw [Nat.mul_add]
          omega
        rw [← h6]
        exact hx3
  · have hsub : ∑ x ∈ S.image (fun x : ℕ => (2 * m + 1) * x + 2 * m), ((x : ℕ) : ℝ)⁻¹
        ≤ ∑ x ∈ P ∪ S.image (fun x : ℕ => (2 * m + 1) * x + 2 * m), ((x : ℕ) : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
        (fun x _ _ => by positivity)
    rw [Finset.sum_image (fun x _ y _ h => hinj h)] at hsub
    calc ∑ x ∈ S, (x : ℝ)⁻¹
        ≤ ∑ x ∈ S, ((4 * m + 1 : ℕ) : ℝ) * ((((2 * m + 1) * x + 2 * m : ℕ)) : ℝ)⁻¹ := by
          apply Finset.sum_le_sum
          intro x _
          rcases Nat.eq_zero_or_pos x with rfl | hx
          · rw [Nat.cast_zero, inv_zero]
            positivity
          · have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
            have hx0 : (0 : ℝ) < x := by linarith
            have hpos : (0 : ℝ) < (((2 * m + 1) * x + 2 * m : ℕ) : ℝ) := by
              exact_mod_cast Nat.add_pos_left (Nat.mul_pos (by omega) hx) _
            rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hx0 hpos]
            push_cast
            nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (sub_nonneg.mpr hx1)]
      _ = ((4 * m + 1 : ℕ) : ℝ) * ∑ x ∈ S, ((((2 * m + 1) * x + 2 * m : ℕ)) : ℝ)⁻¹ := by
          rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsub (by positivity)

end OMAExt

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R1_H1_R1.H2 := by
  intro k hk P hP
  exact OMAExt.ext k hk P hP
