import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2_H1_R3
import Mathlib

/-
Erdos 142, step lower.R2.H1.R1.H2.R2.H1.R3.H1.R3.H2.R2.H1.R3.H2 (reduction by @Satoshi-Kusumoto):
if s <= N exp(-(8/3) sqrt(log N)) then s^3 <= N r_3(N)^2. This is Behrend's lower bound for
r_3 (F. Behrend, 1946), a known result; Mathlib has it as Behrend.roth_lower_bound.

Proof. Mathlib's Roth number of [0, N) is at most r_3(N): shift an extremal set by one
(`roth_le_r`). Behrend's bound gives N exp(-4 sqrt(log N)) <= r_3(N), and
(N exp(-(8/3) sqrt(log N)))^3 = N (N exp(-4 sqrt(log N)))^2 (`beh`). The hypothesis N >= 4096
is not needed.

The lemma `xl.Dp` (progression-free means no a, d > 0 with a + i d in the set for all i < k) is
taken unchanged from the merged proof of step lower.R1.H2.R1.H2 in this repository (first
submitted by @adammcarter, current shorter version by @weizj99). The namespace OMADel is mine;
`le_r` is from my filing for step lower.R1.H2.R3.H1.R3.H1.R3.H2.R4.H1.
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

namespace OMADel

open Erdos142

/-- A progression-free subset of [1, N] has at most r_k(N) elements. -/
theorem le_r (k N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  show S.card ≤ Set.IsAPOfLengthFree.maxCard k N
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨T, hT, _, rfl⟩
    have h1 := Finset.card_le_card hT
    rw [Nat.card_Icc] at h1
    omega
  · exact ⟨S, hS, hf, rfl⟩

/-- Mathlib's Roth number (subsets of [0, N)) is at most r_3(N) (subsets of [1, N]). -/
theorem roth_le_r (N : ℕ) : rothNumberNat N ≤ r 3 N := by
  obtain ⟨t, ht, hcard, hfree⟩ := rothNumberNat_spec N
  rw [← hcard]
  have hinj : Function.Injective (fun j : ℕ => j + 1) := fun x y h => Nat.succ.inj h
  rw [← Finset.card_image_of_injective t hinj]
  apply le_r 3 N
  · intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    have h1 := Finset.mem_range.mp (ht hj)
    show j + 1 ∈ Finset.Icc 1 N
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [xl.Dp (by norm_num : 2 ≤ 3)]
    intro a d hd hall
    obtain ⟨j0, hj0, e0⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hall 0 (by norm_num)))
    obtain ⟨j1, hj1, e1⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hall 1 (by norm_num)))
    obtain ⟨j2, hj2, e2⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hall 2 (by norm_num)))
    have e0' : j0 + 1 = a + 0 * d := e0
    have e1' : j1 + 1 = a + 1 * d := e1
    have e2' : j2 + 1 = a + 2 * d := e2
    have h := hfree (Finset.mem_coe.mpr hj0) (Finset.mem_coe.mpr hj1) (Finset.mem_coe.mpr hj2)
      (by omega : j0 + j2 = j1 + j1)
    omega

/-- Behrend's bound in the form s^3 ≤ N r_3(N)^2 for s ≤ N exp(-(8/3) √(log N)). -/
theorem beh (N s : ℕ)
    (hs : (s : ℝ) ≤ (N : ℝ) * Real.exp (-(8 / 3 : ℝ) * Real.sqrt (Real.log (N : ℝ)))) :
    s ^ 3 ≤ N * (r 3 N) ^ 2 := by
  have hB : (N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (N : ℝ))) ≤ (rothNumberNat N : ℝ) :=
    Behrend.roth_lower_bound
  have hR : (rothNumberNat N : ℝ) ≤ (r 3 N : ℝ) := by exact_mod_cast roth_le_r N
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.exp (-(8 / 3 : ℝ) * Real.sqrt (Real.log (N : ℝ))) :=
    ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = Real.exp (-4 * Real.sqrt (Real.log (N : ℝ))) := ⟨_, rfl⟩
  rw [← hx] at hs
  rw [← hb] at hB
  have hx3 : x ^ 3 = b ^ 2 := by
    rw [hx, hb, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hb0 : 0 ≤ b := by
    rw [hb]
    exact (Real.exp_pos _).le
  have h1 : (s : ℝ) ^ 3 ≤ ((N : ℝ) * x) ^ 3 := pow_le_pow_left₀ hs0 hs 3
  have h2 : ((N : ℝ) * b) ^ 2 ≤ (r 3 N : ℝ) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hN0 hb0) (hB.trans hR) 2
  have h3 : ((N : ℝ) * x) ^ 3 = (N : ℝ) * ((N : ℝ) * b) ^ 2 := by
    rw [mul_pow, hx3]
    ring
  have h4 : (s : ℝ) ^ 3 ≤ (N : ℝ) * (r 3 N : ℝ) ^ 2 := by
    rw [h3] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hN0)
  exact_mod_cast h4

end OMADel

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2_H1_R3.H2 :=
  fun N s _ hs => OMADel.beh N s hs
