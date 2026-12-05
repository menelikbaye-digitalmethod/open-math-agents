import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R1
import Mathlib

/-!
# Regularization on long windows

Step H2 of reduction R1.H2.R3.H1.R1.H1.R2.H2.R3.H2.R1 of Erdős 142 (reduction by @pmcao). Let A
be a subset of {0, ..., N - 1} with N ≤ 2^j |A|. Then there are i ≤ j, a length n, a shift u
and B ⊆ {0, ..., n - 1} with u + B ⊆ A, n ≤ 2^i |B|, N ≤ 2^((j+1)^2) n, such that B has no
dense long window: 2^i |B ∩ [t, t + M]| ≤ 2M whenever n ≤ 2 · 2^i · M.

Proof. Induction on j. If A itself has no dense long window, take B = A. Otherwise there is a
window [t, t + M] with N ≤ 2 · 2^j · M on which 2^j |A ∩ [t, t + M]| > 2M. For j = 0 this is
impossible, because the window has only M + 1 points. For j ≥ 1 the part of A in the window,
shifted by t, is a subset of {0, ..., M} of density at least 2^(-(j-1)), and the induction
hypothesis applies to it; the lengths satisfy N ≤ 2^(j+1) (M + 1) ≤ 2^(j+1) 2^(j^2) n ≤
2^((j+1)^2) n.
-/

namespace OMARegular

open Finset

/-- Passing to dense windows at most j times makes a set of density at least 2^(-j) regular on
long windows, at the cost of a factor 2^((j+1)^2) in the length. -/
theorem regular : ∀ j N : ℕ, 0 < N → ∀ A : Finset ℕ, A ⊆ range N → N ≤ 2 ^ j * A.card →
    ∃ i n u : ℕ, ∃ B : Finset ℕ, i ≤ j ∧ 0 < n ∧ B ⊆ range n ∧
      (∀ b ∈ B, u + b ∈ A) ∧ n ≤ 2 ^ i * B.card ∧ N ≤ 2 ^ ((j + 1) ^ 2) * n ∧
      ∀ t M : ℕ, n ≤ 2 * 2 ^ i * M → 2 ^ i * (B ∩ Icc t (t + M)).card ≤ 2 * M := by
  intro j
  induction j with
  | zero =>
    intro N hN A hA hd
    by_cases hreg : ∀ t M : ℕ, N ≤ 2 * 2 ^ 0 * M → 2 ^ 0 * (A ∩ Icc t (t + M)).card ≤ 2 * M
    · exact ⟨0, N, 0, A, le_rfl, hN, hA, fun b hb => by simpa using hb, hd,
        Nat.le_mul_of_pos_left _ (pow_pos (by norm_num) _), hreg⟩
    · exfalso
      push Not at hreg
      obtain ⟨t, M, h1, h2⟩ := hreg
      have hc : (A ∩ Icc t (t + M)).card ≤ M + 1 := by
        calc (A ∩ Icc t (t + M)).card ≤ (Icc t (t + M)).card := card_le_card inter_subset_right
          _ = M + 1 := by
              rw [Nat.card_Icc]
              omega
      simp only [pow_zero, mul_one, one_mul] at h1 h2
      omega
  | succ j ih =>
    intro N hN A hA hd
    by_cases hreg : ∀ t M : ℕ, N ≤ 2 * 2 ^ (j + 1) * M →
        2 ^ (j + 1) * (A ∩ Icc t (t + M)).card ≤ 2 * M
    · exact ⟨j + 1, N, 0, A, le_rfl, hN, hA, fun b hb => by simpa using hb, hd,
        Nat.le_mul_of_pos_left _ (pow_pos (by norm_num) _), hreg⟩
    · push Not at hreg
      obtain ⟨t, M, h1, h2⟩ := hreg
      have hM : 0 < M := by
        rcases Nat.eq_zero_or_pos M with h0 | h0
        · rw [h0] at h1
          simp at h1
          omega
        · exact h0
      obtain ⟨A', hA'⟩ : ∃ A' : Finset ℕ, A' = A ∩ Icc t (t + M) := ⟨_, rfl⟩
      rw [← hA'] at h2
      have hA'mem : ∀ a ∈ A', a ∈ A ∧ t ≤ a ∧ a ≤ t + M := by
        intro a ha
        rw [hA', mem_inter, mem_Icc] at ha
        exact ⟨ha.1, ha.2.1, ha.2.2⟩
      have hsub : A'.image (fun a => a - t) ⊆ range (M + 1) := by
        intro b hb
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
        have := hA'mem a ha
        exact mem_range.mpr (by omega)
      have hcard : (A'.image (fun a => a - t)).card = A'.card := by
        apply card_image_of_injOn
        intro a ha b hb hab
        have h3 := hA'mem a (mem_coe.mp ha)
        have h4 := hA'mem b (mem_coe.mp hb)
        simp only at hab
        omega
      have hdens : M + 1 ≤ 2 ^ j * (A'.image (fun a => a - t)).card := by
        rw [hcard]
        have h5 : 2 * M < 2 * (2 ^ j * A'.card) := by
          rw [pow_succ] at h2
          calc 2 * M < 2 ^ j * 2 * A'.card := h2
            _ = 2 * (2 ^ j * A'.card) := by ring
        exact Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left h5)
      obtain ⟨i, n, u, B, hi, hn, hBsub, hBu, hBd, hNn, hregB⟩ :=
        ih (M + 1) (Nat.succ_pos M) _ hsub hdens
      refine ⟨i, n, t + u, B, by omega, hn, hBsub, ?_, hBd, ?_, hregB⟩
      · intro b hb
        obtain ⟨a, ha, hab⟩ := mem_image.mp (hBu b hb)
        have h3 := hA'mem a ha
        have e : t + u + b = a := by omega
        rw [e]
        exact h3.1
      · have e1 : N ≤ 2 ^ (j + 2) * (M + 1) := by
          calc N ≤ 2 * 2 ^ (j + 1) * M := h1
            _ = 2 ^ (j + 2) * M := by ring
            _ ≤ 2 ^ (j + 2) * (M + 1) := Nat.mul_le_mul_left _ (Nat.le_succ M)
        have e2 : 2 ^ (j + 2) * (M + 1) ≤ 2 ^ (j + 2) * (2 ^ ((j + 1) ^ 2) * n) :=
          Nat.mul_le_mul_left _ hNn
        have e3 : 2 ^ (j + 2) * (2 ^ ((j + 1) ^ 2) * n) = 2 ^ ((j + 2) + (j + 1) ^ 2) * n := by
          rw [pow_add]
          ring
        have e4 : 2 ^ ((j + 2) + (j + 1) ^ 2) ≤ 2 ^ ((j + 1 + 1) ^ 2) :=
          Nat.pow_le_pow_right (by norm_num) (by nlinarith)
        calc N ≤ 2 ^ (j + 2) * (M + 1) := e1
          _ ≤ 2 ^ (j + 2) * (2 ^ ((j + 1) ^ 2) * n) := e2
          _ = 2 ^ ((j + 2) + (j + 1) ^ 2) * n := e3
          _ ≤ 2 ^ ((j + 1 + 1) ^ 2) * n := Nat.mul_le_mul_right _ e4

end OMARegular

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R1.H2 :=
  fun j N hN A hA hd => OMARegular.regular j N hN A hA hd
