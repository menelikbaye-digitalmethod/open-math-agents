import OMAReductions.R_oeis_a262730_R1
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

-- Reduction oeis-a262730.R1.H1.R1 of step oeis-a262730.R1.H1
-- Credit: @John-A-McMahon

namespace OMA.R_oeis_a262730_R1_H1_R1

open scoped Classical

-- Lower bound for the major arcs in a discrete circle-method expansion.
def H1 : Prop :=
  ∀ B : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    let M := 4 * N ^ 12 + 1
    let A := Finset.Icc 1 (N ^ 4)
    let P := (Finset.Icc (B + 1) (N ^ 6)).filter Nat.Prime
    let F : ZMod M → ℂ := fun t =>
      (∑ x ∈ A, ∑ y ∈ A, ∑ p ∈ P,
        ZMod.stdAddChar (t *
          ((Nat.primeCounting (x ^ 3) : ZMod M) +
            (Nat.primeCounting (y ^ 3) : ZMod M) - (p : ZMod M) ^ 2))) / (M : ℂ)
    let major := Finset.univ.filter fun t : ZMod M =>
      ∃ q ∈ Finset.Icc 1 N, ∃ a ∈ Finset.Icc 0 q,
        |(t.val : ℝ) * (q : ℝ) - (a : ℝ) * (M : ℝ)| ≤ (N : ℝ)
    2 * (N : ℝ) ≤ (∑ t ∈ major, F t).re

-- A one-sided error bound on the complementary minor arcs.
def H2 : Prop :=
  ∀ B : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    let M := 4 * N ^ 12 + 1
    let A := Finset.Icc 1 (N ^ 4)
    let P := (Finset.Icc (B + 1) (N ^ 6)).filter Nat.Prime
    let F : ZMod M → ℂ := fun t =>
      (∑ x ∈ A, ∑ y ∈ A, ∑ p ∈ P,
        ZMod.stdAddChar (t *
          ((Nat.primeCounting (x ^ 3) : ZMod M) +
            (Nat.primeCounting (y ^ 3) : ZMod M) - (p : ZMod M) ^ 2))) / (M : ℂ)
    let major := Finset.univ.filter fun t : ZMod M =>
      ∃ q ∈ Finset.Icc 1 N, ∃ a ∈ Finset.Icc 0 q,
        |(t.val : ℝ) * (q : ℝ) - (a : ℝ) * (M : ℝ)| ≤ (N : ℝ);
    -(N : ℝ) ≤ (∑ t ∈ Finset.univ \ major, F t).re

-- Finite Fourier orthogonality, including the bounds that prevent modular wrap.
def H3 : Prop :=
  ∀ (m : ℕ) [NeZero m] (a b c : ℕ),
    a + b < m → c < m → a + b ≠ c →
      (∑ t : ZMod m,
        ZMod.stdAddChar (t * ((a : ZMod m) + (b : ZMod m) - (c : ZMod m)))) = 0

lemma primeCounting_le_succ (n : ℕ) : Nat.primeCounting n ≤ n + 1 := by
  exact Nat.count_le Nat.Prime

theorem main : H1 → H2 → H3 → OMA.R_oeis_a262730_R1.H1 := by
  classical
  intro hmajor hminor horth
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨N₁, hN₁⟩ := hmajor B
  obtain ⟨N₂, hN₂⟩ := hminor B
  let N := max 1 (max N₁ N₂)
  have hN : 1 ≤ N := le_max_left _ _
  have h₁ : N₁ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : N₂ ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  let M := 4 * N ^ 12 + 1
  let A := Finset.Icc 1 (N ^ 4)
  let P := (Finset.Icc (B + 1) (N ^ 6)).filter Nat.Prime
  let F : ZMod M → ℂ := fun t =>
    (∑ x ∈ A, ∑ y ∈ A, ∑ p ∈ P,
      ZMod.stdAddChar (t *
        ((Nat.primeCounting (x ^ 3) : ZMod M) +
          (Nat.primeCounting (y ^ 3) : ZMod M) - (p : ZMod M) ^ 2))) / (M : ℂ)
  let major := Finset.univ.filter fun t : ZMod M =>
    ∃ q ∈ Finset.Icc 1 N, ∃ a ∈ Finset.Icc 0 q,
      |(t.val : ℝ) * (q : ℝ) - (a : ℝ) * (M : ℝ)| ≤ (N : ℝ)
  have hmaj : 2 * (N : ℝ) ≤ (∑ t ∈ major, F t).re := hN₁ N h₁
  have hmin : -(N : ℝ) ≤ (∑ t ∈ Finset.univ \ major, F t).re := hN₂ N h₂
  have hsplit :
      (∑ t ∈ Finset.univ \ major, F t) + (∑ t ∈ major, F t) = ∑ t, F t :=
    Finset.sum_sdiff (Finset.subset_univ major)
  have hpos : 0 < (∑ t, F t).re := by
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    rw [← hsplit, Complex.add_re]
    linarith
  have hex : ∃ x ∈ A, ∃ y ∈ A, ∃ p ∈ P,
      p ^ 2 = Nat.primeCounting (x ^ 3) + Nat.primeCounting (y ^ 3) := by
    by_contra hnone
    have hz (x : ℕ) (hx : x ∈ A) (y : ℕ) (hy : y ∈ A)
        (p : ℕ) (hp : p ∈ P) :
        (∑ t : ZMod M, ZMod.stdAddChar (t *
          ((Nat.primeCounting (x ^ 3) : ZMod M) +
            (Nat.primeCounting (y ^ 3) : ZMod M) - (p : ZMod M) ^ 2))) = 0 := by
      have hx' : x ≤ N ^ 4 := (Finset.mem_Icc.mp hx).2
      have hy' : y ≤ N ^ 4 := (Finset.mem_Icc.mp hy).2
      have hp' : p ≤ N ^ 6 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      have hxpow : x ^ 3 ≤ N ^ 12 := by
        simpa only [← pow_mul] using Nat.pow_le_pow_left hx' 3
      have hypow : y ^ 3 ≤ N ^ 12 := by
        simpa only [← pow_mul] using Nat.pow_le_pow_left hy' 3
      have hppow : p ^ 2 ≤ N ^ 12 := by
        simpa only [← pow_mul] using Nat.pow_le_pow_left hp' 2
      have hbase : 1 ≤ N ^ 12 := one_le_pow₀ hN
      have hxpi := (primeCounting_le_succ (x ^ 3)).trans (Nat.add_le_add_right hxpow 1)
      have hypi := (primeCounting_le_succ (y ^ 3)).trans (Nat.add_le_add_right hypow 1)
      have hsum : Nat.primeCounting (x ^ 3) + Nat.primeCounting (y ^ 3) < M := by
        dsimp [M]
        omega
      have hpbound : p ^ 2 < M := by dsimp [M]; omega
      have hne : Nat.primeCounting (x ^ 3) + Nat.primeCounting (y ^ 3) ≠ p ^ 2 := by
        intro heq
        exact hnone ⟨x, hx, y, hy, p, hp, heq.symm⟩
      simpa only [Nat.cast_pow] using horth M (Nat.primeCounting (x ^ 3))
        (Nat.primeCounting (y ^ 3)) (p ^ 2) hsum hpbound hne
    have hzero : (∑ t, F t) = 0 := by
      simp only [F, ← Finset.sum_div]
      suffices (∑ t : ZMod M, ∑ x ∈ A, ∑ y ∈ A, ∑ p ∈ P,
          ZMod.stdAddChar (t *
            ((Nat.primeCounting (x ^ 3) : ZMod M) +
              (Nat.primeCounting (y ^ 3) : ZMod M) - (p : ZMod M) ^ 2))) = 0 by
        rw [this, zero_div]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro y hy
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro p hp
      exact hz x hx y hy p hp
    rw [hzero, Complex.zero_re] at hpos
    exact (lt_irrefl 0) hpos
  obtain ⟨x, hx, y, hy, p, hp, heq⟩ := hex
  refine ⟨p, ?_, ?_⟩
  · exact ⟨(Finset.mem_filter.mp hp).2, x, y,
      (Finset.mem_Icc.mp hx).1, (Finset.mem_Icc.mp hy).1, heq⟩
  · have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    omega

end OMA.R_oeis_a262730_R1_H1_R1

