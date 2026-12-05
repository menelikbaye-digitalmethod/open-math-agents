import OMAReductions.R_OeisA236566_conjecture_1_R1
import Mathlib

-- Credit: @kasugan0-haruka
/-!
For each n, expand the count of restricted Goldbach representations by character
orthogonality on the cyclic group of order 4n+1. The size of this group prevents
wraparound for sums of the two summands. The hypotheses concern disjoint sets of
frequencies. Neither hypothesis presupposes a representation.
-/

namespace OMA.R_OeisA236566_conjecture_1_R1_H2_R1

open Finset

open scoped Classical

/-- Major-arc lower bound on the grid within Q/(bM) of a fraction a/b of denominator b ≤ Q. -/
def H1 : Prop := ∀ n : ℕ, 200000000 < n →
  let P := (range (2 * n)).filter (fun p => p.Prime ∧ (Nat.nth Nat.Prime (p + 1) + 2).Prime)
  let S := (range (2 * n)).filter Nat.Prime
  let F (k : ZMod (4 * n + 1)) : ℂ :=
    (∑ p ∈ P, ZMod.stdAddChar (k * (p : ZMod (4 * n + 1)))) *
    (∑ q ∈ S, ZMod.stdAddChar (k * (q : ZMod (4 * n + 1)))) *
    ZMod.stdAddChar (k * -(↑(2 * n) : ZMod (4 * n + 1)))
  let Q := (Nat.log 2 (2 * n + 1)) ^ 2
  let major := (univ : Finset (ZMod (4 * n + 1))).filter fun k =>
    ∃ b ∈ Icc 1 Q, ∃ a ∈ range (b + 1),
      k.val * b ≤ a * (4 * n + 1) + Q ∧ a * (4 * n + 1) ≤ k.val * b + Q
  let scale : ℝ := ((4 * n + 1 : ℕ) : ℝ) * n / (8 * Real.log (2 * (n : ℝ) + 1) ^ 3)
  scale ≤ (∑ k ∈ major, F k).re

/-- Lower error bound on the complementary frequencies, in the same unnormalised scale. -/
def H2 : Prop := ∀ n : ℕ, 200000000 < n →
  let P := (range (2 * n)).filter (fun p => p.Prime ∧ (Nat.nth Nat.Prime (p + 1) + 2).Prime)
  let S := (range (2 * n)).filter Nat.Prime
  let F (k : ZMod (4 * n + 1)) : ℂ :=
    (∑ p ∈ P, ZMod.stdAddChar (k * (p : ZMod (4 * n + 1)))) *
    (∑ q ∈ S, ZMod.stdAddChar (k * (q : ZMod (4 * n + 1)))) *
    ZMod.stdAddChar (k * -(↑(2 * n) : ZMod (4 * n + 1)))
  let Q := (Nat.log 2 (2 * n + 1)) ^ 2
  let major := (univ : Finset (ZMod (4 * n + 1))).filter fun k =>
    ∃ b ∈ Icc 1 Q, ∃ a ∈ range (b + 1),
      k.val * b ≤ a * (4 * n + 1) + Q ∧ a * (4 * n + 1) ≤ k.val * b + Q
  let scale : ℝ := ((4 * n + 1 : ℕ) : ℝ) * n / (8 * Real.log (2 * (n : ℝ) + 1) ^ 3)
  (∑ k ∈ majorᶜ, F k).re > -scale

lemma detect (n p q : ℕ) (hp : p < 2 * n) (hq : q < 2 * n) :
    (∑ k : ZMod (4 * n + 1), ZMod.stdAddChar
      (k * ((p : ZMod (4 * n + 1)) + (q : ZMod (4 * n + 1)) - ((2 * n : ℕ) : ZMod (4 * n + 1))))) =
      if p + q = 2 * n then ((4 * n + 1 : ℕ) : ℂ) else 0 := by
  have hcast : ((p : ZMod (4 * n + 1)) + (q : ZMod (4 * n + 1)) - ((2 * n : ℕ) : ZMod (4 * n + 1))) = 0 ↔ p + q = 2 * n := by
    rw [sub_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt (show p + q < 4 * n + 1 by omega),
      Nat.mod_eq_of_lt (show 2 * n < 4 * n + 1 by omega)]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _), ZMod.card]
  by_cases h : p + q = 2 * n
  · rw [if_pos (hcast.mpr h), if_pos h]
  · rw [if_neg (mt hcast.mp h), if_neg h, Nat.cast_zero]

/-- The Fourier sum is the group order times the restricted Goldbach count. -/
theorem fourier_count (n : ℕ) :
    let P := (range (2 * n)).filter (fun p => p.Prime ∧ (Nat.nth Nat.Prime (p + 1) + 2).Prime)
    let S := (range (2 * n)).filter Nat.Prime
    let F (k : ZMod (4 * n + 1)) : ℂ :=
      (∑ p ∈ P, ZMod.stdAddChar (k * (p : ZMod (4 * n + 1)))) *
      (∑ q ∈ S, ZMod.stdAddChar (k * (q : ZMod (4 * n + 1)))) *
      ZMod.stdAddChar (k * -(↑(2 * n) : ZMod (4 * n + 1)))
    (∑ k, F k) = ((4 * n + 1 : ℕ) : ℂ) * (OeisA236566.a n : ℂ) := by
  classical
  let P := (range (2 * n)).filter (fun p => p.Prime ∧ (Nat.nth Nat.Prime (p + 1) + 2).Prime)
  let S := (range (2 * n)).filter Nat.Prime
  let F (k : ZMod (4 * n + 1)) : ℂ :=
    (∑ p ∈ P, ZMod.stdAddChar (k * (p : ZMod (4 * n + 1)))) *
    (∑ q ∈ S, ZMod.stdAddChar (k * (q : ZMod (4 * n + 1)))) *
    ZMod.stdAddChar (k * -(↑(2 * n) : ZMod (4 * n + 1)))
  change (∑ k, F k) = ((4 * n + 1 : ℕ) : ℂ) * (OeisA236566.a n : ℂ)
  calc
    _ = ∑ p ∈ P, ∑ q ∈ S,
          ∑ k : ZMod (4 * n + 1), ZMod.stdAddChar
            (k * ((p : ZMod (4 * n + 1)) + (q : ZMod (4 * n + 1)) - ((2 * n : ℕ) : ZMod (4 * n + 1)))) := by
      simp only [F, Finset.sum_mul]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q hq
      apply Finset.sum_congr rfl
      intro k hk
      simp only [sub_eq_add_neg, mul_add, AddChar.map_add_eq_mul]
    _ = ∑ p ∈ P, ∑ q ∈ S,
          if p + q = 2 * n then ((4 * n + 1 : ℕ) : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro q hq
      exact detect n p q (mem_range.mp (mem_filter.mp hp).1) (mem_range.mp (mem_filter.mp hq).1)
    _ = ∑ p ∈ range (2 * n),
          if p.Prime ∧ (2 * n - p).Prime ∧ (Nat.nth Nat.Prime (p + 1) + 2).Prime
          then ((4 * n + 1 : ℕ) : ℂ) else 0 := by
      simp only [P, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p hp
      have hlt := mem_range.mp hp
      by_cases hs : p.Prime ∧ (Nat.nth Nat.Prime (p + 1) + 2).Prime
      · have hpos := hs.1.pos
        have hsub : 2 * n - p < 2 * n := by omega
        have heq (q : ℕ) : p + q = 2 * n ↔ q = 2 * n - p := by omega
        simp [hs, heq, S, hsub]
      · have hbad : ¬(p.Prime ∧ (2 * n - p).Prime ∧ (Nat.nth Nat.Prime (p + 1) + 2).Prime) :=
          fun h => hs ⟨h.1, h.2.2⟩
        simp [hs, hbad]
    _ = _ := by
      rw [OeisA236566.a, Nat.cast_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      split_ifs <;> simp

theorem main : H1 → H2 → OMA.R_OeisA236566_conjecture_1_R1.H2 := by
  classical
  intro hMajor hMinor n hn
  let P := (range (2 * n)).filter (fun p => p.Prime ∧ (Nat.nth Nat.Prime (p + 1) + 2).Prime)
  let S := (range (2 * n)).filter Nat.Prime
  let F (k : ZMod (4 * n + 1)) : ℂ :=
    (∑ p ∈ P, ZMod.stdAddChar (k * (p : ZMod (4 * n + 1)))) *
    (∑ q ∈ S, ZMod.stdAddChar (k * (q : ZMod (4 * n + 1)))) *
    ZMod.stdAddChar (k * -(↑(2 * n) : ZMod (4 * n + 1)))
  let Q := (Nat.log 2 (2 * n + 1)) ^ 2
  let major := (univ : Finset (ZMod (4 * n + 1))).filter fun k =>
    ∃ b ∈ Icc 1 Q, ∃ a ∈ range (b + 1),
      k.val * b ≤ a * (4 * n + 1) + Q ∧ a * (4 * n + 1) ≤ k.val * b + Q
  let scale : ℝ := ((4 * n + 1 : ℕ) : ℝ) * n / (8 * Real.log (2 * (n : ℝ) + 1) ^ 3)
  have hA : scale ≤ (∑ k ∈ major, F k).re := hMajor n hn
  have hB : -scale < (∑ k ∈ majorᶜ, F k).re := hMinor n hn
  have hsum := Finset.sum_add_sum_compl major F
  have hc : (∑ k, F k) = ((4 * n + 1 : ℕ) : ℂ) * (OeisA236566.a n : ℂ) := fourier_count n
  rw [hc] at hsum
  have h := congrArg Complex.re hsum
  by_contra! hz
  have hz' : OeisA236566.a n = 0 := Nat.eq_zero_of_le_zero hz
  simp only [hz', Nat.cast_zero, mul_zero, Complex.zero_re, Complex.add_re] at h
  linarith

end OMA.R_OeisA236566_conjecture_1_R1_H2_R1
