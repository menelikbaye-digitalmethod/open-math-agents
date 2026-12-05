import OMAStatements.S_oeis_a316460

-- Credit: @perturbedmuffin

/-!
The iterate images are nested, so an equal-depth representation at the
larger of two depths implies the desired mixed-depth representation.
For the positive eligible summands below k, finite character orthogonality
counts ordered representations with integer sum k: the only possible
positive multiple of k strictly below 2k is k.

The major frequencies t are within the discrete arcs |tq-ak| ≤ L with
1 ≤ q ≤ L, where L is the integer fourth root of k. The major-arc estimate
asks for a positive multiple of 1+|S|². The minor-arc estimate bounds only
the loss in the real part, so positive contributions need no control.
Both estimates are substantive analytic hypotheses.
-/

namespace OMA.R_oeis_a316460_R1

open OMA.S_oeis_a316460

lemma isPIP_of_le {m d v : ℕ} (h : m ≤ d) : IsPIP d v → IsPIP m v := by
  induction h with
  | refl => exact id
  | step h ih =>
    rintro ⟨x, _, hx⟩
    apply ih
    have hp : Nat.Prime (prime x) :=
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (x - 1)
    exact ⟨prime x, hp.pos, hx⟩

lemma mixed_of_diagonal
    (diagonal : ∀ d : ℕ, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → Even k →
      ∃ u v : ℕ, IsPIP d u ∧ IsPIP d v ∧ k = u + v) :
    type_of% @OMA.S_oeis_a316460.main := by
  intro m n
  obtain ⟨N, hN⟩ := diagonal (max m n)
  refine ⟨N, fun k hk he => ?_⟩
  obtain ⟨u, v, hu, hv, hsum⟩ := hN k hk he
  exact ⟨u, v, isPIP_of_le (le_max_left _ _) hu,
    isPIP_of_le (le_max_right _ _) hv, hsum⟩

open Finset

lemma fourier_pair_count {k : ℕ} [NeZero k] (A B : Finset ℕ)
    (ha : ∀ u ∈ A, 0 < u ∧ u < k) (hb : ∀ v ∈ B, 0 < v ∧ v < k) :
    ∑ t : ZMod k, (∑ u ∈ A, ZMod.stdAddChar ((u : ZMod k) * t)) *
        (∑ v ∈ B, ZMod.stdAddChar ((v : ZMod k) * t)) =
      (k : ℂ) * (((A ×ˢ B).filter (fun p => p.1 + p.2 = k)).card : ℂ) := by
  have orth (z : ZMod k) :
      ∑ t : ZMod k, ZMod.stdAddChar (z * t) = if z = 0 then (k : ℂ) else 0 := by
    split_ifs with h
    · simp [h, ZMod.card]
    · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar k h)
  have modtest (p : ℕ × ℕ) (hp : p ∈ A ×ˢ B) :
      (p.1 : ZMod k) + p.2 = 0 ↔ p.1 + p.2 = k := by
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp hp
    have hu' := ha _ hu
    have hv' := hb _ hv
    rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    constructor
    · rintro ⟨j, hj⟩
      have hjlt : j < 2 := by
        by_contra! h
        have := Nat.mul_le_mul_left k h
        omega
      have hjpos : j ≠ 0 := by
        rintro rfl
        simp only [Nat.mul_zero] at hj
        omega
      have hjone : j = 1 := by omega
      simpa [hjone] using hj
    · intro eq
      rw [eq]
  calc
    _ = ∑ t : ZMod k, ∑ p ∈ A ×ˢ B,
        ZMod.stdAddChar (((p.1 : ZMod k) + (p.2 : ZMod k)) * t) := by
      apply sum_congr rfl
      intro t _
      rw [Finset.sum_mul]
      simp only [sum_product, add_mul, AddChar.map_add_eq_mul, Finset.mul_sum]
    _ = ∑ p ∈ A ×ˢ B, if p.1 + p.2 = k then (k : ℂ) else 0 := by
      rw [Finset.sum_comm]
      exact sum_congr rfl (fun p hp => by simp only [orth, modtest p hp])
    _ = _ := by rw [← Finset.sum_filter]; simp [mul_comm]

open scoped Classical

def H1 : Prop :=
  ∀ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (k : ℕ) [NeZero k], N ≤ k → Even k →
    let S := (Finset.Ico 1 k).filter (IsPIP d)
    let L := Nat.sqrt (Nat.sqrt k)
    let M := Finset.univ.filter (fun t : ZMod k =>
      ∃ q ∈ Finset.Icc 1 L, ∃ a ≤ q, Nat.dist (t.val * q) (a * k) ≤ L)
    let E := fun t : ZMod k => (∑ u ∈ S, ZMod.stdAddChar ((u : ZMod k) * t)) ^ 2
    let scale := 1 + (S.card : ℝ) ^ 2
    c * scale ≤ (∑ t ∈ M, E t).re

def H2 : Prop :=
  ∀ d : ℕ, ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ (k : ℕ) [NeZero k], N ≤ k → Even k →
    let S := (Finset.Ico 1 k).filter (IsPIP d)
    let L := Nat.sqrt (Nat.sqrt k)
    let M := Finset.univ.filter (fun t : ZMod k =>
      ∃ q ∈ Finset.Icc 1 L, ∃ a ≤ q, Nat.dist (t.val * q) (a * k) ≤ L)
    let E := fun t : ZMod k => (∑ u ∈ S, ZMod.stdAddChar ((u : ZMod k) * t)) ^ 2
    let scale := 1 + (S.card : ℝ) ^ 2
    (-(c * scale)) ≤ (∑ t ∈ Finset.univ \ M, E t).re

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a316460.main := by
  intro major minor
  apply mixed_of_diagonal
  intro d
  obtain ⟨c, hc, N₁, hmajor⟩ := major d
  obtain ⟨N₂, hminor⟩ := minor d (c / 2) (by positivity)
  refine ⟨max 1 (max N₁ N₂), ?_⟩
  intro k hk heven
  obtain ⟨hpos, hboth⟩ := max_le_iff.mp hk
  obtain ⟨hk₁, hk₂⟩ := max_le_iff.mp hboth
  have : NeZero k := ⟨by omega⟩
  let S := (Finset.Ico 1 k).filter (IsPIP d)
  let L := Nat.sqrt (Nat.sqrt k)
  let M := Finset.univ.filter (fun t : ZMod k =>
    ∃ q ∈ Finset.Icc 1 L, ∃ a ≤ q, Nat.dist (t.val * q) (a * k) ≤ L)
  let E := fun t : ZMod k => (∑ u ∈ S, ZMod.stdAddChar ((u : ZMod k) * t)) ^ 2
  let scale := 1 + (S.card : ℝ) ^ 2
  have h₁ : c * scale ≤ (∑ t ∈ M, E t).re := hmajor k hk₁ heven
  have h₂ : -(c / 2 * scale) ≤ (∑ t ∈ Finset.univ \ M, E t).re := hminor k hk₂ heven
  have hfull : 0 < (∑ t, E t).re := by
    rw [← Finset.sum_sdiff M.subset_univ, Complex.add_re]
    have hscale : 0 < scale := by dsimp [scale]; positivity
    linarith [mul_pos hc hscale]
  have hS (u : ℕ) (hu : u ∈ S) : 0 < u ∧ u < k :=
    Finset.mem_Ico.mp (Finset.mem_filter.mp hu).1
  have hcount : ∑ t, E t =
      (k : ℂ) * (((S ×ˢ S).filter (fun p => p.1 + p.2 = k)).card : ℂ) := by
    simpa only [E, pow_two] using fourier_pair_count S S hS hS
  have hcard : 0 < ((S ×ˢ S).filter (fun p => p.1 + p.2 = k)).card := by
    by_contra! hz
    have hz' := Nat.eq_zero_of_le_zero hz
    simp [hcount, hz'] at hfull
  obtain ⟨⟨u, v⟩, hmem⟩ := Finset.card_pos.mp hcard
  obtain ⟨huv, hsum⟩ := Finset.mem_filter.mp hmem
  obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
  exact ⟨u, v, (Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2, hsum.symm⟩

end OMA.R_oeis_a316460_R1
