import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2

/-!
Decouple `Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H2.R2.H1` by separating large primes `N < 4 * p`:
1. Any `n ∈ range N` with `18 ≤ n` and `p ∣ n - i` (`i < 18`, `N < 4 * p`) satisfies
   `n = p * q + i` with `q ∈ {1, 2, 3}` and `p < N`, so there are at most
   `54 * ((range N).filter Nat.Prime).card` such `n`.
2. This reduces the target to:
   - `H1`: positive density (`2 * N < c * |S|`) of 18-consecutive `√(2n)`-smooth runs for medium
     primes `34 < p` with `4 * p ≤ N`.
   - `H2`: the prime-counting bound `54 * c * π(N) ≤ N` for all sufficiently large `N` (`π(N) = o(N)`).
-/

-- Credit: @scott-cmd11

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1

open Finset
open scoped Classical

private lemma bad_large_prime_card_le (N : ℕ) :
    ((range N).filter (fun n => 18 ≤ n ∧
      ∃ i < 18, ∃ p : ℕ, p.Prime ∧ N < 4 * p ∧ p ∣ n - i)).card ≤
    54 * ((range N).filter Nat.Prime).card := by
  let Bad := (range N).filter (fun n => 18 ≤ n ∧
    ∃ i < 18, ∃ p : ℕ, p.Prime ∧ N < 4 * p ∧ p ∣ n - i)
  let Pr := (range N).filter Nat.Prime
  have hsub : Bad ⊆ Pr.biUnion (fun p => (Icc 1 3).biUnion
      (fun q => (range 18).image (fun i => p * q + i))) := by
    intro n hn
    simp only [Bad, mem_filter, mem_range] at hn
    rcases hn with ⟨hnN, hn18, i, hi18, p, hp, h4p, hpdvd⟩
    obtain ⟨q, hq⟩ := hpdvd
    have hpos : 0 < n - i := by omega
    have hq1 : 1 ≤ q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      rw [hq0, mul_zero] at hq
      omega
    have hq3 : q ≤ 3 := by
      have hlt : p * q < 4 * p := by omega
      have : p * q < p * 4 := by rwa [Nat.mul_comm 4 p] at hlt
      have := (Nat.mul_lt_mul_left hp.pos).mp this
      omega
    have hpN : p < N := by
      have : p ≤ p * q := Nat.le_mul_of_pos_right p (by omega)
      omega
    rw [mem_biUnion]
    refine ⟨p, mem_filter.mpr ⟨mem_range.mpr hpN, hp⟩, ?_⟩
    rw [mem_biUnion]
    refine ⟨q, mem_Icc.mpr ⟨hq1, hq3⟩, ?_⟩
    rw [mem_image]
    refine ⟨i, mem_range.mpr hi18, ?_⟩
    omega
  calc Bad.card
      ≤ (Pr.biUnion (fun p => (Icc 1 3).biUnion
          (fun q => (range 18).image (fun i => p * q + i)))).card := card_le_card hsub
    _ ≤ ∑ p ∈ Pr, ((Icc 1 3).biUnion (fun q => (range 18).image (fun i => p * q + i))).card :=
        card_biUnion_le
    _ ≤ ∑ _p ∈ Pr, 54 := by
        apply sum_le_sum
        intro p _
        calc ((Icc 1 3).biUnion (fun q => (range 18).image (fun i => p * q + i))).card
            ≤ ∑ q ∈ Icc 1 3, ((range 18).image (fun i => p * q + i)).card := card_biUnion_le
          _ ≤ ∑ _q ∈ Icc 1 3, 18 := by
              apply sum_le_sum
              intro q _
              exact le_trans card_image_le (by simp)
          _ = 54 := by decide
    _ = 54 * Pr.card := by simp [Nat.mul_comm]

def H1 : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ ∀ L : ℕ, ∃ N ≥ L,
    2 * N < c * ((range N).filter (fun n => 18 ≤ n ∧
      ∀ i < 18, ∀ p : ℕ, p.Prime → 34 < p → 4 * p ≤ N → p ∣ n - i → p ^ 2 ≤ 2 * n)).card

def H2 : Prop :=
  ∀ c : ℕ, 1 ≤ c → ∃ L₀ : ℕ, ∀ N ≥ L₀,
    54 * c * ((range N).filter Nat.Prime).card ≤ N

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2.H1 := by
  intro h1 h2
  obtain ⟨c, hc1, hc⟩ := h1
  obtain ⟨L₀, hL₀⟩ := h2 c hc1
  refine ⟨c, hc1, ?_⟩
  intro L
  obtain ⟨N, hNge, hNgood⟩ := hc (max L L₀)
  refine ⟨N, le_trans (le_max_left L L₀) hNge, ?_⟩
  let S := (range N).filter (fun n => 18 ≤ n ∧
    ∀ i < 18, ∀ p : ℕ, p.Prime → 34 < p → 4 * p ≤ N → p ∣ n - i → p ^ 2 ≤ 2 * n)
  let B := (range N).filter (fun n => 18 ≤ n ∧
    ∃ i < 18, ∃ p : ℕ, p.Prime ∧ N < 4 * p ∧ p ∣ n - i)
  let T := (range N).filter (fun n => 18 ≤ n ∧
    ∀ i < 18, ∀ p : ℕ, p.Prime → 34 < p → p ∣ n - i → p ^ 2 ≤ 2 * n)
  have hsub : S \ B ⊆ T := by
    intro n hn
    rw [mem_sdiff] at hn
    rcases hn with ⟨hnS, hnB⟩
    simp only [S, mem_filter] at hnS
    rcases hnS with ⟨hnR, hn18, hmed⟩
    simp only [T, mem_filter]
    refine ⟨hnR, hn18, ?_⟩
    intro i hi p hp hp34 hpdvd
    have h4p : 4 * p ≤ N := by
      by_contra hgt
      apply hnB
      simp only [B, mem_filter]
      exact ⟨hnR, hn18, i, hi, p, hp, by omega, hpdvd⟩
    exact hmed i hi p hp hp34 h4p hpdvd
  have hcard1 : S.card ≤ (S \ B).card + B.card := by
    have hu : S ⊆ (S \ B) ∪ B := by
      intro x hx
      by_cases hxb : x ∈ B
      · exact mem_union_right _ hxb
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hxb⟩)
    exact le_trans (card_le_card hu) (card_union_le _ _)
  have hcard2 : (S \ B).card ≤ T.card := card_le_card hsub
  have hB : c * B.card ≤ N := by
    have h1 := bad_large_prime_card_le N
    have h2 := hL₀ N (le_trans (le_max_right L L₀) hNge)
    calc c * B.card ≤ c * (54 * ((range N).filter Nat.Prime).card) := Nat.mul_le_mul_left c h1
      _ = 54 * c * ((range N).filter Nat.Prime).card := by ring
      _ ≤ N := h2
  have hS : 2 * N < c * S.card := hNgood
  have hmul : c * S.card ≤ c * T.card + c * B.card := by
    calc c * S.card ≤ c * (T.card + B.card) := Nat.mul_le_mul_left c (by omega)
      _ = c * T.card + c * B.card := Nat.mul_add c T.card B.card
  change N < c * T.card
  omega

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1
