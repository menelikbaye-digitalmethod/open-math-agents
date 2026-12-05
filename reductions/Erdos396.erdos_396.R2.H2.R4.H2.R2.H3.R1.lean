import OMAReductions.R_Erdos396_erdos_396_R2_H2_R4_H2_R2

/-! Count smooth tuples and discard indices by summing missed carries over primes. -/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R2_H3_R1

open Finset
open scoped BigOperators Classical

/-- Simultaneous smooth values of the k+1 linear forms have positive
upper density, uniformly in the fixed progression modulus. -/
def H1 : Prop :=
  ∀ k C : ℕ, 2 ≤ C → ∃ A : ℕ, 0 < A ∧ ∀ M : ℕ, k + 1 < M →
    ∀ N : ℕ, ∃ T ≥ N,
    let U := (range T).filter fun t =>
      ∀ a ∈ range (k+1), ∀ p ∈ (M*(t+1)-1-a).primeFactors, p^C ≤ T
    T ≤ A * U.card

/-- On sufficiently smooth tuples, bound the first moment of the number
of exceptional primes. The sum counts each offending prime separately. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ C : ℕ, 2 ≤ C ∧ ∀ M D : ℕ, k+1 < M → 2 ≤ D →
    ∃ N : ℕ, ∀ T ≥ N,
      let U := (range T).filter fun t =>
        ∀ a ∈ range (k+1), ∀ p ∈ (M*(t+1)-1-a).primeFactors, p^C ≤ T
      let P := (range (T+1)).filter fun p => p.Prime ∧ T < p^D ∧ p^C ≤ T
      2 * (∑ p ∈ P, (U.filter fun t =>
        let n := M*(t+1)-1
        n % p ≤ k ∧ ∀ j ∈ Icc 2 (2*D), 2*(n % p^j) < p^j).card) ≤ U.card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R2.H3 := by
  intro hs he k
  classical
  obtain ⟨C, hC, hc⟩ := he k
  obtain ⟨A, hA, ha⟩ := hs k C hC
  refine ⟨2*A, by positivity, ?_⟩
  intro M hM D N hD
  obtain ⟨N₀, hb⟩ := hc M D hM hD
  obtain ⟨T, ht, hsize⟩ := ha M hM (max N N₀)
  let U := (range T).filter fun t =>
    ∀ a ∈ range (k+1), ∀ p ∈ (M*(t+1)-1-a).primeFactors, p^C ≤ T
  let P := (range (T+1)).filter fun p => p.Prime ∧ T < p^D ∧ p^C ≤ T
  let F := fun p : ℕ => U.filter fun t =>
    let n := M*(t+1)-1
    n % p ≤ k ∧ ∀ j ∈ Icc 2 (2*D), 2*(n % p^j) < p^j
  let E := P.biUnion F
  have hecard : E.card ≤ ∑ p ∈ P, (F p).card := card_biUnion_le
  have hsum : 2*(∑ p ∈ P, (F p).card) ≤ U.card :=
    hb T ((le_max_right _ _).trans ht)
  change T ≤ A * U.card at hsize
  refine ⟨T, (le_max_left _ _).trans ht, U \ E, ?_, ?_, ?_⟩
  · intro t htS
    have hu := (mem_sdiff.mp htS).1
    simp only [U, mem_filter] at hu
    exact hu.1
  · have hdel := card_sdiff_add_card U E
    have hu := card_le_card (subset_union_left (s₁ := U) (s₂ := E))
    have hkeep : U.card ≤ 2*(U \ E).card := by omega
    exact hsize.trans (by simpa [Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul_left A hkeep)
  · intro t htS p hp hlarge n hrem
    obtain ⟨htu, havoid⟩ := mem_sdiff.mp htS
    have hn : k < n := by
      dsimp [n]
      have hm := Nat.mul_le_mul_left M (show 1 ≤ t+1 by omega)
      simp only [Nat.mul_one] at hm
      omega
    have hd : p ∣ n - n%p := by
      have h := Nat.div_add_mod n p
      exact ⟨n/p, by omega⟩
    have hf := Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩
    have htu2 := htu
    simp only [U, mem_filter] at htu2
    have hpow := htu2.2 (n%p) (mem_range.mpr (by omega)) p hf
    have hpT := (Nat.le_self_pow (by omega : C ≠ 0) p).trans hpow
    have hpP : p ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega), hp, hlarge, hpow⟩
    by_contra! hall
    apply havoid
    apply mem_biUnion.mpr
    refine ⟨p, hpP, ?_⟩
    simp only [F, mem_filter]
    exact ⟨htu, hrem, hall⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R2_H3_R1
