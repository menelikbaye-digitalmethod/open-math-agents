import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R3_H2_R2

/-!
With `b = 2^a * c` and `N = b * ∏ S`, the balance identity says that `N` is a unitary perfect number
with exactly `1 + ω(c) + |S|` distinct prime factors. The bound on `a` is split into:
1. `H1`: for a fixed odd powerful part `c`, the number of simple odd primes `|S|` is bounded
   uniformly in `a` (the open core).
2. `H2`: for a fixed `c` and a fixed number `k = |S|` of simple primes, the exponent `a` is bounded.
   This is the classical finiteness of unitary perfect numbers with a given number of prime factors
   (Subbarao–Warren; Goto's explicit bound `N < 2^(2^ω(N))` gives `a < 2^(1 + ω(c) + k)`).
`main` chooses a per-size bound `F k` from `H2` and takes the finite sum of `F k` over `k ≤ K`,
where `K` is the size bound from `H1`.
-/
-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R3.H2.R2.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R3.H2.R2.H2
-- Credit: @muhuuh

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R3_H2_R2_H2_R1

/-- For a fixed odd powerful part `c`, the number of simple primes is bounded uniformly in `a`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      S.card ≤ K

/-- For a fixed odd powerful part `c` and a fixed number `k` of simple primes, `a` is bounded. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ k : ℕ, ∃ A : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S.card = k → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R3_H2_R2.H2 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R3_H2_R2.H2
  intro c hc hpow
  obtain ⟨K, hK⟩ := h1 c hc hpow
  choose F hF using h2 c hc hpow
  refine ⟨∑ k ∈ Finset.range (K + 1), F k, ?_⟩
  intro a S
  have hK' := hK a S
  have hF' := hF S.card a S
  dsimp only at hK' hF' ⊢
  intro ha hS4 hsub hp hbal
  have hcard : S.card ≤ K := hK' ha hS4 hsub hp hbal
  have haF : a ≤ F S.card := hF' ha hS4 rfl hsub hp hbal
  have hmem : S.card ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
  exact le_trans haF
    (Finset.single_le_sum (f := F) (fun _ _ => Nat.zero_le _) hmem)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R3_H2_R2_H2_R1
