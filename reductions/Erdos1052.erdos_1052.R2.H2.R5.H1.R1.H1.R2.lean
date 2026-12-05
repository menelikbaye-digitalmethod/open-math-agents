import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R5.H1.R1.H1.R2 of step Erdos1052.erdos_1052.R2.H2.R5.H1.R1.H1
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R1_H1_R2

/-- A Mersenne prime dividing the core product either equals three or divides
the fixed odd-core contribution. Indeed, above three the order of two is odd. -/
def H1 : Prop :=
  ∀ a c p : ℕ, 0 < a → Odd c → p.Prime →
    (1 + p).primeFactors.erase 2 = ∅ →
    p ∣ (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) →
    p = 3 ∨ p ∣ (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q))

/-- Bound the distinct Mersenne prime divisors supplied by the shifted primes
after removing those already supplied by the core product. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ A : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      Odd a → (∀ D : Finset ℕ,
        (∀ d ∈ D, d ∣ a ∧ ∃ l j : ℕ, l.Prime ∧ l % 6 = 5 ∧ d = l ^ (j + 1)) →
        D.card ≤ c.primeFactors.card + c.factorization 3) →
      ((S.biUnion (fun r => (1 + r).primeFactors)).filter
        (fun p => (1 + p).primeFactors.erase 2 = ∅ ∧ ¬ p ∣ u)).card ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R1.H1 := by
  classical
  intro core shifts c hc powerful
  obtain ⟨A, cap⟩ := shifts c hc powerful
  let C := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  let P := insert 3 C.primeFactors
  refine ⟨P.card + A, ?_⟩
  intro a S b u ha size interval primes balance odd layers
  let T := (S.biUnion (fun r => (1 + r).primeFactors)).filter
    (fun p => (1 + p).primeFactors.erase 2 = ∅ ∧ ¬ p ∣ u)
  have bound : T.card ≤ A := cap a S ha size interval primes balance odd layers
  have cover : S.filter (fun p => (1 + p).primeFactors.erase 2 = ∅) ⊆ P ∪ T := by
    intro p hp
    obtain ⟨mem, mers⟩ := Finset.mem_filter.mp hp
    have prime := (primes p mem).1
    by_cases d : p ∣ u
    · apply Finset.mem_union_left
      rcases core a c p odd.pos hc prime mers d with eq | fixed
      · exact Finset.mem_insert.mpr (Or.inl eq)
      · have pos : 0 < C := Finset.prod_pos (fun q _ => by positivity)
        exact Finset.mem_insert.mpr (Or.inr (Nat.mem_primeFactors.mpr ⟨prime, fixed, pos.ne'⟩))
    · have dp : p ∣ ∏ r ∈ S, r := Finset.dvd_prod_of_mem _ mem
      have left : p ∣ u * (∏ r ∈ S, (1 + r)) := balance ▸ dvd_mul_of_dvd_right dp _
      have factors := (prime.dvd_mul.mp left).resolve_left d
      obtain ⟨r, hr, div⟩ := (prime.prime.dvd_finsetProd_iff (fun r => 1 + r)).mp factors
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨r, hr, Nat.mem_primeFactors.mpr ⟨prime, div, by omega⟩⟩, mers, d⟩)
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le ..).trans (Nat.add_le_add_left bound _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R1_H1_R2
