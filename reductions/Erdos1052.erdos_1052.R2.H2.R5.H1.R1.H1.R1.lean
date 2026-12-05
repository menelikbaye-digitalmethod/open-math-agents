import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R1_H1_R1

/-- Bound the Mersenne prime factors contributed by the fixed core and the seed. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → ∃ B : ℕ, ∀ a : ℕ, Odd a →
    let b := 2 ^ a * c
    let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    (u.primeFactors.filter (fun p : ℕ => (1 + p).primeFactors.erase 2 = ∅)).card ≤ B

/-- Count successors that supply at least one Mersenne prime factor. -/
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
      (S.filter (fun r => ((1 + r).primeFactors.filter (fun p : ℕ => (1 + p).primeFactors.erase 2 = ∅)).Nonempty)).card ≤ A

/-- Bound the number of distinct Mersenne factors that a single successor supplies. -/
def H3 : Prop :=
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
      ∀ r ∈ S, ((1 + r).primeFactors.filter (fun p : ℕ => (1 + p).primeFactors.erase 2 = ∅)).card ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R1.H1 := by
  classical
  intro seed donors width c hc powerful
  obtain ⟨B, seedBound⟩ := seed c hc
  obtain ⟨D, donorBound⟩ := donors c hc powerful
  obtain ⟨W, widthBound⟩ := width c hc powerful
  refine ⟨B + D * W, ?_⟩
  intro a S b u ha size interval primes balance odd layers
  let pure := (fun p : ℕ => (1 + p).primeFactors.erase 2 = ∅)
  let F := fun r : ℕ => (1 + r).primeFactors.filter pure
  let R := S.filter (fun r => (F r).Nonempty)
  have hd : R.card ≤ D := donorBound a S ha size interval primes balance odd layers
  have hw : ∀ r ∈ R, (F r).card ≤ W := fun r hr =>
    widthBound a S ha size interval primes balance odd layers r (Finset.mem_filter.mp hr).1
  have hu : 0 < u := by dsimp only [u]; exact Finset.prod_pos (fun q _ => by omega)
  have cover : S.filter pure ⊆ u.primeFactors.filter pure ∪ R.biUnion F := by
    intro p hp
    obtain ⟨mem, good⟩ := Finset.mem_filter.mp hp
    have prime := (primes p mem).1
    have divides : p ∣ ∏ r ∈ S, r := (prime.prime.dvd_finsetProd_iff id).2 ⟨p, mem, dvd_rfl⟩
    have lhs := dvd_mul_of_dvd_right divides (2 * b)
    rw [← balance] at lhs
    rcases prime.dvd_mul.mp lhs with source | source
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨prime, source, hu.ne'⟩, good⟩)
    · obtain ⟨r, hr, fac⟩ := (prime.prime.dvd_finsetProd_iff _).1 source
      have member : p ∈ F r := Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨prime, fac, by omega⟩, good⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨r, Finset.mem_filter.mpr ⟨hr, ⟨p, member⟩⟩, member⟩)
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add (seedBound a odd) ((R.card_biUnion_le_card_mul F W hw).trans
      (Nat.mul_le_mul_right W hd))))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R1_H1_R1
