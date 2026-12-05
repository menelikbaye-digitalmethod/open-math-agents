import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2

/-!
# Large prime divisors of the binary depth

The number of different prime factors of `2^s-1` bounds the total number of
prime factors of `s`, with multiplicity. The prime-power layers for different
primes have disjoint supports. This converts the squarefree-divisor budget
in the parent into a bound on the smooth depths. Thus a putative unbounded
family must have arbitrarily large primes dividing the binary depth itself.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1
open Finset
private theorem cardinal_bound {n c : ℕ} (h : 5^(2^n-1)≤c) : n≤c := by
  have a : n < 2^n := Nat.lt_two_pow_self
  have b : 2^n-1 < 2^(2^n-1) := Nat.lt_two_pow_self
  have e := Nat.pow_le_pow_left (by decide : 2≤5) (2^n-1)
  omega

private theorem rough_prime {s c B : ℕ} (hs : 0<s)
    (powers : (∑ p ∈ s.primeFactors,s.factorization p) ≤ c)
    (large : (B+1)^c<s) : ∃ p ∈ s.primeFactors, B<p := by
  classical
  by_contra! smooth
  have term (p : ℕ) (hp : p ∈ s.primeFactors) : p^(s.factorization p) ≤ (B+1)^(s.factorization p) :=
    Nat.pow_le_pow_left (by have := smooth p hp; omega) _
  have prod := prod_le_prod' term
  change (∏ p ∈ s.primeFactors,p^(s.factorization p)) ≤ (∏ p ∈ s.primeFactors,(B+1)^(s.factorization p)) at prod
  rw [←Nat.prod_primeFactors_pow_factorization hs.ne',prod_pow_eq_pow_sum] at prod
  have bound := Nat.pow_le_pow_right (by omega : 0<B+1) powers
  omega

def H1 : Prop := ∀ s : ℕ, 0 < s →
    (∑ p ∈ s.primeFactors,s.factorization p) ≤ (2^s-1).primeFactors.card

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ¬3 ∣ c → (∃ q ∈ c.primeFactors, q % 6 = 5) →
    ∃ K T B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let F := 2 ^ (2 ^ padicValNat 2 a) + 1
      5 ≤ a → 4 ≤ S.card → K < S.card → T < padicValNat 2 a →
      S ⊆ Finset.Icc 3 u → (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q) →
      F.Prime → c < F →
      (∀ q k : ℕ, q.Prime → q ≠ 2 → 2 ≤ k → q ^ k ∣ F + 1 → q ^ k ∣ c) →
      Odd (padicValNat 2 a) →
      (∀ ℓ : ℕ, ℓ.Prime → ℓ % 6 = 5 → ℓ ∣ 2 ^ padicValNat 2 a - 1 →
        ∃ q ∈ c.primeFactors, q % 3 = 2 ∧ orderOf (-2 : ZMod q) = ℓ) →
      (∀ r : ℕ, r.Prime → c = r^2 → (2 ^ padicValNat 2 a - 1).Prime) →
      5 ^ (2 ^ ((2 : ℕ) ^ padicValNat 2 a - 1).primeFactors.card - 1) ≤ c →
      (∃ p ∈ (padicValNat 2 a).primeFactors, B < p) →
      a = 2 ^ padicValNat 2 a

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2.H2 := by
  intro layers rough c oddC powerful nc residue
  obtain ⟨K,T,B,done⟩ := rough c oddC powerful nc residue
  refine ⟨K,max T ((B+1)^c),?_⟩
  intro a S b u F ha hsCard many high range primes balance primeF bigF repeated oddS order square budget
  have old := done a S ha hsCard many (lt_of_le_of_lt (le_max_left _ _) high) range primes balance primeF bigF repeated oddS order square budget
  apply old
  have positive : 0 < padicValNat 2 a := by omega
  exact rough_prime positive ((layers _ positive).trans (cardinal_bound budget))
    (lt_of_le_of_lt (le_max_right _ _) high)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1
