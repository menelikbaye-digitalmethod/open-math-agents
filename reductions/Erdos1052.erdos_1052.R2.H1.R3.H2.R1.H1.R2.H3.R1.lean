import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R2

/-!
The gcd in the target is squarefree. Its primes are precisely the simple
primes that divide the shifted value of some omitted repeated component.
A bound on their count reduces the remaining estimate to the largest
such prime. If there are none, the gcd is one.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R2_H3_R1

open Finset
open scoped BigOperators Classical

/-- Bound the number of simple primes supplied by the omitted components. -/
def H1 : Prop :=
  ∀ c : ℕ, ∃ B K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ P.card → ∀ U ⊆ R, (∏ q ∈ U, q ^ n.factorization q) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty → K < (P ∪ U).card →
      (∀ q ∈ R \ U, K < q ^ n.factorization q) →
      (P.filter (fun p => ∃ q ∈ R \ U, p ∣ 1 + q ^ n.factorization q)).card ≤ B

/-- Given a bound on the number of supplied primes, bound their largest member. -/
def H2 : Prop :=
  ∀ c B : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ P.card → ∀ U ⊆ R, (∏ q ∈ U, q ^ n.factorization q) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty → K < (P ∪ U).card →
      (∀ q ∈ R \ U, K < q ^ n.factorization q) →
      let S := P.filter (fun p => ∃ q ∈ R \ U, p ∣ 1 + q ^ n.factorization q)
      S.card ≤ B → ∀ p ∈ S, 2 * c * p ^ (2 * S.card) < 2 ^ (P ∪ U).card

/-- With distinct prime factors on one side, a gcd retains each common prime once. -/
private theorem gcd_prime_product (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (m : ℕ) (hm : m ≠ 0) :
    (P.prod id).gcd m = (P.filter (fun p => p ∣ m)).prod id := by
  have hP : Squarefree (P.prod id) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hpP q hqP hne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp p hpP) (hp q hqP)).mpr hne)
    · exact fun p hpP => (hp p hpP).squarefree
  have hsquare := hP.squarefree_of_dvd (Nat.gcd_dvd_left (P.prod id) m)
  have hsupport : ((P.prod id).gcd m).primeFactors = P.filter (fun p => p ∣ m) := by
    have hfac : (P.prod id).primeFactors = P := Nat.primeFactors_prod hp
    rw [Nat.primeFactors_gcd hP.ne_zero hm, hfac]
    ext p
    simp only [mem_inter, mem_filter, Nat.mem_primeFactors_of_ne_zero hm]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hp p h.1, h.2⟩⟩
  calc
    (P.prod id).gcd m = ((P.prod id).gcd m).primeFactors.prod id :=
      (Nat.prod_primeFactors_of_squarefree hsquare).symm
    _ = (P.filter (fun p => p ∣ m)).prod id :=
      congrArg (fun Q : Finset ℕ => Q.prod id) hsupport

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R2.H3 := by
  intro hcount hsize c
  obtain ⟨B, K₁, count⟩ := hcount c
  obtain ⟨K₂, size⟩ := hsize c B
  let K := max (2 * c) (max K₁ K₂)
  refine ⟨K, ?_⟩
  intro n hn
  dsimp only
  intro hP U hU hcore hprefix homit hcard hlarge
  let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let W := ∏ q ∈ R \ U, (1 + q ^ n.factorization q)
  let S := P.filter (fun p => ∃ q ∈ R \ U, p ∣ 1 + q ^ n.factorization q)
  change K < (P ∪ U).card at hcard
  change (∀ q ∈ R \ U, K < q ^ n.factorization q) at hlarge
  change 2 * c * ((P.prod id).gcd W) ^ 2 < 2 ^ (P ∪ U).card

  have prime (p : ℕ) (hp : p ∈ P) : Nat.Prime p :=
    Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  have hwPos : 0 < W := Finset.prod_pos (fun _ _ => by positivity)
  have hw : W ≠ 0 := hwPos.ne'
  have hSupplied : P.filter (fun p => p ∣ W) = S := by
    ext p
    simp only [S, mem_filter]
    exact ⟨fun ⟨hp, hd⟩ => ⟨hp, ((prime p hp).prime.dvd_finsetProd_iff _).mp hd⟩,
      fun ⟨hp, hd⟩ => ⟨hp, ((prime p hp).prime.dvd_finsetProd_iff _).mpr hd⟩⟩
  rw [gcd_prime_product P prime W hw, hSupplied]

  have hk₁ : K₁ ≤ K := (le_max_left ..).trans (le_max_right ..)
  have hk₂ : K₂ ≤ K := (le_max_right ..).trans (le_max_right ..)
  have hBound : S.card ≤ B :=
    count n hn hP U hU hcore hprefix homit (hk₁.trans_lt hcard)
      (fun q hq => hk₁.trans_lt (hlarge q hq))
  by_cases hS : S.Nonempty
  · let p := S.max' hS
    have hp : p ∈ S := max'_mem S hS
    have hprod : S.prod id ≤ p ^ S.card := by
      calc
        S.prod id ≤ ∏ _q ∈ S, p := prod_le_prod' (fun q hq => le_max' S q hq)
        _ = p ^ S.card := by simp
    have hpSize := size n hn hP U hU hcore hprefix homit (hk₂.trans_lt hcard)
      (fun q hq => hk₂.trans_lt (hlarge q hq)) hBound p hp
    calc
      2 * c * (S.prod id) ^ 2 ≤ 2 * c * p ^ (2 * S.card) := by
        rw [Nat.mul_comm 2 S.card, pow_mul]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hprod 2)
      _ < 2 ^ (P ∪ U).card := hpSize
  · have hc : 2 * c ≤ K := le_max_left ..
    rw [not_nonempty_iff_eq_empty.mp hS, prod_empty, one_pow, mul_one]
    exact (hc.trans hcard.le).trans_lt Nat.lt_two_pow_self

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R2_H3_R1
