import OMAReductions.R_Erdos985_erdos_985_R3_H1_R2

/-! # The exceptional three-prime supports in the prime primitive-root sieve

Outside two explicit families, the product over prime divisors of p-1
already gives the desired bound. Within either family the pair count
is determined by three modular power tests on primes below p. -/
-- Credit: @Aranduil
open Finset
namespace ThreePrimeFactors

private lemma two_tests {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : q<p)
    (cop : a.Coprime b) (ha : a ∣ p-1) (hb : b ∣ p-1) :
    ((q : ZMod p)^((p-1)/a)=1 ∧ (q : ZMod p)^((p-1)/b)=1) ↔
      (q : ZMod p)^((p-1)/(a*b))=1 := by
  let : Fact p.Prime := ⟨hp⟩
  have ho := ZMod.orderOf_dvd_card_sub_one (PrimeRootSieve.nz_cast hq lt)
  have test (d : ℕ) (hd : d ∣ p-1) :
      ((q : ZMod p)^((p-1)/d)=1) ↔ d ∣ (p-1)/orderOf (q : ZMod p) := by
    rw [←orderOf_dvd_iff_pow_eq_one, Nat.dvd_div_iff_mul_dvd hd, Nat.dvd_div_iff_mul_dvd ho, mul_comm]
  rw [test a ha,test b hb,test (a*b) (cop.mul_dvd_of_dvd_of_dvd ha hb)]
  exact ⟨fun h => cop.mul_dvd_of_dvd_of_dvd h.1 h.2, fun h => ⟨(dvd_mul_right a b).trans h,(dvd_mul_left b a).trans h⟩⟩

private lemma pairs_of_three (a b c : ℕ) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (T : ℕ → Prop) [DecidablePred T] :
    (({a,b,c} : Finset ℕ).filter T).card.choose 2 =
      (if T a ∧ T b then 1 else 0)+(if T a ∧ T c then 1 else 0)+(if T b ∧ T c then 1 else 0) := by
  by_cases ha : T a <;> by_cases hb : T b <;> by_cases hc : T c <;>
    simp [Finset.filter_insert, Finset.filter_singleton, ha, hb, hc, ab, ac, bc]

/-- Pair incidences are exactly three prime counts in explicit power subgroups. -/
theorem sum_pairs {p a b c : ℕ} (hp : p.Prime) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (F : (p-1).primeFactors={a,b,c}) :
    let P := ((range p).filter Nat.Prime)
    let A := fun d : ℕ => (P.filter (fun q : ℕ => (q : ZMod p)^((p-1)/d)=1)).card
    (∑ q ∈ P, ((p-1)/orderOf (q : ZMod p)).primeFactors.card.choose 2) =
      A (a*b) + A (a*c) + A (b*c) := by
  intro P A
  have ha := Nat.mem_primeFactors.mp (show a∈(p-1).primeFactors by rw [F]; simp)
  have hb := Nat.mem_primeFactors.mp (show b∈(p-1).primeFactors by rw [F]; simp)
  have hc := Nat.mem_primeFactors.mp (show c∈(p-1).primeFactors by rw [F]; simp)
  have iab := (Nat.coprime_primes ha.1 hb.1).mpr ab
  have iac := (Nat.coprime_primes ha.1 hc.1).mpr ac
  have ibc := (Nat.coprime_primes hb.1 hc.1).mpr bc
  let test := fun (q d : ℕ) => (q : ZMod p)^((p-1)/d)=1
  let v := fun q d => if test q d then 1 else 0
  calc
    _ = ∑ q ∈ P, (v q (a*b) + v q (a*c) + v q (b*c)) := by
      apply Finset.sum_congr rfl
      intro q hq
      obtain ⟨qlt,qpr⟩ := Finset.mem_filter.mp (show q∈(range p).filter Nat.Prime from hq)
      have lt := Finset.mem_range.mp qlt
      rw [← OMA.R_Erdos985_erdos_985_R3_H1_R2.index_factors p q hp qpr lt, F, pairs_of_three _ _ _ ab ac bc]
      dsimp [v,test]
      simp only [two_tests hp qpr lt iab ha.2.1 hb.2.1, two_tests hp qpr lt iac ha.2.1 hc.2.1,
        two_tests hp qpr lt ibc hb.2.1 hc.2.1]
    _ = _ := by simp only [Finset.sum_add_distrib, v, test, Finset.sum_boole, A, Nat.cast_id]

theorem three_equiv {p r : ℕ} (hp : p.Prime) (hr : 3<r) (F : (p-1).primeFactors={2,3,r}) :
    let P := ((range p).filter Nat.Prime)
    let A := fun d : ℕ => (P.filter (fun q : ℕ => (q : ZMod p)^((p-1)/d)=1)).card
    P.card * (∏ r ∈ (p-1).primeFactors, (r+1)) ≤ 2*(P.card + (∑ q ∈ P, ((p-1)/orderOf (q : ZMod p)).primeFactors.card.choose 2)) * ∏ r ∈ (p-1).primeFactors, r ↔ P.card ≤ r*(A 6 + A (2*r) + A (3*r)) := by
  intro P A
  have n2 : 2≠r := by omega
  have n3 : 3≠r := by omega
  have mass := sum_pairs hp (by decide : (2:ℕ)≠3) n2 n3 F
  change (∑ q ∈ P, ((p-1)/orderOf (q : ZMod p)).primeFactors.card.choose 2) = A (2*3) + A (2*r) + A (3*r) at mass
  rw [F,mass]
  simp [n2,n3]
  constructor <;> intro h <;> nlinarith only [h]

theorem five_seven_equiv {p : ℕ} (hp : p.Prime) (F : (p-1).primeFactors={2,5,7}) :
    let P := ((range p).filter Nat.Prime)
    let A := fun d : ℕ => (P.filter (fun q : ℕ => (q : ZMod p)^((p-1)/d)=1)).card
    P.card * (∏ r ∈ (p-1).primeFactors, (r+1)) ≤ 2*(P.card + (∑ q ∈ P, ((p-1)/orderOf (q : ZMod p)).primeFactors.card.choose 2)) * ∏ r ∈ (p-1).primeFactors, r ↔ P.card ≤ 35*(A 10 + A 14 + A 35) := by
  intro P A
  have mass := sum_pairs hp (by decide : (2:ℕ)≠5) (by decide : (2:ℕ)≠7) (by decide : (5:ℕ)≠7) F
  change (∑ q ∈ P, ((p-1)/orderOf (q : ZMod p)).primeFactors.card.choose 2) = A (2*5) + A (2*7) + A (5*7) at mass
  rw [F,mass]
  simp
  omega

end ThreePrimeFactors

namespace OMA.R_Erdos985_erdos_985_R3_H1_R2_H1_R1
open ThreePrimeFactors

/-- All other prime supports of size at most three already satisfy the baseline estimate. -/
def H1 : Prop := ∀ F : Finset ℕ, (∀ r ∈ F, r.Prime) → 2∈F → F.card≤3 →
    2*(∏ r ∈ F, r) < (∏ r ∈ F, (r+1)) →
    (∃ z : ℕ, z.Prime ∧ 3<z ∧ F={2,3,z}) ∨ F={2,5,7}

/-- Counts in the three power subgroups for support {2,3,r}. -/
def H2 : Prop := ∀ p r : ℕ, p.Prime → 10000<p → r.Prime → 3<r → (p-1).primeFactors={2,3,r} →
    let P := ((range p).filter Nat.Prime)
    let A := fun d : ℕ => (P.filter (fun q : ℕ => (q : ZMod p)^((p-1)/d)=1)).card
    P.card ≤ r*(A 6 + A (2*r) + A (3*r))

/-- The remaining support with no factor of three has the universal denominator 35. -/
def H3 : Prop := ∀ p : ℕ, p.Prime → 10000<p → (p-1).primeFactors={2,5,7} →
    let P := ((range p).filter Nat.Prime)
    let A := fun d : ℕ => (P.filter (fun q : ℕ => (q : ZMod p)^((p-1)/d)=1)).card
    P.card ≤ 35*(A 10 + A 14 + A 35)

/-- The two exceptional families satisfy their precise incidence bounds in the first finite range. -/
def H4 : Prop := ∀ p : ℕ, p.Prime → 2791<p → p≤10000 →
    let P := (range p).filter Nat.Prime
    let A := fun d : ℕ => (P.filter (fun q : ℕ => (q : ZMod p)^((p-1)/d)=1)).card
    (∀ r : ℕ, 3<r → (p-1).primeFactors={2,3,r} →
      P.card ≤ r*(A 6 + A (2*r) + A (3*r))) ∧
    ((p-1).primeFactors={2,5,7} → P.card ≤ 35*(A 10 + A 14 + A 35))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos985_erdos_985_R3_H1_R2.H1 := by
  intro classify threes fives finite p hp hlarge
  dsimp only
  intro cap
  let P := ((range p).filter Nat.Prime)
  let mass := (∑ q ∈ P, ((p-1)/orderOf (q : ZMod p)).primeFactors.card.choose 2)
  change P.card * (∏ r ∈ (p-1).primeFactors, (r+1)) ≤ 2*(P.card+mass) * ∏ r ∈ (p-1).primeFactors, r
  by_cases cheap : (∏ r ∈ (p-1).primeFactors, (r+1)) ≤ 2*(∏ r ∈ (p-1).primeFactors, r)
  · calc
      _ ≤ P.card * (2*(∏ r ∈ (p-1).primeFactors, r)) := Nat.mul_le_mul_left _ cheap
      _ = (2*P.card)*(∏ r ∈ (p-1).primeFactors, r) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have two : 2∈(p-1).primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two,?_,by omega⟩
    obtain ⟨a,ha⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨a,by omega⟩
  rcases classify _ (fun r hr => (Nat.mem_primeFactors.mp hr).1) two cap (Nat.lt_of_not_ge cheap) with ⟨r,hr,h3,F⟩ | F
  · apply (three_equiv hp h3 F).mpr
    by_cases small : p≤10000
    · exact (finite p hp hlarge small).1 r h3 F
    · exact threes p r hp (by omega) hr h3 F
  · apply (five_seven_equiv hp F).mpr
    by_cases small : p≤10000
    · exact (finite p hp hlarge small).2 F
    · exact fives p hp (by omega) F

/-- Both prime-count inequalities are necessary as well as sufficient. -/
theorem necessary (h : OMA.R_Erdos985_erdos_985_R3_H1_R2.H1) : H2 ∧ H3 := by
  constructor
  · intro p r hp large _hr h3 F
    exact (three_equiv hp h3 F).mp (h p hp (by omega) (by rw [F]; exact Finset.card_le_three))
  · intro p hp large F
    exact (five_seven_equiv hp F).mp (h p hp (by omega) (by rw [F]; exact Finset.card_le_three))

end OMA.R_Erdos985_erdos_985_R3_H1_R2_H1_R1
