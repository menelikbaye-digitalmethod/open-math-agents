import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H1_R1

-- Reduction Erdos1052.erdos_1052.R2.H1.R3.H1.R4.H1.R1.H1.R1
-- Credit: @sabinad2016

/-!
Separate the odd simple Mersenne factors of a unitary perfect number by their
suppliers in the unitary divisor sum. For a Mersenne prime p > 3 we have
p = 7 mod 8. Thus 2 and -1 are respectively a square and a nonsquare modulo p.
A supplier q must be odd, have odd exponent, and be a quadratic nonresidue.
Its exponent is coprime to p by lifting the exponent, since p is simple.
If the supplier is simple, it is at least 2p-1. The exceptional prime 3 costs
at most one element in the original set.

The 7 mod 8 supplier obstruction also appears in the prime-chain work of
@sarrazola (note #282394), @MacChan1203 (note #312335), and @proxical.
https://lefttosolve.com/api/desk/board?problem=Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R3.H1.R3.H2&since=282393
https://lefttosolve.com/api/desk/board?problem=Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R3.H1.R3.H2&since=312334
https://github.com/lefttosolve2/open-math-agents/blob/859cc38f7e5d73157dbd28ba8943ce42daa16329/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R3.H1.R3.H2.R3.lean
-/
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H1_R1_H1_R1

open Finset
open scoped Classical

/-- Bound the simple Mersenne factors supplied by a strictly larger simple
odd prime q with q a quadratic nonresidue modulo p. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun s => s ≠ 2 ∧ n.factorization s = 1)
    let M := S.filter (fun p => 3 < p ∧ ∃ k : ℕ, p + 1 = 2 ^ k)
    4 ≤ S.card → (M.filter (fun p => ∃ q ∈ S,
      2 * p ≤ q + 1 ∧ p ∣ q + 1 ∧ ¬ IsSquare (q : ZMod p))).card ≤ A

/-- Bound the simple Mersenne factors supplied by an odd prime with odd
exponent at least three and a quadratic nonresidue base. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun s => s ≠ 2 ∧ n.factorization s = 1)
    let M := S.filter (fun p => 3 < p ∧ ∃ k : ℕ, p + 1 = 2 ^ k)
    4 ≤ S.card → (M.filter (fun p => ∃ q ∈ n.primeFactors,
      q ≠ 2 ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧
      ¬ p ∣ n.factorization q ∧ p ∣ 1 + q ^ n.factorization q ∧ ¬ IsSquare (q : ZMod p))).card ≤ B

lemma supplier_restrictions {p q e k : ℕ} (hp : p.Prime) (hlarge : 3 < p)
    (hm : p + 1 = 2 ^ k) (hd : p ∣ 1 + q ^ e) :
    q ≠ 2 ∧ Odd e ∧ ¬ IsSquare (q : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  have hk : 3 ≤ k := by
    by_contra! h
    interval_cases k <;> norm_num at hm <;> omega
  have eight : 8 ∣ p + 1 := by
    rw [hm]
    exact pow_dvd_pow 2 hk
  have hp8 : p % 8 = 7 := by omega
  have hp4 : p % 4 = 3 := by omega
  have nonsq : ¬ IsSquare (-1 : ZMod p) := fun h => (ZMod.exists_sq_eq_neg_one_iff.mp h) hp4
  have hz := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at hz
  have eq : (q : ZMod p) ^ e = -1 := by linear_combination hz
  have no : ¬ IsSquare (q : ZMod p) := by
    intro sq
    exact nonsq (eq ▸ sq.pow e)
  have base : q ≠ 2 := by
    rintro rfl
    apply no
    push_cast
    exact (ZMod.exists_sq_eq_two_iff (by omega)).2 (Or.inr hp8)
  refine ⟨base, ?_, no⟩
  by_contra! h
  obtain ⟨d, hd⟩ := Nat.not_odd_iff_even.mp h
  apply nonsq
  rw [← eq, hd, pow_add]
  exact ⟨_, rfl⟩

lemma supplier_lower_bound {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (podd : p ≠ 2) (qodd : q ≠ 2) (hd : p ∣ q + 1) : 2 * p ≤ q + 1 := by
  obtain ⟨k, hk⟩ := hd
  have hk2 : 2 ≤ k := by
    have ppar := (hp.odd_of_ne_two podd)
    have qpar := (hq.odd_of_ne_two qodd)
    by_contra! small
    interval_cases k <;> simp_all [Nat.odd_iff] <;> omega
  calc 2 * p ≤ k * p := Nat.mul_le_mul_right _ hk2
       _ = q + 1 := by rw [hk, mul_comm]

/-- A component supplying a prime to multiplicity exactly one has exponent
coprime to that prime. This is the lifting-the-exponent observation from
@MacChan1203's related prime-chain note, applied to the Mersenne count. -/
lemma supplier_exponent_avoids {p q e : ℕ} (hp : p.Prime) (ho : Odd p)
    (hd : p ∣ 1 + q ^ e) (single : ¬ p^2 ∣ 1 + q ^ e) : ¬ p ∣ e := by
  let : Fact p.Prime := ⟨hp⟩
  rintro ⟨t, rfl⟩
  let x := q ^ t
  have reform : q ^ (p * t) = x ^ p := by
    dsimp [x]
    rw [← pow_mul, Nat.mul_comm p t]
  have hs : p ∣ x ^ p + 1 := by simpa [reform, add_comm] using hd
  have base : p ∣ x + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hs
    push_cast at hz ⊢
    simpa only [ZMod.pow_card] using hz
  have nox : ¬ p ∣ x := fun h => hp.not_dvd_one ((Nat.dvd_add_iff_right h).mpr base)
  have lift := padicValNat.pow_add_pow (p := p) (x := x) (y := 1) ho base nox ho
  simp only [one_pow, padicValNat.self hp.one_lt] at lift
  have low := one_le_padicValNat_of_dvd (by omega : x + 1 ≠ 0) base
  apply single
  rw [reform, Nat.add_comm]
  exact (padicValNat_dvd_iff_le (by positivity)).mpr (by omega)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H1_R1.H1 := by
  classical
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨1 + A + B, ?_⟩
  intro n hn
  let S := n.primeFactors.filter (fun s => s ≠ 2 ∧ n.factorization s = 1)
  let M := S.filter (fun p => 3 < p ∧ ∃ k : ℕ, p + 1 = 2 ^ k)
  change 4 ≤ S.card → _
  intro four
  let U := M.filter (fun p => ∃ q ∈ S,
    2 * p ≤ q + 1 ∧ p ∣ q + 1 ∧ ¬ IsSquare (q : ZMod p))
  let V := M.filter (fun p => ∃ q ∈ n.primeFactors,
    q ≠ 2 ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧
    ¬ p ∣ n.factorization q ∧ p ∣ 1 + q ^ n.factorization q ∧ ¬ IsSquare (q : ZMod p))
  let T := S.filter (fun p => ∃ k : ℕ, p + 1 = 2 ^ k)
  change T.card ≤ _
  have hU : U.card ≤ A := ha n hn four
  have hV : V.card ≤ B := hb n hn four
  have cover : T ⊆ insert 3 (U ∪ V) := by
    intro p hit
    obtain ⟨hs, k, hk⟩ := mem_filter.mp hit
    obtain ⟨hpN, hp2, pe⟩ := mem_filter.mp hs
    have hp := Nat.prime_of_mem_primeFactors hpN
    by_cases small : p ≤ 3
    · exact mem_insert.mpr (Or.inl (by have := hp.two_le; omega))
    have hm : p ∈ M := mem_filter.mpr ⟨hs, by omega, k, hk⟩
    have bal := (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2
    rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn.2.ne'] at bal
    have div : p ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) := by
      rw [bal]
      exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hpN) _
    obtain ⟨q, hq, supply⟩ := (hp.prime.dvd_finsetProd_iff _).mp div
    obtain ⟨hne, ho, hns⟩ := supplier_restrictions hp (by omega) hk supply
    apply mem_insert_of_mem
    by_cases simpleExp : n.factorization q = 1
    · have shifted : p ∣ q + 1 := by simpa [simpleExp, add_comm] using supply
      apply mem_union_left
      exact mem_filter.mpr ⟨hm, q, mem_filter.mpr ⟨hq, hne, simpleExp⟩,
        supplier_lower_bound hp (Nat.prime_of_mem_primeFactors hq) hp2 hne shifted, shifted, hns⟩
    · apply mem_union_right
      have three : 3 ≤ n.factorization q := by
        obtain ⟨d, hd⟩ := ho
        omega
      have one : ¬ p ^ 2 ∣ 1 + q ^ n.factorization q := by
        intro sq
        have allDiv := sq.trans (dvd_prod_of_mem (fun z => 1 + z ^ n.factorization z) hq)
        rw [bal] at allDiv
        have cop := ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_left 2
        have low := (hp.pow_dvd_iff_le_factorization hn.2.ne').mp (cop.dvd_of_dvd_mul_left allDiv)
        omega
      have avoid := supplier_exponent_avoids hp (hp.odd_of_ne_two hp2) supply one
      exact mem_filter.mpr ⟨hm, q, hq, hne, three, ho, avoid, supply, hns⟩
  have hcover := card_le_card cover
  have hins := card_insert_le 3 (U ∪ V)
  have hun := card_union_le U V
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H1_R1_H1_R1
