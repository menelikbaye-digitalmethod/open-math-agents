import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3
import Mathlib.Tactic

-- Credit: @tctx. Desk note 288892 gives the cyclotomic proof and finite
-- certificate for H1. The prime-size question is independent of that count.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2

/-- Bound the divisor count of the odd part of the binary exponent by the
exponent of the repeated odd prime. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257) →
    padicValNat 2 n % 16 = 8 → Even (n.factorization 257) →
    (padicValNat 2 n / 8).divisors.card ≤ n.factorization 257

/-- For bounded repeat exponent, bound the primes that can occur in a/8. -/
def H2 : Prop :=
  ∀ E : ℕ, ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257) →
    padicValNat 2 n % 16 = 8 → Even (n.factorization 257) →
    n.factorization 257 ≤ E → ∀ p : ℕ, p.Prime → p ∣ padicValNat 2 n / 8 → p ≤ L

/-- A bound on the prime divisors and divisor count bounds the integer itself. -/
private theorem prime_alphabet (L m : ℕ) (hL : 0<L) (hm : 0 < m)
    (letters : ∀p, p.Prime → p∣m → p≤L) :
    m≤L^(m.divisors.card-1) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases one : m=1
    · subst m; simp
    obtain ⟨p,prime,div⟩ := Nat.exists_prime_and_dvd one
    obtain ⟨u,hu⟩ := div
    have up : 0<u := by
      by_contra! hh
      simp [Nat.eq_zero_of_le_zero hh] at hu
      omega
    have smaller : u < m := by
      rw [hu]
      simpa using Nat.mul_lt_mul_of_pos_right prime.one_lt up
    have ud : u∣m := ⟨p,hu.trans (Nat.mul_comm ..)⟩
    have subset := Nat.divisors_subset_of_dvd hm.ne' ud
    have lt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset subset).mpr
      ⟨m,Nat.mem_divisors.mpr ⟨dvd_refl _,hm.ne'⟩,fun bad => smaller.not_ge (Nat.divisor_le bad)⟩)
    have nz := Finset.card_pos.mpr (show u.divisors.Nonempty from
      ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,up.ne'⟩⟩)
    have prior := ih u smaller up (fun q qp dq => letters q qp (dq.trans ud))
    have lp := letters p prime ⟨u,hu⟩
    calc m = p*u := hu
         _ ≤ L*L^(u.divisors.card-1) := Nat.mul_le_mul lp prior
         _ = L^(u.divisors.card-1+1) := (pow_succ' ..).symm
         _ ≤ L^(m.divisors.card-1) := Nat.pow_le_pow_right hL (by omega)


theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3.H2 := by
  intro count largest E
  obtain ⟨L,hL⟩ := largest E
  refine ⟨8*(L+1)^E, ?_⟩
  intro n hn hrepeat ha he hE
  let a := padicValNat 2 n
  let m := a/8
  have residue : a%16=8 := ha
  have split : a=8*m := by dsimp [m]; omega
  have pos : 0 < m := by dsimp [m]; omega
  have divcount : m.divisors.card≤E := (count n hn hrepeat ha he).trans hE
  have bound := prime_alphabet (L+1) m (Nat.zero_lt_succ L) pos
    (fun p prime div => (hL n hn hrepeat ha he hE p prime div).trans (Nat.le_succ L))
  have exponent : (L+1)^(m.divisors.card-1) ≤ (L+1)^E := Nat.pow_le_pow_right (Nat.zero_lt_succ L)
    (show m.divisors.card-1 ≤ E by omega)
  change a≤_
  rw [split]
  exact Nat.mul_le_mul_left 8 (bound.trans exponent)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2
