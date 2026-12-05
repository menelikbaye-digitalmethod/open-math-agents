import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2
-- Credit: @itsrainingmani

/-! Build quotient divisors from quadratic characters and multiplicative orders. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1

/-- A prime of the form 4q+1 supplies a first-power witness for q = 1 mod 3, q odd. -/
private theorem primeWitness {q : ℕ} (hq : 1 < q) (ho : Odd q) (h3 : q % 3 = 1)
    (hp : (4*q+1).Prime) : ∃ x : ℕ, x%3=2 ∧ x ∣ (2^(2*q)+1)/5 := by
  let p := 4*q+1
  have he : p = 4*q+1 := rfl
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨j,hj⟩ := ho
  have h8 : p%8=5 := by omega
  have hchar := legendreSym.at_two (p := p) (by omega)
  rw [ZMod.χ₈_nat_mod_eight, h8] at hchar
  have hs : legendreSym p 2 = -1 := hchar.trans (by decide)
  have hpow := legendreSym.eq_pow p 2
  rw [hs, show p/2=2*q by omega] at hpow
  have hd : p ∣ 2^(2*q)+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast at hpow ⊢
    rw [← hpow]; simp
  have hf : 5 ∣ 2^(2*q)+1 := by
    simpa [pow_mul] using (show Odd q from ⟨j,hj⟩).nat_add_dvd_pow_add_pow 4 1
  refine ⟨p,by omega,?_⟩
  exact Nat.dvd_div_of_mul_dvd ((Nat.coprime_primes (by decide : Nat.Prime 5) hp).mpr (by omega) |>.mul_dvd_of_dvd_of_dvd hf hd)

/-- Remaining primes congruent to 1 modulo three after all eligible Euler witnesses fail. -/
def H1 : Prop := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 → q%3=1 →
    (∀ k : ℕ, 0 < k → q^k % 3 = 1 → ¬ (4*q^k+1).Prime) →
    ∃ j r : ℕ, r.Prime ∧ r ≠ 5 ∧ r%3=2 ∧ orderOf (2 : ZMod r) = 4*q^j

/-- Remaining primes congruent to 2 modulo three after all eligible Euler witnesses fail. -/
def H2 : Prop := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 → q%3=2 →
    (∀ k : ℕ, 0 < k → q^k % 3 = 1 → ¬ (4*q^k+1).Prime) →
    ∃ j r : ℕ, r.Prime ∧ r ≠ 5 ∧ r%3=2 ∧ orderOf (2 : ZMod r) = 4*q^j

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2 q hq hlarge h8
  have ho : Odd q := Nat.odd_iff.mpr (by omega)
  by_cases easy : ∃ k : ℕ, 0 < k ∧ q^k%3=1 ∧ (4*q^k+1).Prime
  · obtain ⟨k,hk,hm,hp⟩ := easy
    obtain ⟨x,hx,hd⟩ := primeWitness (one_lt_pow' (by omega : 1<q) hk.ne') ho.pow hm hp
    exact ⟨k,x,hx,hd⟩
  have hard : ∀ k : ℕ, 0 < k → q^k%3=1 → ¬ (4*q^k+1).Prime :=
    fun k hk hm hp => easy ⟨k,hk,hm,hp⟩
  have hmod : q%3 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  obtain ⟨j,r,hr,h5,h3,order⟩ : ∃ j r : ℕ, r.Prime ∧ r ≠ 5 ∧ r%3=2 ∧ orderOf (2 : ZMod r) = 4*q^j := by
    by_cases h : q%3=1
    · exact h1 q hq hlarge h8 h hard
    · exact h2 q hq hlarge h8 (by omega) hard
  let : Fact r.Prime := ⟨hr⟩
  let u := (2 : ZMod r)^(2*q^j)
  have sq1 : u^2=1 := by
    dsimp [u]; rw [←pow_mul, show 2*q^j*2=4*q^j by ring,←order,pow_orderOf_eq_one]
  have ne1 : u ≠ 1 := by
    intro h
    have d := orderOf_dvd_of_pow_eq_one h
    rw [order] at d
    have pos : 0 < q^j := pow_pos hq.pos _
    have := Nat.le_of_dvd (show 0<2*q^j by omega) d
    omega
  have neg1 : u = -1 := (sq_eq_one_iff.mp sq1).resolve_left ne1
  have dr : r ∣ 2^(2*q^j)+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast; change u+1=0; rw [neg1]; simp
  have df : 5 ∣ 2^(2*q^j)+1 := by
    simpa [pow_mul] using (show Odd (q^j) from ho.pow).nat_add_dvd_pow_add_pow 4 1
  exact ⟨j,r,h3,Nat.dvd_div_of_mul_dvd (((Nat.coprime_primes (by decide : Nat.Prime 5) hr).mpr h5.symm).mul_dvd_of_dvd_of_dvd df dr)⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1
