import OMAReductions.R_oeis_a007374_R1
import Mathlib.Tactic

/-!
# Carmichael's totient conjecture: every prime with 1806-smooth predecessor divides `x` squared

Target: step `oeis-a007374.R1.H1` (a counterexample `x` with `1806 ^ 2 ∣ x` and `8 ∣ x` has a
totient partner).

The new ingredient is an unbounded family of switches.  Let `q` be a prime such that every prime
divisor of `q - 1` divides `1806`, and suppose `q ∣ x` but `q ^ 2 ∤ x`.  Write `x = q * m`.  Every
prime `p ∣ q - 1` divides `1806`, hence `p ^ 2 ∣ 1806 ^ 2 ∣ x`; as `p ≠ q` this gives `p ∣ m`, so

`y = (q - 1) * m` satisfies `φ y = (q - 1) * φ m = φ (q * m) = φ x` and `y < x`.

Consequently a counterexample `x` satisfies `q ^ 2 ∣ x` for **every** prime `q` whose predecessor is
1806-smooth: this is far more than the finitely many primes handled in `oeis-a007374.R1.H1.R1`.

The residual hypothesis (all such `q` already appear squared in `x`) is split by the 2-adic
valuation of `x`, the same axis as the split of `R1` itself: `H1` is the case `16 ∤ x` (so
`v₂ x = 3`) and `H2` the case `16 ∣ x`.
-/

namespace OMA.R_oeis_a007374_R1_H1_R2

/-- `(v * m).totient = v * m.totient` when every prime divisor of `v` divides `m`. -/
private theorem mul_totient_of_supported (v m : ℕ)
    (hs : ∀ q : ℕ, q.Prime → q ∣ v → q ∣ m) :
    (v * m).totient = v * m.totient := by
  induction v using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul q v hq ih =>
    have hd : q ∣ m := hs q hq (dvd_mul_right q v)
    have hsub : ∀ p : ℕ, p.Prime → p ∣ v → p ∣ m :=
      fun p hp hpv => hs p hp (hpv.trans (dvd_mul_left v q))
    rw [mul_assoc, Nat.totient_mul_of_prime_of_dvd hq (dvd_mul_of_dvd_right hd v), ih hsub,
      ← mul_assoc]

/-- The switch at a prime `q` with 1806-smooth predecessor that divides `x` exactly once. -/
private theorem exists_partner {x q : ℕ} (hx : 0 < x) (hq : q.Prime)
    (hsup : ∀ p : ℕ, p.Prime → p ∣ q - 1 → p ∣ 1806)
    (hd : 1806 ^ 2 ∣ x) (hqx : q ∣ x) (hq2 : ¬ q ^ 2 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  obtain ⟨m, rfl⟩ := hqx
  have hq2' : ¬ q * q ∣ q * m := by simpa [pow_two] using hq2
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, mul_zero] at hx
      exact absurd hx (lt_irrefl 0)
    · exact h
  have hqm : ¬ q ∣ m := by
    intro h
    obtain ⟨t, ht⟩ := h
    exact hq2' ⟨t, by rw [ht, mul_assoc]⟩
  have hsupp : ∀ p : ℕ, p.Prime → p ∣ q - 1 → p ∣ m := by
    intro p hp hpd
    have hp1806 : p ∣ 1806 := hsup p hp hpd
    have hp2 : p * p ∣ 1806 ^ 2 := by
      obtain ⟨s, hs⟩ := hp1806
      exact ⟨s * s, by rw [hs]; ring⟩
    have hpx : p * p ∣ q * m := hp2.trans hd
    have hpq : p ≠ q := by
      rintro rfl
      exact hq2 (by simpa [pow_two] using hp2.trans hd)
    have hpm : p ∣ q * m := (dvd_mul_right p p).trans hpx
    rcases (Nat.Prime.dvd_mul hp).mp hpm with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hp hq).mp h) hpq
    · exact h
  refine ⟨(q - 1) * m, ?_, ?_, ?_⟩
  · exact Nat.mul_pos (by have := hq.two_le; omega) hm0
  · intro h
    have hh : q - 1 = q := Nat.eq_of_mul_eq_mul_right hm0 h
    have h2 := hq.two_le
    omega
  · rw [mul_totient_of_supported (q - 1) m hsupp,
      Nat.totient_mul_of_prime_of_not_dvd hq hqm]

/-- Residual case `16 ∤ x`: a counterexample is divisible by the square of every prime with
1806-smooth predecessor. -/
def H1 : Prop :=
  ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → 8 ∣ x → ¬ (16 ∣ x) →
    (∀ q : ℕ, q.Prime → (∀ p : ℕ, p.Prime → p ∣ q - 1 → p ∣ 1806) → q ∣ x → q ^ 2 ∣ x) →
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

/-- Residual case `16 ∣ x`: a counterexample is divisible by the square of every prime with
1806-smooth predecessor. -/
def H2 : Prop :=
  ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → 8 ∣ x → 16 ∣ x →
    (∀ q : ℕ, q.Prime → (∀ p : ℕ, p.Prime → p ∣ q - 1 → p ∣ 1806) → q ∣ x → q ^ 2 ∣ x) →
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

theorem main : H1 → H2 → OMA.R_oeis_a007374_R1.H1 := by
  intro h1 h2 x hx hd h8
  by_cases hR : ∀ q : ℕ, q.Prime →
      (∀ p : ℕ, p.Prime → p ∣ q - 1 → p ∣ 1806) → q ∣ x → q ^ 2 ∣ x
  · by_cases h16 : 16 ∣ x
    · exact h2 x hx hd h8 h16 hR
    · exact h1 x hx hd h8 h16 hR
  · push_neg at hR
    obtain ⟨q, hq, hsup, hqx, hq2⟩ := hR
    exact exists_partner hx hq hsup hd hqx hq2

end OMA.R_oeis_a007374_R1_H1_R2
