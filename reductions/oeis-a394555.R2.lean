import OMAStatements.S_oeis_a394555

/-!
# A two-prime certificate for the A394555 intersection

A power of an Achilles number with two distinct prime factors has a natural
search parameterization by two coprime base exponents and a common multiplier.
H1 asks for an explicit equality of finite geometric sums in this family.
H2 relates the equality to the sequence and supplies three necessary tests on
its parameters. H1 is a sufficient route to the intersection. A witness with
more than two prime factors could settle the original question independently.
-/

namespace OMA.R_oeis_a394555_R2

open Finset OMA.S_oeis_a394555

/-- Find a product of two prime powers among the normalized geometric row sums.
All bounds and summands are explicit functions of the five search parameters. -/
def H1 : Prop :=
  ∃ p q a b e u v : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧
    2 ≤ a ∧ 2 ≤ b ∧ a.Coprime b ∧ 2 ≤ e ∧
    let x := p ^ (a * e) * q ^ (b * e) / (p * q)
    (∑ j ∈ range (Nat.log q x + 1),
      q ^ j * ∑ i ∈ range (Nat.log p (x / q ^ j) + 1), p ^ i) = q ^ v * p ^ u

/-- Characterize the two-prime certificate and restrict where it can occur.
The tests concern prime repunits, large second primes, and the cube family. -/
def H2 : Prop :=
  ∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q → 2 ≤ a → 2 ≤ b →
    let k := p ^ a * q ^ b
    let x := k / (p * q)
    (∃ u v : ℕ, (∑ j ∈ range (Nat.log q x + 1),
      q ^ j * ∑ i ∈ range (Nat.log p (x / q ^ j) + 1), p ^ i) = q ^ v * p ^ u) ↔
    InSeq k ∧
      (∀ t : ℕ, 2 ≤ t → q = ∑ i ∈ range t, p ^ i → (Nat.log p x + 1) % t ≤ 1) ∧
      (2 * b * p ^ (a - 1) < q → p ^ a ∣ ∑ j ∈ range b, q ^ j) ∧
      ¬ (p = 2 ∧ a = 6 ∧ b = 9)

theorem powerful_prime_power_product {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : 2 ≤ a) (hb : 2 ≤ b) : Powerful (p ^ a * q ^ b) := by
  refine ⟨Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _), ?_⟩
  intro r hr hd
  rcases hr.dvd_mul.mp hd with h | h
  · have hrp := ((Nat.dvd_prime hp).mp (hr.dvd_of_dvd_pow h)).resolve_left hr.ne_one
    subst r
    exact (Nat.pow_dvd_pow p ha).trans (dvd_mul_right _ _)
  · have hrq := ((Nat.dvd_prime hq).mp (hr.dvd_of_dvd_pow h)).resolve_left hr.ne_one
    subst r
    exact (Nat.pow_dvd_pow q hb).trans (dvd_mul_left _ _)

/-- Coprime exponents make the powerful two-prime base primitive. -/
theorem achilles_of_coprime_exponents {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a.Coprime b) :
    Achilles (p ^ a * q ^ b) := by
  refine ⟨powerful_prime_power_product hp hq ha hb, ?_⟩
  rintro ⟨z, j, hj, hz⟩
  have valued (r : ℕ) : j ∣ (p ^ a * q ^ b).factorization r := by
    simp only [hz, Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul]
    exact dvd_mul_right _ _
  have exps : (p ^ a * q ^ b).factorization p = a ∧
      (p ^ a * q ^ b).factorization q = b := by
    simp [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
      Nat.factorization_pow, hp.factorization, hq.factorization, hpq, Ne.symm hpq]
  have hd := Nat.dvd_gcd (exps.1 ▸ valued p) (exps.2 ▸ valued q)
  rw [hab.gcd_eq_one] at hd
  have := Nat.le_of_dvd (by decide : 0 < 1) hd
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a394555.main := by
  rintro ⟨p, q, a, b, e, u, v, hp, hq, hpq, ha, hb, hab, he, hrow⟩ h₂
  have hae : 2 ≤ a * e := ha.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hbe : 2 ≤ b * e := hb.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hmem := ((h₂ p q (a * e) (b * e) hp hq hpq.ne hae hbe).mp ⟨u, v, hrow⟩).1
  refine ⟨_, hmem, p ^ a * q ^ b, e, achilles_of_coprime_exponents hp hq hpq.ne ha hb hab,
    he, ?_⟩
  rw [mul_pow, ← pow_mul, ← pow_mul]

end OMA.R_oeis_a394555_R2
