import OMAStatements.S_oeis_a309268

-- Reduction oeis-a309268.R1 of A309268: Carmichael numbers m such that A309132(m) < m.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A309268: Carmichael numbers `m` with `A309132(m)` prime

Let `m` be a Carmichael number and `p ∣ m` a prime. Write `B_{m-1} = N / D` and `m = p n'`.
Korselt's criterion gives `p ∤ n'` and `p - 1 ∣ m - 1`. Von Staudt-Clausen then gives `p ∥ D`
and `N ≡ -(D / p) (mod p)`. Hence `N m + D = p (N n' + D / p)` with
`N n' + D / p ≡ (D / p) (1 - n') (mod p)`. The denominator of
`F(m) = (N m + D) / m ^ 2` is therefore divisible by `p` exactly when `p ∤ n' - 1`. So
`A309132(m)` is the product of the prime factors `p` of `m` that fail the Giuga condition
`p ∣ m / p - 1`.

* `H1` (provable): for a Carmichael `m` and a prime `p ∣ m`,
  `p ∣ A309132 m ↔ ¬ p ∣ m / p - 1`.
* `H2` (open core): a Carmichael number never has exactly one prime factor failing the Giuga
  condition. If one prime factor fails, another one fails too. The case where no prime factor
  fails is Giuga's conjecture for Carmichael numbers, also open.

`main`: `A309132 m` divides `m ^ 2`, so a prime value `P` of it divides `m`. By `H1`, `P` fails
the Giuga condition, and every other prime factor `q` of `m` satisfies it, because `q ∤ P`.
This contradicts `H2`.
-/

namespace OMA.R_oeis_a309268_R1

open OMA.S_oeis_a309268

/-- Provable: the prime factors of `A309132 m` are the prime factors of `m` failing Giuga. -/
def H1 : Prop :=
  ∀ m : ℕ, IsCarmichael m → ∀ p : ℕ, p.Prime → p ∣ m → (p ∣ A309132 m ↔ ¬ p ∣ (m / p - 1))

/-- Open: a Carmichael number with one prime factor failing Giuga has a second one. -/
def H2 : Prop :=
  ∀ m : ℕ, IsCarmichael m → ∀ P : ℕ, P.Prime → P ∣ m → ¬ P ∣ (m / P - 1) →
    ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q ≠ P ∧ ¬ q ∣ (m / q - 1)

/-- `A309132 m` divides `m ^ 2`. -/
theorem A309132_dvd_sq (m : ℕ) (hm : 0 < m) : A309132 m ∣ m ^ 2 := by
  unfold A309132
  set N : ℤ := (bernoulli (m - 1)).num
  set D : ℕ := (bernoulli (m - 1)).den
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have hF : (N : ℚ) / m + (D : ℚ) / (m : ℚ) ^ 2 = Rat.divInt (N * m + D) ((m : ℤ) ^ 2) := by
    rw [Rat.divInt_eq_div]
    push_cast
    field_simp
  rw [hF]
  have h := Rat.den_dvd (N * m + D) ((m : ℤ) ^ 2)
  exact_mod_cast h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a309268.main := by
  intro h1 h2 m hm hP
  have hm0 : 0 < m := by have := hm.1; omega
  set P := A309132 m with hPdef
  have hPm : P ∣ m := hP.dvd_of_dvd_pow (A309132_dvd_sq m hm0)
  have hPfail : ¬ P ∣ (m / P - 1) := (h1 m hm P hP hPm).mp dvd_rfl
  obtain ⟨q, hq, hqm, hqP, hqfail⟩ := h2 m hm P hP hPm hPfail
  have hqdvd : q ∣ P := (h1 m hm q hq hqm).mpr hqfail
  exact hqP ((Nat.prime_dvd_prime_iff_eq hq hP).mp hqdvd)

end OMA.R_oeis_a309268_R1
