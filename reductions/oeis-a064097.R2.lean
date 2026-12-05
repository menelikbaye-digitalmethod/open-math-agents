import OMAStatements.S_oeis_a064097
import Mathlib

-- Reduction oeis-a064097.R2 of OEIS A064097 (bounds for a quasi-logarithm)
-- Credit: @DataCraftsmanAU

/-!
# A064097: the upper bound reduces to the inductive step at primes

`a(1) = 0`, `a(p) = 1 + a(p - 1)` for primes `p`, `a(nm) = a(n) + a(m)` for `n, m > 1`. The
conjecture is `floor (log₂ n) ≤ a(n) < (5/2) log n` for `n > 1`. `R1` splits off the lower bound;
this reduction splits the open upper bound into the two steps a strong induction on `n` needs.

* `H2` (provable): the composite step. `a (u * v) = a u + a v` and `log u + log v = log (u * v)`,
  so the bound at `u` and `v` gives the bound at `u * v`. No prime theory is used.
* `H1` (the open core): the step at a prime. `a p = 1 + a (p - 1)`, and the induction hypothesis
  buys only `(5/2) * log (p - 1)`, while `1 + (5/2) * log (p - 1) < (5/2) * log p` is false for
  every `p` (it asks `1 < (5/2) * log (p / (p - 1))`). So the `+1` has to be paid for out of the
  factorisation of `p - 1`, and that is the whole content of the conjecture.

`main` proves the lower bound itself (`lower`, from `n ≤ 2 ^ a n`), so the two hypotheses carry
exactly the upper bound, and `main` closes by strong induction with `H1` at primes and `H2` at
products.
-/

namespace OMA.R_oeis_a064097_R2

open Real

/-- The inductive step at a prime: the whole difficulty of the conjecture. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, (∀ p : ℕ, p.Prime → a p = 1 + a (p - 1)) →
    ∀ p : ℕ, p.Prime → (∀ m : ℕ, 1 < m → m < p → (a m : ℝ) < 5 / 2 * log m) →
      (a p : ℝ) < 5 / 2 * log p

/-- The inductive step at a product. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, (∀ n m : ℕ, 1 < n → 1 < m → a (n * m) = a n + a m) →
    ∀ u v : ℕ, 1 < u → 1 < v → (a u : ℝ) < 5 / 2 * log u → (a v : ℝ) < 5 / 2 * log v →
      (a (u * v) : ℝ) < 5 / 2 * log (u * v)

/-- `n ≤ 2 ^ a n`: additivity makes `2 ^ a` multiplicative, and a prime costs a factor of two. -/
lemma power_bound (a : ℕ → ℕ) (h1 : a 1 = 0) (hp : ∀ p : ℕ, p.Prime → a p = 1 + a (p - 1))
    (hm : ∀ n m : ℕ, 1 < n → 1 < m → a (n * m) = a n + a m) (n : ℕ) : n ≤ 2 ^ a n := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  by_cases q : n.Prime
  · have := q.two_le
    have := ih (n - 1) (by omega)
    rw [hp n q, pow_add]
    omega
  obtain g | g := le_or_gt n 1
  · interval_cases n <;> simp [h1]
  obtain ⟨d, ⟨c, rfl⟩, e, f⟩ := Nat.exists_dvd_of_not_prime2 g q
  rw [hm d c e (by nlinarith), pow_add]
  exact Nat.mul_le_mul (ih d f) (ih c (by nlinarith))

/-- The lower bound `floor (log₂ n) ≤ a n`. -/
lemma lower (a : ℕ → ℕ) (h1 : a 1 = 0) (hp : ∀ p : ℕ, p.Prime → a p = 1 + a (p - 1))
    (hm : ∀ n m : ℕ, 1 < n → 1 < m → a (n * m) = a n + a m) {n : ℕ} (hn : 1 < n) :
    Nat.log 2 n ≤ a n :=
  (Nat.log_mono_right (power_bound a h1 hp hm n)).trans (Nat.log_pow one_lt_two _).le

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a064097.main := by
  intro h1 h2 a ha hp hm n hn
  refine ⟨lower a ha hp hm hn, ?_⟩
  induction n using Nat.strong_induction_on with | _ n ih =>
  by_cases q : n.Prime
  · exact h1 a hp n q fun m h1m _ => ih m (by omega) h1m
  obtain ⟨d, ⟨c, rfl⟩, e, f⟩ := Nat.exists_dvd_of_not_prime2 (by omega) q
  rw [Nat.cast_mul]
  exact h2 a hm d c e (by nlinarith) (ih d (by nlinarith) e) (ih c (by nlinarith) (by nlinarith))

end OMA.R_oeis_a064097_R2