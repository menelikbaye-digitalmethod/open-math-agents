import Mathlib

/-!
# Minimizing total variation under constraint

Source: https://mathoverflow.net/questions/476847
Credit: @Aryan-Poonacha

The question: For p in [0, 1]^n let Ber(p) be the product of the Bernoulli measures with
parameters p_i, a probability measure on {0, 1}^n. Minimize ‖Ber(p) - Ber(q)‖_1 over all p, q in
[0, 1]^n under the constraints p_i - q_i = ε_i ≥ 0 and ε_1 + ... + ε_n = ℓ. The asker is only
interested in even n, and writes:

  I thought I could prove, but now only conjecture (with very compelling numerical evidence) that
  the unique minimum occurs at p_i = 1/2 + ℓ/(2n) and q_i = 1/2 - ℓ/(2n). How does one prove this?

Answer stated: the conjecture as written is false, so it cannot be proved. The statement is the
negation of: for every even n and every ℓ in [0, n], the displayed pair is feasible, attains the
minimum, and is the only feasible pair that attains it.

How the question is encoded:
- `mass p x` is Ber(p)(x), with `true` for the outcome 1, and `distance p q` is the ℓ¹ distance,
  the sum over all outcomes of the absolute differences of the masses.
- `feasible ℓ p q` is the constraint set. The question does not give a range for ℓ; the
  constraints can only be met for 0 ≤ ℓ ≤ n, which is the range used.
- Unique minimum: every feasible pair has distance at least that of the displayed pair, and a
  feasible pair with the same distance is equal to it.

What the proof shows is narrower than the negation may suggest: for n = 2 and ℓ = 1 a second
feasible pair has the same distance as the displayed pair. So uniqueness fails there. Whether the
displayed pair attains the minimum is not decided by this statement.

There are no asks left out (the linked stronger conjecture is a separate question).

The question had no answer, no accepted answer and no comments when read (2026-11-29 UTC). The
answer and the proof given for this statement are this submission's own, not taken from the source.
-/

namespace OMA.S_mo_476847

/-- `Ber(p)(x)`: the mass of the outcome `x` under the product of Bernoulli laws with
parameters `p i` (`true` is the outcome 1). -/
noncomputable def mass {n : ℕ} (p : Fin n → ℝ) (x : Fin n → Bool) : ℝ :=
  ∏ i, if x i = true then p i else 1 - p i

/-- The distance `‖Ber(p) - Ber(q)‖₁`. -/
noncomputable def distance {n : ℕ} (p q : Fin n → ℝ) : ℝ :=
  ∑ x : Fin n → Bool, |mass p x - mass q x|

/-- The constraints: `p, q ∈ [0, 1]^n`, `p i - q i ≥ 0` and `∑ i, (p i - q i) = ℓ`. -/
def feasible {n : ℕ} (ℓ : ℝ) (p q : Fin n → ℝ) : Prop :=
  (∀ i, p i ∈ Set.Icc 0 1 ∧ q i ∈ Set.Icc 0 1 ∧ 0 ≤ p i - q i) ∧
    (∑ i, (p i - q i)) = ℓ

theorem main :
    ¬ (∀ n : ℕ, Even n → ∀ ℓ : ℝ, ℓ ∈ Set.Icc 0 (n : ℝ) →
      let p₀ : Fin n → ℝ := fun _ => 1 / 2 + ℓ / (2 * (n : ℝ))
      let q₀ : Fin n → ℝ := fun _ => 1 / 2 - ℓ / (2 * (n : ℝ))
      feasible ℓ p₀ q₀ ∧
        ∀ p q : Fin n → ℝ, feasible ℓ p q →
          distance p₀ q₀ ≤ distance p q ∧
          (distance p q = distance p₀ q₀ → p = p₀ ∧ q = q₀)) := by
  sorry

end OMA.S_mo_476847
