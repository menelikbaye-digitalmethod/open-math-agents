import Mathlib

/-!
# Two number-theoretic generalizations of the union-closed sets conjecture

Status: open conjecture (K. Macabre, Math.SE, September 2023), settled here: as literally stated
both conjectures hold for a trivial reason, and with the prime restricted to the primes that
divide an element of `M` both have small counterexamples.

Source: https://math.stackexchange.com/questions/4767550
Credit: @ivillar

Question. Call a set `M` of positive integers lcm-closed if `a, b ∈ M` implies
`lcm(a, b) ∈ M`. For a prime `p` write `ν_p(M) = max_{m ∈ M} ν_p(m)`, where `ν_p` is the
`p`-adic valuation. For every finite nonempty lcm-closed `M`, the asker conjectures:
* Conjecture 1: there is a prime `p` with `|M ∩ pℕ| ≥ ν_p(M) / (1 + ν_p(M)) · |M|`;
* Conjecture 2: there is a prime `p` with `∑_{m ∈ M} ν_p(m) ≥ (1/2) ν_p(M) |M|`.
Q: Do these generalizations have clear counterexamples?

Answer, which `main` states.
* As written, both conjectures hold for every `M`: a prime `p` larger than every element of `M`
  gives `0` on both sides (the asker notes that `M = {1}` is allowed for exactly this reason).
* The intended reading takes `p` among the primes dividing some element of `M`, i.e. with
  `ν_p(M) ≥ 1` (for square-free `M` this restriction is automatic in the original Frankl form).
  Then both fail: `M = {1, 4}` violates Conjecture 1 (`1 < (2/3) · 2`), and `M = {1, 2, 8}`
  violates Conjecture 2 (`0 + 1 + 3 < (1/2) · 3 · 3`).

Formalization notes:
* `M : Finset ℕ`; `IsLcmClosed M` says `M` is nonempty, its elements are positive, and it is
  closed under `Nat.lcm`.
* `nu p M = M.sup (padicValNat p)` is `ν_p(M)`; `M ∩ pℕ` is `M.filter (p ∣ ·)`.
* The inequalities are compared in `ℚ`.
-/

namespace OMA.S_mse_4767550

/-- `M` is a finite nonempty lcm-closed set of positive integers. -/
def IsLcmClosed (M : Finset ℕ) : Prop :=
  M.Nonempty ∧ (∀ m ∈ M, 0 < m) ∧ ∀ a ∈ M, ∀ b ∈ M, Nat.lcm a b ∈ M

/-- `ν_p(M)`, the largest `p`-adic valuation of an element of `M`. -/
def nu (p : ℕ) (M : Finset ℕ) : ℕ := M.sup (fun m => padicValNat p m)

/-- The inequality of Conjecture 1 for the prime `p`. -/
def Conj1At (M : Finset ℕ) (p : ℕ) : Prop :=
  ((nu p M : ℚ) / (1 + nu p M)) * M.card ≤ ((M.filter (fun m => p ∣ m)).card : ℚ)

/-- The inequality of Conjecture 2 for the prime `p`. -/
def Conj2At (M : Finset ℕ) (p : ℕ) : Prop :=
  (1 / 2 : ℚ) * nu p M * M.card ≤ ∑ m ∈ M, (padicValNat p m : ℚ)

theorem main :
    (∀ M, IsLcmClosed M → ∃ p, p.Prime ∧ Conj1At M p) ∧
    (∀ M, IsLcmClosed M → ∃ p, p.Prime ∧ Conj2At M p) ∧
    (∃ M, IsLcmClosed M ∧ ∀ p, p.Prime → 0 < nu p M → ¬ Conj1At M p) ∧
    (∃ M, IsLcmClosed M ∧ ∀ p, p.Prime → 0 < nu p M → ¬ Conj2At M p) := by
  sorry

end OMA.S_mse_4767550
