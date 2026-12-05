import Mathlib

/-!
# Maximum number of Hamilton paths in a tournament: Paley tournaments

Source: https://mathoverflow.net/questions/415359
Credit: @petepp2

Let `h_max(n)` be the maximum number of Hamilton paths in a tournament on `n` vertices (OEIS
A038375: `1, 1, 3, 5, 15, 45, 189, 661, 3357, 15745, 95095`). The extremal tournaments for
`n = 7` and `n = 11` are the Paley tournaments, and the poser writes that it seems highly
plausible that the Paley tournament always has the maximum number of Hamilton paths whenever it
exists.

We state this for prime orders `p ≡ 3 (mod 4)`: the Paley tournament on `ℤ/p` (with `x → y` iff
`y - x` is a non-zero square; this is a tournament since `-1` is a non-square) has at least as many
Hamilton paths as any tournament on `p` vertices. A Hamilton path is a permutation `σ` of the
vertices with `σ k → σ (k+1)` for all `k`.
-/

namespace OMA.S_mo_415359

/-- `T` is a tournament on `Fin n`. -/
def IsTournament {n : ℕ} (T : Fin n → Fin n → Prop) : Prop :=
  (∀ x, ¬ T x x) ∧ ∀ x y, x ≠ y → (T x y ↔ ¬ T y x)

/-- The number of Hamilton paths of `T`. -/
noncomputable def hamPaths {n : ℕ} (T : Fin n → Fin n → Prop) : ℕ :=
  Nat.card {σ : Equiv.Perm (Fin n) //
    ∀ (k : ℕ) (h : k + 1 < n), T (σ ⟨k, by omega⟩) (σ ⟨k + 1, h⟩)}

/-- The Paley tournament on `Fin p ≃ ℤ/p`. -/
def paley (p : ℕ) (x y : Fin p) : Prop :=
  x ≠ y ∧ IsSquare (((y : ℕ) : ZMod p) - ((x : ℕ) : ZMod p))

/-- MathOverflow 415359: for primes `p ≡ 3 (mod 4)`, the Paley tournament maximizes the number of
Hamilton paths among tournaments on `p` vertices. -/
theorem main : ∀ p : ℕ, p.Prime → p % 4 = 3 →
    ∀ T : Fin p → Fin p → Prop, IsTournament T → hamPaths T ≤ hamPaths (paley p) := by
  sorry

end OMA.S_mo_415359
