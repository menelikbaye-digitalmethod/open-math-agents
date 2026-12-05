import Mathlib

/-!
# Edge-vertex inequality EV ≥ 4^(n-1)

Source: https://mathoverflow.net/questions/508539
Credit: @JeremyDevs

Question (MathOverflow 508539, 2026). Show that for any set `A ⊂ {0,1}^n` of half size
`2^{n-1}` we have `E V ≥ 4^{n-1}`. Here `E` denotes the edge boundary of `A`, i.e. the number of
edges between `A` and its complement, and `V` denotes the inner vertex boundary, i.e. the number
of points in `A` having at least one neighbor outside `A`. (The inequality follows from a
corollary in a recent paper; the asker looks for a direct proof.)

`main` states the inequality.

Conventions:
* The cube `{0,1}^n` is `Fin n → Bool`; two points are neighbors when they differ in exactly one
  coordinate (`Adj`). `n ≥ 1` is assumed so that `2^{n-1}` makes sense.
* `E` counts the pairs `(x, y)` with `x ∈ A`, `y ∉ A`, `x` adjacent to `y` (each boundary edge
  once); `V` counts the `x ∈ A` having a neighbor outside `A`.
-/

namespace OMA.S_mo_508539

/-- Two points of the cube are neighbors when they differ in exactly one coordinate. -/
def Adj {n : ℕ} (x y : Fin n → Bool) : Prop :=
  (Finset.univ.filter (fun i => x i ≠ y i)).card = 1

open Classical in
/-- The edge boundary: number of edges between `A` and its complement. -/
noncomputable def E {n : ℕ} (A : Finset (Fin n → Bool)) : ℕ :=
  ((A ×ˢ Aᶜ).filter (fun p => Adj p.1 p.2)).card

open Classical in
/-- The inner vertex boundary: number of points of `A` with a neighbor outside `A`. -/
noncomputable def V {n : ℕ} (A : Finset (Fin n → Bool)) : ℕ :=
  (A.filter (fun x => ∃ y, y ∉ A ∧ Adj x y)).card

/-- For `A ⊂ {0,1}^n` with `|A| = 2^{n-1}`: `E · V ≥ 4^{n-1}`. -/
theorem main : ∀ (n : ℕ) (A : Finset (Fin n → Bool)), 1 ≤ n → A.card = 2 ^ (n - 1) →
    4 ^ (n - 1) ≤ E A * V A := by
  sorry

end OMA.S_mo_508539
