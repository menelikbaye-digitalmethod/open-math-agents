import Mathlib

/-!
# Fixed-point-free compositions of chord reflections on convex bodies

Source: https://mathoverflow.net/questions/389307
Credit: @petepp2

Let `K ⊂ ℝⁿ` (`n ≥ 2`) be a centrally symmetric convex body. A direction `u` is admissible if every
line `x + ℝu` with `x ∈ ∂K` meets `∂K` in at most two points. Then `θ_u : ∂K → ∂K` sends `x` to the
other point of `∂K ∩ (x + ℝu)`, or to `x` if there is none. This is a weak form of a problem from
the Lviv Scottish Book.

Are there admissible directions `u₁, …, u_m` such that `θ_{u_m} ∘ ⋯ ∘ θ_{u₁}` has no fixed point
on `∂K`? For `n = 2` this holds with `m = 2`; the open case is `n ≥ 3`.

We encode `θ_u(x) = y` as a relation and state the positive answer for every such body.
-/

namespace OMA.S_mo_389307

/-- Euclidean space `ℝⁿ`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The direction `u` is admissible for `K`. -/
def Admissible {n : ℕ} (K : Set (E n)) (u : E n) : Prop :=
  u ≠ 0 ∧ ∀ x ∈ frontier K, {y ∈ frontier K | ∃ t : ℝ, y = x + t • u}.ncard ≤ 2

/-- `θ_u(x) = y`. -/
def Theta {n : ℕ} (K : Set (E n)) (u x y : E n) : Prop :=
  y ∈ frontier K ∧ (∃ t : ℝ, y = x + t • u) ∧
    (y ≠ x ∨ ∀ z ∈ frontier K, (∃ t : ℝ, z = x + t • u) → z = x)

/-- MathOverflow 389307: some composition of chord reflections has no fixed point on `∂K`. -/
theorem main : ∀ (n : ℕ) (K : Set (E n)), 2 ≤ n → Convex ℝ K → IsCompact K →
    (interior K).Nonempty → (∀ x ∈ K, -x ∈ K) →
    ∃ (m : ℕ) (u : Fin m → E n), 1 ≤ m ∧ (∀ i, Admissible K (u i)) ∧
      ∀ x : Fin (m + 1) → E n, x 0 ∈ frontier K →
        (∀ i : Fin m, Theta K (u i) (x i.castSucc) (x i.succ)) → x (Fin.last m) ≠ x 0 := by
  sorry

end OMA.S_mo_389307
