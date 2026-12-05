import FormalConjectures.GreensOpenProblems.«23»

-- Reduction Green23.green_23.R2 of Green's Open Problem 23
-- Credit: @max-otc
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Frantzikinakis, Klurman and Moreira, Partition regularity of Pythagorean pairs, arXiv:2309.10568.

* H1 is their theorem in ratio form: every finite colouring has a colour class that holds `x` and
  `y` with `x / y = (m² - n²) / (2mn)` for some `m > n > 0`, written here with `m = u + v`, `n = u`.
  It follows from their Theorem 1.1: divide a monochromatic Pythagorean pair by its gcd, use the
  parametrization of primitive triples, and swap `x` and `y` when `x` is the even leg.
* H2 is the elementary fact that a natural number whose product with a nonzero square is a square
  is itself a square.
* `main` multiplies the identity `(m² - n²)² + (2mn)² = (m² + n²)²` by `y²` and applies H2.
-/

namespace OMA.R_Green23_green_23_R2

/-- Frantzikinakis-Klurman-Moreira: a monochromatic pair in the ratio of the two legs of a
Pythagorean triple. -/
def H1 : Prop :=
  ∀ (k : ℕ) (c : ℕ → Fin k), ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ c x = c y ∧
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ x * (2 * (u + v) * u) = y * (v * (v + 2 * u))

/-- A natural number whose product with a nonzero square is a square is a square. -/
def H2 : Prop :=
  ∀ n b s : ℕ, 0 < b → n * b ^ 2 = s ^ 2 → IsSquare n

lemma pyth_triple (u v : ℕ) :
    (v * (v + 2 * u)) ^ 2 + (2 * (u + v) * u) ^ 2 = ((u + v) ^ 2 + u ^ 2) ^ 2 := by
  ring

theorem main : H1 → H2 → type_of% @Green23.green_23 := by
  intro h1 h2 k c
  obtain ⟨x, y, hx, hy, hc, u, v, hu, hv, hr⟩ := h1 k c
  refine ⟨x, y, hx, hy, hc, ?_⟩
  have hT := pyth_triple u v
  have hB : 0 < 2 * (u + v) * u := by positivity
  apply h2 (x ^ 2 + y ^ 2) (2 * (u + v) * u) (y * ((u + v) ^ 2 + u ^ 2)) hB
  calc (x ^ 2 + y ^ 2) * (2 * (u + v) * u) ^ 2
      = (x * (2 * (u + v) * u)) ^ 2 + y ^ 2 * (2 * (u + v) * u) ^ 2 := by ring
    _ = (y * (v * (v + 2 * u))) ^ 2 + y ^ 2 * (2 * (u + v) * u) ^ 2 := by rw [hr]
    _ = y ^ 2 * ((v * (v + 2 * u)) ^ 2 + (2 * (u + v) * u) ^ 2) := by ring
    _ = (y * ((u + v) ^ 2 + u ^ 2)) ^ 2 := by rw [hT]; ring

end OMA.R_Green23_green_23_R2
