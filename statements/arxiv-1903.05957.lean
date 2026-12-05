import Mathlib

/-!
# The Atiyah–Sutcliffe determinant

Source: https://arxiv.org/abs/1903.05957, Conjecture 3.1.
-/

namespace OMA.S_arxiv_1903_05957

open scoped BigOperators
open Polynomial

noncomputable section

abbrev Vec3 := Fin 3 → ℝ

abbrev Configuration (n : ℕ) := {x : Fin n → Vec3 // Function.Injective x}

abbrev Edge (n : ℕ) := {p : Fin n × Fin n // p.1 ≠ p.2}

def direction {n : ℕ} (x : Configuration n) (a b : Fin n) : Vec3 :=
  let d := fun j => x.val b j - x.val a j
  fun j => d j / Real.sqrt (∑ k : Fin 3, (d k) ^ 2)

/-- Homogeneous stereographic coordinates: the affine coordinate is the second
coordinate divided by the first. The north pole is represented by `(0,-1)`. -/
def stereo (v : Vec3) : ℂ × ℂ :=
  if v 2 = 1 then (0, -1)
  else ((1 - v 2 : ℝ), (v 0 : ℂ) + (v 1 : ℂ) * Complex.I)

def linearFactor (z : ℂ × ℂ) : ℂ[X] :=
  C z.1 * X - C z.2

def bracket (z w : ℂ × ℂ) : ℂ :=
  z.2 * w.1 - w.2 * z.1

def normalizedDet {n : ℕ} (t : Fin n → Fin n → ℂ × ℂ) : ℂ :=
  let p := fun a => ∏ b ∈ Finset.univ.erase a, linearFactor (t a b)
  (Matrix.det (fun i a => (p a).coeff (n - 1 - (i : ℕ)) :
    Matrix (Fin n) (Fin n) ℂ)) /
    (∏ a : Fin n, ∏ b ∈ Finset.univ.filter (a < ·), bracket (t a b) (t b a))

def atiyahSutcliffe {n : ℕ} (x : Configuration n) : ℂ :=
  normalizedDet (fun a b => stereo (direction x a b))

inductive AngularFactor (n : ℕ)
  | dot (a b : Edge n)
  | triple (a b c : Edge n)

def AngularFactor.eval {n : ℕ} (x : Configuration n) (f : AngularFactor n) : ℝ :=
  let v := fun e : Edge n => direction x e.val.1 e.val.2
  match f with
  | .dot a b => ∑ j : Fin 3, v a j * v b j
  | .triple a b c => Matrix.det (Matrix.of ![v a, v b, v c])

def angularSum {n : ℕ} (terms : List (ℚ × List (AngularFactor n)))
    (x : Configuration n) : ℝ :=
  (terms.map fun (r, factors) => (r : ℝ) * (factors.map (AngularFactor.eval x)).prod).sum

end

/-- The asserted expansion into products of dot products and scalar triple products,
with rational coefficients independent of the configuration. -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    ∃ terms : List (ℚ × List (AngularFactor n)),
      ∀ x : Configuration n, atiyahSutcliffe x = (angularSum terms x : ℂ) := by sorry

end OMA.S_arxiv_1903_05957
