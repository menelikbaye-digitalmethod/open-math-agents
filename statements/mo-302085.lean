import Mathlib

/-! The centralizer question, https://mathoverflow.net/questions/302085.
Use the question's block embedding induced by multiplication on the basis
`1, √2` (a `Sum` of two copies of `Fin 2` indexes the four coordinates).
The formula describes the whole commutant; restricting the input to determinant
one gives the requested centralizer in `SL(4, ℝ)`.
-/
namespace OMA.S_mo_302085

open Matrix
abbrev I₂ := Fin 2
abbrev I₄ := I₂ ⊕ I₂
abbrev Quad := Zsqrtd 2

def tau (G : Matrix I₂ I₂ Quad) : Matrix I₄ I₄ ℝ :=
  fromBlocks (fun i j => (G i j).re) (fun i j => 2 * ((G i j).im : ℝ))
    (fun i j => (G i j).im) (fun i j => (G i j).re)

def scal (a : ℝ) : Matrix I₂ I₂ ℝ := Matrix.diagonal fun _ => a

theorem main : ∀ M : Matrix I₄ I₄ ℝ,
    (∀ G : Matrix I₂ I₂ Quad, G.det = 1 → M * tau G = tau G * M) ↔
    ∃ a b : ℝ, M = fromBlocks (scal a) (scal (2*b)) (scal b) (scal a) := by
  sorry

end OMA.S_mo_302085
