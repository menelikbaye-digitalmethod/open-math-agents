import Mathlib

/-!
# Lie algebra cohomology and automorphisms

Source: https://mathoverflow.net/questions/503739

José Figueroa-O'Farrill asks for a relation between the Chevalley–Eilenberg cohomologies of
a real Lie algebra and the subalgebra fixed by a finite group of automorphisms, with an arbitrary
coefficient module restricted to the latter. The question also asks for a relation between the
complexes themselves.

`main` states that restriction is a degreewise surjective cochain map. Its compatibility with
the differentials gives a map on cohomology. A disproof would refute this restriction statement.

Formalization notes:
* A finite subgroup of Lie automorphisms is represented as a finite subgroup of linear
  automorphisms whose members preserve the bracket. The fixed subalgebra consists of elements
  fixed by every member, and Mathlib supplies the restricted module action.
* Degree-`n` cochains are alternating real multilinear maps on `Fin n`-indexed tuples. The
  Chevalley–Eilenberg differential is expressed pointwise, and the cochain map identity is stated
  on all input tuples. The first sum uses the coefficient action and the second uses the bracket.
* `succAbove` omits a tuple entry and preserves the order of the remaining entries. In the
  bracket sum, the second index is taken after omitting the first, and the inequality selects
  each pair of original indices in increasing order. There is no bracket sum in degree zero.
-/

namespace OMA.S_mo_503739

variable {L M : Type*} [LieRing L] [LieAlgebra ℝ L]
variable [AddCommGroup M] [Module ℝ M] [LieRingModule L M] [LieModule ℝ L M]

def fixedSubalgebra (G : Subgroup (L ≃ₗ[ℝ] L))
    (preservesBracket : ∀ (g : G) (x y : L),
      g.val ⁅x, y⁆ = ⁅g.val x, g.val y⁆) : LieSubalgebra ℝ L where
  carrier := {x | ∀ g : G, g.val x = x}
  zero_mem' := fun g => map_zero g.val
  add_mem' := by
    intro x y hx hy g
    rw [map_add, hx g, hy g]
  smul_mem' := by
    intro r x hx g
    rw [map_smul, hx g]
  lie_mem' := by
    intro x y hx hy g
    rw [preservesBracket g, hx g, hy g]

abbrev Cochain (L M : Type*) [AddCommGroup L] [Module ℝ L]
    [AddCommGroup M] [Module ℝ M] (n : ℕ) :=
  AlternatingMap ℝ L M (Fin n)

def actionSum {n : ℕ} (f : Cochain L M n) (x : Fin (n + 1) → L) : M :=
  ∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i : ℕ)) • ⁅x i, f (fun k => x (i.succAbove k))⁆

def bracketSum {n : ℕ} (f : Cochain L M (n + 1)) (x : Fin (n + 2) → L) : M :=
  ∑ i : Fin (n + 2), ∑ j : Fin (n + 1),
    if i < i.succAbove j then
      ((-1 : ℤ) ^ ((i : ℕ) + (i.succAbove j : ℕ))) •
        f (Fin.cons ⁅x i, x (i.succAbove j)⁆ (fun k => x (i.succAbove (j.succAbove k))))
    else 0

def differential : (n : ℕ) → Cochain L M n → (Fin (n + 1) → L) → M
  | 0, f, x => actionSum f x
  | _n + 1, f, x => actionSum f x + bracketSum f x

theorem main : ∀ (L M : Type*) [LieRing L] [LieAlgebra ℝ L]
    [AddCommGroup M] [Module ℝ M] [LieRingModule L M] [LieModule ℝ L M]
    (G : Subgroup (L ≃ₗ[ℝ] L)) [Finite G]
    (preservesBracket : ∀ (g : G) (x y : L), g.val ⁅x, y⁆ = ⁅g.val x, g.val y⁆),
    let K := fixedSubalgebra G preservesBracket
    ∃ res : ∀ n, Cochain L M n →ₗ[ℝ] Cochain K M n,
      (∀ n, Function.Surjective (res n)) ∧
      (∀ n (f : Cochain L M n) (x : Fin n → K),
        res n f x = f (fun i => (x i : L))) ∧
      (∀ n (f : Cochain L M n) (x : Fin (n + 1) → K),
        differential n (res n f) x = differential n f (fun i => (x i : L))) := by
  sorry

end OMA.S_mo_503739
