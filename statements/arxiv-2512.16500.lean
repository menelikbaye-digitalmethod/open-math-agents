import Mathlib

/-!
# Surjective precomposition reflects the ensemble filtration

S. S. Podkorytov, *Homotopy similarity of maps. Strong similarity*, Lemma 3.2.
https://arxiv.org/abs/2512.16500

An ensemble is a finite integer linear combination of based continuous maps.
The filtration tests whether all restrictions to subspaces with fewer than s non-basepoint
points vanish. We enumerate the tested points by finite tuples. Every finite subspace
arises this way, and the value at the basepoint is fixed.
-/

namespace OMA.S_arxiv_2512_16500

variable {X X' Y : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]

abbrev BasedMap (x₀ : X) (y₀ : Y) := {f : C(X, Y) // f x₀ = y₀}

/-- Precomposition on based continuous maps. -/
def precompose {x₀ : X} {x₀' : X'} {y₀ : Y} (k : BasedMap x₀' x₀) :
    BasedMap x₀ y₀ → BasedMap x₀' y₀ :=
  fun f => ⟨f.val.comp k.val, by
    change f.val (k.val x₀') = y₀
    rw [k.property, f.property]⟩

/-- The s-th stage of the filtration, expressed by testing finite restrictions. -/
def filtration (x₀ : X) (y₀ : Y) (s : ℕ) : Set (BasedMap x₀ y₀ →₀ ℤ) :=
  {v | ∀ n < s, ∀ p : Fin n → X, v.mapDomain (fun f i => f.val (p i)) =
    (0 : (Fin n → Y) →₀ ℤ)}

theorem main : ∀ (X X' Y : Type*) [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace Y] [CompactSpace X] [T2Space X] [CompactSpace X'] [T2Space X']
    {x₀ : X} {x₀' : X'} {y₀ : Y} (k : BasedMap x₀' x₀),
    Function.Surjective k.val → ∀ s : ℕ,
    filtration x₀ y₀ s = Finsupp.mapDomain (precompose k) ⁻¹' filtration x₀' y₀ s := by
  sorry

end OMA.S_arxiv_2512_16500
