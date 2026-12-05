import Mathlib

/-! # The Conway Normal Form and decreasing indices
Source: https://mathoverflow.net/questions/514585 -/

namespace OMA.S_mo_514585

/-- Agreement at the scale of the positive monomial `m`. -/
def Small {K : Type*} [Field K] [LinearOrder K] (e : ℝ →+* K)
    (z m : K) : Prop := ∀ t : ℝ, 0 < t → |z| < e t * m

/-- The reals in the lower part of Conway's coefficient cut. -/
def Lower {K : Type*} [Field K] [LinearOrder K] (e : ℝ →+* K)
    (z m : K) : Set ℝ := {r | e r * m ≤ z}

/-- Numbers having the already specified coefficients. -/
def Prefix {K I : Type*} [Field K] [LinearOrder K] [LT I]
    (e : ℝ →+* K) (p : I → K) (c : I → ℝ) (m : I → K) (i : I) : Set K :=
  {z | ∀ j < i, Small e (z - p j - e (c j) * m j) (m j)}

/-- Conway's decreasing-index step, in ordered-field form. The monomial map
`w` has the omega-map domination property. `p i` is the simplest number
having the earlier coefficients; only its agreement with that prefix is
needed, so simplicity can be any preorder. `I` can in particular be any
ordinal segment of stages, retaining just the nonzero-remainder stages. -/
theorem main :
    ∀ {K E I : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      [LinearOrder E] [LinearOrder I] (e : ℝ →+* K) (w : E → K)
      (simpler : K → K → Prop) (x : K) (p : I → K) (c : I → ℝ) (y : I → E),
      StrictMono e → (∀ a, 0 < w a) →
      (∀ a b, a < b → Small e (w a) (w b)) →
      (∀ i, ∃ l u : ℝ, 0 < l ∧ e l * w (y i) ≤ |x - p i| ∧
        |x - p i| ≤ e u * w (y i)) →
      (∀ i, c i = sSup (Lower e (x - p i) (w (y i)))) →
      (∀ i, p i ∈ Prefix e p c (w ∘ y) i ∧
        ∀ z ∈ Prefix e p c (w ∘ y) i, simpler (p i) z) →
      (∀ i, x ∈ Prefix e p c (w ∘ y) i) ∧
      (∀ i, Small e (x - p i - e (c i) * w (y i)) (w (y i))) ∧
      StrictAnti y := by sorry

end OMA.S_mo_514585
