import Mathlib

/-! # Minimal normal graph
https://mathoverflow.net/questions/397300

Use normal exponential (Fermi) coordinates `(x¹,x²,t)`, so the ambient
metric is `dt² + hᵢⱼ(x,t) dxⁱ dxʲ`. The equation is local and is evaluated
at `(x,f(x))`. We state it in terms of the coordinate jets at an arbitrary
such point; neither the global assumptions nor `∂ₜh(x,0)=0` are needed
for the local calculation.
-/
namespace OMA.S_mo_397300
noncomputable section
abbrev I := Fin 2
abbrev V := I → ℝ
abbrev H := I → I → ℝ

/-- Horizontal components of the ambient connection, with the output
index lowered, on the coordinate tangent vectors to the graph. Here `D k i j`
is `∂ₖ hᵢⱼ` at fixed normal coordinate and `B i j` is `∂ₜ hᵢⱼ`. -/
def lower (D : I → H) (B : H) (p : V) (i j k : I) : ℝ :=
  (D i j k + D j i k - D k i j + p i * B j k + p j * B i k) / 2

/-- The induced metric of the graph in the coordinate tangent basis. -/
def induced (h : H) (p : V) (i j : I) : ℝ := h i j + p i * p j

def det (g : H) : ℝ := g 0 0 * g 1 1 - g 0 1 * g 1 0

def adj (g : H) (i j : I) : ℝ :=
  if i = 0 then (if j = 0 then g 1 1 else -g 0 1)
  else (if j = 0 then -g 1 0 else g 0 0)

/-- The trace of the ambient acceleration of the graph is tangent to it.
The inputs `A i j` are the horizontal and `q i j - B i j / 2` the normal-coordinate
components of the ambient covariant derivative of its coordinate tangent fields.
The trace of the second fundamental form is the normal projection of this trace. -/
def GraphMinimal (h B : H) (p : V) (q : H) (A : I → I → V) : Prop :=
  let g := induced h p
  let c : H := fun i j => adj g i j / det g
  ∃ v : V,
    (∀ k, (∑ i, ∑ j, c i j * A i j k) = v k) ∧
    (∑ i, ∑ j, c i j * (q i j - B i j / 2)) = ∑ k, p k * v k

/-- In Fermi coordinates the normal graph is minimal exactly when
`g_f^{ij} (fᵢⱼ - (∂ₜhᵢⱼ)/2 - (h^{kℓ} f_ℓ) lowerᵢⱼₖ) = 0`.
We clear the positive determinant of the graph metric in the equation. -/
theorem main : ∀ (h B : H) (D : I → H) (p : V) (q : H)
    (A : I → I → V) (w : V),
    (∀ i j, h i j = h j i) → 0 < h 0 0 → 0 < det h →
    (∀ i j k, (∑ l, h k l * A i j l) = lower D B p i j k) →
    (∀ k, (∑ l, h k l * w l) = p k) →
    (GraphMinimal h B p q A ↔
      (∑ i, ∑ j, adj (induced h p) i j *
        (q i j - B i j / 2 - ∑ k, w k * lower D B p i j k)) = 0) := by
  sorry
end
end OMA.S_mo_397300
