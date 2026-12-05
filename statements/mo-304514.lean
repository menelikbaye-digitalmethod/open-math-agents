import Mathlib

/-! # Modular S-matrix for an extended affine Lie algebra
https://mathoverflow.net/questions/304514

Use the simple coroots as coordinates, and allow an extra fixed Cartan
coordinate (the degree direction in affine type). `q` indexes the cycles
of the diagram automorphism: equivalently, its fibers are the node orbits.
-/
namespace OMA.S_mo_304514

variable {I J : Type} [Fintype I] [DecidableEq J]

def invariantCartan (q : I → J) (v : I → ℂ) : Prop :=
  ∀ i k, q i = q k → v i = v k

def orbitCartan (q : I → J) (v : I → ℂ) : J → ℂ :=
  fun j => ∑ i : I, if q i = j then v i else 0

def evalWeight {K : Type} [Fintype K] (a v : K → ℂ) : ℂ := ∑ i, a i * v i

def dominant {K : Type} (a : K → ℂ) : Prop := ∀ i, ∃ n : ℕ, a i = n

theorem main :
    ∀ (I J : Type) [Fintype I] [Fintype J] [DecidableEq J]
      (q : I → J), Function.Surjective q →
    (∀ v : I → ℂ, invariantCartan q v → ∀ i : I,
      orbitCartan q v (q i) = (∑ k : I, if q k = q i then (1 : ℂ) else 0) * v i) ∧
    (∀ w : J → ℂ, ∃! v : I → ℂ, invariantCartan q v ∧ orbitCartan q v = w) ∧
    (∀ (b : J → ℂ) (d : ℂ), ∃! a : I → ℂ,
      invariantCartan q a ∧
      ∀ (v : I → ℂ), invariantCartan q v → ∀ t : ℂ,
        evalWeight a v + d * t = evalWeight b (orbitCartan q v) + d * t) ∧
    (∀ b : J → ℂ, dominant (b ∘ q) ↔ dominant b) ∧
    (∀ a : I → ℂ, dominant a →
      (invariantCartan q a ↔ ∃! b : J → ℂ, dominant b ∧ a = b ∘ q)) := by sorry

end OMA.S_mo_304514
