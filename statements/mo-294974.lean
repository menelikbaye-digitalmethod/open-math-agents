import Mathlib

/-! # Is there a big open cell analogue for parabolic subgroups?
https://mathoverflow.stackexchange.com/questions/294974

Bruhat-data formulation on rational points. The inputs for the proof are the minimal-parabolic big cell, the standard actions of the ambient and Levi longest elements on roots, and uniqueness in the characterization from the question. Elements acting on roots are in the torus normalizer; its kernel on roots is contained in the parabolic. -/
namespace OMA.S_mo_294974

def cell {G : Type*} [Group G] (P : Subgroup G) (w : G) : Set G :=
  {g | ∃ p q : P, g = (p : G) * w * (q : G)}

theorem main : ∀ {G R : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (B P N : Subgroup G) (act : N →* Equiv.Perm R) (neg : R → R)
    (Δ θ pos : Set R) (long levi w : N),
    B ≤ P → θ ⊆ Δ → (∀ n ∈ act.ker, (n : G) ∈ P) →
    (levi : G) ∈ P → IsOpen (cell B (long : G)) →
    (∀ a ∈ Δ, act long (neg a) ∈ Δ) →
    (∀ a ∈ pos, ∃ b ∈ pos, act long a = neg b) →
    (∀ a ∈ θ, ∃ b ∈ θ, act levi a = neg b) →
    (∀ a ∈ Δ \ θ, act levi a ∈ pos) →
    (∀ n : N, (∀ a ∈ θ, act n a ∈ Δ) →
      (∀ a ∈ Δ \ θ, ∃ b ∈ pos, act n a = neg b) → act n = act w) →
    IsOpen (cell P (w : G)) := by
  sorry

end OMA.S_mo_294974
