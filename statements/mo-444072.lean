import Mathlib

/-!
# Oda's strong factorization conjecture for smooth fans

Source: https://mathoverflow.net/questions/444072

This states the smooth toric strong factorization problem discussed in the question.
Two finite smooth fans in the same lattice whose supports agree should have a common
fan obtained from each by a finite sequence of smooth star subdivisions. Each cone is
represented by its set of primitive ray generators. Smoothness means those vectors
extend to a basis of the lattice.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_444072

abbrev Lattice (d : ℕ) := Fin d → ℤ

abbrev Rays (d : ℕ) := Finset (Lattice d)

/-- The real cone spanned by a finite set of lattice vectors. -/
def cone {d : ℕ} (a : Rays d) : Set (Fin d → ℝ) :=
  {x | ∃ w : (v : Lattice d) → ℝ, (∀ v ∈ a, 0 ≤ w v) ∧
    x = ∑ v ∈ a, w v • (fun j => (v j : ℝ))}

/-- A finite collection of smooth cones, closed under faces and meeting along common faces. -/
def IsSmoothFan {d : ℕ} (F : Finset (Rays d)) : Prop :=
  F.Nonempty ∧
  (∀ a ∈ F, ∃ b : Module.Basis (Fin d) ℤ (Lattice d), (↑a : Set (Lattice d)) ⊆ Set.range b) ∧
  (∀ a ∈ F, ∀ b ⊆ a, b ∈ F) ∧
  (∀ a ∈ F, ∀ b ∈ F, cone a ∩ cone b = cone (a ∩ b))

/-- The union of the cones in a fan. -/
def support {d : ℕ} (F : Finset (Rays d)) : Set (Fin d → ℝ) :=
  {x | ∃ a ∈ F, x ∈ cone a}

/-- Insert the ray given by the sum of the generators of the center cone. Each containing
cone is replaced by the cones obtained by omitting one center generator, and all their faces. -/
def StarSubdivision {d : ℕ} (F H : Finset (Rays d)) : Prop :=
  ∃ a ∈ F, 2 ≤ a.card ∧
    ∀ c, c ∈ H ↔
      (c ∈ F ∧ ¬ a ⊆ c) ∨
      ∃ b ∈ F, a ⊆ b ∧ ∃ v ∈ a, c ⊆ insert (∑ w ∈ a, w) (b.erase v)

theorem main :
    ∀ (d : ℕ) (F G : Finset (Rays d)),
      IsSmoothFan F → IsSmoothFan G → support F = support G →
        ∃ H, IsSmoothFan H ∧ Relation.ReflTransGen StarSubdivision F H ∧
          Relation.ReflTransGen StarSubdivision G H := by
  sorry

end OMA.S_mo_444072
