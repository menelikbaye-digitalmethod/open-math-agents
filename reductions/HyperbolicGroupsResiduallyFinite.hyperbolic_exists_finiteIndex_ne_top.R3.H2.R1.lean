import OMAReductions.R_HyperbolicGroupsResiduallyFinite_hyperbolic_exists_finiteIndex_ne_top_R3
import Mathlib

/-!
# Absorbing one generator in a hyperbolic quotient

Credit: @csjune

The geometric input only puts one prescribed element into a subgroup image.
The products of a fixed pair in opposite orders serve as two points to keep
distinct. This lets us repeat the construction through a finite generating
set. Olshanskii's quotient theorem, in the form of Theorem 4.6 of Minasyan,
Osin and Witzel, supplies the geometric input on paper.
-/

namespace OMA.R_HyperbolicGroupsResiduallyFinite_hyperbolic_exists_finiteIndex_ne_top_R3_H2_R1

/-- A torsion-free virtually cyclic group is abelian. -/
def H1 : Prop :=
  ∀ (A : Type) [Group A], (∀ (a : A) (n : ℕ), 0 < n → a ^ n = 1 → a = 1) →
    (∃ K : Subgroup A, K.FiniteIndex ∧ IsCyclic K) → ∀ a b : A, a*b = b*a

/-- One-element filling with a protected noncommuting pair. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Group.IsHyperbolic G],
    (∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1) →
    ∀ (H : Subgroup G), (¬ ∃ K : Subgroup H, K.FiniteIndex ∧ IsCyclic K) →
    ∀ (x : G) (a b : H), a*b ≠ b*a →
      ∃ (Q : Type) (_ : Group Q) (_ : Group.IsHyperbolic Q) (f : G →* Q),
        Function.Surjective f ∧ (∀ (q : Q) (n : ℕ), 0 < n → q ^ n = 1 → q = 1) ∧
        f x ∈ H.map f ∧ f a * f b ≠ f b * f a

lemma noncommuting_free :
    FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 ≠ FreeGroup.of 1 * FreeGroup.of 0 := by
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let f := FreeGroup.lift (fun j : Fin 2 => if j = 0 then a else b)
  intro eq
  have h := congrArg f eq
  simp [f] at h
  have different : a*b ≠ b*a := by decide
  exact different h

lemma fill_finite (abelian : H1) (fill : H2)
    {G P : Type} [Group G] [Group P] [Group.IsHyperbolic G]
    (torsion : ∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1)
    (i : P →* G) (a b : P) (different : i a * i b ≠ i b * i a) (s : Finset G) :
    ∃ (Q : Type) (_ : Group Q) (_ : Group.IsHyperbolic Q) (f : G →* Q),
      Function.Surjective f ∧ (∀ (q : Q) (n : ℕ), 0 < n → q ^ n = 1 → q = 1) ∧
      (∀ g ∈ s, f g ∈ (f.comp i).range) ∧ f (i a)*f (i b) ≠ f (i b)*f (i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨G, inferInstance, inferInstance, MonoidHom.id G, fun y => ⟨y,rfl⟩,
      torsion, by simp, different⟩
  | @insert x s _ ih =>
    obtain ⟨Q, hGroup, hHyp, f, onto, tf, old, pair⟩ := ih
    let H := (f.comp i).range
    let u : H := ⟨f (i a), a, rfl⟩
    let v : H := ⟨f (i b), b, rfl⟩
    have uv : u*v ≠ v*u := fun h => pair (congrArg Subtype.val h)
    have notVC : ¬ ∃ K : Subgroup H, K.FiniteIndex ∧ IsCyclic K := by
      intro cyclic
      apply uv
      apply abelian H _ cyclic u v
      intro z n pos h
      exact Subtype.ext (tf z n pos (congrArg Subtype.val h))
    obtain ⟨R, hGroupR, hHypR, t, ontoT, tfR, hit, kept⟩ := fill Q tf H notVC (f x) u v uv
    refine ⟨R, hGroupR, hHypR, t.comp f, ontoT.comp onto, tfR, ?_, kept⟩
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | prev
    · obtain ⟨h, ⟨w, hw⟩, he⟩ := hit
      exact ⟨w, (congrArg t hw).trans he⟩
    · obtain ⟨w, hw⟩ := old g prev
      exact ⟨w, congrArg t hw⟩

theorem main : H1 → H2 →
    OMA.R_HyperbolicGroupsResiduallyFinite_hyperbolic_exists_finiteIndex_ne_top_R3.H2 := by
  intro abelian fill G hGroup hHyp tf i injective
  let a := FreeGroup.of (0 : Fin 2)
  let b := FreeGroup.of (1 : Fin 2)
  have distinct : i a * i b ≠ i b * i a := by
    intro h
    apply noncommuting_free
    exact injective (by simpa only [map_mul] using h)
  obtain ⟨s, hs⟩ := Group.fg_def.mp (inferInstance : Group.FG G)
  obtain ⟨Q, hGroupQ, hHypQ, f, onto, _, inside, kept⟩ := fill_finite abelian fill tf i a b distinct s
  have all : (⊤ : Subgroup G) ≤ (f.comp i).range.comap f := by
    rw [← hs, Subgroup.closure_le]
    exact fun g hg => inside g hg
  refine ⟨Q, hGroupQ, hHypQ, nontrivial_of_ne _ _ kept, f, ?_⟩
  intro q
  obtain ⟨g,rfl⟩ := onto q
  exact all (Subgroup.mem_top g)

end OMA.R_HyperbolicGroupsResiduallyFinite_hyperbolic_exists_finiteIndex_ne_top_R3_H2_R1
