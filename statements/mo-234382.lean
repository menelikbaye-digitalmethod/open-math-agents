import Mathlib

namespace OMA.S_mo_234382

abbrev Simplex (k : ℕ) := ↥(stdSimplex ℝ (Fin k))

def face {n : ℕ} (i : Fin (n + 1)) (x : Simplex n) : Simplex (n + 1) :=
  ⟨i.insertNth (0 : ℝ) x.val, by
    constructor
    · intro j
      refine i.succAboveCases ?_ (fun k => ?_) j
      · simp
      · simpa using x.property.1 k
    · rw [Fin.sum_univ_succAbove _ i]
      simpa using x.property.2⟩

/-- A singular chain is given by its signed occurrences (repeating a simplex
according to its multiplicity). A matching certifies that it is a cycle.
For zero-dimensional chains the formal faces are empty, so no cancellation
condition is imposed. -/
structure Matching {X : Type*} [TopologicalSpace X] {n : ℕ} {I : Type}
    (ε : I → Bool) (f : I → C(Simplex (n+1), X)) where
  mate : I × Fin (n+1) → I × Fin (n+1)
  involutive : Function.Involutive mate
  cancels : ∀ a, 0 < n →
    (if ε (mate a).1 then (1 : ℤ) else -1) * (-1) ^ (mate a).2.val =
      -((if ε a.1 then (1 : ℤ) else -1) * (-1) ^ a.2.val)
  agrees : ∀ a x, f a.1 (face a.2 x) = f (mate a).1 (face (mate a).2 x)

inductive FaceRel {X : Type*} [TopologicalSpace X] {n : ℕ} {I : Type}
    {ε : I → Bool} {f : I → C(Simplex (n+1), X)} (p : Matching ε f) :
    (I × Simplex (n+1)) → (I × Simplex (n+1)) → Prop
  | glue (a : I × Fin (n+1)) (x : Simplex n) :
      FaceRel p (a.1, face a.2 x) ((p.mate a).1, face (p.mate a).2 x)

abbrev Realization {X : Type*} [TopologicalSpace X] {n : ℕ} {I : Type}
    {ε : I → Bool} {f : I → C(Simplex (n+1), X)} (p : Matching ε f) := Quot (FaceRel p)

inductive Seam {X : Type*} [TopologicalSpace X] {n : ℕ} {I : Type}
    {ε : I → Bool} {f : I → C(Simplex (n+1), X)} (p q : Matching ε f) :
    (Realization p × unitInterval ⊕ Realization q × unitInterval) →
    (Realization p × unitInterval ⊕ Realization q × unitInterval) → Prop
  | glue (a : I × Simplex (n+1)) :
      Seam p q (.inl (Quot.mk (FaceRel p) a, 1)) (.inr (Quot.mk (FaceRel q) a, 1))

abbrev Bordism {X : Type*} [TopologicalSpace X] {n : ℕ} {I : Type}
    {ε : I → Bool} {f : I → C(Simplex (n+1), X)} (p q : Matching ε f) := Quot (Seam p q)

abbrev Collar := {t : unitInterval // t ≠ 1}

/--
Title: Relation between representations of homology class
Source: https://mathoverflow.net/questions/234382

A collared prism bordism between arbitrary two cancelling-face gluings of the
same signed singular cycle in any space. Prisms have their side faces matched
by the two given matchings on the respective halves, and their middle faces
are glued occurrence by occurrence. Singularities at lower-dimensional faces
are allowed: no manifold assumption is made on the quotients. The two open
collars are disjoint, have the prescribed end maps, and the map to the target
is constant along the prism direction on each occurrence.
-/
theorem main :
    ∀ (X : Type*) [TopologicalSpace X] (n : ℕ) (I : Type) [Fintype I]
      (ε : I → Bool) (f : I → C(Simplex (n+1), X)) (p q : Matching ε f),
      letI : TopologicalSpace I := ⊥
      let L : Realization p × Collar → Bordism p q :=
        fun z => Quot.mk (Seam p q) (.inl (z.1, z.2.val))
      let R : Realization q × Collar → Bordism p q :=
        fun z => Quot.mk (Seam p q) (.inr (z.1, z.2.val))
      CompactSpace (Bordism p q) ∧ Topology.IsOpenEmbedding L ∧
        Topology.IsOpenEmbedding R ∧ Disjoint (Set.range L) (Set.range R) ∧
        ∃ F : C(Bordism p q, X), ∀ (i : I) (x : Simplex (n+1)) (t : unitInterval),
          F (Quot.mk (Seam p q) (.inl (Quot.mk (FaceRel p) (i,x), t))) = f i x ∧
          F (Quot.mk (Seam p q) (.inr (Quot.mk (FaceRel q) (i,x), t))) = f i x := by
  sorry

end OMA.S_mo_234382
