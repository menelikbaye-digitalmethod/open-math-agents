import Mathlib

namespace OMA.S_arxiv_2412_04288

universe u

noncomputable def stageLabels (n : ℕ) : Finset ℤ :=
  Finset.Icc (-((n : ℤ) + 1)) (-1) ∪ Finset.Icc 1 ((n : ℤ) + 1)

def Coordinate (n : ℕ) :=
  {s : Finset ℤ // s ⊆ stageLabels n ∧ s.card = n + 1}

def extendCoordinate {n : ℕ} (s : Coordinate n) : Coordinate (n + 1) := by
  have hfresh : (n : ℤ) + 2 ∉ s.val := by
    intro hs
    have hlabel := s.property.1 hs
    simp [stageLabels] at hlabel
    omega
  refine ⟨insert ((n : ℤ) + 2) s.val, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_insert.mp hi with hnew | hold
    · subst i
      simp [stageLabels]
      omega
    · have hlabel := s.property.1 hold
      simp [stageLabels] at hlabel ⊢
      omega
  · rw [Finset.card_insert_of_notMem hfresh, s.property.2]

abbrev StagePolynomial (k : Type u) [Field k] (n : ℕ) :=
  MvPolynomial (Coordinate n) k

abbrev AmbientPolynomial (k : Type u) [Field k] :=
  MvPolynomial (Σ n, Coordinate n) k

variable {k : Type u} [Field k]

noncomputable def genericMinors (n : ℕ) :
    StagePolynomial k n →+* MvPolynomial (Fin (n + 1) × ℤ) k :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun s =>
    Matrix.det fun i j : Fin (n + 1) =>
      MvPolynomial.X (i, s.val.orderIsoOfFin s.property.2 j)

noncomputable def liftStage (n : ℕ) : StagePolynomial k n →+* AmbientPolynomial k :=
  (MvPolynomial.rename (R := k) (fun s : Coordinate n =>
    (⟨n, s⟩ : Σ m, Coordinate m))).toRingHom

def definingRelations (k : Type u) [Field k] : Set (AmbientPolynomial k) :=
  {f | (∃ (n : ℕ) (p : StagePolynomial k n),
      genericMinors n p = 0 ∧ f = liftStage n p) ∨
    ∃ (n : ℕ) (s : Coordinate n),
      f = MvPolynomial.X ⟨n, s⟩ - MvPolynomial.X ⟨n + 1, extendCoordinate s⟩}

abbrev AffineInfiniteGrassmannian (k : Type u) [Field k] :=
  {x : PrimeSpectrum (AmbientPolynomial k) // definingRelations k ⊆ (x.asIdeal : Set _)}

def SupportedOn (g : Equiv.Perm ℤ) (n : ℕ) : Prop :=
  ∀ i, i ∉ stageLabels n → g i = i

def permuteCoordinate {n : ℕ} (g : Equiv.Perm ℤ) (hg : SupportedOn g n) (s : Coordinate n) :
    Coordinate n := by
  refine ⟨s.val.map g.toEmbedding, ?_, by rw [Finset.card_map, s.property.2]⟩
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
  change g j ∈ stageLabels n
  by_contra hnot
  have hfix : g j = j := g.injective (hg (g j) hnot)
  exact hnot (hfix.symm ▸ s.property.1 hj)

noncomputable def permuteStage {n : ℕ} (g : Equiv.Perm ℤ) (hg : SupportedOn g n) :
    StagePolynomial k n →+* StagePolynomial k n :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun s =>
    let ordered := s.val.orderIsoOfFin s.property.2
    let inversions := (Finset.univ.filter fun ij : Fin (n + 1) × Fin (n + 1) =>
      ij.1 < ij.2 ∧ g (ordered ij.2) < g (ordered ij.1)).card
    MvPolynomial.C ((-1 : k) ^ inversions) * MvPolynomial.X (permuteCoordinate g hg s)

def PermutationRelates (g : Equiv.Perm ℤ) (bound : ℕ)
    (x y : AffineInfiniteGrassmannian k) : Prop :=
  ∀ (n : ℕ) (_ : bound ≤ n) (hstage : SupportedOn g n) (f : StagePolynomial k n),
    liftStage n f ∈ y.val.asIdeal ↔
      liftStage n (permuteStage g hstage f) ∈ x.val.asIdeal

def PermutationStable (S : Set (AffineInfiniteGrassmannian k)) : Prop :=
  ∀ (g : Equiv.Perm ℤ) (bound : ℕ) (x y : AffineInfiniteGrassmannian k),
    SupportedOn g bound → PermutationRelates g bound x y → (x ∈ S ↔ y ∈ S)

/-- Draisma's topological Matroid Minor Conjecture, Conjecture 2.6. -/
theorem main :
    ∀ (k : Type u) [Field k] (chain : ℕ → Set (AffineInfiniteGrassmannian k)),
      Antitone chain → (∀ n, IsClosed (chain n) ∧ PermutationStable (chain n)) →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n → chain n = chain N := by
  sorry

end OMA.S_arxiv_2412_04288
