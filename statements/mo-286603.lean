import Mathlib

/-!
# Cup product on flat fiber bundles vs cup product on the corresponding Serre spectral sequence

Source: https://mathoverflow.net/questions/286603
Credit: @evnsnclr
Asker: ort96
-/

namespace OMA.S_mo_286603

open scoped Simplicial
open SimplexCategory

def IsClosedManifold (X : Type) [TopologicalSpace X] (d : ℕ) : Prop :=
  CompactSpace X ∧ T2Space X ∧ SecondCountableTopology X ∧
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d)) X)

def IsFlatBundle (F : Type) [TopologicalSpace F]
    {E B : Type} [TopologicalSpace E] [TopologicalSpace B] (π : C(E, B)) : Prop :=
  ∃ e : B → Bundle.Trivialization F (⇑π),
    (∀ b, b ∈ (e b).baseSet) ∧
    ∀ i j, IsLocallyConstant
      (fun b : ((e i).baseSet ∩ (e j).baseSet : Set B) ↦ (e i).coordChange (e j) b.val)

abbrev Simplex (X : Type) [TopologicalSpace X] (n : ℕ) :=
  C(stdSimplex ℝ (Fin (n + 1)), X)

abbrev Cochains (X : Type) [TopologicalSpace X] (n : ℕ) :=
  Simplex X n → ℚ

noncomputable def simplexMap {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) :
    C(stdSimplex ℝ (Fin (m + 1)), stdSimplex ℝ (Fin (n + 1))) :=
  ⟨stdSimplex.map f, stdSimplex.continuous_map f⟩

noncomputable def coboundary {X : Type} [TopologicalSpace X] (n : ℕ) :
    Cochains X n →ₗ[ℚ] Cochains X (n + 1) where
  toFun c σ := ∑ i : Fin (n + 2), (-1 : ℚ) ^ i.val *
    c (σ.comp (simplexMap (SimplexCategory.δ i).toOrderHom))
  map_add' c d := by
    funext σ
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' r c := by
    funext σ
    simp [Finset.mul_sum, mul_left_comm]

noncomputable def coboundaries (X : Type) [TopologicalSpace X] (n : ℕ) :
    Submodule ℚ (Cochains X n) :=
  match n with
  | Nat.zero => ⊥
  | Nat.succ k => LinearMap.range (coboundary (X := X) k)

noncomputable def cup {X : Type} [TopologicalSpace X] {m n : ℕ}
    (a : Cochains X m) (b : Cochains X n) : Cochains X (m + n) :=
  fun σ ↦
    a (σ.comp (simplexMap (fun i ↦ ⟨i.val, by omega⟩))) *
    b (σ.comp (simplexMap (fun i ↦ ⟨m + i.val, by omega⟩)))

def OverLowerSkeleton {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (π : C(E, B)) {n : ℕ} (p : ℕ) (σ : Simplex E n) : Prop :=
  ∃ k < p, ∃ (τ : Simplex B k) (f : ⦋n⦌ ⟶ ⦋k⦌),
    π.comp σ = τ.comp (simplexMap f.toOrderHom)

noncomputable def serreStep {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (π : C(E, B)) (n p : ℕ) : Submodule ℚ (Cochains E n ⧸ coboundaries E n) :=
  Submodule.map (coboundaries E n).mkQ
    (LinearMap.ker (coboundary (X := E) n) ⊓
      ⨅ σ : {σ : Simplex E n // OverLowerSkeleton π p σ},
        LinearMap.ker (LinearMap.proj σ.val : Cochains E n →ₗ[ℚ] ℚ))

noncomputable abbrev nextStep {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (π : C(E, B)) (n p : ℕ) : Submodule ℚ (serreStep π n p) :=
  Submodule.comap (serreStep π n p).subtype (serreStep π n (p + 1))

abbrev EInfinity {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (π : C(E, B)) (p q : ℕ) :=
  serreStep π (p + q) p ⧸ nextStep π (p + q) p

structure SerreSplitting {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (π : C(E, B)) where
  lift (p q : ℕ) : EInfinity π p q →ₗ[ℚ] serreStep π (p + q) p
  rightInverse (p q : ℕ) (a : EInfinity π p q) :
    (nextStep π (p + q) p).mkQ (lift p q a) = a

/--
For a flat bundle of closed manifolds, can two pieces of the limiting Serre page have
a nonzero cup product in the top degree of the total space with base degrees summing
below the base dimension and fiber degrees summing above the fiber dimension?
This is the second paragraph of https://mathoverflow.net/questions/286603 by ort96.

The opening sentence supplies the manifold and flatness conventions. Closed manifolds
are compact Hausdorff second-countable topological manifolds with charts in real
Euclidean space, so the dimensions count real coordinates and the manifolds have
empty boundary. Flatness means the bundle has trivializations whose fiber changes on
each overlap are locally constant as functions to the homeomorphisms of the fiber.

For the rational cohomology in the first paragraph we use singular cochains and the
alternating face coboundary. The cocycle classes are represented inside the quotient
of all cochains by coboundaries. The Serre filtration comes from pulling back the
skeleta of the singular simplicial set of the base. Its step p is the image of
cocycles vanishing on simplices over the base skeleton in dimensions less than p.
The term EInfinity in bidegree (p, q) is the successive quotient in total degree p + q,
with p and q natural numbers as in the first-quadrant Serre spectral sequence.

The isomorphism (*) in the first paragraph is a choice of rational linear splitting
of this filtration. The statement quantifies existentially over one such splitting,
used for both factors, as in https://mathoverflow.net/a/288870. Linear sections of
the successive quotients give this isomorphism since the filtration in each degree
is finite. The second paragraph asks for the product in the total space, computed
using the front and back faces of a singular simplex on cocycles lifting the two classes.
Their product represents a nonzero class exactly when it is outside the coboundaries.

Controls run in Python. For Lawson's sphere product, the dimensions (4, 2, 2)
and bidegrees (0, 2), (0, 2) pass all three degree tests. In the rational ring
with x² = y² = 0, the fiber generator lifts as y or x + y, with top coefficient
0 or 2 respectively when squared. The mapping-torus bidegrees (0, 1), (0, 1)
with dimensions (3, 2, 1) fail the top-degree and fiber-degree tests.
On the six simplices of a triangulated 3-torus cube, the signed boundary cancels
modulo integer translations. With the base in the first coordinate, the ordered
coordinate products (2, 2, 3) and (2, 2, 3) + (2, 1, 3) evaluate to 0 and −1.

Not stated here: The mapping-torus and nonflat sphere-bundle examples motivate the
degree and flatness requirements and do not ask separate questions.
-/
theorem main :
    ∃ (E F B : Type) (tE : TopologicalSpace E) (tF : TopologicalSpace F)
      (tB : TopologicalSpace B) (dE dF dB : ℕ),
      IsClosedManifold E dE ∧ IsClosedManifold F dF ∧ IsClosedManifold B dB ∧
      ∃ π : C(E, B), IsFlatBundle F π ∧
      ∃ (s : SerreSplitting π) (p q p' q' : ℕ),
        p + q + p' + q' = dE ∧ p + p' < dB ∧ dF < q + q' ∧
        ∃ (a : EInfinity π p q) (b : EInfinity π p' q')
          (x : Cochains E (p + q)) (y : Cochains E (p' + q')),
          coboundary (p + q) x = 0 ∧ coboundary (p' + q') y = 0 ∧
          (coboundaries E (p + q)).mkQ x = (s.lift p q a).val ∧
          (coboundaries E (p' + q')).mkQ y = (s.lift p' q' b).val ∧
          cup x y ∉ coboundaries E ((p + q) + (p' + q')) := by
  sorry

end OMA.S_mo_286603

