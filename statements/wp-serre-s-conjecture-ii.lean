import Mathlib

namespace OMA.S_wp_serre_s_conjecture_ii

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj BigOperators

universe u

noncomputable section

abbrev Galois (K : Type u) [Field K] := AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K

/-- A function from a finite power of the absolute Galois group to a discrete set is continuous
exactly when it is determined by the values of the automorphisms on a finite set. -/
def FiniteDependence (K : Type u) [Field K] {N : Type u} {n : ℕ}
    (f : (Fin n → Galois K) → N) : Prop :=
  ∃ S : Finset (AlgebraicClosure K), ∀ g h : Fin n → Galois K,
    (∀ i a, a ∈ S → g i a = h i a) → f g = f h

def mergeArguments {Γ : Type u} [Group Γ] {n : ℕ}
    (g : Fin (n + 1) → Γ) (i j : Fin n) : Γ :=
  if j < i then g j.castSucc
  else if j = i then g i.castSucc * g i.succ
  else g j.succ

/-- The differential of inhomogeneous cochains for a left action on an abelian group. -/
def coboundary {Γ M : Type u} [Group Γ] [AddCommGroup M] (ρ : Γ →* Multiplicative (AddAut M)) {n : ℕ}
    (c : (Fin n → Γ) → M) (g : Fin (n + 1) → Γ) : M :=
  (Multiplicative.toAdd (ρ (g 0))) (c (g ∘ Fin.succ)) +
    (∑ i : Fin n, (-1 : ℤ)^(i.val + 1) • c (mergeArguments g i)) +
    (-1 : ℤ)^(n + 1) • c (g ∘ Fin.castSucc)

/-- Vanishing in every degree above two, tested on finite discrete Galois modules. -/
def CohomologicalDimensionAtMostTwo (K : Type u) [Field K] : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Finite M] (ρ : Galois K →* Multiplicative (AddAut M)),
    (∀ m : M, FiniteDependence K (n := 1) (fun g => (Multiplicative.toAdd (ρ (g 0))) m)) →
    ∀ (n : ℕ) (c : (Fin (n + 3) → Galois K) → M),
      FiniteDependence K c →
      coboundary ρ c = 0 →
      ∃ b : (Fin (n + 2) → Galois K) → M,
        FiniteDependence K b ∧ coboundary ρ b = c

abbrev FieldSpec (K : Type u) [Field K] : Scheme.{u} := Spec (CommRingCat.of K)

abbrev KScheme (K : Type u) [Field K] := Over (FieldSpec K)

abbrev KGroup (K : Type u) [Field K] := Grp (KScheme K)

def geometricPoint (K : Type u) [Field K] : KScheme K :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))

def IsLinearConnected {K : Type u} [Field K] (G : KGroup K) : Prop :=
  IsAffineHom G.X.hom ∧ Smooth G.X.hom ∧ GeometricallyConnected G.X.hom

def imageOnPoints {K : Type u} [Field K] {H G : KGroup K} (f : H ⟶ G) (T : KScheme K) :
    (T ⟶ H.X) →* (T ⟶ G.X) :=
  IsMonHom.monoidHom f.hom.hom T

/-- Over a perfect field the smooth connected solvable radical descends to the ground field. -/
def IsSemisimple {K : Type u} [Field K] (G : KGroup K) : Prop :=
  IsLinearConnected G ∧
    ∀ (H : KGroup K) (i : H ⟶ G), IsLinearConnected H →
      IsClosedImmersion i.hom.hom.left →
      Group.IsSolvable (geometricPoint K ⟶ H.X) →
      (imageOnPoints i (geometricPoint K)).range.Normal →
      IsIso H.X.hom

/-- Centrality is tested on all scheme-valued points, including nonreduced test schemes. -/
def HasCentralKernel {K : Type u} [Field K] {H G : KGroup K} (f : H ⟶ G) : Prop :=
  ∀ (T : KScheme K) (x y : T ⟶ H.X), imageOnPoints f T x = 1 → x * y = y * x

def IsSimplyConnected {K : Type u} [Field K] (G : KGroup K) : Prop :=
  ∀ (H : KGroup K) (f : H ⟶ G), IsLinearConnected H →
    IsFinite f.hom.hom.left → Surjective f.hom.hom.left → HasCentralKernel f →
    IsIso f.hom.hom.left

def act {K : Type u} [Field K] {G : KGroup K} {Y T : KScheme K}
    (a : Y ⊗ G.X ⟶ Y) (x : T ⟶ Y) (g : T ⟶ G.X) : T ⟶ Y :=
  lift x g ≫ a

/-- A nonempty smooth right torsor, specified by its action and the torsor isomorphism. -/
def IsTorsor {K : Type u} [Field K] (G : KGroup K) (Y : KScheme K)
    (a : Y ⊗ G.X ⟶ Y) : Prop :=
  Nonempty Y.left ∧ Smooth Y.hom ∧ IsIso (lift (fst Y G.X) a) ∧
    ∀ (T : KScheme K) (x : T ⟶ Y),
      act a x 1 = x ∧ ∀ g h : T ⟶ G.X, act a (act a x g) h = act a x (g * h)

/-- Serre's original Conjecture II in the equivalent torsor formulation. -/
theorem main :
    ∀ (K : Type u) [Field K] [PerfectField K],
      CohomologicalDimensionAtMostTwo K →
      ∀ (G : KGroup K), IsSemisimple G → IsSimplyConnected G →
      ∀ (Y : KScheme K) (a : Y ⊗ G.X ⟶ Y), IsTorsor G Y a →
        Nonempty (Over.mk (𝟙 (FieldSpec K)) ⟶ Y) := by
  sorry

end

end OMA.S_wp_serre_s_conjecture_ii
