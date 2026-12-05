import Mathlib

namespace OMA.S_wp_weight_monodromy_conjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.Functor CategoryTheory.Functor.IsDenseSubsite Opposite
open scoped AlgebraicGeometry Padic TensorProduct

noncomputable section

abbrev FieldSpec (K : Type) [Field K] : Scheme.{0} :=
  Spec (CommRingCat.of K)

def geometricMap (K : Type) [Field K] : FieldSpec (AlgebraicClosure K) ⟶ FieldSpec K :=
  Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))

abbrev GeometricFiber {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ FieldSpec K) :=
  pullback f (geometricMap K)

abbrev Galois (K : Type) [Field K] :=
  AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K

/-- The scheme automorphism defined by transport of the geometric base point. -/
def IsGeometricAutomorphism {K : Type} [Field K] {X : Scheme.{0}}
    (f : X ⟶ FieldSpec K) (σ : Galois K) (e : GeometricFiber f ≅ GeometricFiber f) : Prop :=
  e.hom ≫ pullback.fst f (geometricMap K) = pullback.fst f (geometricMap K) ∧
    e.hom ≫ pullback.snd f (geometricMap K) =
      pullback.snd f (geometricMap K) ≫ Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom)

/-- Postcomposing objects of the pro-étale site with a scheme automorphism. -/
def siteRebase (X : Scheme.{0}) (e : X ≅ X) : X.ProEt ⥤ X.ProEt where
  obj U := Scheme.ProEt.mk (U.hom ≫ e.hom)
  map {U V} g := MorphismProperty.Over.homMk g.left (by
    change g.left ≫ (V.hom ≫ e.hom) = U.hom ≫ e.hom
    have hg : g.left ≫ V.hom = U.hom :=
      MorphismProperty.Over.w (P := @WeaklyEtale) (Q := ⊤) (X := X) (A := U) (B := V) g
    exact (Category.assoc g.left V.hom e.hom).symm.trans
      (congrArg (fun f : U.left ⟶ X => f ≫ e.hom) hg))
  map_id U := by
    apply MorphismProperty.Over.Hom.ext
    rfl
  map_comp g h := by
    apply MorphismProperty.Over.Hom.ext
    rfl

abbrev IntegralCoefficient (X : Scheme.{0}) (ℓ : ℕ) [Fact ℓ.Prime] :
    Sheaf (Scheme.ProEt.topology X) Ab.{1} :=
  (sheafCompose _ AddCommGrpCat.uliftFunctor.{1}).obj (X.ellAdicSheaf ℓ)

abbrev ConstantIntegerSheaf (X : Scheme.{0}) : Sheaf (Scheme.ProEt.topology X) Ab.{1} :=
  (constantSheaf (Scheme.ProEt.topology X) Ab.{1}).obj (AddCommGrpCat.of (ULift.{1} ℤ))

/-- Coefficient multiplication on the continuous ℓ-adic functions, passed to
cohomology by the functoriality of Ext in the coefficient sheaf. -/
def IsCohomologyScalarAction (X : Scheme.{0}) (ℓ i : ℕ) [Fact ℓ.Prime]
    (S : ℤ_[ℓ] →+* AddMonoid.End (X.EllAdicCohomology ℓ i)) : Prop :=
  ∀ r : ℤ_[ℓ], ∃ m : IntegralCoefficient X ℓ ⟶ IntegralCoefficient X ℓ,
    (∀ (U : X.ProEt) (s : ULift.{1} C(U.left, ℤ_[ℓ])) (x : U.left),
      let out : ULift.{1} C(U.left, ℤ_[ℓ]) := m.hom.app (op U) s
      out.down x = r * s.down x) ∧
    ∀ ξ : X.EllAdicCohomology ℓ i, S r ξ = Sheaf.H.map m i ξ

/-- The action on Ext obtained by the exact rebase functor and the canonical
identifications of its constant and continuous coefficient sheaves. -/
def IsCohomologyPullback (X : Scheme.{0}) (ℓ i : ℕ) [Fact ℓ.Prime] (e : X ≅ X)
    (A : AddMonoid.End (X.EllAdicCohomology ℓ i)) : Prop :=
  let J := Scheme.ProEt.topology X
  let G := siteRebase X e
  ∃ hd : G.IsDenseSubsite J J,
    letI := hd
    let P := G.sheafPushforwardContinuous Ab.{1} J J
    ∃ (he : P.IsEquivalence) (ha : P.Additive)
      (hf : PreservesFiniteLimits P) (hc : PreservesFiniteColimits P),
      letI := he
      letI := ha
      letI := hf
      letI := hc
      ∃ (T : X.ProEt) (ht : IsTerminal T) (ht' : IsTerminal (G.obj T)),
        let Z := ConstantIntegerSheaf X
        let Q := IntegralCoefficient X ℓ
        let a : Z ≅ P.obj Z :=
          (equivCommuteConstant' J Ab.{1} J G ht ht').app (AddCommGrpCat.of (ULift.{1} ℤ))
        ∃ b : P.obj Q ≅ Q,
          (∀ (U : X.ProEt) (s : ULift.{1} C(U.left, ℤ_[ℓ])) (x : U.left),
            let z : (P.obj Q).obj.obj (op U) := s
            let out : ULift.{1} C(U.left, ℤ_[ℓ]) := b.hom.hom.app (op U) z
            out.down x = s.down x) ∧
          ∀ ξ : X.EllAdicCohomology ℓ i,
            A ξ = ((Ext.mk₀ a.hom).comp (P.mapExtAddHom Z Q i ξ) (zero_add i)).comp
              (Ext.mk₀ b.hom) (add_zero i)

/-- The ultrametric norm on an algebraic closure of a complete discretely
valued field, extending the given field norm. -/
structure LocalData (K : Type) [NormedField K] where
  p : ℕ
  exponent : ℕ
  prime : p.Prime
  positive_exponent : 0 < exponent
  uniformizer : K
  positive_uniformizer_norm : 0 < ‖uniformizer‖
  uniformizer_norm_lt_one : ‖uniformizer‖ < 1
  discrete : ∀ x : K, x ≠ 0 → ∃ z : ℤ, ‖x‖ = ‖uniformizer‖ ^ z
  extendedNorm : AlgebraicClosure K → ℝ
  norm_zero : extendedNorm 0 = 0
  norm_one : extendedNorm 1 = 1
  norm_pos : ∀ x, x ≠ 0 → 0 < extendedNorm x
  norm_mul : ∀ x y, extendedNorm (x * y) = extendedNorm x * extendedNorm y
  ultrametric : ∀ x y, extendedNorm (x + y) ≤ max (extendedNorm x) (extendedNorm y)
  extension : ∀ x : K, extendedNorm (algebraMap K (AlgebraicClosure K) x) = ‖x‖
  residue_size : ∃ s : Setoid {x : K // ‖x‖ ≤ 1},
    (∀ x y, s.r x y ↔ ‖x.val - y.val‖ < 1) ∧
      Finite (Quotient s) ∧ Nat.card (Quotient s) = p ^ exponent

def LocalData.IsInertia {K : Type} [NormedField K] (D : LocalData K) (σ : Galois K) : Prop :=
  ∀ x, D.extendedNorm x ≤ 1 → D.extendedNorm (σ x - x) < 1

def LocalData.IsGeometricFrobenius {K : Type} [NormedField K] (D : LocalData K)
    (σ : Galois K) : Prop :=
  ∀ x, D.extendedNorm x ≤ 1 → D.extendedNorm ((σ x) ^ (D.p ^ D.exponent) - x) < 1

abbrev Coordinates (ℓ d : ℕ) [Fact ℓ.Prime] := Fin d → ℚ_[ℓ]

def unipotentPart {ℓ d : ℕ} [Fact ℓ.Prime]
    (A : Coordinates ℓ d ≃ₗ[ℚ_[ℓ]] Coordinates ℓ d) :
    Module.End ℚ_[ℓ] (Coordinates ℓ d) :=
  A.toLinearMap - LinearMap.id

/-- The filtration centered at zero, with monodromy lowering indices by two.
The last clauses express the isomorphisms between opposite graded pieces. -/
def IsMonodromyFiltration {ℓ d : ℕ} [Fact ℓ.Prime]
    (N : Module.End ℚ_[ℓ] (Coordinates ℓ d))
    (M : ℤ → Submodule ℚ_[ℓ] (Coordinates ℓ d)) : Prop :=
  Monotone M ∧ (∃ lo hi : ℤ, M lo = ⊥ ∧ M hi = ⊤) ∧
  (∀ j x, x ∈ M j → N x ∈ M (j - 2)) ∧
  ∀ k : ℕ,
    (∀ x ∈ M (k : ℤ), (N ^ k) x ∈ M (-(k : ℤ))) ∧
    (∀ x ∈ M (k : ℤ), (N ^ k) x ∈ M (-(k : ℤ) - 1) ↔ x ∈ M ((k : ℤ) - 1)) ∧
    (∀ y ∈ M (-(k : ℤ)), ∃ x ∈ M (k : ℤ), y - (N ^ k) x ∈ M (-(k : ℤ) - 1))

abbrev Grade {ℓ d : ℕ} [Fact ℓ.Prime]
    (M : ℤ → Submodule ℚ_[ℓ] (Coordinates ℓ d)) (j : ℤ) :=
  (M j) ⧸ (M (j - 1)).comap (M j).subtype

/-- The eigenvalue is algebraic over the rational numbers and every complex
conjugate has absolute value given by the weight. -/
def IsWeilNumber (ℓ : ℕ) [Fact ℓ.Prime] (q : ℕ) (w : ℤ)
    (α : AlgebraicClosure ℚ_[ℓ]) : Prop :=
  ∃ P : Polynomial ℚ, P.Monic ∧ Irreducible P ∧
    P.eval₂ (algebraMap ℚ (AlgebraicClosure ℚ_[ℓ])) α = 0 ∧
    ∀ z : ℂ, P.eval₂ (algebraMap ℚ ℂ) z = 0 → ‖z‖ = (q : ℝ) ^ ((w : ℝ) / 2)

def IsPureOnGrade {ℓ d : ℕ} [Fact ℓ.Prime]
    (M : ℤ → Submodule ℚ_[ℓ] (Coordinates ℓ d)) (j : ℤ)
    (A : Coordinates ℓ d ≃ₗ[ℚ_[ℓ]] Coordinates ℓ d) (q : ℕ) (w : ℤ) : Prop :=
  ∃ F : Module.End ℚ_[ℓ] (Grade M j),
    (∀ x : M j, ∃ y : M j, y.val = A x.val ∧
      F ((Submodule.mkQ ((M (j - 1)).comap (M j).subtype)) x) =
        (Submodule.mkQ ((M (j - 1)).comap (M j).subtype)) y) ∧
    ∀ α : AlgebraicClosure ℚ_[ℓ],
      F.charpoly.eval₂ (algebraMap ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) α = 0 →
        IsWeilNumber ℓ q w α

/-- One unipotent inertia element of maximal ranks generates the same
monodromy filtration as the logarithm from the local monodromy theorem. -/
def HasPureMonodromy {K : Type} [NormedField K] (D : LocalData K)
    (ℓ i d : ℕ) [Fact ℓ.Prime]
    (ρ : Galois K →* (Coordinates ℓ d ≃ₗ[ℚ_[ℓ]] Coordinates ℓ d)) : Prop :=
  ∃ σ : Galois K, D.IsInertia σ ∧ IsNilpotent (unipotentPart (ρ σ)) ∧
    (∀ τ : Galois K, D.IsInertia τ → IsNilpotent (unipotentPart (ρ τ)) → ∀ k : ℕ,
      Module.finrank ℚ_[ℓ] (LinearMap.range (unipotentPart (ρ τ) ^ k)) ≤
        Module.finrank ℚ_[ℓ] (LinearMap.range (unipotentPart (ρ σ) ^ k))) ∧
    ∃ M : ℤ → Submodule ℚ_[ℓ] (Coordinates ℓ d),
      IsMonodromyFiltration (unipotentPart (ρ σ)) M ∧
      (∀ (τ : Galois K) (j : ℤ) (x : Coordinates ℓ d), x ∈ M j → ρ τ x ∈ M j) ∧
      ∀ φ : Galois K, D.IsGeometricFrobenius φ → ∀ j : ℤ,
        IsPureOnGrade M j (ρ φ) (D.p ^ D.exponent) ((i : ℤ) + j)

/-- A finite-dimensional presentation of geometric cohomology with its
coefficient action and the representation induced by the base-field automorphisms. -/
def HasGeometricPureMonodromy {K : Type} [NormedField K] (D : LocalData K)
    {X : Scheme.{0}} (f : X ⟶ FieldSpec K) (ℓ i : ℕ) [Fact ℓ.Prime] : Prop :=
  let Y := GeometricFiber f
  let H := Y.EllAdicCohomology ℓ i
  ∃ S : ℤ_[ℓ] →+* AddMonoid.End H, IsCohomologyScalarAction Y ℓ i S ∧
    letI : Module ℤ_[ℓ] H := Module.compHom H S
    ∃ (d : ℕ) (B : (ℚ_[ℓ] ⊗[ℤ_[ℓ]] H) ≃ₗ[ℚ_[ℓ]] Coordinates ℓ d)
      (ρ : Galois K →* (Coordinates ℓ d ≃ₗ[ℚ_[ℓ]] Coordinates ℓ d)),
      (∀ σ : Galois K, ∃ (e : Y ≅ Y) (A : AddMonoid.End H),
        IsGeometricAutomorphism f σ e ∧ IsCohomologyPullback Y ℓ i e A ∧
        ∀ (r : ℚ_[ℓ]) (ξ : H), ρ σ (B (r ⊗ₜ[ℤ_[ℓ]] ξ)) =
          B (r ⊗ₜ[ℤ_[ℓ]] (A ξ))) ∧
      HasPureMonodromy D ℓ i d ρ

/-- Deligne's conjecture on geometric ℓ-adic cohomology of a smooth proper
variety over a nonarchimedean local field. -/
theorem main : ∀ (K : Type) [NormedField K] [CompleteSpace K] (D : LocalData K)
    (X : Scheme.{0}) (f : X ⟶ FieldSpec K), Smooth f → IsProper f →
    ∀ (ℓ i : ℕ) [Fact ℓ.Prime], ℓ ≠ D.p → HasGeometricPureMonodromy D f ℓ i := by
  sorry

end

end OMA.S_wp_weight_monodromy_conjecture
