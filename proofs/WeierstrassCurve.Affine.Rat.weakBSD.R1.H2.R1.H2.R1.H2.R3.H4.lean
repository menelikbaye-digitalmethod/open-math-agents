import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3
import Mathlib

/-! Finiteness of the first dyadic Tate–Shafarevich layer by two-descent. -/

namespace BSDContinuousCohomology

open CategoryTheory ContRepresentation TopRep

variable {k G : Type*} [Ring k] [Group G] [TopologicalSpace k]
  [TopologicalSpace G] [IsTopologicalGroup G]

theorem differential01 (X : TopRep k G) (σ : (homogeneousCochains X).X 0)
    (u v : G) : ((d X 1).hom σ.val) u v = σ.val v - σ.val u := by
  rfl

theorem differential12 (X : TopRep k G) (σ : (homogeneousCochains X).X 1)
    (u v w : G) :
    ((d X 2).hom σ.val) u v w = σ.val v w - (σ.val u w - σ.val u v) := by
  rfl

theorem diagonal_invariance (X : TopRep k G) (σ : (homogeneousCochains X).X 1)
    (g u v : G) : σ.val (g * u) (g * v) = X.ρ g (σ.val u v) := by
  have eq := DFunLike.ext_iff.1 (DFunLike.ext_iff.1 (σ.property g) (g * u)) (g * v)
  simpa using eq.symm

theorem bundled_cocycle_identity (X : TopRep k G) (σ : (homogeneousCochains X).X 1)
    (hσ : σ ∈ ((homogeneousCochains X).d 1 2).hom.ker) (u v w : G) :
    σ.val u w = σ.val u v + σ.val v w := by
  have eq := congrArg (fun τ : (homogeneousCochains X).X 2 => τ.val u v w)
    (LinearMap.mem_ker.mp hσ)
  change (((homogeneousCochains X).d 1 2).hom σ).val u v w = 0 at eq
  rw [homogeneousCochains.d_apply, differential12, sub_eq_zero] at eq
  simpa [add_comm] using (eq_sub_iff_add_eq.mp eq).symm

theorem bundled_evaluate_cocycle (X : TopRep k G) (σ : (homogeneousCochains X).X 1)
    (hσ : σ ∈ ((homogeneousCochains X).d 1 2).hom.ker) (g h : G) :
    σ.val 1 (g * h) = σ.val 1 g + X.ρ g (σ.val 1 h) := by
  rw [bundled_cocycle_identity X σ hσ 1 g (g * h)]
  simpa using congrArg (σ.val 1 g + ·) (diagonal_invariance X σ g 1 h)

theorem bundled_evaluate_boundary (X : TopRep k G) (τ : (homogeneousCochains X).X 0)
    (g : G) : ((d X 1).hom τ.val) 1 g = X.ρ g (τ.val 1) - τ.val 1 := by
  rw [differential01]
  have eq := DFunLike.ext_iff.1 (τ.property g) g
  simpa using congrArg (· - τ.val 1) eq.symm

def bundle (X : TopRep k G) (F : C(G × G, X))
    (hF : ∀ g u v : G, F (g * u, g * v) = X.ρ g (F (u, v))) :
    (homogeneousCochains X).X 1 := by
  refine ⟨F.curry, ?_⟩
  rw [ContRepresentation.mem_invariants]
  intro g
  ext u v
  change X.ρ g (F (g⁻¹ * u, g⁻¹ * v)) = F (u, v)
  simpa using (hF g (g⁻¹ * u) (g⁻¹ * v)).symm

theorem bundle_mem_ker (X : TopRep k G) (F : C(G × G, X))
    (hF : ∀ g u v : G, F (g * u, g * v) = X.ρ g (F (u, v)))
    (hc : ∀ u v w : G, F (u, w) = F (u, v) + F (v, w)) :
    bundle X F hF ∈ ((homogeneousCochains X).d 1 2).hom.ker := by
  apply LinearMap.mem_ker.mpr
  apply Subtype.ext
  change (((homogeneousCochains X).d 1 2).hom (bundle X F hF)).val = 0
  rw [homogeneousCochains.d_apply]
  ext u v w
  change ((d X 2).hom (bundle X F hF).val) u v w = 0
  rw [differential12]
  change F (v, w) - (F (u, w) - F (u, v)) = 0
  rw [hc u v w]
  abel

end BSDContinuousCohomology


namespace BSDContinuousCohomology

open CategoryTheory

variable {k : Type*} [Ring k] [TopologicalSpace k]

abbrev quotientData (S : ShortComplex (TopModuleCat k)) : S.LeftHomologyData :=
  ⟨_, _, _, _, _, TopModuleCat.isLimitKer _, by simp, TopModuleCat.isColimitCoker _⟩

noncomputable def cycleClass (S : ShortComplex (TopModuleCat k)) :
    TopModuleCat.ker S.g ⟶ S.homology :=
  CategoryStruct.comp (quotientData S).π (quotientData S).homologyIso.inv

theorem cycleClass_surjective (S : ShortComplex (TopModuleCat k)) :
    Function.Surjective (cycleClass S) :=
  (ConcreteCategory.bijective_of_isIso (quotientData S).homologyIso.inv).2.comp
    (TopModuleCat.cokerπ_surjective _)

theorem cycleClass_eq_zero_iff (S : ShortComplex (TopModuleCat k))
    (z : TopModuleCat.ker S.g) :
    cycleClass S z = 0 ↔ ∃ x : S.X₁, S.f x = z.val := by
  let D := quotientData S
  have hz : cycleClass S z = 0 ↔ D.π z = 0 := by
    change D.homologyIso.inv (D.π z) = 0 ↔ D.π z = 0
    rw [← show D.homologyIso.inv 0 = 0 from map_zero D.homologyIso.inv.hom]
    exact (ConcreteCategory.bijective_of_isIso D.homologyIso.inv).1.eq_iff
  rw [hz]
  let z' : D.K := z
  change (Submodule.Quotient.mk z' : D.K ⧸ D.f'.hom.range) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  have hi (x : S.X₁) : ((D.f') x).val = S.f x := by
    have h := ConcreteCategory.congr_hom D.f'_i x
    rw [ConcreteCategory.comp_apply] at h
    exact h
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, (hi x).symm.trans (congrArg Subtype.val hx)⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, Subtype.ext ((hi x).trans hx)⟩

end BSDContinuousCohomology

namespace BSDContinuousCohomology

open CategoryTheory TopRep

variable {k G : Type*} [Ring k] [Group G] [TopologicalSpace k]
  [TopologicalSpace G] [IsTopologicalGroup G]

abbrev cohomologyOneComplex (X : TopRep k G) :=
  (homogeneousCochains X).sc' 0 1 2

noncomputable def cohomologyOneIso (X : TopRep k G) :
    continuousCohomology 1 X ≅ (cohomologyOneComplex X).homology :=
  (homogeneousCochains X).homologyIsoSc' 0 1 2
    ((ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel 0 1 from rfl))
    ((ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel 1 2 from rfl))

/-- Express an m-torsion class in the registered H¹ as a cocycle with m times that
    cocycle a coboundary. This is the input to the elementwise Kummer lift. -/
theorem torsion_class_cocycle (X : TopRep k G) (m : ℕ)
    (η : continuousCohomology 1 X) (hη : m • η = 0) :
    ∃ (z : TopModuleCat.ker (cohomologyOneComplex X).g),
      cycleClass (cohomologyOneComplex X) z = (cohomologyOneIso X).hom η ∧
      ∃ (c : G → X) (b : X), (∀ g, c g = z.val.val 1 g) ∧ Continuous c ∧
        (∀ g h, c (g * h) = c g + X.ρ g (c h)) ∧
        ∀ g, m • c g = X.ρ g b - b := by
  let S := cohomologyOneComplex X
  let f := (cohomologyOneIso X).hom.hom
  have hf : m • f η = 0 := by rw [← map_nsmul, hη, map_zero]
  obtain ⟨z, hz⟩ := cycleClass_surjective S (f η)
  have hzero : cycleClass S (m • z) = 0 := by
    change (cycleClass S).hom (m • z) = 0
    rw [map_nsmul]
    exact hz ▸ hf
  obtain ⟨τ, hτ⟩ := (cycleClass_eq_zero_iff S (m • z)).mp hzero
  let τ₀ : (homogeneousCochains X).X 0 := τ
  let σ : (homogeneousCochains X).X 1 := z.val
  have hσ : σ ∈ ((homogeneousCochains X).d 1 2).hom.ker := z.property
  refine ⟨z, hz, fun g => σ.val 1 g, τ₀.val 1, (fun _ => rfl), (σ.val 1).continuous,
    bundled_evaluate_cocycle X σ hσ, ?_⟩
  intro g
  have hτ' := congrArg (fun a : (homogeneousCochains X).X 1 => a.val 1 g) hτ
  change (((homogeneousCochains X).d 0 1).hom τ₀).val 1 g = m • σ.val 1 g at hτ'
  rw [homogeneousCochains.d_apply X 0 τ₀, bundled_evaluate_boundary] at hτ'
  exact hτ'.symm

end BSDContinuousCohomology

namespace BSDContinuousCohomology

open CategoryTheory TopRep ContinuousCohomology

variable {k : Type*} {G H : Type v} [Ring k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

theorem mapped_cochain_eval {X : TopRep k G} {Y : TopRep k H}
    (φ : H →ₜ* G) (f : res φ X ⟶ Y) (σ : (homogeneousCochains X).X 1)
    (u v : H) :
    (((cochainsMap φ f).f 1).hom σ).val u v = f.hom (σ.val (φ u) (φ v)) := by
  rfl

theorem mapped_cochain_eval_one {X : TopRep k G} {Y : TopRep k H}
    (φ : H →ₜ* G) (f : res φ X ⟶ Y) (σ : (homogeneousCochains X).X 1)
    (g : H) :
    (((cochainsMap φ f).f 1).hom σ).val 1 g = f.hom (σ.val 1 (φ g)) := by
  rw [mapped_cochain_eval, map_one]


variable {S T : ShortComplex (TopModuleCat k)}

noncomputable def kernelMap (φ : S ⟶ T) : TopModuleCat.ker S.g ⟶ TopModuleCat.ker T.g :=
  CategoryStruct.comp (quotientData S).cyclesIso.inv
    (CategoryStruct.comp (ShortComplex.cyclesMap φ) (quotientData T).cyclesIso.hom)

theorem kernelMap_inclusion (φ : S ⟶ T) :
    CategoryStruct.comp (kernelMap φ) (TopModuleCat.kerι T.g) =
      CategoryStruct.comp (TopModuleCat.kerι S.g) φ.τ₂ := by
  let D := quotientData S
  let E := quotientData T
  change CategoryStruct.comp
    (CategoryStruct.comp D.cyclesIso.inv
      (CategoryStruct.comp (ShortComplex.cyclesMap φ) E.cyclesIso.hom)) E.i =
    CategoryStruct.comp D.i φ.τ₂
  simp only [Category.assoc, E.cyclesIso_hom_comp_i, ShortComplex.cyclesMap_i,
    D.cyclesIso_inv_comp_iCycles_assoc]

theorem cyclesIso_cycleClass (S : ShortComplex (TopModuleCat k)) :
    CategoryStruct.comp (quotientData S).cyclesIso.hom (cycleClass S) = S.homologyπ := by
  let D := quotientData S
  change CategoryStruct.comp D.cyclesIso.hom (CategoryStruct.comp D.π D.homologyIso.inv) = S.homologyπ
  rw [D.π_comp_homologyIso_inv, Iso.hom_inv_id_assoc]

theorem cycleClass_natural (φ : S ⟶ T) :
    CategoryStruct.comp (cycleClass S) (ShortComplex.homologyMap φ) =
      CategoryStruct.comp (kernelMap φ) (cycleClass T) := by
  apply (cancel_epi (quotientData S).cyclesIso.hom).mp
  rw [← Category.assoc, cyclesIso_cycleClass, ShortComplex.homologyπ_naturality]
  simp only [kernelMap, Category.assoc, Iso.hom_inv_id_assoc, cyclesIso_cycleClass]

end BSDContinuousCohomology

namespace BSDContinuousCohomology

open CategoryTheory TopRep ContinuousCohomology

variable {k : Type*} {G H : Type v} [Ring k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

abbrev cohomologyOneComplexMap {X : TopRep k G} {Y : TopRep k H}
    (φ : H →ₜ* G) (f : res φ X ⟶ Y) :
    cohomologyOneComplex X ⟶ cohomologyOneComplex Y :=
  (HomologicalComplex.shortComplexFunctor' _ _ 0 1 2).map (cochainsMap φ f)

theorem cohomologyOneIso_natural {X : TopRep k G} {Y : TopRep k H}
    (φ : H →ₜ* G) (f : res φ X ⟶ Y) :
    CategoryStruct.comp (ContinuousCohomology.map φ f 1) (cohomologyOneIso Y).hom =
      CategoryStruct.comp (cohomologyOneIso X).hom
        (ShortComplex.homologyMap (cohomologyOneComplexMap φ f)) := by
  let e := HomologicalComplex.natIsoSc' (TopModuleCat k) (ComplexShape.up ℕ) 0 1 2
    ((ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel 0 1 from rfl))
    ((ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel 1 2 from rfl))
  let ψ := cochainsMap φ f
  change CategoryStruct.comp (ShortComplex.homologyMap (_ : _ ⟶ _))
      (ShortComplex.homologyMap (e.hom.app (homogeneousCochains Y))) =
    CategoryStruct.comp (ShortComplex.homologyMap (e.hom.app (homogeneousCochains X)))
      (ShortComplex.homologyMap (cohomologyOneComplexMap φ f))
  rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp,
    e.hom.naturality ψ]

/-- If a registered class restricts to zero, the restriction of its chosen
    inhomogeneous cocycle is an explicit coboundary. -/
theorem local_coboundary_of_zero_class {X : TopRep k G} {Y : TopRep k H}
    (φ : H →ₜ* G) (f : res φ X ⟶ Y)
    (η : continuousCohomology 1 X)
    (z : TopModuleCat.ker (cohomologyOneComplex X).g)
    (hz : cycleClass (cohomologyOneComplex X) z = (cohomologyOneIso X).hom η)
    (hzero : ContinuousCohomology.map φ f 1 η = 0) :
    ∃ b : Y, ∀ g : H, f.hom (z.val.val 1 (φ g)) = Y.ρ g b - b := by
  let ψ := cohomologyOneComplexMap φ f
  have hn := ConcreteCategory.congr_hom (cohomologyOneIso_natural φ f) η
  have hc := ConcreteCategory.congr_hom (cycleClass_natural ψ) z
  simp only [ConcreteCategory.comp_apply] at hn hc
  rw [hzero] at hn
  change (cohomologyOneIso Y).hom.hom 0 = ShortComplex.homologyMap ψ
    ((cohomologyOneIso X).hom η) at hn
  rw [map_zero, ← hz] at hn
  have hkernel : cycleClass (cohomologyOneComplex Y) (kernelMap ψ z) = 0 := hc.symm.trans hn.symm
  obtain ⟨τ, hτ⟩ := (cycleClass_eq_zero_iff _ _).mp hkernel
  let σ : (homogeneousCochains X).X 1 := z.val
  let τ₀ : (homogeneousCochains Y).X 0 := τ
  have hi := ConcreteCategory.congr_hom (kernelMap_inclusion ψ) z
  simp only [ConcreteCategory.comp_apply] at hi
  have hτ' := hτ.trans hi
  refine ⟨τ₀.val 1, fun g => ?_⟩
  have h := congrArg (fun a : (homogeneousCochains Y).X 1 => a.val 1 g) hτ'
  change (((homogeneousCochains Y).d 0 1).hom τ₀).val 1 g =
    (((cochainsMap φ f).f 1).hom σ).val 1 g at h
  rw [homogeneousCochains.d_apply Y 0 τ₀, bundled_evaluate_boundary] at h
  exact (mapped_cochain_eval_one φ f σ g).symm.trans h.symm

end BSDContinuousCohomology

namespace BSDContinuousCohomology

open CategoryTheory TopRep ContinuousCohomology

universe v

variable {k : Type*} {G : Type v} [Ring k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A registered torsion class that restricts to zero everywhere has a single
torsion-valued continuous representative satisfying all local conditions. -/
theorem locally_trivial_torsion_representative
    (X : TopRep k G) (m : ℕ) (hm : Function.Surjective fun a : X => m • a)
    (orbit : ∀ x : X, Continuous fun g : G => X.ρ g x)
    {ι : Type*} {H : ι → Type v} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] (Y : ∀ i, TopRep k (H i))
    (φ : ∀ i, H i →ₜ* G) (f : ∀ i, res (φ i) X ⟶ Y i)
    (η : continuousCohomology 1 X) (hη : m • η = 0)
    (hlocal : ∀ i, ContinuousCohomology.map (φ i) (f i) 1 η = 0) :
    ∃ (z : TopModuleCat.ker (cohomologyOneComplex X).g),
      cycleClass (cohomologyOneComplex X) z = (cohomologyOneIso X).hom η ∧
      ∃ (d : G → {a : X // m • a = 0}) (x : X), Continuous d ∧
        (∀ g h, (d (g * h)).val = (d g).val + X.ρ g (d h).val) ∧
        (∀ g, z.val.val 1 g = (d g).val + (X.ρ g x - x)) ∧
        ∀ i, ∃ b : Y i, ∀ g : H i, (f i).hom (d (φ i g)).val = (Y i).ρ g b - b := by
  obtain ⟨z, hz, c, a, hrepr, hcont, hc, ha⟩ := torsion_class_cocycle X m η hη
  obtain ⟨x, rfl⟩ := hm a
  let d₀ (g : G) := c g - (X.ρ g x - x)
  have hd₀ (g : G) : m • d₀ g = 0 := by
    dsimp [d₀]
    rw [nsmul_sub, nsmul_sub, ← map_nsmul, ha, sub_self]
  have hdcont : Continuous d₀ := hcont.sub ((orbit x).sub continuous_const)
  refine ⟨z, hz, fun g => ⟨d₀ g, hd₀ g⟩, x, hdcont.subtype_mk hd₀, ?_, ?_, ?_⟩
  · intro g h
    change d₀ (g * h) = d₀ g + X.ρ g (d₀ h)
    have hmul : X.ρ (g * h) x = X.ρ g (X.ρ h x) :=
      DFunLike.congr_fun (map_mul X.ρ g h) x
    dsimp [d₀]
    rw [hc g h, hmul, map_sub, map_sub]
    abel
  · intro g
    change z.val.val 1 g = d₀ g + (X.ρ g x - x)
    rw [← hrepr g]
    exact (sub_add_cancel _ _).symm
  · intro i
    obtain ⟨b, hb⟩ := local_coboundary_of_zero_class (φ i) (f i) η z hz (hlocal i)
    refine ⟨b - (f i).hom x, fun g => ?_⟩
    have hcomm : (f i).hom (X.ρ (φ i g) x) = (Y i).ρ g ((f i).hom x) :=
      (f i).hom.isIntertwining g x
    change (f i).hom (d₀ (φ i g)) = (Y i).ρ g (b - (f i).hom x) -
      (b - (f i).hom x)
    dsimp [d₀]
    rw [map_sub, map_sub, hrepr, hb, hcomm, map_sub]
    abel

end BSDContinuousCohomology


namespace BSDContinuousCohomology

open WeierstrassCurve Polynomial

variable {F : Type*} [Field F] (W : Affine F)

private def denominator (x : F) : F :=
  4*x^3 + W.b₂*x^2 + 2*W.b₄*x + W.b₆

private def numerator (x : F) : F :=
  x^4 - W.b₄*x^2 - 2*W.b₆*x - W.b₈

private def tangentNumerator (x y : F) : F :=
  3*x^2 + 2*W.a₂*x + W.a₄ - W.a₁*y

private theorem tangentDenominator_sq {x y : F} (h : W.Equation x y) :
    (2*y + W.a₁*x + W.a₃)^2 = denominator W x := by
  have he := (W.equation_iff' x y).mp h
  unfold denominator WeierstrassCurve.b₂ WeierstrassCurve.b₄ WeierstrassCurve.b₆
  linear_combination 4 * he

private theorem tangentNumerator_identity {x y : F} (h : W.Equation x y) :
    let D := 2*y + W.a₁*x + W.a₃
    let N := tangentNumerator W x y
    N^2 + W.a₁*N*D - (W.a₂ + 2*x)*D^2 = numerator W x := by
  dsimp [tangentNumerator, numerator, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  have he := (W.equation_iff' x y).mp h
  linear_combination -(W.a₁^2 + 4*W.a₂ + 8*x) * he

private theorem quartic_has_root [IsAlgClosed F] (t : F) :
    ∃ x, numerator W x = t * denominator W x := by
  let p : F[X] := X^4 - C W.b₄ * X^2 - C (2*W.b₆) * X - C W.b₈ -
    C t * (C 4 * X^3 + C W.b₂ * X^2 + C (2*W.b₄) * X + C W.b₆)
  have hc : p.coeff 4 = 1 := by
    norm_num [p, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X]
  have hd : p.degree ≠ 0 := by
    intro hz
    have hlt : p.degree < (4 : WithBot ℕ) := by simp [hz]
    exact one_ne_zero (hc.symm.trans (coeff_eq_zero_of_degree_lt hlt))
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root p hd
  exact ⟨x, sub_eq_zero.mp (by simpa [Polynomial.IsRoot, p, numerator, denominator] using hx)⟩

variable [IsAlgClosed F] [CharZero F] [W.IsElliptic]

private theorem ordinate_exists (x : F) : ∃ y, W.Nonsingular x y := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (denominator W x) (n := 2) (by decide)
  let y := (r - W.a₁*x - W.a₃) / 2
  have hd : 2*y + W.a₁*x + W.a₃ = r := by dsimp [y]; ring
  refine ⟨y, W.equation_iff_nonsingular.mp ((W.equation_iff' x y).mpr ?_)⟩
  have hs : (2*y + W.a₁*x + W.a₃)^2 = denominator W x := by rw [hd, hr]
  unfold denominator WeierstrassCurve.b₂ WeierstrassCurve.b₄ WeierstrassCurve.b₆ at hs
  linear_combination hs / 4

/-- Doubling is onto on the affine point group over an algebraically closed field of
characteristic zero. The quartic is the numerator of the duplication equation for x. -/
theorem doubling_surjective [DecidableEq F] : Function.Surjective fun P : W.Point => (2 : ℕ) • P := by
  intro Q
  cases Q with
  | zero =>
    refine ⟨0, ?_⟩
    change (2 : ℕ) • (0 : W.Point) = Affine.Point.zero
    rw [smul_zero, Affine.Point.zero_def]
  | some t u hQ =>
    obtain ⟨x, hx⟩ := quartic_has_root W t
    obtain ⟨y, hxy⟩ := ordinate_exists W x
    let D := 2*y + W.a₁*x + W.a₃
    let N := tangentNumerator W x y
    have hD : D^2 = denominator W x := tangentDenominator_sq W hxy.1
    have hN : N^2 + W.a₁*N*D - (W.a₂ + 2*x)*D^2 = numerator W x :=
      tangentNumerator_identity W hxy.1
    have heq : N^2 + W.a₁*N*D - (W.a₂ + 2*x)*D^2 = t*D^2 := by
      rw [hN, hx, hD]
    have hD₀ : D ≠ 0 := by
      intro hZ
      have hn₀ : N = 0 := by
        have hz : N ^ 2 = 0 := by simpa [hZ] using heq
        exact sq_eq_zero_iff.mp hz
      have hns := (W.nonsingular_iff' x y).mp hxy
      rcases hns.2 with hX | hY
      · apply hX
        dsimp [N, tangentNumerator] at hn₀
        linear_combination -hn₀
      · exact hY hZ
    have hy : y ≠ W.negY x y := by
      intro h
      apply hD₀
      unfold Affine.negY at h
      dsimp [D]
      linear_combination h
    have hadd : W.addX x x (W.slope x x y y) = t := by
      rw [Affine.slope_of_Y_ne rfl hy, Affine.addX]
      have hden : y - W.negY x y = D := by unfold Affine.negY; dsimp [D]; ring
      rw [hden]
      change (N / D)^2 + W.a₁*(N/D) - W.a₂ - x - x = t
      field_simp [hD₀]
      linear_combination heq
    let P : W.Point := .some x y hxy
    have hsum : P + P = .some _ _ (Affine.nonsingular_add hxy hxy (fun h => hy h.2)) :=
      Affine.Point.add_self_of_Y_ne hy
    have htwo : P + P = .some t u hQ ∨ P + P = -.some t u hQ := by
      rw [hsum]
      exact Affine.Point.X_eq_iff.mp hadd
    rcases htwo with h | h
    · exact ⟨P, (two_nsmul P).trans h⟩
    · refine ⟨-P, ?_⟩
      change (2 : ℕ) • (-P) = .some t u hQ
      rw [smul_neg, two_nsmul, h, neg_neg]

theorem power_two_smul_surjective [DecidableEq F] (n : ℕ) :
    Function.Surjective fun P : W.Point => (2 ^ n : ℕ) • P := by
  induction n with
  | zero =>
    intro P
    exact ⟨P, by simp⟩
  | succ n ih =>
    intro Q
    obtain ⟨R, hR⟩ := ih Q
    obtain ⟨P, hP⟩ := doubling_surjective W R
    refine ⟨P, ?_⟩
    change (2 ^ (n + 1) : ℕ) • P = Q
    change (2 : ℕ) • P = R at hP
    change (2 ^ n : ℕ) • R = Q at hR
    rw [pow_succ, mul_smul, hP, hR]

end BSDContinuousCohomology


namespace BSDContinuousCohomology

open WeierstrassCurve

/-- The Krull-topological absolute Galois group acts continuously on each
geometric point in the discrete representation used by the catalogue. -/
theorem elliptic_orbit_continuous {K : Type*} [Field K] (W : Affine K)
    (p : W.galoisRepresentation) :
    Continuous fun g : Field.absoluteGaloisGroup K => W.galoisRepresentation.ρ g p := by
  classical
  let X := W.galoisRepresentation
  let G := Field.absoluteGaloisGroup K
  let _ : MulAction G X :=
    { smul := fun g q => X.ρ g q
      one_smul := fun q => by
        change X.ρ 1 q = q
        exact DFunLike.congr_fun (map_one X.ρ) q
      mul_smul := fun g h q => by
        change X.ρ (g * h) q = X.ρ g (X.ρ h q)
        exact DFunLike.congr_fun (map_mul X.ρ g h) q }
  let _ : DiscreteTopology X := ⟨rfl⟩
  have hstab (q : X) : IsOpen (MulAction.stabilizer G q : Set G) := by
    change IsOpen {g : G | X.ρ g q = q}
    change Affine.Point (W⁄(AlgebraicClosure K)) at q
    cases q with
    | zero =>
      convert isOpen_univ using 1
      ext g
      simp only [Set.mem_univ, iff_true]
      rfl
    | some x y h =>
      let G₀ := AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K
      let A : Set G := (MulAction.stabilizer (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) x : Set G₀)
      let B : Set G := (MulAction.stabilizer (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) y : Set G₀)
      have hA : IsOpen A := stabilizer_isOpen_of_isIntegral (K := K) x
      have hB : IsOpen B := stabilizer_isOpen_of_isIntegral (K := K) y
      convert hA.inter hB using 1
      ext g
      change Affine.Point.map (W' := W) g.toAlgHom (.some x y h) = .some x y h ↔
        g.toAlgHom x = x ∧ g.toAlgHom y = y
      rw [Affine.Point.map_some]
      simp
  let _ : ContinuousSMul G X := (continuousSMul_iff_stabilizer_isOpen (M := G)).2 hstab
  change Continuous fun g : G => g • (p : X)
  exact continuous_id.smul continuous_const

end BSDContinuousCohomology

namespace BSDContinuousCohomology

open CategoryTheory TopRep ContinuousCohomology WeierstrassCurve NumberField IsDedekindDomain

universe u

abbrev BSDPlace (K : Type u) [Field K] [NumberField K] :=
  InfinitePlace K ⊕ HeightOneSpectrum (𝓞 K)

abbrev BSDLocalGroup {K : Type u} [Field K] [NumberField K] (v : BSDPlace K) : Type u :=
  match v with
  | .inl i => Field.absoluteGaloisGroup i.Completion
  | .inr p => Field.absoluteGaloisGroup (p.adicCompletion K)

noncomputable instance {K : Type u} [Field K] [NumberField K] (v : BSDPlace K) :
    Group (BSDLocalGroup v) := by cases v <;> infer_instance

noncomputable instance {K : Type u} [Field K] [NumberField K] (v : BSDPlace K) :
    TopologicalSpace (BSDLocalGroup v) := by cases v <;> infer_instance

instance {K : Type u} [Field K] [NumberField K] (v : BSDPlace K) :
    IsTopologicalGroup (BSDLocalGroup v) := by cases v <;> infer_instance

noncomputable def BSDLocalMap {K : Type u} [Field K] [NumberField K] (v : BSDPlace K) :
    BSDLocalGroup v →ₜ* Field.absoluteGaloisGroup K := by
  cases v with
  | inl i => exact Field.absoluteGaloisGroup.map (algebraMap K i.Completion)
  | inr p => exact Field.absoluteGaloisGroup.map (algebraMap K (p.adicCompletion K))

set_option maxHeartbeats 1600000 in
/-- Construct a continuous torsion-valued representative of a class in the
registered Tate–Shafarevich group, with the local Kummer conditions at all places. -/
theorem registered_sha_lift {K : Type u} [Field K] [NumberField K]
    (W : Affine K) [W.IsElliptic] (n : ℕ) (η : W.tateShafarevich)
    (hη : (2 ^ n : ℕ) • η = 0) :
    let X := W.galoisRepresentation
    let m := (2 ^ n : ℕ)
    ∃ (z : TopModuleCat.ker (cohomologyOneComplex X).g),
      cycleClass (cohomologyOneComplex X) z = (cohomologyOneIso X).hom η.val ∧
      ∃ (d : Field.absoluteGaloisGroup K → {a : X // m • a = 0}) (x : X), Continuous d ∧
        (∀ g h, (d (g * h)).val = (d g).val + X.ρ g (d h).val) ∧
        (∀ g, z.val.val 1 g = (d g).val + (X.ρ g x - x)) ∧
        ∀ v : BSDPlace K, ∃ b : X, ∀ g : BSDLocalGroup v,
          (d (BSDLocalMap v g)).val = X.ρ (BSDLocalMap v g) b - b := by
  classical
  let X := W.galoisRepresentation
  let m := (2 ^ n : ℕ)
  have hm : Function.Surjective fun a : X => m • a := by
    let _ : (W⁄(AlgebraicClosure K)).IsElliptic :=
      inferInstanceAs (W.map (algebraMap K (AlgebraicClosure K))).IsElliptic
    exact power_two_smul_surjective (W⁄(AlgebraicClosure K)) n
  have htor : m • (η.val : continuousCohomology 1 X) = 0 := congrArg Subtype.val hη
  have hmem :
      η.val ∈ ContinuousCohomology.tateShafarevich (fun j : InfinitePlace K => j.Completion) X 1 ⊓
        ContinuousCohomology.tateShafarevich
          (fun j : HeightOneSpectrum (𝓞 K) => j.adicCompletion K) X 1 := η.property
  let Y (v : BSDPlace K) : TopRep ℤ (BSDLocalGroup v) :=
    res (BSDLocalMap v : BSDLocalGroup v →* Field.absoluteGaloisGroup K) X
  have hloc (v : BSDPlace K) :
      (ContinuousCohomology.map (X := X) (Y := Y v) (BSDLocalMap v) (𝟙 (Y v)) 1).hom η.val = 0 := by
    cases v with
    | inl i =>
      exact (ContinuousCohomology.mem_tateShafarevich
        (fun j : InfinitePlace K => j.Completion) X 1 η.val).mp hmem.1 i
    | inr p =>
      exact (ContinuousCohomology.mem_tateShafarevich
        (fun j : HeightOneSpectrum (𝓞 K) => j.adicCompletion K) X 1 η.val).mp hmem.2 p
  exact locally_trivial_torsion_representative X m hm (elliptic_orbit_continuous W)
    Y BSDLocalMap (fun v => 𝟙 (Y v)) η.val htor hloc

end BSDContinuousCohomology

namespace BSDContinuousCohomology

open CategoryTheory TopRep

universe v

variable {k : Type*} {G : Type v} [Ring k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem representation_apply_mul (X : TopRep k G) (g h : G) (x : X) :
    X.ρ (g * h) x = X.ρ g (X.ρ h x) :=
  DFunLike.congr_fun (map_mul X.ρ g h) x

private def orbitCochain (X : TopRep k G) (x : X)
    (hx : Continuous fun g : G => X.ρ g x) : (homogeneousCochains X).X 0 := by
  refine ⟨⟨fun g => X.ρ g x, hx⟩, ?_⟩
  rw [ContRepresentation.mem_invariants]
  intro g
  ext u
  change X.ρ g (X.ρ (g⁻¹ * u) x) = X.ρ u x
  rw [← representation_apply_mul]
  simp

private theorem cochain_from_eval (X : TopRep k G)
    (σ : (homogeneousCochains X).X 1) (u v : G) :
    σ.val u v = X.ρ u (σ.val 1 (u⁻¹ * v)) := by
  simpa using diagonal_invariance X σ u 1 (u⁻¹ * v)

/-- A coboundary difference between evaluated cocycles implies equality of the
registered classes. In particular, a single torsion-valued representative
cannot represent two different classes. -/
theorem cycleClass_eq_of_coboundary (X : TopRep k G)
    (z w : TopModuleCat.ker (cohomologyOneComplex X).g)
    (x : X) (hx : Continuous fun g : G => X.ρ g x)
    (h : ∀ g, z.val.val 1 g - w.val.val 1 g = X.ρ g x - x) :
    cycleClass (cohomologyOneComplex X) z = cycleClass (cohomologyOneComplex X) w := by
  let S := cohomologyOneComplex X
  let σ : (homogeneousCochains X).X 1 := z.val
  let ω : (homogeneousCochains X).X 1 := w.val
  let τ := orbitCochain X x hx
  have hd : S.f τ = (z - w).val := by
    change ((homogeneousCochains X).d 0 1).hom τ = σ - ω
    apply Subtype.ext
    ext u v
    change (((homogeneousCochains X).d 0 1).hom τ).val u v = σ.val u v - ω.val u v
    rw [homogeneousCochains.d_apply X 0 τ, differential01]
    change X.ρ v x - X.ρ u x = σ.val u v - ω.val u v
    rw [cochain_from_eval X σ u v, cochain_from_eval X ω u v, ← map_sub]
    have eq := h (u⁻¹ * v)
    change σ.val 1 (u⁻¹ * v) - ω.val 1 (u⁻¹ * v) = X.ρ (u⁻¹ * v) x - x at eq
    rw [eq, map_sub, ← representation_apply_mul]
    simp
  have hzero : cycleClass S (z - w) = 0 :=
    (cycleClass_eq_zero_iff S (z - w)).mpr ⟨τ, hd⟩
  change (cycleClass S).hom (z - w) = 0 at hzero
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero

end BSDContinuousCohomology

namespace BSDContinuousCohomology

open CategoryTheory TopRep ContinuousCohomology WeierstrassCurve NumberField

universe u

variable {K : Type u} [Field K] [NumberField K]

abbrev GeometricDyadicTorsion (W : Affine K) (n : ℕ) :=
  {a : W.galoisRepresentation // (2 ^ n : ℕ) • a = 0}

def DyadicSelmerCocycle (W : Affine K) (n : ℕ) :=
  {d : Field.absoluteGaloisGroup K → GeometricDyadicTorsion W n //
    Continuous d ∧
    (∀ g h, (d (g * h)).val = (d g).val + W.galoisRepresentation.ρ g (d h).val) ∧
    ∀ v : BSDPlace K, ∃ b : W.galoisRepresentation, ∀ g : BSDLocalGroup v,
      (d (BSDLocalMap v g)).val = W.galoisRepresentation.ρ (BSDLocalMap v g) b - b}

def dyadicSelmerSetoid (W : Affine K) (n : ℕ) : Setoid (DyadicSelmerCocycle W n) where
  r d e := ∃ x : GeometricDyadicTorsion W n, ∀ g,
    (d.val g).val - (e.val g).val = W.galoisRepresentation.ρ g x.val - x.val
  iseqv := by
    constructor
    · intro d
      exact ⟨⟨0, by simp⟩, fun g => by simp⟩
    · intro d e
      rintro ⟨x, hx⟩
      refine ⟨⟨-x.val, by rw [smul_neg, x.property, neg_zero]⟩, ?_⟩
      intro g
      change (e.val g).val - (d.val g).val = W.galoisRepresentation.ρ g (-x.val) - (-x.val)
      calc
        (e.val g).val - (d.val g).val = -((d.val g).val - (e.val g).val) := by abel
        _ = _ := by rw [hx, map_neg]; abel
    · intro d e t
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      refine ⟨⟨x.val + y.val, by rw [nsmul_add, x.property, y.property, add_zero]⟩, ?_⟩
      intro g
      change (d.val g).val - (t.val g).val =
        W.galoisRepresentation.ρ g (x.val + y.val) - (x.val + y.val)
      calc
        (d.val g).val - (t.val g).val =
            ((d.val g).val - (e.val g).val) + ((e.val g).val - (t.val g).val) := by abel
        _ = _ := by rw [hx, hy, map_add]; abel

set_option maxHeartbeats 2000000 in
/-- The registered dyadic layer injects into the Selmer classes of continuous
geometric torsion cocycles. Distinct registered classes stay distinct modulo
coboundaries valued in the geometric torsion. -/
theorem sha_layer_embeds_in_selmer (W : Affine K) [W.IsElliptic] (n : ℕ) :
    Nonempty ({η : W.tateShafarevich // (2 ^ n : ℕ) • η = 0} ↪
      Quotient (dyadicSelmerSetoid W n)) := by
  classical
  let X := W.galoisRepresentation
  let A := {η : W.tateShafarevich // (2 ^ n : ℕ) • η = 0}
  have hrep (η : A) : ∃ (d : DyadicSelmerCocycle W n)
      (z : TopModuleCat.ker (cohomologyOneComplex X).g) (x : X),
      cycleClass (cohomologyOneComplex X) z = (cohomologyOneIso X).hom η.val.val ∧
      ∀ g, z.val.val 1 g = (d.val g).val + (X.ρ g x - x) := by
    obtain ⟨z, hz, d, x, hd, hc, hr, hl⟩ := registered_sha_lift W n η.val η.property
    exact ⟨⟨d, hd, hc, hl⟩, z, x, hz, hr⟩
  choose d hd using hrep
  refine ⟨⟨fun η => Quotient.mk (dyadicSelmerSetoid W n) (d η), ?_⟩⟩
  intro η θ eq
  obtain ⟨b, hb⟩ := Quotient.exact eq
  obtain ⟨z, x, hz, hx⟩ := hd η
  obtain ⟨w, y, hw, hy⟩ := hd θ
  have hc := cycleClass_eq_of_coboundary X z w (b.val + x - y)
    (elliptic_orbit_continuous W _) (fun g => by
      rw [hx g, hy g, map_sub, map_add]
      have hb' := hb g
      change (d η |>.val g).val - (d θ |>.val g).val = X.ρ g b.val - b.val at hb'
      linear_combination (norm := abel) hb')
  rw [hz, hw] at hc
  exact Subtype.ext (Subtype.ext
    ((ConcreteCategory.bijective_of_isIso (cohomologyOneIso X).hom).1 hc))

end BSDContinuousCohomology



namespace BSDContinuousCohomology

open WeierstrassCurve Polynomial

variable {F : Type*} [Field F] [CharZero F] [DecidableEq F] (W : Affine F)

omit [CharZero F] in
private theorem y_eq_negY_of_double_eq_zero {x y : F} (h : W.Nonsingular x y)
    (hp : (2 : ℕ) • (Affine.Point.some x y h : W.Point) = 0) : y = W.negY x y := by
  by_contra hy
  rw [two_nsmul, Affine.Point.add_self_of_Y_ne hy] at hp
  exact Affine.Point.some_ne_zero _ hp

omit [CharZero F] in
private theorem isRoot_of_double_eq_zero {x y : F} (h : W.Nonsingular x y)
    (hp : (2 : ℕ) • (Affine.Point.some x y h : W.Point) = 0) :
    W.twoTorsionPolynomial.toPoly.IsRoot x := by
  have hY := y_eq_negY_of_double_eq_zero W h hp
  unfold Affine.negY at hY
  have hD : 2*y + W.a₁*x + W.a₃ = 0 := by linear_combination hY
  have he := (W.equation_iff' x y).mp h.1
  simp only [IsRoot, Cubic.toPoly, WeierstrassCurve.twoTorsionPolynomial, eval_add, eval_mul, eval_pow, eval_C, eval_X,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  linear_combination (2*y + W.a₁*x + W.a₃) * hD - 4 * he

private noncomputable def torsionRoot :
    {P : W.Point // (2 : ℕ) • P = 0} → Option {x : F // W.twoTorsionPolynomial.toPoly.IsRoot x}
  | ⟨.zero, _⟩ => none
  | ⟨.some x _y h, hp⟩ => some ⟨x, isRoot_of_double_eq_zero W h hp⟩

private theorem torsionRoot_injective : Function.Injective (torsionRoot W) := by
  rintro ⟨P, hP⟩ ⟨Q, hQ⟩ he
  apply Subtype.ext
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some x y h => cases he
  | some x y h =>
    cases Q with
    | zero => cases he
    | some x' y' h' =>
      have he' := Option.some.inj he
      have hx : x = x' := congrArg Subtype.val he'
      subst x'
      have hy := y_eq_negY_of_double_eq_zero W h hP
      have hy' := y_eq_negY_of_double_eq_zero W h' hQ
      unfold Affine.negY at hy hy'
      have eq_y : y = y' := by linear_combination (hy - hy') / 2
      subst y'
      rfl

/-- The two-torsion points form a finite type: the point at infinity and at most
one point above each root of the cubic duplication denominator. -/
theorem elliptic_two_torsion_finite : Finite {P : W.Point // (2 : ℕ) • P = 0} := by
  classical
  have hc : W.twoTorsionPolynomial.toPoly.coeff 3 = 4 := by
    norm_num [Cubic.toPoly, WeierstrassCurve.twoTorsionPolynomial, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X]
  have hn : W.twoTorsionPolynomial.toPoly ≠ 0 := by
    intro h
    rw [h, coeff_zero] at hc
    norm_num at hc
  let _ : Finite {x : F // W.twoTorsionPolynomial.toPoly.IsRoot x} :=
    finite_setOfPred_isRoot hn
  exact Finite.of_injective (torsionRoot W) (torsionRoot_injective W)

/-- Each rational root of the cubic gives one rational two-torsion point, even
when the other roots only exist over an extension field. -/
private theorem torsionRoot_surjective [W.IsElliptic] : Function.Surjective (torsionRoot W) := by
  rintro (_ | ⟨x, hx⟩)
  · exact ⟨⟨0, by simp⟩, rfl⟩
  · let y := -(W.a₁*x + W.a₃)/2
    have hd : 2*y + W.a₁*x + W.a₃ = 0 := by dsimp [y]; ring
    have h := hx
    simp only [IsRoot, Cubic.toPoly, WeierstrassCurve.twoTorsionPolynomial, eval_add, eval_mul, eval_pow, eval_C, eval_X,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] at h
    have he : W.Equation x y := by
      apply (W.equation_iff' x y).mpr
      linear_combination ((2*y + W.a₁*x + W.a₃) * hd - h)/4
    have hns := W.equation_iff_nonsingular.mp he
    have hY : y = W.negY x y := by
      unfold Affine.negY
      linear_combination hd
    have hz : (2 : ℕ) • Affine.Point.some x y hns = 0 :=
      (two_nsmul _).trans (Affine.Point.add_self_of_Y_eq hY)
    exact ⟨⟨.some x y hns, hz⟩, rfl⟩

/-- The point at infinity and the roots of the two-torsion cubic classify the
full rational two-torsion subgroup over a field of characteristic zero. -/
noncomputable def elliptic_two_torsion_equiv_roots [W.IsElliptic] :
    {P : W.Point // (2 : ℕ) • P = 0} ≃ Option {x : F // W.twoTorsionPolynomial.toPoly.IsRoot x} :=
  Equiv.ofBijective (torsionRoot W) ⟨torsionRoot_injective W, torsionRoot_surjective W⟩

end BSDContinuousCohomology



namespace BSDFiniteCocycles

/-- A crossed homomorphism is determined by its restriction to a subgroup
and its values at a set of coset representatives. -/
theorem finite_of_finite_restrictions {G M D : Type*} [Group G] [AddCommGroup M] [Finite M]
    (H : Subgroup G) [H.Normal] [Finite (G ⧸ H)] (ρ : G → M → M)
    (d : D → G → M) (hd : Function.Injective d)
    (law : ∀ (a : D) (g h : G), d a (g*h) = d a g + ρ g (d a h))
    (hrest : Finite (Set.range (fun a (h : H) => d a h.val))) : Finite D := by
  classical
  let : Finite (Set.range (fun a (h : H) => d a h.val)) := hrest
  let π := QuotientGroup.mk' H
  have hrep (q : G ⧸ H) : ∃ x, π x = q := QuotientGroup.mk'_surjective H q
  choose r hr using hrep
  let f : D → Set.range (fun a (h : H) => d a h.val) × ((G ⧸ H) → M) :=
    fun a => (⟨fun h => d a h.val, ⟨a, rfl⟩⟩, fun q => d a (r q))
  apply Finite.of_injective f
  intro a b hab
  apply hd
  funext g
  let q := π g
  have hq : π g = π (r q) := (hr q).symm
  have hk : (r q)⁻¹ * g ∈ H := by
    have ht : π ((r q)⁻¹ * g) = 1 := by rw [map_mul, map_inv, hq, inv_mul_cancel]
    exact (QuotientGroup.eq_one_iff _).mp ht
  let k : H := ⟨(r q)⁻¹ * g, hk⟩
  have hg : r q * k.val = g := by simp [k]
  have hr₀ : d a (r q) = d b (r q) := congrArg (fun p => p.2 q) hab
  have hk₀ : d a k.val = d b k.val := congrArg (fun p => p.1.val k) hab
  calc
    d a g = d a (r q * k.val) := congrArg (d a) hg.symm
    _ = d a (r q) + ρ (r q) (d a k.val) := law a (r q) k.val
    _ = d b (r q) + ρ (r q) (d b k.val) := by rw [hr₀, hk₀]
    _ = d b (r q * k.val) := (law b (r q) k.val).symm
    _ = d b g := congrArg (d b) hg


/-- In a finite abelian group killed by two, the characters to ZMod 2
separate points. Finitely many scalar restrictions therefore give finitely
many vector-valued restrictions. -/
theorem finite_range_of_scalar_restrictions {M D H : Type*} [AddCommGroup M] [Finite M]
    (htwo : ∀ x : M, (2 : ℕ) • x = 0) (d : D → H → M)
    (h : ∀ χ : M →+ ZMod 2, Finite (Set.range (fun a v => χ (d a v)))) :
    Finite (Set.range d) := by
  classical
  let : Module (ZMod 2) M := AddCommGroup.zmodModule htwo
  let B := Module.Basis.ofVectorSpace (ZMod 2) M
  let R (χ : M →+ ZMod 2) := Set.range (fun a v => χ (d a v))
  let : Finite (M →+ ZMod 2) :=
    Finite.of_injective (fun f : M →+ ZMod 2 => (f : M → ZMod 2)) DFunLike.coe_injective
  let (χ : M →+ ZMod 2) : Finite (R χ) := h χ
  let f (a : Set.range d) (χ : M →+ ZMod 2) : R χ :=
    ⟨fun v => χ (a.val v), by
      obtain ⟨t, ht⟩ := a.property
      exact ⟨t, congrArg (fun m : H → M => fun v => χ (m v)) ht⟩⟩
  apply Finite.of_injective f
  intro a b hab
  apply Subtype.ext
  funext v
  apply B.repr.injective
  ext i
  exact congrArg (fun p => (p (B.coord i).toAddMonoidHom).val v) hab

end BSDFiniteCocycles



namespace BSDContinuousCohomology

open WeierstrassCurve NumberField
open scoped Classical

universe u

variable {K : Type u} [Field K] [NumberField K]

/-- The 2-Selmer cocycles take values in the additive group of geometric two-torsion. -/
noncomputable abbrev geometricTwoTorsion (W : Affine K) : AddSubgroup W.galoisRepresentation :=
  (nsmulAddMonoidHom (2 : ℕ)).ker

/-- Every Galois automorphism acts on the geometric two-torsion subgroup. -/
noncomputable def geometricTwoTorsionAction (W : Affine K) :
    Field.absoluteGaloisGroup K →* Equiv.Perm (geometricTwoTorsion W) where
  toFun g :=
    { toFun := fun x => ⟨W.galoisRepresentation.ρ g x.val, by
        have h : (2 : ℕ) • x.val = 0 := x.property
        change (2 : ℕ) • W.galoisRepresentation.ρ g x.val = 0
        rw [← map_nsmul, h, map_zero]⟩
      invFun := fun x => ⟨W.galoisRepresentation.ρ g⁻¹ x.val, by
        have h : (2 : ℕ) • x.val = 0 := x.property
        change (2 : ℕ) • W.galoisRepresentation.ρ g⁻¹ x.val = 0
        rw [← map_nsmul, h, map_zero]⟩
      left_inv := fun x => Subtype.ext (by
        change W.galoisRepresentation.ρ g⁻¹ (W.galoisRepresentation.ρ g x.val) = x.val
        rw [← representation_apply_mul, inv_mul_cancel, map_one]
        rfl)
      right_inv := fun x => Subtype.ext (by
        change W.galoisRepresentation.ρ g (W.galoisRepresentation.ρ g⁻¹ x.val) = x.val
        rw [← representation_apply_mul, mul_inv_cancel, map_one]
        rfl) }
  map_one' := by
    ext x
    change W.galoisRepresentation.ρ 1 x.val = x.val
    rw [map_one]
    rfl
  map_mul' g h := by
    ext x
    exact representation_apply_mul W.galoisRepresentation g h x.val

/-- The subgroup fixing all geometric two-torsion. -/
noncomputable abbrev twoTorsionFixingSubgroup (W : Affine K) :=
  (geometricTwoTorsionAction W).ker

theorem two_torsion_fixing_subgroup_isOpen (W : Affine K) :
    IsOpen (twoTorsionFixingSubgroup W : Set (Field.absoluteGaloisGroup K)) := by
  let X := W.galoisRepresentation
  let M := geometricTwoTorsion W
  have : Finite M := by
    change Finite {p : Affine.Point (W⁄(AlgebraicClosure K)) // (2 : ℕ) • p = 0}
    exact elliptic_two_torsion_finite (W⁄(AlgebraicClosure K))
  have he : (twoTorsionFixingSubgroup W : Set (Field.absoluteGaloisGroup K)) =
      ⋂ x : M, {g | X.ρ g x.val = x.val} := by
    ext g
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe, MonoidHom.mem_ker]
    constructor
    · intro hg x
      exact congrArg (fun a : Equiv.Perm M => (a x).val) hg
    · intro hg
      apply Equiv.ext
      intro x
      exact Subtype.ext (hg x)
  rw [he]
  let : DiscreteTopology X := ⟨rfl⟩
  exact isOpen_iInter_of_finite fun x =>
    (isOpen_discrete ({x.val} : Set X)).preimage (elliptic_orbit_continuous W x.val)

noncomputable def twoTorsionField (W : Affine K) : IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.fixedField (twoTorsionFixingSubgroup W)

theorem fixingSubgroup_twoTorsionField (W : Affine K) :
    (twoTorsionField W).fixingSubgroup = twoTorsionFixingSubgroup W := by
  let H : OpenSubgroup (Field.absoluteGaloisGroup K) :=
    ⟨twoTorsionFixingSubgroup W, two_torsion_fixing_subgroup_isOpen W⟩
  let H' : ClosedSubgroup (Field.absoluteGaloisGroup K) := ⟨H.toSubgroup, H.isClosed⟩
  exact InfiniteGalois.fixingSubgroup_fixedField H'

theorem finiteDimensional_twoTorsionField (W : Affine K) :
    FiniteDimensional K (twoTorsionField W) := by
  apply (InfiniteGalois.isOpen_iff_finite (twoTorsionField W)).mp
  rw [fixingSubgroup_twoTorsionField W]
  exact two_torsion_fixing_subgroup_isOpen W

theorem numberField_twoTorsionField (W : Affine K) : NumberField (twoTorsionField W) := by
  have : FiniteDimensional K (twoTorsionField W) := finiteDimensional_twoTorsionField W
  exact NumberField.of_module_finite K (twoTorsionField W)

/-- Finiteness of the restrictions to the kernel of the action suffices for
finiteness of the 2-Selmer group. -/
theorem finite_selmer_of_finite_torsion_kernel_restrictions (W : Affine K)
    (hrests : Finite (Set.range (fun (d : DyadicSelmerCocycle W 1) (g : twoTorsionFixingSubgroup W) =>
      (show geometricTwoTorsion W from ⟨(d.val g.val).val, by
        change (2 : ℕ) • (d.val g.val).val = 0
        simpa only [pow_one] using (d.val g.val).property⟩)))) :
    Finite (Quotient (dyadicSelmerSetoid W 1)) := by
  let M := geometricTwoTorsion W
  have hM : Finite M := by
    change Finite {p : Affine.Point (W⁄(AlgebraicClosure K)) // (2 : ℕ) • p = 0}
    exact elliptic_two_torsion_finite (W⁄(AlgebraicClosure K))
  let : Finite M := hM
  let H := twoTorsionFixingSubgroup W
  let f := geometricTwoTorsionAction W
  have hAut : Finite (Equiv.Perm M) :=
    Finite.of_injective (fun a : Equiv.Perm M => (a : M → M)) DFunLike.coe_injective
  let : Finite (Equiv.Perm M) := hAut
  let : Finite (Field.absoluteGaloisGroup K ⧸ H) :=
    Finite.of_injective (QuotientGroup.kerLift f) (QuotientGroup.kerLift_injective f)
  let c (d : DyadicSelmerCocycle W 1) (g : Field.absoluteGaloisGroup K) : M :=
    ⟨(d.val g).val, by
      change (2 : ℕ) • (d.val g).val = 0
      simpa only [pow_one] using (d.val g).property⟩
  have hc : Function.Injective c := by
    intro d e h
    apply Subtype.ext
    funext g
    exact Subtype.ext (congrArg (fun j : Field.absoluteGaloisGroup K → M => (j g).val) h)
  have hlaw (d : DyadicSelmerCocycle W 1) (g h : Field.absoluteGaloisGroup K) :
      c d (g*h) = c d g + f g (c d h) := Subtype.ext (d.property.2.1 g h)
  let : Finite (DyadicSelmerCocycle W 1) :=
    BSDFiniteCocycles.finite_of_finite_restrictions H (fun g x => f g x) c hc hlaw hrests
  infer_instance


/-- Restricting a Selmer cocycle to the action kernel makes each scalar
coordinate an ordinary quadratic character. -/
noncomputable def selmerQuadraticCharacter (W : Affine K) (d : DyadicSelmerCocycle W 1)
    (χ : geometricTwoTorsion W →+ ZMod 2) :
    twoTorsionFixingSubgroup W →* Multiplicative (ZMod 2) := by
  let f := geometricTwoTorsionAction W
  let c (g : Field.absoluteGaloisGroup K) : geometricTwoTorsion W :=
    ⟨(d.val g).val, by
      change (2 : ℕ) • (d.val g).val = 0
      simpa only [pow_one] using (d.val g).property⟩
  have hfix (g : twoTorsionFixingSubgroup W) (x : geometricTwoTorsion W) :
      f g.val x = x := by
    have hg : f g.val = 1 := g.property
    rw [hg]
    rfl
  have hzero : c 1 = 0 := by
    apply Subtype.ext
    have h := d.property.2.1 1 1
    simp only [one_mul, map_one] at h
    change (d.val 1).val = (d.val 1).val + (d.val 1).val at h
    exact (add_left_cancel (show (d.val 1).val + (d.val 1).val = (d.val 1).val + 0 from h.symm.trans (add_zero _).symm))
  refine { toFun := fun g => Multiplicative.ofAdd (χ (c g.val))
           map_one' := ?_
           map_mul' := ?_ }
  · change Multiplicative.ofAdd (χ (c 1)) = 1
    rw [hzero, map_zero]
    rfl
  · intro g h
    have hadd : c (g.val*h.val) = c g.val + f g.val (c h.val) :=
      Subtype.ext (d.property.2.1 g.val h.val)
    change Multiplicative.ofAdd (χ (c (g.val*h.val))) =
      Multiplicative.ofAdd (χ (c g.val)) * Multiplicative.ofAdd (χ (c h.val))
    rw [hadd, hfix, map_add]
    rfl

theorem selmerQuadraticCharacter_continuous (W : Affine K) (d : DyadicSelmerCocycle W 1)
    (χ : geometricTwoTorsion W →+ ZMod 2) :
    @Continuous _ _ _ ⊥ (selmerQuadraticCharacter W d χ) := by
  let : DiscreteTopology W.galoisRepresentation := ⟨rfl⟩
  let : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  let f (x : GeometricDyadicTorsion W 1) : Multiplicative (ZMod 2) :=
    Multiplicative.ofAdd (χ ⟨x.val, by
      change (2 : ℕ) • x.val = 0
      simpa only [pow_one] using x.property⟩)
  exact (continuous_of_discreteTopology : Continuous f).comp
    (d.property.1.comp continuous_subtype_val)

/-- Finiteness of the families of scalar quadratic characters suffices for the
2-Selmer group to be finite. -/
theorem finite_selmer_of_finite_quadratic_characters (W : Affine K)
    (h : ∀ χ : geometricTwoTorsion W →+ ZMod 2,
      Finite (Set.range (fun d : DyadicSelmerCocycle W 1 => selmerQuadraticCharacter W d χ))) :
    Finite (Quotient (dyadicSelmerSetoid W 1)) := by
  have : Finite (geometricTwoTorsion W) := by
    change Finite {p : Affine.Point (W⁄(AlgebraicClosure K)) // (2 : ℕ) • p = 0}
    exact elliptic_two_torsion_finite (W⁄(AlgebraicClosure K))
  have ht (x : geometricTwoTorsion W) : (2 : ℕ) • x = 0 := Subtype.ext x.property
  let c (d : DyadicSelmerCocycle W 1) (g : twoTorsionFixingSubgroup W) : geometricTwoTorsion W :=
    ⟨(d.val g.val).val, by
      change (2 : ℕ) • (d.val g.val).val = 0
      simpa only [pow_one] using (d.val g.val).property⟩
  apply finite_selmer_of_finite_torsion_kernel_restrictions W
  change Finite (Set.range c)
  apply BSDFiniteCocycles.finite_range_of_scalar_restrictions ht c
  intro χ
  have : Finite (Set.range (fun d : DyadicSelmerCocycle W 1 => selmerQuadraticCharacter W d χ)) := h χ
  apply Finite.of_surjective (fun t :
    Set.range (fun d : DyadicSelmerCocycle W 1 => selmerQuadraticCharacter W d χ) =>
      (⟨fun g => Multiplicative.toAdd (t.val g), by
        obtain ⟨d, hd⟩ := t.property
        exact ⟨d, by rw [← hd]; rfl⟩⟩ : Set.range (fun d g => χ (c d g))))
  rintro ⟨f, d, rfl⟩
  exact ⟨⟨selmerQuadraticCharacter W d χ, ⟨d, rfl⟩⟩, rfl⟩

end BSDContinuousCohomology






namespace BSDRestrictedSquareClasses

variable {U A B C : Type*} [CommGroup U] [CommGroup A] [CommGroup B] [CommGroup C]

abbrev squares (A : Type*) [CommGroup A] : Subgroup A := (powMonoidHom 2 : A →* A).range

abbrev SquareClasses (A : Type*) [CommGroup A] := A ⧸ squares A

/-- An element whose image is a square gives a class in the kernel of the induced map. -/
noncomputable def squareClassMap (f : A →* B) : SquareClasses A →* SquareClasses B :=
  QuotientGroup.map _ _ f (by
    rintro _ ⟨a, rfl⟩
    exact ⟨f a, (map_pow f a 2).symm⟩)

/-- If the kernel of the principal-ideal map is represented by units and its
cokernel is finite, only finitely many field square classes have square ideal. -/
theorem finite_kernel_squareClassMap (units : U →* A) (principal : A →* B) (classOf : B →* C)
    (hunit : principal.ker = units.range) (hclass : classOf.ker = principal.range)
    [Finite (SquareClasses U)] [Finite C] :
    Finite (squareClassMap principal).ker := by
  classical
  let P := {p : A × B // principal p.1 = p.2 ^ 2}
  let T := (squareClassMap principal).ker
  have hrep (t : T) : ∃ p : P, QuotientGroup.mk p.val.1 = t.val := by
    obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective (squares A) t.val
    have ht : squareClassMap principal t.val = 1 := t.property
    rw [← ha] at ht
    change squareClassMap principal (QuotientGroup.mk a) = 1 at ht
    simp only [squareClassMap, QuotientGroup.map_mk] at ht
    obtain ⟨b, hb⟩ := (QuotientGroup.eq_one_iff _).mp ht
    exact ⟨⟨(a, b), hb.symm⟩, ha⟩
  choose pick hpick using hrep
  let c (t : T) : C := classOf (pick t).val.2
  have hchoose (b : Set.range c) : ∃ t : T, c t = b.val := b.property
  choose base hbase using hchoose
  have hfib (t : T) : ∃ u : U, QuotientGroup.mk (units u) *
      (base ⟨c t, ⟨t, rfl⟩⟩).val = t.val := by
    let b : Set.range c := ⟨c t, ⟨t, rfl⟩⟩
    let s := base b
    let p := pick t
    let q := pick s
    have hsame : classOf (p.val.2 / q.val.2) = 1 := by
      rw [map_div, div_eq_one]
      exact (hbase b).symm
    have hmem : p.val.2 / q.val.2 ∈ principal.range :=
      hclass ▸ (MonoidHom.mem_ker.mpr hsame)
    obtain ⟨a, ha⟩ := hmem
    have ha' : principal (p.val.1 / (q.val.1 * a^2)) = 1 := by
      rw [map_div, map_mul, map_pow, p.property, q.property, ha, div_pow, mul_div_cancel, div_self']
    obtain ⟨u, hu⟩ := hunit ▸ (MonoidHom.mem_ker.mpr ha')
    refine ⟨u, ?_⟩
    change QuotientGroup.mk (units u) * s.val = t.val
    rw [hu, ← hpick s, ← hpick t]
    let π := QuotientGroup.mk' (squares A)
    change π (p.val.1 / (q.val.1 * a^2)) * π q.val.1 = π p.val.1
    have hsq : π (a^2) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨a, rfl⟩
    rw [map_div, map_mul, hsq, mul_one, div_mul_cancel]
  choose u hu using hfib
  let F (t : T) : Set.range c × SquareClasses U :=
    (⟨c t, ⟨t, rfl⟩⟩, QuotientGroup.mk (u t))
  apply Finite.of_injective F
  intro s t he
  have hbase' := congrArg (fun p : Set.range c × SquareClasses U => base p.1) he
  have hunit' := congrArg (fun p : Set.range c × SquareClasses U => squareClassMap units p.2) he
  change QuotientGroup.mk (units (u s)) = QuotientGroup.mk (units (u t)) at hunit'
  apply Subtype.ext
  rw [← hu s, ← hu t, hunit', hbase']

end BSDRestrictedSquareClasses

namespace BSDRestrictedSquareClasses

open IsDedekindDomain FractionalIdeal NumberField
open scoped nonZeroDivisors

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]

theorem principal_ker_eq_units :
    (toPrincipalIdeal R K).ker = (Units.map (algebraMap R K).toMonoidHom).range := by
  ext x
  rw [MonoidHom.mem_ker, toPrincipalIdeal_eq_iff, Units.val_one, ← spanSingleton_one,
    spanSingleton_eq_spanSingleton]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u⁻¹, Units.ext ?_⟩
    change algebraMap R K ((u⁻¹ : Rˣ) : R) = (x : K)
    have hx : (algebraMap R K (u : R)) * (x : K) = 1 := by
      simpa only [Algebra.smul_def, Units.smul_def] using hu
    have hne : algebraMap R K (u : R) ≠ 0 := (Units.map (algebraMap R K).toMonoidHom u).ne_zero
    apply mul_left_cancel₀ hne
    rw [← map_mul, Units.mul_inv, map_one, hx]
  · rintro ⟨u, rfl⟩
    refine ⟨u⁻¹, ?_⟩
    simp only [Units.smul_def, Algebra.smul_def, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_coe]
    rw [← map_mul, Units.inv_mul, map_one]

theorem class_ker_eq_principal :
    (ClassGroup.mk K : (FractionalIdeal R⁰ K)ˣ →* ClassGroup R).ker =
      (toPrincipalIdeal R K).range := by
  ext I
  rw [MonoidHom.mem_ker, ClassGroup.mk_eq_one_iff, mem_principal_ideals_iff]
  have h := FractionalIdeal.isPrincipal_iff (I : FractionalIdeal R⁰ K)
  exact h.trans (exists_congr fun x => eq_comm)

theorem ideal_is_square_of_even_counts (I : (FractionalIdeal R⁰ K)ˣ)
    (h : ∀ v : HeightOneSpectrum R, 2 ∣ count K v I.val) :
    ∃ J : (FractionalIdeal R⁰ K)ˣ, J ^ 2 = I := by
  classical
  let e (v : HeightOneSpectrum R) := count K v I.val / 2
  have he : ∀ᶠ v : HeightOneSpectrum R in Filter.cofinite, e v = 0 := by
    filter_upwards [FractionalIdeal.finite_factors I.val] with v hv
    simp [e, hv]
  let J : FractionalIdeal R⁰ K := ∏ᶠ v : HeightOneSpectrum R,
    (v.asIdeal : FractionalIdeal R⁰ K) ^ (e v)
  have hJ : J ≠ 0 := finprod_ne_zero fun v => zpow_ne_zero _ (coeIdeal_ne_zero.mpr v.ne_bot)
  refine ⟨Units.mk0 J hJ, Units.ext ?_⟩
  change J ^ 2 = I.val
  have hcount (v : HeightOneSpectrum R) :
      count K v (J ^ 2) = count K v I.val := by
    rw [count_pow, count_finprod K v e he]
    dsimp [e]
    exact Int.mul_ediv_cancel' (h v)
  rw [← finprod_heightOneSpectrum_factorization' K (pow_ne_zero 2 hJ),
    ← finprod_heightOneSpectrum_factorization' K I.ne_zero]
  exact finprod_congr fun v => congrArg _ (hcount v)

theorem principal_count_eq_neg_valuation (v : HeightOneSpectrum R) (x : Kˣ) :
    count K v (toPrincipalIdeal R K x).val = -Multiplicative.toAdd (v.valuationOfNeZero x) := by
  classical
  let p := IsLocalization.sec R⁰ (x : K)
  have hp : (x : K) = (algebraMap R K p.1) * (algebraMap R K (p.2 : R))⁻¹ := by
    rw [← div_eq_mul_inv, ← IsFractionRing.mk'_eq_div]
    exact (IsLocalization.mk'_sec K (x : K)).symm
  have hI : (toPrincipalIdeal R K x).val =
      spanSingleton R⁰ (algebraMap R K (p.2 : R))⁻¹ * ↑(Ideal.span {p.1}) := by
    rw [coe_toPrincipalIdeal, hp, coeIdeal_span_singleton, spanSingleton_mul_spanSingleton, mul_comm]
  rw [count_well_defined K v (toPrincipalIdeal R K x).ne_zero hI]
  change _ = -Multiplicative.toAdd (v.valuationOfNeZeroToFun x)
  simp only [HeightOneSpectrum.valuationOfNeZeroToFun, p, toAdd_ofAdd]
  ring

theorem valuation_mod_two_mk_eq_one_iff (v : HeightOneSpectrum R) (x : Kˣ) :
    v.valuationOfNeZeroMod 2 (QuotientGroup.mk x : SquareClasses Kˣ) = 1 ↔
      2 ∣ Multiplicative.toAdd (v.valuationOfNeZero x) := by
  classical
  let e := (Int.quotientZMultiplesNatEquivZMod 2).toMultiplicative
  change e (Multiplicative.ofAdd (QuotientAddGroup.mk (Multiplicative.toAdd (v.valuationOfNeZero x)))) = 1 ↔ _
  rw [← e.map_one, e.injective.eq_iff]
  change QuotientAddGroup.mk (Multiplicative.toAdd (v.valuationOfNeZero x)) =
    (0 : ℤ ⧸ AddSubgroup.zmultiples (2 : ℤ)) ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  exact Int.mem_zmultiples_iff

/-- The number-field square classes with even valuations off a finite set are finite. -/
theorem finite_valuation_restricted_square_classes (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite) :
    Finite (selmerGroup (K := F) (S := S) (n := 2)) := by
  classical
  have hempty : Finite (selmerGroup (K := F) (S := (∅ : Set (HeightOneSpectrum (𝓞 F)))) (n := 2)) := by
    let f := toPrincipalIdeal (𝓞 F) F
    have : Group.FG (𝓞 F)ˣ := Group.fg_iff_monoid_fg.mpr inferInstance
    let := Subgroup.finiteIndex_range_powMonoidHom_of_fg (𝓞 F)ˣ (n := 2) (by decide)
    have : Finite (squareClassMap f).ker := finite_kernel_squareClassMap
      (Units.map (algebraMap (𝓞 F) F).toMonoidHom) f (ClassGroup.mk F)
      principal_ker_eq_units class_ker_eq_principal
    have hm (x : selmerGroup (K := F) (S := (∅ : Set (HeightOneSpectrum (𝓞 F)))) (n := 2)) :
        x.val ∈ (squareClassMap f).ker := by
      obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective (squares Fˣ) x.val
      rw [← ha, MonoidHom.mem_ker]
      change squareClassMap f (QuotientGroup.mk a) = 1
      rw [squareClassMap, QuotientGroup.map_mk, QuotientGroup.eq_one_iff]
      apply ideal_is_square_of_even_counts
      intro v
      have hv := x.property v (Set.notMem_empty v)
      rw [← ha] at hv
      rw [principal_count_eq_neg_valuation, dvd_neg]
      exact (valuation_mod_two_mk_eq_one_iff v a).mp hv
    exact Finite.of_injective (fun x => (⟨x.val, hm x⟩ : (squareClassMap f).ker))
      (fun _ _ h => Subtype.ext (congrArg (fun x : (squareClassMap f).ker => x.val) h))
  let v := selmerGroup.valuation (K := F) (S := S) (n := 2)
  have : Finite S := hS
  have hker : Finite v.ker := by
    rw [selmerGroup.valuation_ker_eq]
    let T := selmerGroup (K := F) (S := (∅ : Set (HeightOneSpectrum (𝓞 F)))) (n := 2)
    exact Finite.of_injective (fun x => (⟨x.val.val, x.property⟩ : T))
      (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x : T => x.val) h)))
  exact v.finite_iff_finite_ker_range.mpr ⟨hker, inferInstance⟩

end BSDRestrictedSquareClasses



namespace BSDQuadraticCharacters

open scoped Classical

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [IsGalois F L]

abbrev Character (F L : Type*) [Field F] [Field L] [Algebra F L] :=
  (L ≃ₐ[F] L) →* Multiplicative (ZMod 2)

def sign (x : Multiplicative (ZMod 2)) : L := if x = 1 then 1 else -1

theorem eq_of_nontrivial {x y : Multiplicative (ZMod 2)} (hx : x ≠ 1) (hy : y ≠ 1) : x = y := by
  apply Multiplicative.toAdd.injective
  have hx' : x.toAdd ≠ 0 := fun h => hx (Multiplicative.toAdd.injective h)
  have hy' : y.toAdd ≠ 0 := fun h => hy (Multiplicative.toAdd.injective h)
  have h (u : ZMod 2) : u = 0 ∨ u = 1 := by
    fin_cases u
    · left; rfl
    · right; rfl
  rw [(h x.toAdd).resolve_left hx', (h y.toAdd).resolve_left hy']

theorem quadratic_mul_self (x : Multiplicative (ZMod 2)) : x * x = 1 := by
  apply Multiplicative.toAdd.injective
  change x.toAdd + x.toAdd = 0
  generalize x.toAdd = u
  fin_cases u <;> decide

/-- A square-class representative and a nonzero square root whose Galois
action realizes the quadratic character. -/
def Represents (χ : Character F L) (a : Fˣ) (b : Lˣ) : Prop :=
  (b : L) ^ 2 = algebraMap F L a.val ∧
  ∀ σ : L ≃ₐ[F] L, σ b.val = sign (L := L) (χ σ) * b.val

set_option maxHeartbeats 1600000 in
theorem exists_representation (χ : Character F L)
    (hχ : @Continuous _ _ _ ⊥ χ) :
    ∃ (a : Fˣ) (b : Lˣ), Represents χ a b := by
  by_cases hzero : ∀ σ, χ σ = 1
  · refine ⟨1, 1, ?_, ?_⟩
    · simp
    · intro σ
      simp [sign, hzero]
  push Not at hzero
  obtain ⟨g, hg⟩ := hzero
  let : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  have : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  let M : OpenSubgroup (L ≃ₐ[F] L) :=
    ⟨χ.ker, (isOpen_discrete ({1} : Set (Multiplicative (ZMod 2)))).preimage hχ⟩
  let H : ClosedSubgroup (L ≃ₐ[F] L) := ⟨χ.ker, M.isClosed⟩
  let E := IntermediateField.fixedField χ.ker
  have hE : E.fixingSubgroup = χ.ker := InfiniteGalois.fixingSubgroup_fixedField H
  have moved : g ∉ E.fixingSubgroup := hE ▸ hg
  rw [IntermediateField.mem_fixingSubgroup_iff E] at moved
  push Not at moved
  obtain ⟨x, hx, hgx⟩ := moved
  have hfix (σ : L ≃ₐ[F] L) (hσ : χ σ = 1) : σ x = x :=
    (IntermediateField.mem_fixingSubgroup_iff E σ).mp (hE.symm ▸ hσ) x hx
  let b := x - g x
  have hb : b ≠ 0 := sub_ne_zero.mpr hgx.symm
  have hfix_b (σ : L ≃ₐ[F] L) (hσ : χ σ = 1) : σ b = b := by
    have hconj : χ (g⁻¹*σ*g) = 1 := by rw [map_mul, map_mul, hσ, mul_one, map_inv, inv_mul_cancel]
    have heq := congrArg (fun y : L => g y) (hfix (g⁻¹*σ*g) hconj)
    have hσg : σ (g x) = g x := by
      change ((g*(g⁻¹*σ*g)) : L ≃ₐ[F] L) x = g x at heq
      rwa [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul] at heq
    simp only [b, map_sub, hfix σ hσ, hσg]
  have hneg : g b = -b := by
    have hgg : χ (g*g) = 1 := by rw [map_mul, quadratic_mul_self]
    have he := hfix (g*g) hgg
    change g (g x) = x at he
    simp only [b, map_sub, he, neg_sub]
  have hact (σ : L ≃ₐ[F] L) : σ b = sign (L := L) (χ σ) * b := by
    by_cases hσ : χ σ = 1
    · simp [sign, hσ, hfix_b σ hσ]
    · have hχeq : χ σ = χ g := eq_of_nontrivial hσ hg
      have hker : χ (σ*g⁻¹) = 1 := by rw [map_mul, map_inv, hχeq, mul_inv_cancel]
      have heq : (σ*g⁻¹) (g b) = -b := by rw [hneg, map_neg, hfix_b _ hker]
      change ((σ*g⁻¹)*g : L ≃ₐ[F] L) b = -b at heq
      rw [mul_assoc, inv_mul_cancel, mul_one] at heq
      simpa [sign, hσ] using heq
  obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (b^2)).mpr (fun σ => by
    rw [map_pow, hact]
    by_cases hσ : χ σ = 1 <;> simp [sign, hσ])
  have ha₀ : a ≠ 0 := by
    intro h
    rw [h, map_zero] at ha
    exact (pow_ne_zero 2 hb) ha.symm
  exact ⟨Units.mk0 a ha₀, Units.mk0 b hb, ha.symm, hact⟩


abbrev SquareClasses (F : Type*) [Field F] := Fˣ ⧸ (powMonoidHom 2 : Fˣ →* Fˣ).range

omit [IsGalois F L] in
theorem eq_character_of_eq_square_class [CharZero L]
    {χ ψ : Character F L} {a c : Fˣ} {b d : Lˣ}
    (hχ : Represents χ a b) (hψ : Represents ψ c d)
    (hclass : (QuotientGroup.mk a : SquareClasses F) = QuotientGroup.mk c) :
    χ = ψ := by
  obtain ⟨u, hu⟩ := QuotientGroup.eq_iff_div_mem.mp hclass
  have hu' : (u : F)^2 = (a : F)/(c : F) := by
    change u^2 = a / c at hu
    simpa only [Units.val_pow_eq_pow_val, Units.val_div_eq_div_val] using congrArg (fun z : Fˣ => z.val) hu
  have hsq : ((b : L)/(d : L))^2 = (algebraMap F L (u : F))^2 := by
    rw [div_pow, hχ.1, hψ.1, ← map_pow, hu', map_div₀]
  have hrat (σ : L ≃ₐ[F] L) : σ ((b : L)/(d : L)) = (b : L)/(d : L) := by
    rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hsq with h | h
    · rw [h, AlgEquiv.commutes]
    · rw [h, map_neg, AlgEquiv.commutes]
  apply MonoidHom.ext
  intro σ
  have ha := hrat σ
  rw [map_div₀, hχ.2, hψ.2] at ha
  have hd0 : sign (L := L) (ψ σ) * (d : L) ≠ 0 := by
    apply mul_ne_zero _ d.ne_zero
    by_cases h : ψ σ = 1 <;> simp [sign,h]
  have heq := (div_eq_div_iff hd0 d.ne_zero).mp ha
  have hsign : sign (L := L) (χ σ) = sign (L := L) (ψ σ) := by
    apply mul_right_cancel₀ (mul_ne_zero b.ne_zero d.ne_zero)
    rw [← mul_assoc, heq, mul_left_comm]
  by_cases hχσ : χ σ = 1 <;> by_cases hψσ : ψ σ = 1
  · rw [hχσ, hψσ]
  · simp [sign,hχσ,hψσ] at hsign
    norm_num at hsign
  · simp [sign,hχσ,hψσ] at hsign
    norm_num at hsign
  · exact eq_of_nontrivial hχσ hψσ

theorem eq_square_class_of_same_character
    {χ : Character F L} {a c : Fˣ} {b d : Lˣ}
    (h₁ : Represents χ a b) (h₂ : Represents χ c d) :
    (QuotientGroup.mk a : SquareClasses F) = QuotientGroup.mk c := by
  have hrat : ∀ σ : L ≃ₐ[F] L, σ ((b : L)/(d : L)) = (b : L)/(d : L) := by
    intro σ
    rw [map_div₀, h₁.2, h₂.2]
    apply mul_div_mul_left
    by_cases h : χ σ = 1 <;> simp [sign, h]
  obtain ⟨x, hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr hrat
  have hxn : x ≠ 0 := by
    intro h
    rw [h, map_zero] at hx
    exact (div_ne_zero b.ne_zero d.ne_zero) hx.symm
  have hsq : x^2 = (a : F)/(c : F) := by
    apply (algebraMap F L).injective
    rw [map_pow, hx, div_pow, h₁.1, h₂.1, map_div₀]
  apply QuotientGroup.eq_iff_div_mem.mpr
  refine ⟨Units.mk0 x hxn, Units.ext ?_⟩
  simpa only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_div_eq_div_val, Units.val_mk0] using hsq

/-- Distinct continuous quadratic characters determine distinct square classes. -/
theorem continuous_characters_embed_in_square_classes [CharZero L] :
    Nonempty ({χ : Character F L // @Continuous _ _ _ ⊥ χ} ↪ SquareClasses F) := by
  classical
  have hex (χ : {χ : Character F L // @Continuous _ _ _ ⊥ χ}) := exists_representation χ.val χ.property
  choose a b hab using hex
  refine ⟨⟨fun χ => QuotientGroup.mk (a χ), ?_⟩⟩
  intro χ ψ h
  exact Subtype.ext (eq_character_of_eq_square_class (hab χ) (hab ψ) h)

end BSDQuadraticCharacters





namespace BSDQuadraticCharacters

open scoped Topology

/-- Viewing a field automorphism over an intermediate field as a member of its
fixing subgroup is continuous for the Krull topology. -/
theorem continuous_to_fixing_subgroup {F L : Type*} [Field F] [Field L] [Algebra F L]
    [IsGalois F L] (E : IntermediateField F L) :
    Continuous E.fixingSubgroupEquiv.symm := by
  let f : (L ≃ₐ[E] L) →* (L ≃ₐ[F] L) :=
    E.fixingSubgroup.subtype.comp E.fixingSubgroupEquiv.symm.toMonoidHom
  have hf : Continuous f := by
    apply continuous_of_continuousAt_one f
    refine continuousAt_def.mpr fun A hA => ?_
    rw [map_one, krullTopology_mem_nhds_one_iff] at hA
    obtain ⟨D, hD, hDA⟩ := hA
    let : FiniteDimensional F D := hD
    obtain ⟨x, hx⟩ := Field.exists_primitive_element F D
    have hDx : IntermediateField.adjoin F {x.val} = D := by
      rw [← IntermediateField.lift_adjoin_simple F D x, hx, IntermediateField.lift_top]
    have hopen := stabilizer_isOpen_of_isIntegral (K := E) x.val
    apply Filter.mem_of_superset (hopen.mem_nhds (MulAction.mem_stabilizer_iff.mpr (one_smul _ _)))
    intro σ hσ
    apply hDA
    apply (IntermediateField.mem_fixingSubgroup_iff D (f σ)).mpr
    intro y hy
    rw [← hDx] at hy
    apply (IntermediateField.forall_mem_adjoin_smul_eq_self_iff F (f σ)).mpr _ y hy
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact MulAction.mem_stabilizer_iff.mp hσ
  exact continuous_induced_rng.mpr hf

end BSDQuadraticCharacters



namespace BSDQuadraticCharacters

open NumberField IsDedekindDomain

/-- A square in an extension of ramification index one has even valuation
already downstairs. -/
theorem even_valuation_of_square_of_ramification_index_one
    {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E))
    [w.asIdeal.LiesOver v.asIdeal] (hw : v.asIdeal.ramificationIdx' w.asIdeal = 1)
    (a : Fˣ) (b : Eˣ) (hsq : (b : E)^2 = algebraMap F E (a : F)) :
    2 ∣ Multiplicative.toAdd (v.valuationOfNeZero a) := by
  have h := HeightOneSpectrum.valuation_liesOver E v w (a : F)
  rw [hw, pow_one, ← hsq, map_pow] at h
  have h' : v.valuationOfNeZero a = (w.valuationOfNeZero b)^2 := by
    apply WithZero.coe_injective
    simpa only [WithZero.coe_pow, HeightOneSpectrum.valuationOfNeZero_eq] using h
  refine ⟨Multiplicative.toAdd (w.valuationOfNeZero b), ?_⟩
  exact congrArg Multiplicative.toAdd h'

end BSDQuadraticCharacters



namespace BSDQuadraticCharacters

open WithZero

/-- On a split cubic with distinct reductions, the square-class coordinate
x - a of a point away from the two-torsion has even valuation. -/
theorem split_cubic_x_sub_even {F : Type*} [Field F] (v : Valuation F (WithZero (Multiplicative ℤ)))
    (a b c x y : F) (ha : v a ≤ 1) (hb : v b ≤ 1) (hc : v c ≤ 1)
    (hba : v (b-a) = 1) (hca : v (c-a) = 1)
    (hy₀ : y ≠ 0) (hy : y^2 = (x-a)*(x-b)*(x-c)) :
    2 ∣ WithZero.log (v (x-a)) := by
  have hnonzero : (x-a)*(x-b)*(x-c) ≠ 0 := hy ▸ pow_ne_zero 2 hy₀
  have hna : v (x-a) ≠ 0 := (map_ne_zero v).mpr (left_ne_zero_of_mul (left_ne_zero_of_mul hnonzero))
  have hnb : v (x-b) ≠ 0 := (map_ne_zero v).mpr (right_ne_zero_of_mul (left_ne_zero_of_mul hnonzero))
  have hnc : v (x-c) ≠ 0 := (map_ne_zero v).mpr (right_ne_zero_of_mul hnonzero)
  have hvalue := congrArg (fun z => WithZero.log (v z)) hy
  simp only [map_mul, map_pow, log_pow, log_mul (mul_ne_zero hna hnb) hnc, log_mul hna hnb,
    Int.nsmul_eq_mul, Nat.cast_ofNat] at hvalue
  rcases le_or_gt (v x) 1 with hx | hx
  · have hxa := v.map_sub_le hx ha
    by_cases h : v (x-a) = 1
    · simp [h]
    have hlt : v (x-a) < 1 := hxa.lt_of_ne h
    have hsep (p : F) (hp : v p ≤ 1) (hpa : v (p-a) = 1) : v (x-p) = 1 := by
      apply le_antisymm (v.map_sub_le hx hp)
      by_contra! hxp
      have he : x-a-(x-p) = p-a := by ring
      have hm' : v (p-a) < 1 := by
        have hm'' := v.map_sub_le (le_max_left (v (x-a)) (v (x-p))) (le_max_right (v (x-a)) (v (x-p)))
        rw [he] at hm''
        exact hm''.trans_lt (max_lt hlt hxp)
      exact hm'.ne hpa
    rw [hsep b hb hba, hsep c hc hca, log_one, add_zero, add_zero] at hvalue
    exact ⟨WithZero.log (v y), hvalue.symm⟩
  · rw [v.map_sub_eq_of_lt_left (ha.trans_lt hx), v.map_sub_eq_of_lt_left (hb.trans_lt hx),
      v.map_sub_eq_of_lt_left (hc.trans_lt hx)] at hvalue
    rw [v.map_sub_eq_of_lt_left (ha.trans_lt hx)]
    refine ⟨WithZero.log (v y) - WithZero.log (v x), ?_⟩
    omega


/-- A root of a monic cubic with integral coefficients is integral. -/
theorem cubic_root_integral {F : Type*} [Field F] (v : Valuation F (WithZero (Multiplicative ℤ)))
    (b c d r : F) (hb : v b ≤ 1) (hc : v c ≤ 1) (hd : v d ≤ 1)
    (hr : r^3 + b*r^2 + c*r + d = 0) : v r ≤ 1 := by
  by_contra! h
  have h₂ : v r ^ 2 < v r ^ 3 := by
    rw [pow_succ (v r) 2]
    calc
      v r ^ 2 = v r ^ 2 * 1 := (mul_one _).symm
      _ < _ := mul_lt_mul_of_pos_left h (pow_pos (zero_lt_one.trans h) 2)
  have h₁ : v r < v r ^ 2 := by
    rw [pow_two]
    calc
      v r = v r * 1 := (mul_one _).symm
      _ < _ := mul_lt_mul_of_pos_left h (zero_lt_one.trans h)
  have hb₂ : v (b*r^2) < v r ^ 3 := by
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left _root_.zero_le hb).trans_lt h₂
  have hcr : v (c*r) < v r ^ 3 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left _root_.zero_le hc).trans_lt (h₁.trans h₂)
  have he : r^3 = -(b*r^2 + c*r + d) := by
    linear_combination hr
  have hval := v.map_add_lt (v.map_add_lt hb₂ hcr) (hd.trans_lt (h.trans (h₁.trans h₂)))
  rw [← v.map_neg (b*r^2 + c*r + d), ← he, map_pow] at hval
  exact (lt_irrefl _) hval

/-- For a short model split over this field, good odd reduction forces every
difference between the three roots to have unit valuation. -/
theorem split_cubic_root_differences_unit {F : Type*} [Field F]
    (v : Valuation F (WithZero (Multiplicative ℤ))) (a b c : F)
    (ha : v a ≤ 1) (hb : v b ≤ 1) (hc : v c ≤ 1) (htwo : v (2 : F) = 1)
    (hDisc : v (16 * ((b-a)*(c-a)*(c-b))^2) = 1) :
    v (b-a) = 1 ∧ v (c-a) = 1 ∧ v (c-b) = 1 := by
  have h₁ := v.map_sub_le hb ha
  have h₂ := v.map_sub_le hc ha
  have h₃ := v.map_sub_le hc hb
  have h16 : v (16 : F) = 1 := by
    rw [show (16 : F) = (2 : F)^4 by norm_num, map_pow, htwo, one_pow]
  rw [map_mul, h16, one_mul, map_pow, map_mul, map_mul] at hDisc
  let p := v (b-a) * v (c-a) * v (c-b)
  have hp₁ : p ≤ v (b-a) :=
    (mul_le_of_le_one_right _root_.zero_le h₃).trans (mul_le_of_le_one_right _root_.zero_le h₂)
  have hp₂ : p ≤ v (c-a) :=
    (mul_le_of_le_one_right _root_.zero_le h₃).trans (mul_le_of_le_one_left _root_.zero_le h₁)
  have hp₃ : p ≤ v (c-b) :=
    mul_le_of_le_one_left _root_.zero_le ((mul_le_of_le_one_right _root_.zero_le h₂).trans h₁)
  have hp : p = 1 := by
    have hple : p ≤ 1 := hp₁.trans h₁
    apply le_antisymm hple
    change p^2 = 1 at hDisc
    rw [← hDisc, pow_two]
    exact mul_le_of_le_one_right _root_.zero_le hple
  exact ⟨le_antisymm h₁ (hp ▸ hp₁), le_antisymm h₂ (hp ▸ hp₂), le_antisymm h₃ (hp ▸ hp₃)⟩


/-- The discriminant of the Weierstrass model with right-hand side
`(x-a)(x-b)(x-c)`. -/
theorem split_model_discriminant {F : Type*} [CommRing F] (a b c : F) :
    (show WeierstrassCurve F from ⟨0, -(a+b+c), 0, a*b+a*c+b*c, -(a*b*c)⟩).Δ =
      16 * ((b-a)*(c-a)*(c-b))^2 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

end BSDQuadraticCharacters




namespace BSDContinuousCohomology

open WeierstrassCurve NumberField IsDedekindDomain

variable {F : Type*} [Field F] [NumberField F]

/-- Any nonzero field element has valuation one at all but finitely many primes. -/
theorem eventually_valuation_one (x : F) (hx : x ≠ 0) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, v.valuation F x = 1 := by
  let a : Fˣ := Units.mk0 x hx
  filter_upwards [FractionalIdeal.finite_factors (toPrincipalIdeal (𝓞 F) F a).val] with v hv
  rw [BSDRestrictedSquareClasses.principal_count_eq_neg_valuation] at hv
  have h : v.valuationOfNeZero a = 1 :=
    Multiplicative.toAdd.injective (by change _ = (0 : ℤ); exact neg_eq_zero.mp hv)
  have hv' := congrArg (fun z : Multiplicative ℤ => (z : WithZero (Multiplicative ℤ))) h
  simpa only [HeightOneSpectrum.valuationOfNeZero_eq, WithZero.coe_one, a, Units.val_mk0] using hv'

theorem eventually_valuation_le_one (x : F) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, v.valuation F x ≤ 1 := by
  by_cases h : x = 0
  · simp [h]
  · exact (eventually_valuation_one x h).mono fun v hv => hv.le

/-- Away from a finite set of primes, the given equation is integral, the
discriminant is a unit and the residue characteristic is odd. -/
theorem eventually_integral_unit_discriminant_and_two (W : Affine F) [W.IsElliptic] :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      v.valuation F W.a₁ ≤ 1 ∧ v.valuation F W.a₂ ≤ 1 ∧ v.valuation F W.a₃ ≤ 1 ∧
      v.valuation F W.a₄ ≤ 1 ∧ v.valuation F W.a₆ ≤ 1 ∧
      v.valuation F W.Δ = 1 ∧ v.valuation F (2 : F) = 1 := by
  filter_upwards [eventually_valuation_le_one W.a₁, eventually_valuation_le_one W.a₂,
    eventually_valuation_le_one W.a₃, eventually_valuation_le_one W.a₄,
    eventually_valuation_le_one W.a₆, eventually_valuation_one W.Δ W.Δ'.ne_zero,
    eventually_valuation_one (2 : F) two_ne_zero] with v h₁ h₂ h₃ h₄ h₆ hΔ htwo
  exact ⟨h₁, h₂, h₃, h₄, h₆, hΔ, htwo⟩

end BSDContinuousCohomology


namespace BSDContinuousCohomology

open NumberField IsDedekindDomain WeierstrassCurve
open scoped Classical

universe u

variable {K : Type u} [Field K] [NumberField K]

/-- Identify the kernel of the two-torsion action with the Galois group
over its finite fixed field inside the original algebraic closure. -/
noncomputable def twoTorsionFieldGaloisEquiv (W : Affine K) :
    (AlgebraicClosure K ≃ₐ[twoTorsionField W] AlgebraicClosure K) ≃*
      twoTorsionFixingSubgroup W :=
  (twoTorsionField W).fixingSubgroupEquiv.symm.trans
    (MulEquiv.subgroupCongr (fixingSubgroup_twoTorsionField W))

theorem continuous_twoTorsionFieldGaloisEquiv (W : Affine K) :
    Continuous (twoTorsionFieldGaloisEquiv W) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun σ : AlgebraicClosure K ≃ₐ[twoTorsionField W] AlgebraicClosure K =>
    ((twoTorsionField W).fixingSubgroupEquiv.symm σ).val)
  exact continuous_subtype_val.comp
    (BSDQuadraticCharacters.continuous_to_fixing_subgroup (twoTorsionField W))

noncomputable def selmerCharacterOverTorsionField (W : Affine K)
    (d : DyadicSelmerCocycle W 1) (χ : geometricTwoTorsion W →+ ZMod 2) :
    BSDQuadraticCharacters.Character (twoTorsionField W) (AlgebraicClosure K) :=
  (selmerQuadraticCharacter W d χ).comp (twoTorsionFieldGaloisEquiv W).toMonoidHom

/-- A character obtained from a registered Selmer cocycle has a square-class
representative over the finite two-torsion field. -/
theorem selmer_character_has_square_class (W : Affine K)
    (d : DyadicSelmerCocycle W 1) (χ : geometricTwoTorsion W →+ ZMod 2) :
    ∃ (a : (twoTorsionField W)ˣ) (b : (AlgebraicClosure K)ˣ),
      BSDQuadraticCharacters.Represents (selmerCharacterOverTorsionField W d χ) a b := by
  apply BSDQuadraticCharacters.exists_representation
  exact (selmerQuadraticCharacter_continuous W d χ).comp (continuous_twoTorsionFieldGaloisEquiv W)

/-- The single remaining input for 2-Selmer finiteness is a common finite set
of primes outside which the representing square classes have even valuation. -/
theorem finite_selmer_of_even_valuations (W : Affine K)
    (hval : let E := twoTorsionField W
      letI : NumberField E := numberField_twoTorsionField W
      ∃ S : Set (HeightOneSpectrum (𝓞 E)), S.Finite ∧
        ∀ (d : DyadicSelmerCocycle W 1) (χ : geometricTwoTorsion W →+ ZMod 2),
          ∃ (a : Eˣ) (b : (AlgebraicClosure K)ˣ),
            BSDQuadraticCharacters.Represents (selmerCharacterOverTorsionField W d χ) a b ∧
            ∀ v : HeightOneSpectrum (𝓞 E), v ∉ S →
              2 ∣ Multiplicative.toAdd (v.valuationOfNeZero a)) :
    Finite (Quotient (dyadicSelmerSetoid W 1)) := by
  let E := twoTorsionField W
  let : NumberField E := numberField_twoTorsionField W
  obtain ⟨S, hS, hs⟩ := hval
  apply finite_selmer_of_finite_quadratic_characters W
  intro χ
  let T := Set.range (fun d : DyadicSelmerCocycle W 1 => selmerQuadraticCharacter W d χ)
  let U := selmerGroup (K := E) (S := S) (n := 2)
  let : Finite U := BSDRestrictedSquareClasses.finite_valuation_restricted_square_classes E S hS
  let e := twoTorsionFieldGaloisEquiv W
  have hrep (t : T) : ∃ (a : Eˣ) (b : (AlgebraicClosure K)ˣ),
      BSDQuadraticCharacters.Represents (t.val.comp e.toMonoidHom) a b ∧
      ∀ v : HeightOneSpectrum (𝓞 E), v ∉ S →
        2 ∣ Multiplicative.toAdd (v.valuationOfNeZero a) := by
    obtain ⟨d, hd⟩ := t.property
    rw [← hd]
    exact hs d χ
  choose a b hab using hrep
  let f (t : T) : U := ⟨QuotientGroup.mk (a t), fun v hv =>
    (BSDRestrictedSquareClasses.valuation_mod_two_mk_eq_one_iff v (a t)).mpr ((hab t).2 v hv)⟩
  apply Finite.of_injective f
  intro s t h
  apply Subtype.ext
  have heq := BSDQuadraticCharacters.eq_character_of_eq_square_class
    (hab s).1 (hab t).1 (congrArg (fun x : U => x.val) h)
  apply MonoidHom.ext
  intro g
  obtain ⟨σ, rfl⟩ := e.surjective g
  exact DFunLike.congr_fun heq σ

end BSDContinuousCohomology


namespace BSDContinuousCohomology

open WeierstrassCurve NumberField IsDedekindDomain TopRep
open scoped Classical

universe u v

section Extension

variable {K : Type u} {M : Type v} [Field K] [Field M] [CharZero K] [Algebra K M]
variable [Algebra (AlgebraicClosure K) (AlgebraicClosure M)]
variable [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure M)]

/-- The absolute Galois restriction map commutes with embedding the geometric
points into the algebraic closure of the larger base field. -/
theorem mapOfAlgebra_equivariant_on_points (W : Affine K) (σ : Field.absoluteGaloisGroup M)
    (P : Affine.Point (W⁄(AlgebraicClosure K))) :
    let f := IsScalarTower.toAlgHom K (AlgebraicClosure K) (AlgebraicClosure M)
    Affine.Point.map (W' := W) f (W.galoisRepresentation.ρ (Field.absoluteGaloisGroup.mapOfAlgebra K M σ) P) =
      Affine.Point.map (W' := W) (σ.toAlgHom.restrictScalars K) (Affine.Point.map (W' := W) f P) := by
  dsimp only
  let f := IsScalarTower.toAlgHom K (AlgebraicClosure K) (AlgebraicClosure M)
  let τ := Field.absoluteGaloisGroup.mapOfAlgebra K M σ
  change Affine.Point.map (W' := W) f (Affine.Point.map (W' := W) τ.toAlgHom P) =
    Affine.Point.map (W' := W) (σ.toAlgHom.restrictScalars K) (Affine.Point.map (W' := W) f P)
  rw [Affine.Point.map_map, Affine.Point.map_map]
  have h : f.comp τ.toAlgHom = (σ.toAlgHom.restrictScalars K).comp f := by
    ext x
    exact ((σ.restrictScalarsHom K).restrictNormal_commutes (AlgebraicClosure K) x)
  exact congrArg (fun g : AlgebraicClosure K →ₐ[K] AlgebraicClosure M =>
    Affine.Point.map (W' := W) g P) h


variable [CharZero M]

omit [CharZero K] [Algebra (AlgebraicClosure K) (AlgebraicClosure M)]
  [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure M)] in
/-- A geometric point fixed by the local absolute Galois group descends to
a point over the local ground field. -/
theorem point_of_local_fixed (W : Affine K) (Q : Affine.Point (W⁄(AlgebraicClosure M)))
    (hQ : ∀ σ : Field.absoluteGaloisGroup M,
      Affine.Point.map (W' := W) (σ.toAlgHom.restrictScalars K) Q = Q) :
    ∃ P : Affine.Point (W⁄M),
      Affine.Point.map (W' := W) ((Algebra.ofId M (AlgebraicClosure M)).restrictScalars K) P = Q := by
  let i := Algebra.ofId M (AlgebraicClosure M)
  cases Q with
  | zero => exact ⟨0, map_zero _⟩
  | some x y h =>
    have hxy (σ : Field.absoluteGaloisGroup M) : σ.toAlgHom x = x ∧ σ.toAlgHom y = y := by
      have hs := hQ σ
      rw [Affine.Point.map_some] at hs
      exact ⟨(Affine.Point.some.inj hs).1, (Affine.Point.some.inj hs).2⟩
    obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr (fun g => (hxy g).1)
    obtain ⟨b, hb⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr (fun g => (hxy g).2)
    have hbase : Affine.Nonsingular (W⁄M) a b := by
      apply (W.baseChange_nonsingular i.injective a b).mp
      change Affine.Nonsingular (W⁄(AlgebraicClosure M)) (algebraMap M (AlgebraicClosure M) a)
        (algebraMap M (AlgebraicClosure M) b)
      rwa [ha, hb]
    refine ⟨.some a b hbase, ?_⟩
    rw [Affine.Point.map_some]
    simp only [Affine.Point.some.injEq]
    exact ⟨ha, hb⟩

end Extension


section LocalPoints

variable {K : Type u} {M : Type v} [Field K] [NumberField K] [Field M] [CharZero M]

/-- For the actual restriction map used in the BSD definition, a local
coboundary of a two-torsion cocycle is the displacement of a half of a local
rational point. -/
theorem local_halves_for_field_map (f : K →+* M) (W : Affine K) (d : DyadicSelmerCocycle W 1)
    (hlocal : ∃ b : W.galoisRepresentation, ∀ σ : Field.absoluteGaloisGroup M,
      (d.val (Field.absoluteGaloisGroup.map f σ)).val =
        W.galoisRepresentation.ρ (Field.absoluteGaloisGroup.map f σ) b - b) :
    letI : Algebra K M := f.toAlgebra
    let e : AlgebraicClosure K →ₐ[K] AlgebraicClosure M := IsAlgClosed.lift
    ∃ (P : Affine.Point (W⁄M)) (Q : Affine.Point (W⁄(AlgebraicClosure M))),
      (2 : ℕ) • Q =
        Affine.Point.map (W' := W) ((Algebra.ofId M (AlgebraicClosure M)).restrictScalars K) P ∧
      ∀ σ : Field.absoluteGaloisGroup M,
        Affine.Point.map (W' := W) e ((d.val (Field.absoluteGaloisGroup.map f σ)).val) =
          Affine.Point.map (W' := W) (σ.toAlgHom.restrictScalars K) Q - Q := by
  let : Algebra K M := f.toAlgebra
  let e : AlgebraicClosure K →ₐ[K] AlgebraicClosure M := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure M) := e.toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure M) := IsScalarTower.of_algHom e
  obtain ⟨b, hb⟩ := hlocal
  let b' : Affine.Point (W⁄(AlgebraicClosure K)) := b
  let eP := Affine.Point.map (W' := W) e
  let Q := eP b'
  let c (σ : Field.absoluteGaloisGroup M) : Affine.Point (W⁄(AlgebraicClosure K)) :=
    (d.val (Field.absoluteGaloisGroup.map f σ)).val
  have hd (σ : Field.absoluteGaloisGroup M) :
      eP (c σ) = Affine.Point.map (W' := W) (σ.toAlgHom.restrictScalars K) Q - Q := by
    let r : Affine.Point (W⁄(AlgebraicClosure K)) :=
      W.galoisRepresentation.ρ (Field.absoluteGaloisGroup.map f σ) b
    have hb' : c σ = r - b' := hb σ
    calc
      eP (c σ) = eP (r-b') := congrArg eP hb'
      _ = eP r - Q := map_sub eP r b'
      _ = Affine.Point.map (W' := W) (σ.toAlgHom.restrictScalars K) Q - Q :=
        congrArg (fun x => x-Q) (mapOfAlgebra_equivariant_on_points W σ b')
  have hf (σ : Field.absoluteGaloisGroup M) :
      Affine.Point.map (W' := W) (σ.toAlgHom.restrictScalars K) ((2 : ℕ) • Q) = (2 : ℕ) • Q := by
    rw [← sub_eq_zero, map_nsmul, ← nsmul_sub, ← hd σ, ← map_nsmul]
    have htwo : (2 : ℕ) • c σ = 0 := by
      change (2 : ℕ) • (d.val (Field.absoluteGaloisGroup.map f σ)).val = 0
      simpa only [pow_one] using (d.val (Field.absoluteGaloisGroup.map f σ)).property
    rw [htwo, map_zero]
  obtain ⟨P, hP⟩ := point_of_local_fixed W ((2 : ℕ) • Q) hf
  exact ⟨P, Q, hP.symm, hd⟩


/-- The local halves exist at each actual finite place in the Selmer condition. -/
theorem local_halves_at_finite_place (W : Affine K) (d : DyadicSelmerCocycle W 1)
    (p : HeightOneSpectrum (𝓞 K)) :
    let M := p.adicCompletion K
    letI : Algebra K M := (algebraMap K M).toAlgebra
    let e : AlgebraicClosure K →ₐ[K] AlgebraicClosure M := IsAlgClosed.lift
    ∃ (P : Affine.Point (W⁄M)) (Q : Affine.Point (W⁄(AlgebraicClosure M))),
      (2 : ℕ) • Q =
        Affine.Point.map (W' := W) ((Algebra.ofId M (AlgebraicClosure M)).restrictScalars K) P ∧
      ∀ σ : Field.absoluteGaloisGroup M,
        Affine.Point.map (W' := W) e ((d.val (BSDLocalMap (.inr p) σ)).val) =
          Affine.Point.map (W' := W) (σ.toAlgHom.restrictScalars K) Q - Q := by
  have : CharZero (p.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (p.adicCompletion K)).injective
  exact local_halves_for_field_map (algebraMap K (p.adicCompletion K)) W d
    (d.property.2.2 (.inr p))

end LocalPoints

end BSDContinuousCohomology




namespace BSDContinuousCohomology

open WeierstrassCurve NumberField

universe u v

variable {K : Type u} [Field K] [NumberField K]

/-- Changing the embedding used to restrict a local cocycle conjugates the
Galois map. The local coboundary condition is invariant under that change. -/
theorem dyadic_selmer_local_coboundary_conjugate (W : Affine K) (n : ℕ)
    (d : DyadicSelmerCocycle W n) (s : Field.absoluteGaloisGroup K) {H : Type v}
    (φ : H → Field.absoluteGaloisGroup K) (b : W.galoisRepresentation)
    (hlocal : ∀ g : H, (d.val (φ g)).val = W.galoisRepresentation.ρ (φ g) b - b) :
    ∀ g : H, (d.val (s * φ g * s⁻¹)).val =
      W.galoisRepresentation.ρ (s * φ g * s⁻¹)
          (W.galoisRepresentation.ρ s b - (d.val s).val) -
        (W.galoisRepresentation.ρ s b - (d.val s).val) := by
  intro g
  let X := W.galoisRepresentation
  let t := s * φ g * s⁻¹
  have ht : t * s = s * φ g := by simp [t]
  have hd1 := d.property.2.1 s (φ g)
  have hd2 := d.property.2.1 t s
  rw [ht] at hd2
  have he := hd2.symm.trans hd1
  have hm : X.ρ s (X.ρ (φ g) b) = X.ρ t (X.ρ s b) := by
    rw [← representation_apply_mul, ← representation_apply_mul, ht]
  change (d.val t).val + X.ρ t (d.val s).val =
    (d.val s).val + X.ρ s (d.val (φ g)).val at he
  rw [hlocal g, map_sub, hm] at he
  change (d.val t).val = X.ρ t (X.ρ s b - (d.val s).val) - (X.ρ s b - (d.val s).val)
  rw [map_sub]
  linear_combination (norm := abel) he

end BSDContinuousCohomology



namespace BSDQuadraticCharacters

universe u v w

variable {F : Type u} {L : Type v} {N : Type w} [Field F] [Field L] [Field N]
  [Algebra F L] [Algebra F N] [Normal F L]

/-- Two embeddings of a normal field into an extension differ by an
automorphism of their common source. -/
theorem embeddings_differ_by_aut (e f : L →ₐ[F] N) :
    ∃ s : L ≃ₐ[F] L, ∀ x : L, e x = f (s x) := by
  let : Algebra L N := f.toAlgebra
  have : IsScalarTower F L N := IsScalarTower.of_algHom f
  let s := e.restrictNormal' L
  refine ⟨s, ?_⟩
  intro x
  have he := AlgHom.restrictNormal_commutes (ϕ := e) L x
  exact he.symm

omit [Normal F L] in
/-- Restricting the same automorphism via two normal embeddings produces
conjugate automorphisms of the source. -/
theorem conjugate_restrictions (e f : L →ₐ[F] N) (σ : N ≃ₐ[F] N)
    (τₑ τf s : L ≃ₐ[F] L)
    (hs : ∀ x, e x = f (s x))
    (he : ∀ x, e (τₑ x) = σ (e x)) (hf : ∀ x, f (τf x) = σ (f x)) :
    τf = s * τₑ * s⁻¹ := by
  have hmul : s * τₑ = τf * s := by
    ext x
    apply f.injective
    change f (s (τₑ x)) = f (τf (s x))
    rw [← hs, he, hs, hf]
  rw [hmul, mul_inv_cancel_right]

end BSDQuadraticCharacters


namespace BSDContinuousCohomology

open NumberField WeierstrassCurve

universe u v

section Embedding

variable {K : Type u} {M : Type v} [Field K] [Field M] [CharZero K] [Algebra K M]

/-- Restrict absolute Galois automorphisms along a specified embedding of
algebraic closures. -/
noncomputable def restrictViaEmbedding (e : AlgebraicClosure K →ₐ[K] AlgebraicClosure M) :
    Field.absoluteGaloisGroup M →ₜ* Field.absoluteGaloisGroup K :=
  letI : Algebra (AlgebraicClosure K) (AlgebraicClosure M) := e.toAlgebra
  letI : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure M) := IsScalarTower.of_algHom e
  Field.absoluteGaloisGroup.mapOfAlgebra K M

theorem restrictViaEmbedding_commutes (e : AlgebraicClosure K →ₐ[K] AlgebraicClosure M)
    (σ : Field.absoluteGaloisGroup M) (x : AlgebraicClosure K) :
    e ((restrictViaEmbedding e σ).toAlgHom x) = σ.toAlgHom (e x) := by
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure M) := e.toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure M) := IsScalarTower.of_algHom e
  exact (σ.restrictScalarsHom K).restrictNormal_commutes (AlgebraicClosure K) x


/-- Restriction along compatible embeddings composes along a tower. -/
theorem restrictViaEmbedding_comp
    {N : Type*} [Field N] [CharZero M] [Algebra M N] [Algebra K N]
    [IsScalarTower K M N]
    (e : AlgebraicClosure K →ₐ[K] AlgebraicClosure M)
    (f : AlgebraicClosure M →ₐ[M] AlgebraicClosure N)
    (σ : Field.absoluteGaloisGroup N) :
    restrictViaEmbedding ((f.restrictScalars K).comp e) σ =
      restrictViaEmbedding e (restrictViaEmbedding f σ) := by
  let τ := restrictViaEmbedding f σ
  let g := (f.restrictScalars K).comp e
  change (restrictViaEmbedding g σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) =
    (restrictViaEmbedding e τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
  apply AlgEquiv.ext
  intro x
  apply g.injective
  change g ((restrictViaEmbedding g σ).toAlgHom x) = f (e ((restrictViaEmbedding e τ).toAlgHom x))
  rw [restrictViaEmbedding_commutes g σ, restrictViaEmbedding_commutes e τ,
    restrictViaEmbedding_commutes f σ]
  rfl

end Embedding

section Local

variable {K : Type u} {M : Type v} [Field K] [NumberField K] [Field M]

/-- A local coboundary for the catalogue's chosen embedding is a local
coboundary for every embedding of the two algebraic closures. -/
theorem local_condition_invariant_under_closure_embedding
    (f : K →+* M) (W : Affine K) (n : ℕ) (d : DyadicSelmerCocycle W n)
    (hlocal : ∃ b : W.galoisRepresentation, ∀ σ : Field.absoluteGaloisGroup M,
      (d.val (Field.absoluteGaloisGroup.map f σ)).val =
        W.galoisRepresentation.ρ (Field.absoluteGaloisGroup.map f σ) b - b) :
    letI : Algebra K M := f.toAlgebra
    ∀ e : AlgebraicClosure K →ₐ[K] AlgebraicClosure M, ∃ b : W.galoisRepresentation,
      ∀ σ : Field.absoluteGaloisGroup M, (d.val (restrictViaEmbedding e σ)).val =
        W.galoisRepresentation.ρ (restrictViaEmbedding e σ) b - b := by
  let : Algebra K M := f.toAlgebra
  intro e
  let chosen : AlgebraicClosure K →ₐ[K] AlgebraicClosure M := IsAlgClosed.lift
  obtain ⟨s, hs⟩ := BSDQuadraticCharacters.embeddings_differ_by_aut chosen e
  obtain ⟨b, hb⟩ := hlocal
  let τ (σ : Field.absoluteGaloisGroup M) := Field.absoluteGaloisGroup.map f σ
  have τeq (σ : Field.absoluteGaloisGroup M) : τ σ = restrictViaEmbedding chosen σ := rfl
  let s' : Field.absoluteGaloisGroup K := s
  have hc (σ : Field.absoluteGaloisGroup M) :
      restrictViaEmbedding e σ = s' * τ σ * s'⁻¹ := by
    have he := BSDQuadraticCharacters.conjugate_restrictions chosen e (σ.restrictScalars K)
      (restrictViaEmbedding chosen σ) (restrictViaEmbedding e σ) s hs
      (restrictViaEmbedding_commutes chosen σ) (restrictViaEmbedding_commutes e σ)
    rw [τeq]
    exact he
  refine ⟨W.galoisRepresentation.ρ s' b - (d.val s').val, fun σ => ?_⟩
  rw [hc]
  exact dyadic_selmer_local_coboundary_conjugate W n d s' τ b hb σ


/-- The local Selmer condition persists after extending the local base field. -/
theorem local_condition_extends
    {N : Type*} [Field N] [CharZero M] [Algebra K M] [Algebra M N] [Algebra K N]
    [IsScalarTower K M N]
    (W : Affine K) (n : ℕ) (d : DyadicSelmerCocycle W n)
    (e : AlgebraicClosure K →ₐ[K] AlgebraicClosure M)
    (f : AlgebraicClosure M →ₐ[M] AlgebraicClosure N)
    (hlocal : ∃ b : W.galoisRepresentation, ∀ σ : Field.absoluteGaloisGroup M,
      (d.val (restrictViaEmbedding e σ)).val =
        W.galoisRepresentation.ρ (restrictViaEmbedding e σ) b - b) :
    ∃ b : W.galoisRepresentation, ∀ σ : Field.absoluteGaloisGroup N,
      (d.val (restrictViaEmbedding ((f.restrictScalars K).comp e) σ)).val =
        W.galoisRepresentation.ρ (restrictViaEmbedding ((f.restrictScalars K).comp e) σ) b - b := by
  obtain ⟨b, hb⟩ := hlocal
  refine ⟨b, fun σ => ?_⟩
  rw [restrictViaEmbedding_comp]
  exact hb (restrictViaEmbedding f σ)

end Local

end BSDContinuousCohomology





namespace BSDContinuousCohomology

open NumberField IsDedekindDomain
open scoped Valued

universe u v

variable {K : Type u} {L : Type v} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L]

/-- Embed the finite completion downstairs in the finite completion upstairs. -/
noncomputable def finiteCompletionMap
    (p : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver p.asIdeal] :
    p.adicCompletion K →+* w.adicCompletion L :=
  ((HeightOneSpectrum.adicCompletion.equiv L w).symm.toRingHom.comp
    (UniformSpace.Completion.mapRingHom
      (algebraMap (WithVal (p.valuation K)) (WithVal (w.valuation L)))
      (HeightOneSpectrum.uniformContinuous_algebraMap_liesOver (K := K) (L := L) p w).continuous)).comp
    (HeightOneSpectrum.adicCompletion.equiv K p).toRingHom

@[simp] theorem finiteCompletionMap_algebraMap
    (p : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver p.asIdeal] (x : K) :
    finiteCompletionMap p w (algebraMap K (p.adicCompletion K) x) =
      algebraMap L (w.adicCompletion L) (algebraMap K L x) := by
  let e := HeightOneSpectrum.adicCompletion.equiv L w
  let f := algebraMap (WithVal (p.valuation K)) (WithVal (w.valuation L))
  have hf : Continuous f :=
    (HeightOneSpectrum.uniformContinuous_algebraMap_liesOver (K := K) (L := L) p w).continuous
  apply e.injective
  change e (e.symm (UniformSpace.Completion.mapRingHom f hf
    ((WithVal.toVal (p.valuation K) x : WithVal (p.valuation K)) :
      UniformSpace.Completion (WithVal (p.valuation K))))) =
      ((f (WithVal.toVal (p.valuation K) x) : WithVal (w.valuation L)) :
        UniformSpace.Completion (WithVal (w.valuation L)))
  rw [RingEquiv.apply_symm_apply]
  exact UniformSpace.Completion.mapRingHom_coe hf _

/-- The normalized adic valuation of a global square class can be checked
after embedding its representative into the completion. -/
theorem even_valuation_iff_even_completion
    (p : HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    (2 ∣ Multiplicative.toAdd (p.valuationOfNeZero a)) ↔
      2 ∣ WithZero.log (Valued.v (algebraMap K (p.adicCompletion K) (a : K))) := by
  change _ ↔ 2 ∣ WithZero.log (Valued.v ((a : K) : p.adicCompletion K))
  rw [p.valuedAdicCompletion_eq_valuation', ← HeightOneSpectrum.valuationOfNeZero_eq]
  rfl

end BSDContinuousCohomology


namespace BSDContinuousCohomology

open NumberField IsDedekindDomain WeierstrassCurve

universe u v

section Generic

variable {K : Type u} {M : Type v} [Field K] [Field M] [NumberField K] [Algebra K M]

/-- The local coboundary condition is independent of the embedding used
to compare the algebraic closures, even when neither embedding is the
catalogue's designated choice. -/
theorem local_condition_for_other_embedding
    (e f : AlgebraicClosure K →ₐ[K] AlgebraicClosure M) (W : Affine K)
    (n : ℕ) (d : DyadicSelmerCocycle W n)
    (h : ∃ b : W.galoisRepresentation, ∀ σ : Field.absoluteGaloisGroup M,
      (d.val (restrictViaEmbedding e σ)).val =
        W.galoisRepresentation.ρ (restrictViaEmbedding e σ) b - b) :
    ∃ b : W.galoisRepresentation, ∀ σ : Field.absoluteGaloisGroup M,
      (d.val (restrictViaEmbedding f σ)).val =
        W.galoisRepresentation.ρ (restrictViaEmbedding f σ) b - b := by
  obtain ⟨s, hs⟩ := BSDQuadraticCharacters.embeddings_differ_by_aut e f
  obtain ⟨b, hb⟩ := h
  let s' : Field.absoluteGaloisGroup K := s
  have hc (σ : Field.absoluteGaloisGroup M) :
      restrictViaEmbedding f σ = s' * restrictViaEmbedding e σ * s'⁻¹ :=
    BSDQuadraticCharacters.conjugate_restrictions e f (σ.restrictScalars K)
      (restrictViaEmbedding e σ) (restrictViaEmbedding f σ) s hs
      (restrictViaEmbedding_commutes e σ) (restrictViaEmbedding_commutes f σ)
  refine ⟨W.galoisRepresentation.ρ s' b - (d.val s').val, fun σ => ?_⟩
  rw [hc]
  exact dyadic_selmer_local_coboundary_conjugate W n d s' (restrictViaEmbedding e) b hb σ

end Generic

section Completions

variable {K : Type u} {E : Type v} [Field K] [Field E] [NumberField K] [NumberField E] [Algebra K E]

/-- At a prime upstairs, a registered Selmer cocycle is locally a
coboundary for every embedding of the original closure into the
closure of the upstairs completion. -/
theorem local_condition_at_completion_above
    (p : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 E))
    [w.asIdeal.LiesOver p.asIdeal] (W : Affine K) (n : ℕ) (d : DyadicSelmerCocycle W n)
    (j : AlgebraicClosure K →ₐ[K] AlgebraicClosure (w.adicCompletion E)) :
    ∃ b : W.galoisRepresentation, ∀ σ : Field.absoluteGaloisGroup (w.adicCompletion E),
      (d.val (restrictViaEmbedding j σ)).val =
        W.galoisRepresentation.ρ (restrictViaEmbedding j σ) b - b := by
  let M := p.adicCompletion K
  let N := w.adicCompletion E
  let fK : K →+* M := algebraMap K M
  let : Algebra K M := fK.toAlgebra
  let : Algebra M N := (finiteCompletionMap p w).toAlgebra
  have : IsScalarTower K M N := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    change algebraMap K N x = finiteCompletionMap p w (fK x)
    exact (IsScalarTower.algebraMap_apply K E N x).trans (finiteCompletionMap_algebraMap p w x).symm
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  let e : AlgebraicClosure K →ₐ[K] AlgebraicClosure M := IsAlgClosed.lift
  let f : AlgebraicClosure M →ₐ[M] AlgebraicClosure N := IsAlgClosed.lift
  have he : ∃ b : W.galoisRepresentation, ∀ σ : Field.absoluteGaloisGroup M,
      (d.val (restrictViaEmbedding e σ)).val =
        W.galoisRepresentation.ρ (restrictViaEmbedding e σ) b - b := by
    exact local_condition_invariant_under_closure_embedding fK W n d
      (d.property.2.2 (.inr p)) e
  exact local_condition_for_other_embedding _ j W n d (local_condition_extends W n d e f he)

end Completions

end BSDContinuousCohomology


namespace BSDContinuousCohomology

open NumberField WeierstrassCurve

universe u v

variable {K : Type u} {N : Type v} [Field K] [CharZero K] [Field N]
variable (E : IntermediateField K (AlgebraicClosure K))
variable [Algebra E N] [Algebra K N] [IsScalarTower K E N]

/-- Restrict a local Galois automorphism to the original closure, retaining
its linearity over an intermediate field. -/
noncomputable def restrictToIntermediateVia
    (j : AlgebraicClosure K →ₐ[E] AlgebraicClosure N) :
    Field.absoluteGaloisGroup N →* (AlgebraicClosure K ≃ₐ[E] AlgebraicClosure K) where
  toFun σ :=
    { toRingEquiv := (restrictViaEmbedding (j.restrictScalars K) σ).toRingEquiv
      commutes' := fun x => by
        apply j.injective
        change j ((restrictViaEmbedding (j.restrictScalars K) σ).toAlgHom
          (algebraMap E (AlgebraicClosure K) x)) = j (algebraMap E (AlgebraicClosure K) x)
        have he := restrictViaEmbedding_commutes (j.restrictScalars K) σ
          (algebraMap E (AlgebraicClosure K) x)
        change j ((restrictViaEmbedding (j.restrictScalars K) σ).toAlgHom
          (algebraMap E (AlgebraicClosure K) x)) = σ.toAlgHom (j (algebraMap E (AlgebraicClosure K) x)) at he
        rw [he, j.commutes, IsScalarTower.algebraMap_apply E N (AlgebraicClosure N)]
        exact σ.toAlgHom.commutes _ }
  map_one' := by
    apply AlgEquiv.ext
    intro x
    have h := map_one (restrictViaEmbedding (j.restrictScalars K))
    exact congrArg (fun τ : Field.absoluteGaloisGroup K => τ.toAlgHom x) h
  map_mul' σ τ := by
    apply AlgEquiv.ext
    intro x
    have h := map_mul (restrictViaEmbedding (j.restrictScalars K)) σ τ
    exact congrArg (fun γ : Field.absoluteGaloisGroup K => γ.toAlgHom x) h

theorem restrictToIntermediateVia_commutes
    (j : AlgebraicClosure K →ₐ[E] AlgebraicClosure N) (σ : Field.absoluteGaloisGroup N)
    (x : AlgebraicClosure K) :
    j (restrictToIntermediateVia E j σ x) = σ.toAlgHom (j x) :=
  restrictViaEmbedding_commutes (j.restrictScalars K) σ x

/-- A square-class representative over the intermediate field remains a
representative at the local field, using the compatible closure embedding. -/
theorem square_class_representative_after_intermediate_restriction
    (j : AlgebraicClosure K →ₐ[E] AlgebraicClosure N)
    (χ : BSDQuadraticCharacters.Character E (AlgebraicClosure K))
    (a : Eˣ) (b : (AlgebraicClosure K)ˣ)
    (h : BSDQuadraticCharacters.Represents χ a b) :
    BSDQuadraticCharacters.Represents (χ.comp (restrictToIntermediateVia E j))
      (Units.map (algebraMap E N).toMonoidHom a) (Units.map j.toMonoidHom b) := by
  refine ⟨?_, ?_⟩
  · change (j (b : AlgebraicClosure K))^2 = algebraMap N (AlgebraicClosure N) (algebraMap E N (a : E))
    rw [← map_pow, h.1, j.commutes, IsScalarTower.algebraMap_apply E N (AlgebraicClosure N)]
  · intro σ
    let τ := restrictToIntermediateVia E j σ
    change σ.toAlgHom (j (b : AlgebraicClosure K)) =
      BSDQuadraticCharacters.sign (L := AlgebraicClosure N) (χ τ) * j b
    calc
      _ = j (τ (b : AlgebraicClosure K)) :=
        (restrictToIntermediateVia_commutes E j σ b).symm
      _ = j (BSDQuadraticCharacters.sign (L := AlgebraicClosure K) (χ τ) * b) :=
        congrArg j (h.2 τ)
      _ = _ := by
        rw [map_mul]
        by_cases hs : χ τ = 1 <;> simp [BSDQuadraticCharacters.sign, hs]

end BSDContinuousCohomology


namespace BSDContinuousCohomology

open WeierstrassCurve Polynomial
open scoped Classical

universe u v w

variable {K : Type u} {A : Type v} {B : Type w}
  [Field K] [Field A] [Field B] [CharZero K] [Algebra K A] [Algebra K B]

omit [CharZero K] in
theorem twoTorsionPolynomial_map (W : Affine K) (f : A →ₐ[K] B) :
    ((W⁄A).twoTorsionPolynomial.toPoly).map f.toRingHom = (W⁄B).twoTorsionPolynomial.toPoly := by
  simp [WeierstrassCurve.twoTorsionPolynomial, Cubic.toPoly, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.baseChange, WeierstrassCurve.map,
    Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_add, map_mul,
    map_pow, map_ofNat, AlgHom.commutes]

/-- An algebraically closed source already contains all geometric
two-torsion points, so its embedding induces a bijection on two-torsion. -/
theorem map_surjective_on_two_torsion_of_isAlgClosed [IsAlgClosed A]
    (W : Affine K) (f : A →ₐ[K] B)
    (P : Affine.Point (W⁄B)) (hP : (2 : ℕ) • P = 0) :
    ∃ Q : Affine.Point (W⁄A), (2 : ℕ) • Q = 0 ∧ Affine.Point.map (W' := W) f Q = P := by
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have : CharZero B := charZero_of_injective_algebraMap (algebraMap K B).injective
  cases P with
  | zero => exact ⟨0, nsmul_zero _, map_zero _⟩
  | some x y h =>
    let W₀ : Affine A := W⁄A
    let W₁ : Affine B := W⁄B
    let p := W₀.twoTorsionPolynomial.toPoly
    have hp : p ≠ 0 := by
      intro h0
      have hc := congrArg (fun q : A[X] => q.coeff 3) h0
      norm_num [p, W₀, WeierstrassCurve.twoTorsionPolynomial, Cubic.toPoly] at hc
    have hx : (p.map f.toRingHom).IsRoot x := by
      change ((W⁄A).twoTorsionPolynomial.toPoly.map f.toRingHom).IsRoot x
      rw [twoTorsionPolynomial_map]
      exact isRoot_of_double_eq_zero W₁ h hP
    obtain ⟨x₀, h₀⟩ := (IsAlgClosed.splits p).mem_range_of_isRoot hp hx
    change f x₀ = x at h₀
    have hy : y = W₁.negY x y := y_eq_negY_of_double_eq_zero W₁ h hP
    let y₀ := -(W₀.a₁*x₀+W₀.a₃)/2
    have hy₀ : f y₀ = y := by
      have hcoef₁ : f W₀.a₁ = W₁.a₁ := f.commutes _
      have hcoef₃ : f W₀.a₃ = W₁.a₃ := f.commutes _
      dsimp only [y₀]
      rw [map_div₀, map_neg, map_add, map_mul, hcoef₁, h₀, hcoef₃, map_ofNat]
      apply (div_eq_iff (two_ne_zero : (2 : B) ≠ 0)).mpr
      unfold Affine.negY at hy
      linear_combination -hy
    have hQ : W₀.Nonsingular x₀ y₀ := by
      apply (W.baseChange_nonsingular f.injective x₀ y₀).mp
      rwa [h₀, hy₀]
    let Q : W₀.Point := Affine.Point.some x₀ y₀ hQ
    have hmap : Affine.Point.map (W' := W) f Q = Affine.Point.some x y h := by
      dsimp only [Q]
      rw [Affine.Point.map_some]
      simp only [Affine.Point.some.injEq]
      exact ⟨h₀, hy₀⟩
    refine ⟨Q, ?_, hmap⟩
    apply Affine.Point.map_injective f
    rw [map_nsmul, hmap, map_zero]
    exact hP


noncomputable abbrev pointTwoTorsion (W : Affine A) : AddSubgroup W.Point :=
  (nsmulAddMonoidHom (2 : ℕ)).ker

noncomputable def twoTorsionPointMapEquiv [IsAlgClosed A] (W : Affine K) (f : A →ₐ[K] B) :
    pointTwoTorsion (W⁄A) ≃+ pointTwoTorsion (W⁄B) := by
  let g : pointTwoTorsion (W⁄A) →+ pointTwoTorsion (W⁄B) :=
    ((Affine.Point.map (W' := W) f).comp (pointTwoTorsion (W⁄A)).subtype).codRestrict _
      (fun P => by
        change (2 : ℕ) • (Affine.Point.map (W' := W) f P.val) = 0
        have hP : (2 : ℕ) • P.val = 0 := P.property
        rw [← map_nsmul, hP, map_zero])
  refine AddEquiv.ofBijective g ⟨?_, ?_⟩
  · intro P Q h
    exact Subtype.ext (Affine.Point.map_injective f (congrArg (fun R : pointTwoTorsion (W⁄B) => R.val) h))
  · intro P
    obtain ⟨Q, hQ, h⟩ := map_surjective_on_two_torsion_of_isAlgClosed W f P.val P.property
    exact ⟨⟨Q, hQ⟩, Subtype.ext h⟩

theorem twoTorsionPointMapEquiv_apply_val [IsAlgClosed A] (W : Affine K) (f : A →ₐ[K] B)
    (P : pointTwoTorsion (W⁄A)) :
    (twoTorsionPointMapEquiv W f P).val = Affine.Point.map (W' := W) f P.val := rfl

end BSDContinuousCohomology



namespace BSDContinuousCohomology

open WeierstrassCurve NumberField IsDedekindDomain
open scoped Classical

universe u v

section Halves

variable {K : Type u} {N : Type v} [Field K] [NumberField K] [Field N] [CharZero N] [Algebra K N]

/-- Extract an actual local half for an arbitrary compatible closure embedding. -/
theorem local_halves_via_embedding (W : Affine K) (d : DyadicSelmerCocycle W 1)
    (e : AlgebraicClosure K →ₐ[K] AlgebraicClosure N)
    (hlocal : ∃ b : W.galoisRepresentation, ∀ σ : Field.absoluteGaloisGroup N,
      (d.val (restrictViaEmbedding e σ)).val =
        W.galoisRepresentation.ρ (restrictViaEmbedding e σ) b - b) :
    ∃ (P : Affine.Point (W⁄N)) (Q : Affine.Point (W⁄(AlgebraicClosure N))),
      (2 : ℕ) • Q =
        Affine.Point.map (W' := W) ((Algebra.ofId N (AlgebraicClosure N)).restrictScalars K) P ∧
      ∀ σ : Field.absoluteGaloisGroup N,
        Affine.Point.map (W' := W) e ((d.val (restrictViaEmbedding e σ)).val) =
          Affine.Point.map (W' := W) (σ.toAlgHom.restrictScalars K) Q - Q := by
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure N) := e.toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure N) := IsScalarTower.of_algHom e
  obtain ⟨b, hb⟩ := hlocal
  let b' : Affine.Point (W⁄(AlgebraicClosure K)) := b
  let eP := Affine.Point.map (W' := W) e
  let Q := eP b'
  let c (σ : Field.absoluteGaloisGroup N) : Affine.Point (W⁄(AlgebraicClosure K)) :=
    (d.val (restrictViaEmbedding e σ)).val
  have hd (σ : Field.absoluteGaloisGroup N) :
      eP (c σ) = Affine.Point.map (W' := W) (σ.toAlgHom.restrictScalars K) Q - Q := by
    let r : Affine.Point (W⁄(AlgebraicClosure K)) :=
      W.galoisRepresentation.ρ (restrictViaEmbedding e σ) b
    have hb' : c σ = r - b' := hb σ
    calc
      eP (c σ) = eP (r-b') := congrArg eP hb'
      _ = eP r - Q := map_sub eP r b'
      _ = Affine.Point.map (W' := W) (σ.toAlgHom.restrictScalars K) Q - Q :=
        congrArg (fun x => x-Q) (mapOfAlgebra_equivariant_on_points W σ b')
  have hf (σ : Field.absoluteGaloisGroup N) :
      Affine.Point.map (W' := W) (σ.toAlgHom.restrictScalars K) ((2 : ℕ) • Q) = (2 : ℕ) • Q := by
    rw [← sub_eq_zero, map_nsmul, ← nsmul_sub, ← hd σ, ← map_nsmul]
    have htwo : (2 : ℕ) • c σ = 0 := by
      change (2 : ℕ) • (d.val (restrictViaEmbedding e σ)).val = 0
      simpa only [pow_one] using (d.val (restrictViaEmbedding e σ)).property
    rw [htwo, map_zero]
  obtain ⟨P, hP⟩ := point_of_local_fixed W ((2 : ℕ) • Q) hf
  exact ⟨P, Q, hP.symm, hd⟩

end Halves

section Match

variable {K : Type u} {N : Type v} [Field K] [NumberField K] [Field N] [CharZero N]
variable (W : Affine K)
variable [Algebra (twoTorsionField W) N] [Algebra K N] [IsScalarTower K (twoTorsionField W) N]

omit [CharZero N] in
/-- Forgetting the intermediate field after restriction gives the original
restriction on the original algebraic closure. -/
theorem twoTorsionField_restriction_compat
    (j : AlgebraicClosure K →ₐ[twoTorsionField W] AlgebraicClosure N)
    (σ : Field.absoluteGaloisGroup N) :
    (twoTorsionFieldGaloisEquiv W (restrictToIntermediateVia (twoTorsionField W) j σ)).val =
      restrictViaEmbedding (j.restrictScalars K) σ := by
  rfl

noncomputable def transportSelmerScalar
    (e : AlgebraicClosure K →ₐ[K] AlgebraicClosure N) (χ : geometricTwoTorsion W →+ ZMod 2) :
    pointTwoTorsion (W⁄(AlgebraicClosure N)) →+ ZMod 2 :=
  χ.comp (twoTorsionPointMapEquiv W e).symm.toAddMonoidHom

/-- The restricted character from the catalogue is the scalar evaluation of
the Galois displacement of a half of a local rational point. -/
theorem registered_scalar_character_is_local_half (d : DyadicSelmerCocycle W 1)
    (χ : geometricTwoTorsion W →+ ZMod 2)
    (j : AlgebraicClosure K →ₐ[twoTorsionField W] AlgebraicClosure N)
    (hlocal : ∃ b : W.galoisRepresentation, ∀ σ : Field.absoluteGaloisGroup N,
      (d.val (restrictViaEmbedding (j.restrictScalars K) σ)).val =
        W.galoisRepresentation.ρ (restrictViaEmbedding (j.restrictScalars K) σ) b - b) :
    ∃ (P : Affine.Point (W⁄N)) (Q : Affine.Point (W⁄(AlgebraicClosure N))),
      (2 : ℕ) • Q =
        Affine.Point.map (W' := W) ((Algebra.ofId N (AlgebraicClosure N)).restrictScalars K) P ∧
      ∀ σ : Field.absoluteGaloisGroup N,
        ∃ T : pointTwoTorsion (W⁄(AlgebraicClosure N)),
          T.val = Affine.Point.map (W' := W) (σ.toAlgHom.restrictScalars K) Q - Q ∧
          (selmerCharacterOverTorsionField W d χ).comp (restrictToIntermediateVia (twoTorsionField W) j) σ =
            Multiplicative.ofAdd (transportSelmerScalar W (j.restrictScalars K) χ T) := by
  let e := j.restrictScalars K
  obtain ⟨P, Q, hQ, hb⟩ := local_halves_via_embedding W d e hlocal
  refine ⟨P, Q, hQ, fun σ => ?_⟩
  let τ := restrictViaEmbedding e σ
  let U : geometricTwoTorsion W := ⟨(d.val τ).val, by
    change (2 : ℕ) • (d.val τ).val = 0
    simpa only [pow_one] using (d.val τ).property⟩
  let T := twoTorsionPointMapEquiv W e U
  refine ⟨T, hb σ, ?_⟩
  let conv (t : pointTwoTorsion (W⁄(AlgebraicClosure K))) : geometricTwoTorsion W := t
  have he : (twoTorsionPointMapEquiv W e).symm T =
      (show pointTwoTorsion (W⁄(AlgebraicClosure K)) from U) :=
    (twoTorsionPointMapEquiv W e).symm_apply_apply U
  change Multiplicative.ofAdd (χ U) =
    Multiplicative.ofAdd (χ (conv ((twoTorsionPointMapEquiv W e).symm T)))
  exact (congrArg (fun x => Multiplicative.ofAdd (χ (conv x))) he).symm

end Match


section Completion

variable {K : Type u} [Field K] [NumberField K]
variable (W : Affine K) [NumberField (twoTorsionField W)]

set_option synthInstance.maxHeartbeats 220000 in
set_option maxHeartbeats 1600000 in
/-- At each prime of the field containing the two-torsion, the registered
character has the local half description with a compatible closure embedding. -/
theorem registered_scalar_character_at_torsion_completion
    (d : DyadicSelmerCocycle W 1) (χ : geometricTwoTorsion W →+ ZMod 2)
    (p : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 (twoTorsionField W)))
    [w.asIdeal.LiesOver p.asIdeal] :
    let N := w.adicCompletion (twoTorsionField W)
    ∃ (j : AlgebraicClosure K →ₐ[twoTorsionField W] AlgebraicClosure N)
      (P : Affine.Point (W⁄N)) (Q : Affine.Point (W⁄(AlgebraicClosure N))),
      (2 : ℕ) • Q =
        Affine.Point.map (W' := W) ((Algebra.ofId N (AlgebraicClosure N)).restrictScalars K) P ∧
      ∀ σ : Field.absoluteGaloisGroup N,
        ∃ T : pointTwoTorsion (W⁄(AlgebraicClosure N)),
          T.val = Affine.Point.map (W' := W) (σ.toAlgHom.restrictScalars K) Q - Q ∧
          (selmerCharacterOverTorsionField W d χ).comp (restrictToIntermediateVia (twoTorsionField W) j) σ =
            Multiplicative.ofAdd (transportSelmerScalar W (j.restrictScalars K) χ T) := by
  let E := twoTorsionField W
  let N := w.adicCompletion E
  have : CharZero N := charZero_of_injective_algebraMap (algebraMap E N).injective
  have : Module.IsTorsionFree E (AlgebraicClosure N) := DivisionSemiring.to_moduleIsTorsionFree
  have : Algebra.IsAlgebraic E (AlgebraicClosure K) := Algebra.IsAlgebraic.tower_top (K := K) E
  let j : AlgebraicClosure K →ₐ[E] AlgebraicClosure N := IsAlgClosed.lift
  have h := local_condition_at_completion_above p w W 1 d (j.restrictScalars K)
  obtain ⟨P, Q, hQ, hT⟩ := registered_scalar_character_is_local_half W d χ j h
  exact ⟨j, P, Q, hQ, hT⟩

end Completion

end BSDContinuousCohomology



namespace BSDContinuousCohomology

open WeierstrassCurve NumberField Polynomial
open scoped Classical

universe u

variable {K : Type u} [Field K] [NumberField K]

/-- Every root of the two-torsion cubic belongs to the field fixed by the
kernel of the geometric two-torsion action. -/
theorem root_mem_twoTorsionField (W : Affine K) [W.IsElliptic]
    (x : AlgebraicClosure K) (hx : (W⁄(AlgebraicClosure K)).twoTorsionPolynomial.toPoly.IsRoot x) :
    x ∈ twoTorsionField W := by
  have : (W⁄(AlgebraicClosure K)).IsElliptic :=
    inferInstanceAs (W.map (algebraMap K (AlgebraicClosure K))).IsElliptic
  obtain ⟨⟨P, hP⟩, hRoot⟩ := torsionRoot_surjective (W⁄(AlgebraicClosure K)) (some ⟨x, hx⟩)
  cases P with
  | zero => contradiction
  | some y z h =>
    have he : y = x := congrArg Subtype.val (Option.some.inj hRoot)
    subst y
    apply (IntermediateField.mem_fixedField_iff (twoTorsionFixingSubgroup W) x).mpr
    intro g hg
    let t : geometricTwoTorsion W := ⟨Affine.Point.some x z h, hP⟩
    have hEq : geometricTwoTorsionAction W g = 1 := hg
    have hfix := congrArg (fun e : Equiv.Perm (geometricTwoTorsion W) => (e t).val) hEq
    change Affine.Point.map (W' := W) g.toAlgHom (.some x z h) = .some x z h at hfix
    rw [Affine.Point.map_some] at hfix
    exact (Affine.Point.some.inj hfix).1

/-- The two-torsion polynomial splits over the fixed field used to restrict
the Selmer characters. -/
theorem twoTorsionPolynomial_splits_over_twoTorsionField (W : Affine K) [W.IsElliptic] :
    (W⁄(twoTorsionField W)).twoTorsionPolynomial.toPoly.Splits := by
  let A := AlgebraicClosure K
  let E := twoTorsionField W
  let e := IsScalarTower.toAlgHom K E A
  let p := (W⁄E).twoTorsionPolynomial.toPoly
  have hmap : p.map e.toRingHom = (W⁄A).twoTorsionPolynomial.toPoly := twoTorsionPolynomial_map W e
  apply Polynomial.Splits.of_splits_map e.toRingHom (IsAlgClosed.splits _)
  intro x hx
  rw [hmap] at hx
  have hroot : (W⁄A).twoTorsionPolynomial.toPoly.IsRoot x := isRoot_of_mem_roots hx
  exact ⟨⟨x, root_mem_twoTorsionField W x hroot⟩, rfl⟩

end BSDContinuousCohomology



namespace BSDSplitCubic

open WeierstrassCurve Affine

variable {F : Type*} [Field F]

/-- The Weierstrass model with equation y² = (x-a)(x-b)(x-c). -/
def model (a b c : F) : Affine F := ⟨0, -(a+b+c), 0, a*b+a*c+b*c, -(a*b*c)⟩

def rootProduct (a b c : F) : F := (a-b)*(a-c)

def halfCoordinate (a b c x y : F) : F := ((x-a)^2 - rootProduct a b c)/(2*y)

theorem model_equation_iff (a b c x y : F) :
    (model a b c).Equation x y ↔ y^2 = (x-a)*(x-b)*(x-c) := by
  rw [Affine.equation_iff]
  dsimp [model]
  constructor <;> intro h <;> linear_combination h

/-- The coordinate attached to a root is a square root of x(2Q)-a. -/
theorem halfCoordinate_sq_eq_duplication [DecidableEq F] [NeZero (2 : F)]
    (a b c x y : F) (hy₀ : y ≠ 0) (hy : y^2 = (x-a)*(x-b)*(x-c)) :
    halfCoordinate a b c x y ^ 2 =
      (model a b c).addX x x ((model a b c).slope x x y y) - a := by
  have hyneg : y ≠ (model a b c).negY x y := by
    simp only [Affine.negY, model, zero_mul, sub_zero]
    intro h
    have hzy : (2 : F)*y = 0 := by linear_combination h
    exact (mul_ne_zero (NeZero.ne _) hy₀) hzy
  rw [Affine.slope_of_Y_ne rfl hyneg]
  simp only [halfCoordinate, rootProduct, Affine.addX, Affine.negY, model, zero_mul, sub_zero, sub_neg_eq_add]
  rw [show y+y = 2*y by ring]
  field_simp
  linear_combination (8*x-4*b-4*c) * hy

/-- The translated x-coordinate under addition of the root point (r,0). -/
theorem addRoot_x (r s t x y : F) (hx : x ≠ r)
    (hy : y^2 = (x-r)*(x-s)*(x-t)) :
    let W := model r s t
    let ℓ := y/(x-r)
    W.addX x r ℓ = r + rootProduct r s t/(x-r) := by
  dsimp [model, Affine.addX, rootProduct]
  field_simp [sub_ne_zero.mpr hx]
  linear_combination hy

/-- The translated y-coordinate under addition of the root point (r,0). -/
theorem addRoot_y (r s t x y : F) (hx : x ≠ r)
    (hy : y^2 = (x-r)*(x-s)*(x-t)) :
    let W := model r s t
    let ℓ := y/(x-r)
    W.addY x r y ℓ = -rootProduct r s t*y/(x-r)^2 := by
  dsimp
  rw [Affine.addY, Affine.negY, Affine.negAddY, addRoot_x r s t x y hx hy]
  dsimp [model, rootProduct]
  field_simp [sub_ne_zero.mpr hx]
  ring

/-- Translation by the root point corresponding to the chosen coordinate
leaves its square root fixed. -/
theorem halfCoordinate_add_same_root [NeZero (2 : F)] (r s t x y : F)
    (hx : x ≠ r) (hy₀ : y ≠ 0) (hrs : r ≠ s) (hrt : r ≠ t)
    (hy : y^2 = (x-r)*(x-s)*(x-t)) :
    let W := model r s t
    let ℓ := y/(x-r)
    halfCoordinate r s t (W.addX x r ℓ) (W.addY x r y ℓ) =
      halfCoordinate r s t x y := by
  dsimp only
  rw [addRoot_x r s t x y hx hy, addRoot_y r s t x y hx hy]
  have hprod : rootProduct r s t ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hrs) (sub_ne_zero.mpr hrt)
  unfold halfCoordinate
  field_simp [sub_ne_zero.mpr hx, hy₀, hprod]
  ring

theorem model_swap_first_two (a b c : F) : model a b c = model b a c := by
  simp only [model]
  congr 1 <;> ring

/-- Translation by a different root point negates the square root. -/
theorem halfCoordinate_add_other_root [NeZero (2 : F)] (a r t x y : F)
    (hx : x ≠ r) (hy₀ : y ≠ 0) (hra : r ≠ a) (hrt : r ≠ t)
    (hy : y^2 = (x-a)*(x-r)*(x-t)) :
    let W := model a r t
    let ℓ := y/(x-r)
    halfCoordinate a r t (W.addX x r ℓ) (W.addY x r y ℓ) =
      -halfCoordinate a r t x y := by
  have hy' : y^2 = (x-r)*(x-a)*(x-t) := by rw [hy, mul_comm (x-r) (x-a)]
  dsimp only
  rw [model_swap_first_two a r t, addRoot_x r a t x y hx hy', addRoot_y r a t x y hx hy']
  have hprod : rootProduct r a t ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hra) (sub_ne_zero.mpr hrt)
  unfold halfCoordinate
  field_simp [sub_ne_zero.mpr hx, hy₀, hprod]
  unfold rootProduct
  ring

end BSDSplitCubic


namespace BSDSplitCubic

open WeierstrassCurve Polynomial
open scoped Classical

variable {F : Type*} [Field F] [CharZero F]

/-- Complete the square without changing the x-coordinate. -/
def completeSquareChange (W : Affine F) : WeierstrassCurve.VariableChange F :=
  ⟨1, 0, -W.a₁/2, -W.a₃/2⟩

omit [CharZero F] in
theorem discriminant_completeSquare (W : Affine F) :
    (completeSquareChange W • W).Δ = W.Δ := by
  rw [WeierstrassCurve.variableChange_Δ]
  simp [completeSquareChange]

/-- If the two-torsion polynomial splits, completing the square realizes
the curve as a split cubic with the same discriminant. -/
theorem completeSquare_is_split_model (W : Affine F) [W.IsElliptic]
    (hs : W.twoTorsionPolynomial.toPoly.Splits) :
    ∃ a b c : F, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ completeSquareChange W • W = model a b c := by
  let P := W.twoTorsionPolynomial
  have hp : P.a ≠ 0 := by change (4 : F) ≠ 0; norm_num
  obtain ⟨a, b, c, hr⟩ := (Cubic.splits_iff_roots_eq_three (φ := RingHom.id F) hp).mp (by simpa [P])
  have hn := (Cubic.discr_ne_zero_iff_roots_ne hp hr).mp
    (W.twoTorsionPolynomial_discr_ne_zero_of_isElliptic (isUnit_iff_ne_zero.mpr two_ne_zero))
  have hb := Cubic.b_eq_three_roots hp hr
  have hc := Cubic.c_eq_three_roots hp hr
  have hd := Cubic.d_eq_three_roots hp hr
  change W.b₂ = 4 * -(a+b+c) at hb
  change 2*W.b₄ = 4*(a*b + a*c + b*c) at hc
  change W.b₆ = 4*-(a*b*c) at hd
  refine ⟨a, b, c, hn.1, hn.2.1, hn.2.2, ?_⟩
  ext <;> simp [model, completeSquareChange, WeierstrassCurve.variableChange_a₁,
    WeierstrassCurve.variableChange_a₂, WeierstrassCurve.variableChange_a₃,
    WeierstrassCurve.variableChange_a₄, WeierstrassCurve.variableChange_a₆]
  case a₁ => ring
  case a₂ =>
    simp only [WeierstrassCurve.b₂] at hb
    linear_combination hb/4
  case a₃ => ring
  case a₄ =>
    simp only [WeierstrassCurve.b₄] at hc
    linear_combination hc/4
  case a₆ =>
    simp only [WeierstrassCurve.b₆] at hd
    linear_combination hd/4


def completeSquareY (W : Affine F) (x y : F) : F := y + (W.a₁*x + W.a₃)/2

/-- Completing the square gives the expected affine change of coordinates. -/
theorem equation_completeSquare (W : Affine F) (x y : F) :
    Affine.Equation (completeSquareChange W • W) x (completeSquareY W x y) ↔
      W.Equation x y := by
  rw [Affine.equation_iff, Affine.equation_iff]
  simp only [completeSquareY, completeSquareChange, WeierstrassCurve.variableChange_a₁,
    WeierstrassCurve.variableChange_a₂, WeierstrassCurve.variableChange_a₃,
    WeierstrassCurve.variableChange_a₄, WeierstrassCurve.variableChange_a₆]
  norm_num
  constructor <;> intro h <;> linear_combination h

theorem nonsingular_completeSquare (W : Affine F) [W.IsElliptic] (x y : F) :
    Affine.Nonsingular (completeSquareChange W • W) x (completeSquareY W x y) ↔
      W.Nonsingular x y := by
  have : (completeSquareChange W • W).IsElliptic := inferInstance
  rw [← Affine.equation_iff_nonsingular, ← Affine.equation_iff_nonsingular]
  exact equation_completeSquare W x y

end BSDSplitCubic



namespace BSDContinuousCohomology

open WeierstrassCurve NumberField
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

/-- Over the same field used to restrict the Selmer character, completing
 the square realizes the original curve as a cubic with distinct roots. -/
theorem torsionField_completeSquare_split (W : Affine K) [W.IsElliptic] :
    let E := twoTorsionField W
    ∃ a b c : E, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      BSDSplitCubic.completeSquareChange (W⁄E) • (W⁄E) = BSDSplitCubic.model a b c := by
  let E := twoTorsionField W
  have : (W⁄E).IsElliptic := inferInstanceAs (W.map (algebraMap K E)).IsElliptic
  exact BSDSplitCubic.completeSquare_is_split_model (W⁄E)
    (twoTorsionPolynomial_splits_over_twoTorsionField W)

end BSDContinuousCohomology


namespace BSDSplitCubic

open WeierstrassCurve Affine
open scoped Classical

universe u

variable {F : Type u} [Field F] [NeZero (2 : F)]
variable (a b c : F) [(model a b c).IsElliptic]

/-- The affine point with y-coordinate zero at a root of the cubic. -/
def rootPoint (r : F) (hr : (r-a)*(r-b)*(r-c) = 0) : (model a b c).Point :=
  .some r 0 (equation_iff_nonsingular.mp
    ((model_equation_iff a b c r 0).mpr (by simp [hr])))

omit [NeZero (2 : F)] in
theorem rootPoint_double (r : F) (hr : (r-a)*(r-b)*(r-c) = 0) :
    (2 : ℕ) • rootPoint a b c r hr = 0 := by
  rw [two_nsmul, rootPoint]
  apply Point.add_self_of_Y_eq
  simp [model, Affine.negY]

abbrev firstRoot : (model a b c).Point := rootPoint a b c a (by simp)
abbrev secondRoot : (model a b c).Point := rootPoint a b c b (by simp)
abbrev thirdRoot : (model a b c).Point := rootPoint a b c c (by simp)

omit [NeZero (2 : F)] in
theorem first_add_second (hab : a ≠ b) :
    firstRoot a b c + secondRoot a b c = thirdRoot a b c := by
  unfold firstRoot secondRoot thirdRoot rootPoint
  rw [Point.add_some (fun h => hab h.1)]
  simp only [Point.some.injEq]
  rw [Affine.slope_of_X_ne hab, sub_self, zero_div]
  constructor
  · simp [Affine.addX, model]; ring
  · simp [Affine.addY, Affine.negY, model]

/-- The only points killed by doubling are the identity and the three roots. -/
theorem two_torsion_cases (P : (model a b c).Point) (hP : (2 : ℕ) • P = 0) :
    P = 0 ∨ P = firstRoot a b c ∨ P = secondRoot a b c ∨ P = thirdRoot a b c := by
  cases P with
  | zero => exact Or.inl rfl
  | some x y h =>
    have hy : y = (model a b c).negY x y := by
      by_contra hne
      rw [two_nsmul, Point.add_self_of_Y_ne hne] at hP
      exact Point.some_ne_zero _ hP
    have hy₀ : y = 0 := by
      simp only [Affine.negY, model, zero_mul, sub_zero] at hy
      have hz : (2 : F)*y = 0 := by linear_combination hy
      exact (mul_eq_zero.mp hz).resolve_left (NeZero.ne _)
    subst y
    have hx : (x-a)*(x-b)*(x-c) = 0 := by
      have he := (model_equation_iff a b c x 0).mp h.1
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using he.symm
    rcases mul_eq_zero.mp hx with h' | h'
    · rcases mul_eq_zero.mp h' with ha | hb
      · obtain rfl := sub_eq_zero.mp ha
        exact Or.inr (Or.inl rfl)
      · obtain rfl := sub_eq_zero.mp hb
        exact Or.inr (Or.inr (Or.inl rfl))
    · obtain rfl := sub_eq_zero.mp h'
      exact Or.inr (Or.inr (Or.inr rfl))

noncomputable def halfCoordinateOnPoint (P : (model a b c).Point) : F :=
  match P with
  | .zero => 0
  | .some x y _ => halfCoordinate a b c x y

omit [(model a b c).IsElliptic] in
theorem halfCoordinateOnPoint_sq_of_double
    {x y p q : F} (h : (model a b c).Nonsingular x y)
    (h' : (model a b c).Nonsingular p q)
    (hd : (2 : ℕ) • (Point.some x y h : (model a b c).Point) = Point.some p q h') :
    halfCoordinateOnPoint a b c (Point.some x y h)^2 = p-a := by
  have hy₀ : y ≠ 0 := by
    intro hy
    subst y
    rw [two_nsmul, Point.add_self_of_Y_eq (by simp [model, Affine.negY])] at hd
    exact (Point.some_ne_zero _ hd.symm)
  have hyneg : y ≠ (model a b c).negY x y := by
    intro hy
    have hz : (2 : F)*y = 0 := by
      simp only [Affine.negY, model, zero_mul, sub_zero] at hy
      linear_combination hy
    exact (mul_ne_zero (NeZero.ne _) hy₀) hz
  rw [two_nsmul, Point.add_self_of_Y_ne hyneg] at hd
  have hp := (Point.some.inj hd).1
  change halfCoordinate a b c x y ^ 2 = p-a
  rw [halfCoordinate_sq_eq_duplication a b c x y hy₀ ((model_equation_iff a b c x y).mp h.1), hp]

/-- Adding the first root point preserves its half-coordinate. -/
theorem halfCoordinateOnPoint_add_first {x y : F} (h : (model a b c).Nonsingular x y)
    (hy : y ≠ 0) (hab : a ≠ b) (hac : a ≠ c) :
    halfCoordinateOnPoint a b c (Point.some x y h + firstRoot a b c) =
      halfCoordinateOnPoint a b c (Point.some x y h) := by
  have he := (model_equation_iff a b c x y).mp h.1
  have hx : x ≠ a := by
    intro ha
    rw [ha, sub_self, zero_mul, zero_mul] at he
    exact (pow_ne_zero 2 hy) he
  unfold firstRoot rootPoint
  rw [Point.add_some (fun H => hx H.1)]
  change halfCoordinate a b c
      ((model a b c).addX x a ((model a b c).slope x a y 0))
      ((model a b c).addY x a y ((model a b c).slope x a y 0)) = halfCoordinate a b c x y
  rw [Affine.slope_of_X_ne hx, sub_zero]
  exact halfCoordinate_add_same_root a b c x y hx hy hab hac he

/-- Adding the second root point negates the first half-coordinate. -/
theorem halfCoordinateOnPoint_add_second {x y : F} (h : (model a b c).Nonsingular x y)
    (hy : y ≠ 0) (hba : b ≠ a) (hbc : b ≠ c) :
    halfCoordinateOnPoint a b c (Point.some x y h + secondRoot a b c) =
      -halfCoordinateOnPoint a b c (Point.some x y h) := by
  have he := (model_equation_iff a b c x y).mp h.1
  have hx : x ≠ b := by
    intro hb
    rw [hb, sub_self, mul_zero, zero_mul] at he
    exact (pow_ne_zero 2 hy) he
  unfold secondRoot rootPoint
  rw [Point.add_some (fun H => hx H.1)]
  change halfCoordinate a b c
      ((model a b c).addX x b ((model a b c).slope x b y 0))
      ((model a b c).addY x b y ((model a b c).slope x b y 0)) = -halfCoordinate a b c x y
  rw [Affine.slope_of_X_ne hx, sub_zero]
  exact halfCoordinate_add_other_root a b c x y hx hy hba hbc he


omit [NeZero (2 : F)] [(model a b c).IsElliptic] in
theorem y_ne_zero_of_double_ne_zero {x y : F} (h : (model a b c).Nonsingular x y)
    (hd : (2 : ℕ) • (Point.some x y h : (model a b c).Point) ≠ 0) : y ≠ 0 := by
  intro he
  subst y
  rw [two_nsmul, Point.add_self_of_Y_eq (by simp [model, Affine.negY])] at hd
  exact hd rfl

theorem halfCoordinateOnPoint_add_first_of_double_ne_zero (P : (model a b c).Point)
    (hd : (2 : ℕ) • P ≠ 0) (hab : a ≠ b) (hac : a ≠ c) :
    halfCoordinateOnPoint a b c (P + firstRoot a b c) =
      halfCoordinateOnPoint a b c P := by
  cases P with
  | zero => exact (hd (nsmul_zero _)).elim
  | some x y h =>
    exact halfCoordinateOnPoint_add_first a b c h
      (y_ne_zero_of_double_ne_zero a b c h hd) hab hac

theorem halfCoordinateOnPoint_add_second_of_double_ne_zero (P : (model a b c).Point)
    (hd : (2 : ℕ) • P ≠ 0) (hba : b ≠ a) (hbc : b ≠ c) :
    halfCoordinateOnPoint a b c (P + secondRoot a b c) =
      -halfCoordinateOnPoint a b c P := by
  cases P with
  | zero => exact (hd (nsmul_zero _)).elim
  | some x y h =>
    exact halfCoordinateOnPoint_add_second a b c h
      (y_ne_zero_of_double_ne_zero a b c h hd) hba hbc

/-- The signs for all four two-torsion translations, for the first coordinate. -/
theorem halfCoordinateOnPoint_add_two_torsion (P T : (model a b c).Point)
    (hP : (2 : ℕ) • P ≠ 0) (hT : (2 : ℕ) • T = 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    halfCoordinateOnPoint a b c (P + T) =
      (if T = 0 ∨ T = firstRoot a b c then 1 else -1) * halfCoordinateOnPoint a b c P := by
  have hsecondZero : secondRoot a b c ≠ 0 := Point.some_ne_zero _
  have hthirdZero : thirdRoot a b c ≠ 0 := Point.some_ne_zero _
  have hsecondFirst : secondRoot a b c ≠ firstRoot a b c :=
    fun h => hab.symm (Point.some.inj h).1
  have hthirdFirst : thirdRoot a b c ≠ firstRoot a b c :=
    fun h => hac.symm (Point.some.inj h).1
  have h₁ := halfCoordinateOnPoint_add_first_of_double_ne_zero a b c P hP hab hac
  have h₂ := halfCoordinateOnPoint_add_second_of_double_ne_zero a b c P hP hab.symm hbc
  have hP' : (2 : ℕ) • (P + secondRoot a b c) ≠ 0 := by
    rw [nsmul_add, rootPoint_double, add_zero]
    exact hP
  rcases two_torsion_cases a b c T hT with rfl | rfl | rfl | rfl
  · simp
  · simpa using h₁
  · simpa [hsecondZero, hsecondFirst] using h₂
  · simp only [hthirdZero, hthirdFirst, or_self, if_false, neg_one_mul]
    rw [← first_add_second a b c hab, add_comm (firstRoot a b c) (secondRoot a b c),
      ← add_assoc, halfCoordinateOnPoint_add_first_of_double_ne_zero a b c _ hP' hab hac, h₂]


noncomputable abbrev TwoTorsion := ((nsmulAddMonoidHom (2 : ℕ) :
  (model a b c).Point →+ (model a b c).Point).ker)

abbrev firstTorsion : TwoTorsion a b c :=
  ⟨firstRoot a b c, rootPoint_double a b c a (by simp)⟩

abbrev secondTorsion : TwoTorsion a b c :=
  ⟨secondRoot a b c, rootPoint_double a b c b (by simp)⟩

abbrev thirdTorsion : TwoTorsion a b c :=
  ⟨thirdRoot a b c, rootPoint_double a b c c (by simp)⟩

omit [NeZero (2 : F)] in
theorem scalar_add_first_second (hab : a ≠ b) (χ : TwoTorsion a b c →+ ZMod 2) :
    χ (thirdTorsion a b c) = χ (firstTorsion a b c) + χ (secondTorsion a b c) := by
  have h : firstTorsion a b c + secondTorsion a b c = thirdTorsion a b c :=
    Subtype.ext (first_add_second a b c hab)
  rw [← h, map_add]

omit [NeZero (2 : F)] in
/-- A scalar component vanishes on at least one of the three root points. -/
theorem scalar_vanishes_at_root (hab : a ≠ b) (χ : TwoTorsion a b c →+ ZMod 2) :
    χ (firstTorsion a b c) = 0 ∨ χ (secondTorsion a b c) = 0 ∨
      χ (thirdTorsion a b c) = 0 := by
  by_cases ha : χ (firstTorsion a b c) = 0
  · exact Or.inl ha
  by_cases hb : χ (secondTorsion a b c) = 0
  · exact Or.inr (Or.inl hb)
  have only_one (z : ZMod 2) (hz : z ≠ 0) : z = 1 := by
    fin_cases z
    · exact (hz rfl).elim
    · rfl
  refine Or.inr (Or.inr ?_)
  rw [scalar_add_first_second a b c hab χ, only_one _ ha, only_one _ hb]
  decide

theorem scalar_zero_iff_first (hab : a ≠ b) (χ : TwoTorsion a b c →+ ZMod 2)
    (hχ : χ ≠ 0) (hfirst : χ (firstTorsion a b c) = 0)
    (T : TwoTorsion a b c) :
    χ T = 0 ↔ T.val = 0 ∨ T.val = firstRoot a b c := by
  have hthird := scalar_add_first_second a b c hab χ
  rw [hfirst, zero_add] at hthird
  have hc : ∀ t : TwoTorsion a b c,
      t = 0 ∨ t = firstTorsion a b c ∨ t = secondTorsion a b c ∨ t = thirdTorsion a b c := by
    intro t
    rcases two_torsion_cases a b c t.val t.property with h | h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))
  have hsecond : χ (secondTorsion a b c) ≠ 0 := by
    intro hz
    apply hχ
    apply AddMonoidHom.ext
    intro t
    rcases hc t with rfl | rfl | rfl | rfl
    · simp
    · exact hfirst
    · exact hz
    · exact hthird.trans hz
  constructor
  · intro hz
    rcases hc T with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hsecond hz).elim
    · exact (hsecond (hthird.symm.trans hz)).elim
  · rintro (ht | ht)
    · rw [show T = 0 from Subtype.ext ht, map_zero]
    · rw [show T = firstTorsion a b c from Subtype.ext ht, hfirst]

end BSDSplitCubic




namespace BSDSplitCubic

open WeierstrassCurve Affine
open scoped Classical

universe u v

variable {F : Type u} {L : Type v} [Field F] [Field L] [Algebra F L]

theorem model_baseChange (a b c : F) :
    (model a b c)⁄L = model (algebraMap F L a) (algebraMap F L b) (algebraMap F L c) := by
  simp [model, WeierstrassCurve.baseChange, WeierstrassCurve.map, map_add, map_mul, map_neg]

noncomputable def pointModelCongr {W W' : Affine L} (h : W = W') : W.Point ≃+ W'.Point :=
  h ▸ AddEquiv.refl W.Point

theorem pointModelCongr_some {W W' : Affine L} (e : W = W')
    {x y : L} (h : W.Nonsingular x y) :
    pointModelCongr e (Point.some x y h) =
      Point.some x y (e ▸ h) := by
  subst W'
  rfl

noncomputable def splitPointMap (a b c : F) (σ : L ≃ₐ[F] L) :
    (model (algebraMap F L a) (algebraMap F L b) (algebraMap F L c)).Point →+
      (model (algebraMap F L a) (algebraMap F L b) (algebraMap F L c)).Point :=
  (pointModelCongr (model_baseChange a b c)).toAddMonoidHom.comp
    ((Point.map (W' := model a b c) σ.toAlgHom).comp
      (pointModelCongr (model_baseChange a b c).symm).toAddMonoidHom)

theorem splitPointMap_some (a b c : F) (σ : L ≃ₐ[F] L) {x y : L}
    (h : (model (algebraMap F L a) (algebraMap F L b) (algebraMap F L c)).Nonsingular x y) :
    ∃ h' : (model (algebraMap F L a) (algebraMap F L b) (algebraMap F L c)).Nonsingular (σ x) (σ y),
      splitPointMap a b c σ (Point.some x y h) = Point.some (σ x) (σ y) h' := by
  let e := pointModelCongr (model_baseChange (L := L) a b c)
  let e' := pointModelCongr (model_baseChange (L := L) a b c).symm
  change ∃ h', e (Point.map (W' := model a b c) σ.toAlgHom (e' (Point.some x y h))) =
    Point.some (σ x) (σ y) h'
  have he' := pointModelCongr_some (model_baseChange (L := L) a b c).symm h
  change e' (Point.some x y h) = _ at he'
  rw [he', Point.map_some]
  dsimp only [e]
  rw [pointModelCongr_some]
  exact ⟨_, rfl⟩

theorem halfCoordinateOnPoint_splitPointMap (a b c : F) (σ : L ≃ₐ[F] L)
    (P : (model (algebraMap F L a) (algebraMap F L b) (algebraMap F L c)).Point) :
    halfCoordinateOnPoint (algebraMap F L a) (algebraMap F L b) (algebraMap F L c)
        (splitPointMap a b c σ P) =
      σ (halfCoordinateOnPoint (algebraMap F L a) (algebraMap F L b) (algebraMap F L c) P) := by
  cases P with
  | zero =>
    change halfCoordinateOnPoint _ _ _ (splitPointMap a b c σ 0) = σ 0
    rw [map_zero, map_zero]
    rfl
  | some x y h =>
    obtain ⟨h', he⟩ := splitPointMap_some a b c σ h
    rw [he]
    simp [halfCoordinateOnPoint, halfCoordinate, rootProduct, map_div₀, map_mul, map_sub,
      map_pow, map_ofNat, AlgEquiv.commutes]

theorem splitPointMap_fixed_base_coordinates (a b c : F) (σ : L ≃ₐ[F] L) {x y : F}
    (h : (model (algebraMap F L a) (algebraMap F L b) (algebraMap F L c)).Nonsingular
      (algebraMap F L x) (algebraMap F L y)) :
    splitPointMap a b c σ (Point.some _ _ h) = Point.some _ _ h := by
  obtain ⟨h', he⟩ := splitPointMap_some a b c σ h
  rw [he]
  simp [AlgEquiv.commutes]

end BSDSplitCubic


namespace BSDSplitCubic

open WeierstrassCurve Affine
open scoped Classical

variable {F : Type*} [Field F] [CharZero F]

private theorem completeSquare_a₁ (W : Affine F) :
    (completeSquareChange W • W).a₁ = 0 := by
  simp only [completeSquareChange, WeierstrassCurve.variableChange_a₁]
  norm_num
  ring

private theorem completeSquare_a₂ (W : Affine F) :
    (completeSquareChange W • W).a₂ = W.a₂ + W.a₁^2/4 := by
  simp only [completeSquareChange, WeierstrassCurve.variableChange_a₂]
  norm_num
  ring

private theorem completeSquare_a₃ (W : Affine F) :
    (completeSquareChange W • W).a₃ = 0 := by
  simp only [completeSquareChange, WeierstrassCurve.variableChange_a₃]
  norm_num
  ring

private theorem completeSquare_a₄ (W : Affine F) :
    (completeSquareChange W • W).a₄ = W.a₄ + W.a₁*W.a₃/2 := by
  simp only [completeSquareChange, WeierstrassCurve.variableChange_a₄]
  norm_num
  ring

private theorem completeSquare_neg (W : Affine F) (x y : F) :
    (completeSquareChange W • W).negY x (completeSquareY W x y) =
      completeSquareY W x (W.negY x y) := by
  simp only [negY, completeSquare_a₁, completeSquare_a₃, completeSquareY]
  ring

omit [CharZero F] in
private theorem completeSquare_y_injective (W : Affine F) (x : F) :
    Function.Injective (completeSquareY W x) :=
  fun _ _ h => add_right_cancel h

private theorem completeSquare_slope (W : Affine F) [DecidableEq F]
    {x₁ x₂ y₁ y₂ : F} (h₁ : W.Equation x₁ y₁) (h₂ : W.Equation x₂ y₂)
    (h : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂)) :
    (completeSquareChange W • W).slope x₁ x₂ (completeSquareY W x₁ y₁)
      (completeSquareY W x₂ y₂) = W.slope x₁ x₂ y₁ y₂ + W.a₁/2 := by
  by_cases hx : x₁ = x₂
  · subst x₂
    have hn : y₁ ≠ W.negY x₁ y₂ := fun hy => h ⟨rfl, hy⟩
    have hy : y₁ = y₂ := (Y_eq_of_X_eq h₁ h₂ rfl).resolve_right hn
    subst y₂
    have hn' : completeSquareY W x₁ y₁ ≠
        (completeSquareChange W • W).negY x₁ (completeSquareY W x₁ y₁) := by
      rw [completeSquare_neg]
      exact fun he => hn (completeSquare_y_injective W x₁ he)
    rw [slope_of_Y_ne rfl hn', slope_of_Y_ne rfl hn, completeSquare_neg]
    rw [show completeSquareY W x₁ y₁ - completeSquareY W x₁ (W.negY x₁ y₁) =
      y₁ - W.negY x₁ y₁ by unfold completeSquareY; ring]
    simp only [completeSquare_a₁, completeSquare_a₂, completeSquare_a₄, zero_mul, sub_zero]
    field_simp [sub_ne_zero.mpr hn]
    simp only [negY]
    ring
  · rw [slope_of_X_ne hx, slope_of_X_ne hx]
    unfold completeSquareY
    field_simp [sub_ne_zero.mpr hx]
    ring

private theorem completeSquare_addX (W : Affine F) (x₁ x₂ ℓ : F) :
    (completeSquareChange W • W).addX x₁ x₂ (ℓ + W.a₁/2) = W.addX x₁ x₂ ℓ := by
  simp only [addX, completeSquare_a₁, completeSquare_a₂]
  ring

private theorem completeSquare_addY (W : Affine F) (x₁ x₂ y₁ ℓ : F) :
    (completeSquareChange W • W).addY x₁ x₂ (completeSquareY W x₁ y₁) (ℓ + W.a₁/2) =
      completeSquareY W (W.addX x₁ x₂ ℓ) (W.addY x₁ x₂ y₁ ℓ) := by
  simp only [addY, negAddY, completeSquare_addX, negY, completeSquare_a₁,
    completeSquare_a₃, completeSquareY]
  ring

private def completeSquarePoint (W : Affine F) [W.IsElliptic] :
    W.Point → (completeSquareChange W • W).Point
  | .zero => .zero
  | .some x y h => .some x (completeSquareY W x y) ((nonsingular_completeSquare W x y).mpr h)

/-- Completing the square preserves point addition and has the inverse y-shift. -/
noncomputable def completeSquarePointEquiv (W : Affine F) [W.IsElliptic] :
    W.Point ≃+ (completeSquareChange W • W).Point := by
  classical
  refine AddEquiv.ofBijective
    ({ toFun := completeSquarePoint W
       map_zero' := rfl
       map_add' := ?_ } : W.Point →+ (completeSquareChange W • W).Point) ?_
  · rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    · rfl
    · rfl
    · rfl
    have hneg (hx : x₁ = x₂) : completeSquareY W x₁ y₁ =
        (completeSquareChange W • W).negY x₂ (completeSquareY W x₂ y₂) ↔
        y₁ = W.negY x₂ y₂ := by
      rw [completeSquare_neg, hx]
      exact (completeSquare_y_injective W x₂).eq_iff
    by_cases h : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
    · rw [Point.add_of_Y_eq h.1 h.2]
      change 0 = Point.some x₁ (completeSquareY W x₁ y₁) _ +
        Point.some x₂ (completeSquareY W x₂ y₂) _
      rw [Point.add_of_Y_eq h.1 ((hneg h.1).mpr h.2)]
    · have hn : ¬(x₁ = x₂ ∧ completeSquareY W x₁ y₁ =
          (completeSquareChange W • W).negY x₂ (completeSquareY W x₂ y₂)) :=
        fun he => h ⟨he.1, (hneg he.1).mp he.2⟩
      rw [Point.add_some h]
      simp only [completeSquarePoint, Point.add_some hn, Point.some.injEq]
      rw [completeSquare_slope W h₁.1 h₂.1 h, completeSquare_addX, completeSquare_addY]
      exact ⟨rfl, rfl⟩
  · constructor
    · rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) he
      · rfl
      · cases he
      · cases he
      · obtain ⟨hx, hy⟩ := Point.some.inj he
        subst x₂
        obtain rfl := completeSquare_y_injective W x₁ hy
        rfl
    · rintro (_ | ⟨x, y, h⟩)
      · exact ⟨.zero, rfl⟩
      let z := y - (W.a₁*x + W.a₃)/2
      have hz : completeSquareY W x z = y := by simp [completeSquareY, z]
      have h' : W.Nonsingular x z := (nonsingular_completeSquare W x z).mp (hz ▸ h)
      refine ⟨.some x z h', ?_⟩
      exact Point.some.injEq .. |>.mpr ⟨rfl, hz⟩

theorem completeSquarePointEquiv_some (W : Affine F) [W.IsElliptic] {x y : F}
    (h : W.Nonsingular x y) :
    completeSquarePointEquiv W (Point.some x y h) = Point.some x (completeSquareY W x y)
      ((nonsingular_completeSquare W x y).mpr h) := by
  rfl

end BSDSplitCubic


namespace BSDSplitCubic

open WeierstrassCurve Affine
open scoped Classical

universe u v w

variable {F : Type u} {L : Type v} {M : Type w} [Field F] [Field L] [Field M]
  [Algebra F L] [Algebra F M] [CharZero L] [CharZero M]

omit [CharZero L] in
/-- The change of Weierstrass coordinates is defined over the base field. -/
theorem completeSquare_baseChange (W : Affine F) :
    (completeSquareChange W • W)⁄L = completeSquareChange (W⁄L) • (W⁄L) := by
  let f := algebraMap F L
  change (completeSquareChange W • W).map f = completeSquareChange (W.map f) • W.map f
  have h : (completeSquareChange W).map f = completeSquareChange (W.map f) := by
    simp only [completeSquareChange, WeierstrassCurve.VariableChange.map, map_one,
      map_zero, WeierstrassCurve.map, map_div₀, map_neg, map_ofNat]
  exact (WeierstrassCurve.map_variableChange W (completeSquareChange W) f).symm.trans
    (congrArg (fun C : VariableChange L => C • W.map f) h)

/-- Point addition is compatible with completing the square over an extension. -/
noncomputable def completeSquareBaseChangePointEquiv (W : Affine F) [W.IsElliptic] :
    (W⁄L).Point ≃+ ((completeSquareChange W • W)⁄L).Point := by
  have : (W⁄L).IsElliptic := inferInstanceAs (W.map (algebraMap F L)).IsElliptic
  exact (completeSquarePointEquiv (W⁄L)).trans (pointModelCongr (completeSquare_baseChange W).symm)

theorem completeSquareBaseChangePointEquiv_some (W : Affine F) [W.IsElliptic]
    {x y : L} (h : (W⁄L).Nonsingular x y) :
    ∃ h', completeSquareBaseChangePointEquiv W (Point.some x y h) =
      Point.some x (completeSquareY (W⁄L) x y) h' := by
  unfold completeSquareBaseChangePointEquiv
  rw [AddEquiv.trans_apply, completeSquarePointEquiv_some, pointModelCongr_some]
  exact ⟨_, rfl⟩

/-- The point-group isomorphism commutes with extension maps and, in particular,
with automorphisms of the algebraic closure over the base field. -/
theorem completeSquareBaseChangePointEquiv_natural (W : Affine F) [W.IsElliptic]
    (f : L →ₐ[F] M) (P : (W⁄L).Point) :
    completeSquareBaseChangePointEquiv W (Point.map (W' := W) f P) =
      Point.map (W' := completeSquareChange W • W) f (completeSquareBaseChangePointEquiv W P) := by
  cases P with
  | zero =>
    change completeSquareBaseChangePointEquiv W (Point.map (W' := W) f 0) =
      Point.map (W' := completeSquareChange W • W) f (completeSquareBaseChangePointEquiv W 0)
    simp only [map_zero]
  | some x y h =>
    rw [Point.map_some]
    rw [(completeSquareBaseChangePointEquiv_some W _).choose_spec,
      (completeSquareBaseChangePointEquiv_some W h).choose_spec, Point.map_some, Point.some.injEq]
    refine ⟨rfl, ?_⟩
    simp only [completeSquareY, map_add, map_mul, map_div₀, map_ofNat]
    change _ + (algebraMap F M W.a₁ * _ + algebraMap F M W.a₃) / 2 =
      _ + (f (algebraMap F L W.a₁) * _ + f (algebraMap F L W.a₃)) / 2
    rw [f.commutes, f.commutes]

end BSDSplitCubic


namespace BSDSplitCubic

open WeierstrassCurve Affine
open scoped Classical

universe u v w

variable {F : Type u} {L : Type v} {M : Type w} [Field F] [Field L] [Field M]
  [Algebra F L] [Algebra F M]

theorem pointModelCongr_baseChange_map {W W' : Affine F} (e : W = W')
    (f : L →ₐ[F] M) (P : (W⁄L).Point) :
    pointModelCongr (congrArg (fun V : Affine F => V⁄M) e) (Point.map (W' := W) f P) =
      Point.map (W' := W') f (pointModelCongr (congrArg (fun V : Affine F => V⁄L) e) P) := by
  subst W'
  rfl

theorem pointModelCongr_symm_apply {W W' : Affine L} (e : W = W') (P : W.Point) :
    pointModelCongr e.symm (pointModelCongr e P) = P := by
  subst W'
  rfl

variable [CharZero L]

/-- Over a splitting field, completing the square identifies points on the
original curve with points on the explicit split cubic. -/
noncomputable def completeSquareSplitPointEquiv (W : Affine F) [W.IsElliptic]
    {a b c : F} (e : completeSquareChange W • W = model a b c) :
    (W⁄L).Point ≃+ (model (algebraMap F L a) (algebraMap F L b) (algebraMap F L c)).Point :=
  ((completeSquareBaseChangePointEquiv W).trans
    (pointModelCongr (congrArg (fun V : Affine F => V⁄L) e))).trans
    (pointModelCongr (model_baseChange a b c))

theorem completeSquareSplitPointEquiv_some (W : Affine F) [W.IsElliptic]
    {a b c : F} (e : completeSquareChange W • W = model a b c)
    {x y : L} (h : (W⁄L).Nonsingular x y) :
    ∃ h', completeSquareSplitPointEquiv W e (Point.some x y h) =
      Point.some x (completeSquareY (W⁄L) x y) h' := by
  obtain ⟨h', hh⟩ := completeSquareBaseChangePointEquiv_some W h
  let he := congrArg (fun V : Affine F => V⁄L) e
  let hm := model_baseChange (L := L) a b c
  refine ⟨hm ▸ he ▸ h', ?_⟩
  simp only [completeSquareSplitPointEquiv, AddEquiv.trans_apply, hh, pointModelCongr_some]

/-- The identification with the split cubic commutes with extension maps. -/
theorem completeSquareSplitPointEquiv_natural [CharZero M] (W : Affine F) [W.IsElliptic]
    {a b c : F} (e : completeSquareChange W • W = model a b c)
    (f : L →ₐ[F] M) (P : (W⁄L).Point) :
    completeSquareSplitPointEquiv W e (Point.map (W' := W) f P) =
      pointModelCongr (model_baseChange a b c)
        (Point.map (W' := model a b c) f
          (pointModelCongr (model_baseChange (L := L) a b c).symm
            (completeSquareSplitPointEquiv W e P))) := by
  let jL := completeSquareBaseChangePointEquiv (L := L) W
  let jM := completeSquareBaseChangePointEquiv (L := M) W
  let hL := model_baseChange (L := L) a b c
  let hM := model_baseChange (L := M) a b c
  let eL := congrArg (fun V : Affine F => V⁄L) e
  let eM := congrArg (fun V : Affine F => V⁄M) e
  change pointModelCongr hM (pointModelCongr eM (jM (Point.map (W' := W) f P))) =
    pointModelCongr hM (Point.map (W' := model a b c) f
      (pointModelCongr hL.symm (pointModelCongr hL (pointModelCongr eL (jL P)))))
  rw [pointModelCongr_symm_apply, completeSquareBaseChangePointEquiv_natural,
    pointModelCongr_baseChange_map e]

/-- The split cubic identification respects the Galois action in its Kummer calculation. -/
theorem completeSquareSplitPointEquiv_galois (W : Affine F) [W.IsElliptic]
    {a b c : F} (e : completeSquareChange W • W = model a b c)
    (σ : L ≃ₐ[F] L) (P : (W⁄L).Point) :
    completeSquareSplitPointEquiv W e (Point.map (W' := W) σ.toAlgHom P) =
      splitPointMap a b c σ (completeSquareSplitPointEquiv W e P) :=
  completeSquareSplitPointEquiv_natural W e σ.toAlgHom P

end BSDSplitCubic


namespace BSDSplitCubic

open WeierstrassCurve Affine
open scoped Classical

universe u v w x

variable {F : Type u} {E : Type v} {L : Type w} {M : Type x}
  [Field F] [Field E] [Field L] [Field M] [Algebra F E]
  [Algebra F L] [Algebra F M] [Algebra E L] [Algebra E M]
  [IsScalarTower F E L] [IsScalarTower F E M]

/-- Base change through the two-torsion field gives the same curve as direct
base change from the original field. -/
theorem model_baseChange_tower (W : Affine F) : (W⁄E)⁄L = W⁄L :=
  W.map_baseChange (Algebra.ofId E L)

@[simp]
theorem pointModelCongr_zero {V V' : Affine L} (h : V = V') :
    pointModelCongr h 0 = 0 := map_zero _

/-- The identification for base change in a tower respects the maps on points. -/
theorem pointModelCongr_baseChange_tower (W : Affine F) (f : L →ₐ[E] M)
    (P : ((W⁄E)⁄L).Point) :
    pointModelCongr (model_baseChange_tower (E := E) (L := M) W)
      (Point.map (W' := W⁄E) f P) =
    Point.map (W' := W) (f.restrictScalars F)
      (pointModelCongr (model_baseChange_tower (E := E) (L := L) W) P) := by
  cases P with
  | zero =>
    change pointModelCongr (model_baseChange_tower (E := E) (L := M) W)
        (Point.map (W' := W⁄E) f 0) =
      Point.map (W' := W) (f.restrictScalars F)
        (pointModelCongr (model_baseChange_tower (E := E) (L := L) W) 0)
    simp only [map_zero]
  | some a b h =>
    rw [Point.map_some, pointModelCongr_some, pointModelCongr_some, Point.map_some]
    rfl

variable [CharZero L] [CharZero M]

/-- Use a split model over an intermediate field to identify points of the
original curve over any field farther up the tower. -/
noncomputable def completeSquareTowerSplitPointEquiv (W : Affine F) [W.IsElliptic]
    {a b c : E} (e : completeSquareChange (W⁄E) • (W⁄E) = model a b c) :
    (W⁄L).Point ≃+ (model (algebraMap E L a) (algebraMap E L b) (algebraMap E L c)).Point := by
  have : (W⁄E).IsElliptic := inferInstanceAs (W.map (algebraMap F E)).IsElliptic
  exact (pointModelCongr (model_baseChange_tower (E := E) (L := L) W)).symm.trans
    (completeSquareSplitPointEquiv (W⁄E) e)

theorem completeSquareTowerSplitPointEquiv_natural (W : Affine F) [W.IsElliptic]
    {a b c : E} (e : completeSquareChange (W⁄E) • (W⁄E) = model a b c)
    (f : L →ₐ[E] M) (P : (W⁄L).Point) :
    completeSquareTowerSplitPointEquiv W e (Point.map (W' := W) (f.restrictScalars F) P) =
      pointModelCongr (model_baseChange a b c)
        (Point.map (W' := model a b c) f
          (pointModelCongr (model_baseChange (L := L) a b c).symm
            (completeSquareTowerSplitPointEquiv W e P))) := by
  have : (W⁄E).IsElliptic := inferInstanceAs (W.map (algebraMap F E)).IsElliptic
  let i := pointModelCongr (model_baseChange_tower (E := E) (L := L) W)
  let j := pointModelCongr (model_baseChange_tower (E := E) (L := M) W)
  have h : j.symm (Point.map (W' := W) (f.restrictScalars F) P) =
      Point.map (W' := W⁄E) f (i.symm P) := by
    apply j.injective
    rw [j.apply_symm_apply]
    have h' := pointModelCongr_baseChange_tower W f (i.symm P)
    change j _ = Point.map (W' := W) (f.restrictScalars F) (i (i.symm P)) at h'
    rw [i.apply_symm_apply] at h'
    exact h'.symm
  simp only [completeSquareTowerSplitPointEquiv, AddEquiv.trans_apply]
  change completeSquareSplitPointEquiv (W⁄E) e (j.symm (Point.map (W' := W) (f.restrictScalars F) P)) = _
  rw [h]
  exact completeSquareSplitPointEquiv_natural (W⁄E) e f (i.symm P)

end BSDSplitCubic


namespace BSDSplitCubic

open WeierstrassCurve
open scoped Classical

universe u v w

variable {F : Type u} {E : Type v} {N : Type w} [Field F] [Field E] [Field N]
  [Algebra F E] [Algebra E N] [Algebra F N] [IsScalarTower F E N]

/-- The roots for the normalized curve in a larger field are the images of
those from the intermediate splitting field. -/
theorem split_model_in_tower (W : Affine F) {a b c : E}
    (h : completeSquareChange (W⁄E) • (W⁄E) = model a b c) :
    completeSquareChange (W⁄N) • (W⁄N) =
      model (algebraMap E N a) (algebraMap E N b) (algebraMap E N c) := by
  calc
    completeSquareChange (W⁄N) • (W⁄N) = completeSquareChange ((W⁄E)⁄N) • ((W⁄E)⁄N) :=
      (congrArg (fun V : Affine N => completeSquareChange V • V) (model_baseChange_tower W)).symm
    _ = (completeSquareChange (W⁄E) • (W⁄E))⁄N := (completeSquare_baseChange (W⁄E)).symm
    _ = (model a b c)⁄N := congrArg (fun V : Affine E => V⁄N) h
    _ = _ := model_baseChange a b c

end BSDSplitCubic


namespace BSDContinuousCohomology

noncomputable def torsionKernelCongr {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) : (nsmulAddMonoidHom (2 : ℕ) : A →+ A).ker ≃+
      (nsmulAddMonoidHom (2 : ℕ) : B →+ B).ker where
  toFun P := ⟨e P.val, by
    change (2 : ℕ) • e P.val = 0
    rw [← map_nsmul, show (2 : ℕ) • P.val = 0 from P.property, map_zero]⟩
  invFun P := ⟨e.symm P.val, by
    change (2 : ℕ) • e.symm P.val = 0
    rw [← map_nsmul, show (2 : ℕ) • P.val = 0 from P.property, map_zero]⟩
  left_inv P := Subtype.ext (e.symm_apply_apply P.val)
  right_inv P := Subtype.ext (e.apply_symm_apply P.val)
  map_add' P Q := Subtype.ext (e.map_add P.val Q.val)

end BSDContinuousCohomology

namespace BSDContinuousCohomology

open WeierstrassCurve Affine NumberField BSDSplitCubic
open scoped Classical

universe u v

section

variable {K : Type u} {N : Type v} [Field K] [NumberField K]
  [Field N] [CharZero N] [Algebra K N]
variable (W : Affine K) [W.IsElliptic] [Algebra (twoTorsionField W) N]
  [IsScalarTower K (twoTorsionField W) N]

set_option synthInstance.maxHeartbeats 220000 in
set_option maxHeartbeats 1600000 in
/-- After completing the square, the registered local character is the split
cubic's character of a half of a rational point, with the scalar transported
by the same point equivalence. -/
theorem registered_scalar_character_is_split_local_half {a b c : N}
    (hnorm : completeSquareChange (W⁄N) • (W⁄N) = model a b c)
    (d : DyadicSelmerCocycle W 1) (χ : geometricTwoTorsion W →+ ZMod 2)
    (j : AlgebraicClosure K →ₐ[twoTorsionField W] AlgebraicClosure N)
    (hlocal : ∃ b : W.galoisRepresentation, ∀ σ : Field.absoluteGaloisGroup N,
      (d.val (restrictViaEmbedding (j.restrictScalars K) σ)).val =
        W.galoisRepresentation.ρ (restrictViaEmbedding (j.restrictScalars K) σ) b - b) :
    let L := AlgebraicClosure N
    ∃ (P : ((model a b c)⁄N).Point)
      (Q : (model (algebraMap N L a) (algebraMap N L b) (algebraMap N L c)).Point)
      (ψ : TwoTorsion (algebraMap N L a) (algebraMap N L b) (algebraMap N L c) →+ ZMod 2),
      (2 : ℕ) • Q = pointModelCongr (model_baseChange a b c)
        (Affine.Point.map (W' := model a b c) (Algebra.ofId N L) P) ∧
      ∀ σ : Field.absoluteGaloisGroup N,
        ∃ T : TwoTorsion (algebraMap N L a) (algebraMap N L b) (algebraMap N L c),
          T.val = splitPointMap a b c σ Q - Q ∧
          (selmerCharacterOverTorsionField W d χ).comp
            (restrictToIntermediateVia (twoTorsionField W) j) σ =
            Multiplicative.ofAdd (ψ T) := by
  let L := AlgebraicClosure N
  obtain ⟨P, Q, hQ, hT⟩ := registered_scalar_character_is_local_half W d χ j hlocal
  let i := completeSquareTowerSplitPointEquiv (L := N) W hnorm
  let e := completeSquareTowerSplitPointEquiv (L := L) W hnorm
  let e₂ := torsionKernelCongr e
  let ψ := (transportSelmerScalar W (j.restrictScalars K) χ).comp e₂.symm.toAddMonoidHom
  refine ⟨pointModelCongr (model_baseChange a b c).symm (i P), e Q, ψ, ?_, ?_⟩
  · have he := congrArg e hQ
    rw [map_nsmul] at he
    refine he.trans ?_
    exact completeSquareTowerSplitPointEquiv_natural W hnorm (Algebra.ofId N L) P
  · intro σ
    obtain ⟨T, hval, hchar⟩ := hT σ
    refine ⟨e₂ T, ?_, ?_⟩
    · change e T.val = splitPointMap a b c σ (e Q) - e Q
      rw [hval, map_sub]
      congr 1
      exact completeSquareTowerSplitPointEquiv_natural W hnorm σ.toAlgHom Q
    · simpa only [ψ, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        AddEquiv.symm_apply_apply] using hchar

end

end BSDContinuousCohomology


namespace BSDContinuousCohomology

open WeierstrassCurve Affine NumberField IsDedekindDomain BSDSplitCubic
open scoped Classical

universe u

variable {K : Type u} [Field K] [NumberField K]
variable (W : Affine K) [W.IsElliptic] [NumberField (twoTorsionField W)]

set_option synthInstance.maxHeartbeats 220000 in
set_option maxHeartbeats 1800000 in
/-- The square class of a registered scalar Selmer character still represents
that character in the explicit split model at a completion of the torsion field. -/
theorem square_class_at_split_torsion_completion
    {a b c : twoTorsionField W}
    (hnorm : completeSquareChange (W⁄(twoTorsionField W)) • (W⁄(twoTorsionField W)) =
      model a b c)
    (p : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 (twoTorsionField W)))
    [w.asIdeal.LiesOver p.asIdeal]
    (d : DyadicSelmerCocycle W 1) (χ : geometricTwoTorsion W →+ ZMod 2)
    (x : (twoTorsionField W)ˣ) (y : (AlgebraicClosure K)ˣ)
    (hrep : BSDQuadraticCharacters.Represents (selmerCharacterOverTorsionField W d χ) x y) :
    let E := twoTorsionField W
    let N := w.adicCompletion E
    let L := AlgebraicClosure N
    let a' := algebraMap E N a
    let b' := algebraMap E N b
    let c' := algebraMap E N c
    let f := algebraMap N L
    ∃ (P : ((model a' b' c')⁄N).Point)
      (Q : (model (f a') (f b') (f c')).Point)
      (χ' : TwoTorsion (f a') (f b') (f c') →+ ZMod 2)
      (ψ : BSDQuadraticCharacters.Character N L) (z : Lˣ),
      (2 : ℕ) • Q = pointModelCongr (model_baseChange a' b' c')
        (Point.map (W' := model a' b' c') (Algebra.ofId N L) P) ∧
      BSDQuadraticCharacters.Represents ψ (Units.map (algebraMap E N).toMonoidHom x) z ∧
      ∀ σ : Field.absoluteGaloisGroup N,
        ∃ T : TwoTorsion (f a') (f b') (f c'),
          T.val = splitPointMap a' b' c' σ Q - Q ∧ ψ σ = Multiplicative.ofAdd (χ' T) := by
  let E := twoTorsionField W
  let N := w.adicCompletion E
  have : CharZero N := charZero_of_injective_algebraMap (algebraMap E N).injective
  have : Module.IsTorsionFree E (AlgebraicClosure N) := DivisionSemiring.to_moduleIsTorsionFree
  have : Algebra.IsAlgebraic E (AlgebraicClosure K) := Algebra.IsAlgebraic.tower_top (K := K) E
  let j : AlgebraicClosure K →ₐ[E] AlgebraicClosure N := IsAlgClosed.lift
  have hlocal := local_condition_at_completion_above p w W 1 d (j.restrictScalars K)
  have hmodel := split_model_in_tower (N := N) W hnorm
  obtain ⟨P, Q, χ', hQ, hχ'⟩ := registered_scalar_character_is_split_local_half W hmodel d χ j hlocal
  refine ⟨P, Q, χ', _, Units.map j.toMonoidHom y, hQ, ?_, hχ'⟩
  exact square_class_representative_after_intermediate_restriction E j _ x y hrep

end BSDContinuousCohomology


namespace BSDContinuousCohomology

open NumberField IsDedekindDomain
open scoped Valued

variable {E : Type*} [Field E] [NumberField E]

/-- The same finite set of exceptions works for the valuations of all three
root coordinates and all their pairwise differences in the completions. -/
theorem eventually_split_roots_integral_and_separated {a b c : E}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite,
      let N := w.adicCompletion E
      let f := algebraMap E N
      let v : Valuation N (WithZero (Multiplicative ℤ)) := Valued.v
      v (f a) ≤ 1 ∧ v (f b) ≤ 1 ∧ v (f c) ≤ 1 ∧
      v (f b - f a) = 1 ∧ v (f c - f a) = 1 ∧ v (f c - f b) = 1 := by
  filter_upwards [eventually_valuation_le_one a, eventually_valuation_le_one b,
    eventually_valuation_le_one c, eventually_valuation_one (b-a) (sub_ne_zero.mpr hab.symm),
    eventually_valuation_one (c-a) (sub_ne_zero.mpr hac.symm),
    eventually_valuation_one (c-b) (sub_ne_zero.mpr hbc.symm)] with w ha hb hc hba hca hcb
  dsimp only
  rw [← map_sub, ← map_sub, ← map_sub]
  exact ⟨(w.valuedAdicCompletion_eq_valuation' a).trans_le ha,
    (w.valuedAdicCompletion_eq_valuation' b).trans_le hb,
    (w.valuedAdicCompletion_eq_valuation' c).trans_le hc,
    (w.valuedAdicCompletion_eq_valuation' (b-a)).trans hba,
    (w.valuedAdicCompletion_eq_valuation' (c-a)).trans hca,
    (w.valuedAdicCompletion_eq_valuation' (c-b)).trans hcb⟩

end BSDContinuousCohomology


namespace BSDQuadraticCharacters

open WithZero

/-- The first descent coordinate has even valuation also at the other two
root points. This covers every finite point whose x-coordinate differs from a. -/
theorem split_cubic_nonzero_coordinate_even {F : Type*} [Field F]
    (v : Valuation F (WithZero (Multiplicative ℤ))) (a b c x y : F) (hxa : x-a ≠ 0)
    (ha : v a ≤ 1) (hb : v b ≤ 1) (hc : v c ≤ 1)
    (hba : v (b-a) = 1) (hca : v (c-a) = 1)
    (hy : y^2 = (x-a)*(x-b)*(x-c)) :
    2 ∣ WithZero.log (v (x-a)) := by
  by_cases h : y = 0
  · rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hy
    have roots : x = b ∨ x = c := by
      rcases mul_eq_zero.mp hy.symm with h' | h'
      · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hxa))
      · exact Or.inr (sub_eq_zero.mp h')
    rcases roots with rfl | rfl
    · simp [hba]
    · simp [hca]
  · exact split_cubic_x_sub_even v a b c x y ha hb hc hba hca h hy


/-- Even valuation depends only on the square class. -/
theorem even_log_iff_of_eq_square_class {F : Type*} [Field F]
    (v : Valuation F (WithZero (Multiplicative ℤ))) {x y : Fˣ}
    (h : (QuotientGroup.mk x : Fˣ ⧸ (powMonoidHom 2 : Fˣ →* Fˣ).range) =
      QuotientGroup.mk y) :
    (2 ∣ WithZero.log (v (x : F))) ↔ (2 ∣ WithZero.log (v (y : F))) := by
  obtain ⟨u, hu⟩ := QuotientGroup.eq_iff_div_mem.mp h
  have hu' : (u : F)^2 = (x : F)/(y : F) := by
    change u^2 = x/y at hu
    simpa only [Units.val_pow_eq_pow_val, Units.val_div_eq_div_val] using congrArg (fun z : Fˣ => z.val) hu
  have hx : (x : F) = (y : F)*(u : F)^2 := by
    rw [hu', mul_div_cancel₀ _ y.ne_zero]
  have hval : WithZero.log (v (x : F)) =
      WithZero.log (v (y : F)) + 2*WithZero.log (v (u : F)) := by
    conv_lhs => rw [hx, map_mul, map_pow]
    rw [log_mul ((map_ne_zero v).mpr y.ne_zero) (pow_ne_zero _ ((map_ne_zero v).mpr u.ne_zero)),
      log_pow, Int.nsmul_eq_mul, Nat.cast_ofNat]
  rw [hval]
  omega

end BSDQuadraticCharacters


namespace BSDSplitCubic

open WeierstrassCurve Affine
open scoped Classical

universe u v

variable {F : Type u} {L : Type v} [Field F] [Field L] [Algebra F L]
variable (a b c : F)


/-- When twice Q is fixed, its Galois displacement is a two-torsion point. -/
noncomputable def displacement (Q : (Affine.Point (model (algebraMap F L a) (algebraMap F L b) (algebraMap F L c)))) (σ : L ≃ₐ[F] L)
    (h : splitPointMap a b c σ ((2 : ℕ) • Q) = (2 : ℕ) • Q) :
    TwoTorsion (algebraMap F L a) (algebraMap F L b) (algebraMap F L c) :=
  ⟨splitPointMap a b c σ Q - Q, by
    change (2 : ℕ) • (splitPointMap a b c σ Q - Q) = 0
    rw [nsmul_sub, ← map_nsmul, h, sub_self]⟩

variable [NeZero (2 : L)] [WeierstrassCurve.IsElliptic (model (algebraMap F L a) (algebraMap F L b) (algebraMap F L c))]

set_option maxHeartbeats 1800000 in
/-- The scalar character of a half of a rational point is represented by p-a
when the scalar vanishes at the first root point and p differs from a. -/
theorem character_of_half_representation
    {p q : F} (hpq : Affine.Nonsingular (model (algebraMap F L a) (algebraMap F L b) (algebraMap F L c)) (algebraMap F L p) (algebraMap F L q))
    (Q : (Affine.Point (model (algebraMap F L a) (algebraMap F L b) (algebraMap F L c)))) (hQ : (2 : ℕ) • Q = Point.some _ _ hpq)
    (hpa : p-a ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (χ : TwoTorsion (algebraMap F L a) (algebraMap F L b) (algebraMap F L c) →+ ZMod 2) (hχ : χ ≠ 0)
    (hfirst : χ (firstTorsion (algebraMap F L a) (algebraMap F L b) (algebraMap F L c)) = 0)
    (ψ : BSDQuadraticCharacters.Character F L)
    (hψ : ∀ σ : L ≃ₐ[F] L, ψ σ = Multiplicative.ofAdd
      (χ (displacement a b c Q σ (hQ.symm ▸ splitPointMap_fixed_base_coordinates a b c σ hpq)))) :
    ∃ b₀ : Lˣ, BSDQuadraticCharacters.Represents ψ (Units.mk0 (p-a) hpa) b₀ := by
  let t := halfCoordinateOnPoint (algebraMap F L a) (algebraMap F L b) (algebraMap F L c) Q
  have hP₀ : (2 : ℕ) • Q ≠ 0 := hQ.symm ▸ Point.some_ne_zero _
  have hsq : t^2 = algebraMap F L (p-a) := by
    cases Q with
    | zero => exact (hP₀ (nsmul_zero _)).elim
    | some x y h =>
      change halfCoordinateOnPoint (algebraMap F L a) (algebraMap F L b) (algebraMap F L c) (Point.some x y h)^2 = algebraMap F L (p-a)
      rw [halfCoordinateOnPoint_sq_of_double (algebraMap F L a) (algebraMap F L b) (algebraMap F L c) h hpq hQ, map_sub]
  have ht : t ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hsq
    exact hpa ((algebraMap F L).injective (hsq.symm.trans (map_zero _).symm))
  refine ⟨Units.mk0 t ht, hsq, ?_⟩
  intro σ
  let T := displacement a b c Q σ (hQ.symm ▸ splitPointMap_fixed_base_coordinates a b c σ hpq)
  have ha : Q + T.val = splitPointMap a b c σ Q := by
    change Q + (splitPointMap a b c σ Q - Q) = splitPointMap a b c σ Q
    abel
  have hab' : (algebraMap F L a) ≠ (algebraMap F L b) := (algebraMap F L).injective.ne hab
  have hac' : (algebraMap F L a) ≠ (algebraMap F L c) := (algebraMap F L).injective.ne hac
  have hbc' : (algebraMap F L b) ≠ (algebraMap F L c) := (algebraMap F L).injective.ne hbc
  have htr := halfCoordinateOnPoint_add_two_torsion (algebraMap F L a) (algebraMap F L b) (algebraMap F L c) Q T.val hP₀ T.property hab' hac' hbc'
  have hsign : ψ σ = 1 ↔ T.val = 0 ∨ T.val = firstRoot (algebraMap F L a) (algebraMap F L b) (algebraMap F L c) := by
    rw [hψ σ]
    change Multiplicative.ofAdd (χ T) = Multiplicative.ofAdd (0 : ZMod 2) ↔ _
    rw [Multiplicative.ofAdd.injective.eq_iff, scalar_zero_iff_first (algebraMap F L a) (algebraMap F L b) (algebraMap F L c) hab' χ hχ hfirst]
  change σ t = BSDQuadraticCharacters.sign (L := L) (ψ σ) * t
  calc
    σ t = halfCoordinateOnPoint (algebraMap F L a) (algebraMap F L b) (algebraMap F L c) (splitPointMap a b c σ Q) :=
      (halfCoordinateOnPoint_splitPointMap a b c σ Q).symm
    _ = halfCoordinateOnPoint (algebraMap F L a) (algebraMap F L b) (algebraMap F L c) (Q + T.val) := congrArg _ ha.symm
    _ = (if T.val = 0 ∨ T.val = firstRoot (algebraMap F L a) (algebraMap F L b) (algebraMap F L c) then (1 : L) else -1) * t := htr
    _ = BSDQuadraticCharacters.sign (L := L) (ψ σ) * t := by
      by_cases h : ψ σ = 1
      · simp only [BSDQuadraticCharacters.sign, if_pos h, if_pos (hsign.mp h)]
      · have hn := fun hh => h (hsign.mpr hh)
        simp only [BSDQuadraticCharacters.sign, if_neg h, if_neg hn]


omit [NeZero (2 : L)]
  [WeierstrassCurve.IsElliptic (model (algebraMap F L a) (algebraMap F L b) (algebraMap F L c))] in
/-- For the point above, the representing element p-a has even valuation
when the three roots are integral and their differences are units. -/
theorem base_point_nonzero_coordinate_even
    (valuation : Valuation F (WithZero (Multiplicative ℤ))) {p q : F}
    (hpq : (model (algebraMap F L a) (algebraMap F L b) (algebraMap F L c)).Nonsingular
      (algebraMap F L p) (algebraMap F L q))
    (hpa : p-a ≠ 0) (ha : valuation a ≤ 1) (hb : valuation b ≤ 1) (hc : valuation c ≤ 1)
    (hba : valuation (b-a) = 1) (hca : valuation (c-a) = 1) :
    2 ∣ WithZero.log (valuation (p-a)) := by
  have he : q^2 = (p-a)*(p-b)*(p-c) := by
    apply (algebraMap F L).injective
    simpa only [map_pow, map_mul, map_sub] using
      (model_equation_iff (algebraMap F L a) (algebraMap F L b) (algebraMap F L c)
        (algebraMap F L p) (algebraMap F L q)).mp hpq.1
  exact BSDQuadraticCharacters.split_cubic_nonzero_coordinate_even valuation a b c p q hpa
    ha hb hc hba hca he

end BSDSplitCubic



namespace BSDSplitCubic

open WeierstrassCurve Affine
open scoped Classical

universe u v

variable {F : Type u} {L : Type v} [Field F] [Field L] [Algebra F L]
variable (a b c : F)

theorem splitPointMap_one
    (P : (model (algebraMap F L a) (algebraMap F L b) (algebraMap F L c)).Point) :
    splitPointMap a b c (1 : L ≃ₐ[F] L) P = P := by
  cases P with
  | zero => exact map_zero _
  | some x y h =>
    obtain ⟨h', hh⟩ := splitPointMap_some a b c (1 : L ≃ₐ[F] L) h
    exact hh

theorem splitPointMap_mul (σ τ : L ≃ₐ[F] L)
    (P : (model (algebraMap F L a) (algebraMap F L b) (algebraMap F L c)).Point) :
    splitPointMap a b c (σ*τ) P = splitPointMap a b c σ (splitPointMap a b c τ P) := by
  cases P with
  | zero =>
    change splitPointMap a b c (σ*τ) 0 = splitPointMap a b c σ (splitPointMap a b c τ 0)
    simp
  | some x y h =>
    obtain ⟨h', hh⟩ := splitPointMap_some a b c (σ*τ) h
    obtain ⟨hτ, hsτ⟩ := splitPointMap_some a b c τ h
    obtain ⟨hστ, hsστ⟩ := splitPointMap_some a b c σ hτ
    rw [hh, hsτ, hsστ]
    rfl

variable [NeZero (2 : L)]
  [WeierstrassCurve.IsElliptic (model (algebraMap F L a) (algebraMap F L b) (algebraMap F L c))]

theorem splitPointMap_fixes_two_torsion (σ : L ≃ₐ[F] L)
    (T : TwoTorsion (algebraMap F L a) (algebraMap F L b) (algebraMap F L c)) :
    splitPointMap a b c σ T.val = T.val := by
  have hroot (r : F) (hr : (algebraMap F L r - algebraMap F L a) *
      (algebraMap F L r - algebraMap F L b) * (algebraMap F L r - algebraMap F L c) = 0) :
      splitPointMap a b c σ (rootPoint (algebraMap F L a) (algebraMap F L b)
        (algebraMap F L c) (algebraMap F L r) hr) =
      rootPoint (algebraMap F L a) (algebraMap F L b) (algebraMap F L c) (algebraMap F L r) hr := by
    unfold rootPoint
    rw [(splitPointMap_some a b c σ _).choose_spec]
    simp [AlgEquiv.commutes, map_zero]
  rcases two_torsion_cases _ _ _ T.val T.property with h | h | h | h
  · rw [h, map_zero]
  · rw [h]
    exact hroot a (by simp)
  · rw [h]
    exact hroot b (by simp)
  · rw [h]
    exact hroot c (by simp)

/-- The component of the Kummer character obtained by applying a scalar map
to Galois displacement of a geometric half of a fixed point. -/
noncomputable def characterOfHalf
    (Q : (model (algebraMap F L a) (algebraMap F L b) (algebraMap F L c)).Point)
    (hQ : ∀ σ : L ≃ₐ[F] L, splitPointMap a b c σ ((2 : ℕ) • Q) = (2 : ℕ) • Q)
    (χ : TwoTorsion (algebraMap F L a) (algebraMap F L b) (algebraMap F L c) →+ ZMod 2) :
    BSDQuadraticCharacters.Character F L where
  toFun σ := Multiplicative.ofAdd (χ (displacement a b c Q σ (hQ σ)))
  map_one' := by
    have h : displacement a b c Q 1 (hQ 1) = 0 := by
      apply Subtype.ext
      change splitPointMap a b c 1 Q - Q = 0
      rw [splitPointMap_one, sub_self]
    rw [h, map_zero]
    rfl
  map_mul' σ τ := by
    have hτ := splitPointMap_fixes_two_torsion a b c σ (displacement a b c Q τ (hQ τ))
    have h : displacement a b c Q (σ*τ) (hQ (σ*τ)) =
        displacement a b c Q σ (hQ σ) + displacement a b c Q τ (hQ τ) := by
      apply Subtype.ext
      change splitPointMap a b c (σ*τ) Q - Q =
        (splitPointMap a b c σ Q - Q) + (splitPointMap a b c τ Q - Q)
      change splitPointMap a b c σ (splitPointMap a b c τ Q - Q) = splitPointMap a b c τ Q - Q at hτ
      rw [map_sub] at hτ
      rw [splitPointMap_mul]
      linear_combination (norm := abel) hτ
    rw [h, map_add]
    rfl


/-- At a good split prime, any square class representing this character has
even valuation, provided the selected x-coordinate is nonzero. -/
theorem even_valuation_of_characterOfHalf [IsGalois F L]
    {p q : F}
    (hpq : (model (algebraMap F L a) (algebraMap F L b) (algebraMap F L c)).Nonsingular
      (algebraMap F L p) (algebraMap F L q))
    (Q : (model (algebraMap F L a) (algebraMap F L b) (algebraMap F L c)).Point)
    (hQ : (2 : ℕ) • Q = Point.some _ _ hpq)
    (hpa : p-a ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (χ : TwoTorsion (algebraMap F L a) (algebraMap F L b) (algebraMap F L c) →+ ZMod 2)
    (hχ : χ ≠ 0) (hfirst : χ (firstTorsion (algebraMap F L a) (algebraMap F L b) (algebraMap F L c)) = 0)
    (u : Fˣ) (z : Lˣ)
    (hrep : BSDQuadraticCharacters.Represents
      (characterOfHalf a b c Q (fun σ => hQ.symm ▸ splitPointMap_fixed_base_coordinates a b c σ hpq) χ) u z)
    (v : Valuation F (WithZero (Multiplicative ℤ)))
    (ha : v a ≤ 1) (hb : v b ≤ 1) (hc : v c ≤ 1)
    (hba : v (b-a) = 1) (hca : v (c-a) = 1) :
    2 ∣ WithZero.log (v (u : F)) := by
  obtain ⟨r, hr⟩ := character_of_half_representation a b c hpq Q hQ hpa hab hac hbc χ hχ hfirst
    (characterOfHalf a b c Q (fun σ => hQ.symm ▸ splitPointMap_fixed_base_coordinates a b c σ hpq) χ)
    (fun _ => rfl)
  have he := BSDQuadraticCharacters.eq_square_class_of_same_character hrep hr
  apply (BSDQuadraticCharacters.even_log_iff_of_eq_square_class v he).mpr
  change 2 ∣ WithZero.log (v (p-a))
  exact base_point_nonzero_coordinate_even a b c v hpq hpa ha hb hc hba hca

end BSDSplitCubic



namespace BSDSplitCubic

open WeierstrassCurve Affine
open scoped Classical

universe u v

section Coordinates

variable {F : Type u} [Field F] [NeZero (2 : F)]
variable (a b c : F) [(model a b c).IsElliptic]

def xMinusFirstRoot (Q : (model a b c).Point) : F :=
  match Q with
  | .zero => 0
  | .some x _ _ => x-a

theorem xMinusFirstRoot_sq_of_double_first (Q : (model a b c).Point)
    (hQ : (2 : ℕ) • Q = firstRoot a b c) :
    xMinusFirstRoot a b c Q ^ 2 = rootProduct a b c := by
  have he : (2 : ℕ) • Q ≠ 0 := hQ.symm ▸ Point.some_ne_zero _
  cases Q with
  | zero => exact (he (nsmul_zero _)).elim
  | some x y h =>
    have hy := y_ne_zero_of_double_ne_zero a b c h he
    have hh := halfCoordinateOnPoint_sq_of_double a b c h
      (equation_iff_nonsingular.mp ((model_equation_iff a b c a 0).mpr (by simp))) hQ
    change halfCoordinate a b c x y ^ 2 = a-a at hh
    rw [sub_self] at hh
    have ht : halfCoordinate a b c x y = 0 := by
      by_contra hn
      exact (pow_ne_zero 2 hn) hh
    change ((x-a)^2 - rootProduct a b c)/(2*y) = 0 at ht
    have hn := (div_eq_zero_iff.mp ht).resolve_right (mul_ne_zero (NeZero.ne _) hy)
    exact sub_eq_zero.mp hn

theorem xMinusFirstRoot_add_first_of_double_first (Q : (model a b c).Point)
    (hQ : (2 : ℕ) • Q = firstRoot a b c) :
    xMinusFirstRoot a b c (Q + firstRoot a b c) = xMinusFirstRoot a b c Q := by
  have hs := xMinusFirstRoot_sq_of_double_first a b c Q hQ
  have he : (2 : ℕ) • Q ≠ 0 := hQ.symm ▸ Point.some_ne_zero _
  cases Q with
  | zero => exact (he (nsmul_zero _)).elim
  | some x y h =>
    have hy := y_ne_zero_of_double_ne_zero a b c h he
    have hv := (model_equation_iff a b c x y).mp h.1
    have hx : x ≠ a := by
      intro hxa
      rw [hxa, sub_self, zero_mul, zero_mul] at hv
      exact (pow_ne_zero 2 hy) hv
    unfold firstRoot rootPoint
    rw [Point.add_some (fun H => hx H.1)]
    change (model a b c).addX x a ((model a b c).slope x a y 0) - a = x-a
    rw [Affine.slope_of_X_ne hx, sub_zero, addRoot_x a b c x y hx hv, add_sub_cancel_left]
    change (x-a)^2 = rootProduct a b c at hs
    rw [← hs, pow_two, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hx)]

theorem xMinusFirstRoot_add_second_of_double_first (Q : (model a b c).Point)
    (hQ : (2 : ℕ) • Q = firstRoot a b c) :
    xMinusFirstRoot a b c (Q + secondRoot a b c) = -xMinusFirstRoot a b c Q := by
  have hs := xMinusFirstRoot_sq_of_double_first a b c Q hQ
  have he : (2 : ℕ) • Q ≠ 0 := hQ.symm ▸ Point.some_ne_zero _
  cases Q with
  | zero => exact (he (nsmul_zero _)).elim
  | some x y h =>
    have hy := y_ne_zero_of_double_ne_zero a b c h he
    have hv := (model_equation_iff a b c x y).mp h.1
    have hx : x ≠ b := by
      intro hxb
      rw [hxb, sub_self, mul_zero, zero_mul] at hv
      exact (pow_ne_zero 2 hy) hv
    unfold secondRoot rootPoint
    rw [Point.add_some (fun H => hx H.1)]
    change (model a b c).addX x b ((model a b c).slope x b y 0) - a = -(x-a)
    have hv' : y^2 = (x-b)*(x-a)*(x-c) := by rw [hv, mul_comm (x-b) (x-a)]
    rw [Affine.slope_of_X_ne hx, sub_zero, model_swap_first_two a b c, addRoot_x b a c x y hx hv']
    field_simp [sub_ne_zero.mpr hx]
    change (x-a)^2 = rootProduct a b c at hs
    unfold rootProduct at *
    linear_combination hs

theorem xMinusFirstRoot_add_two_torsion_of_double_first
    (Q T : (model a b c).Point) (hQ : (2 : ℕ) • Q = firstRoot a b c)
    (hT : (2 : ℕ) • T = 0) (hab : a ≠ b) (hac : a ≠ c) :
    xMinusFirstRoot a b c (Q + T) =
      (if T = 0 ∨ T = firstRoot a b c then 1 else -1) * xMinusFirstRoot a b c Q := by
  have hsecondZero : secondRoot a b c ≠ 0 := Point.some_ne_zero _
  have hthirdZero : thirdRoot a b c ≠ 0 := Point.some_ne_zero _
  have hsecondFirst : secondRoot a b c ≠ firstRoot a b c :=
    fun h => hab.symm (Point.some.inj h).1
  have hthirdFirst : thirdRoot a b c ≠ firstRoot a b c :=
    fun h => hac.symm (Point.some.inj h).1
  have hQ' : (2 : ℕ) • (Q + secondRoot a b c) = firstRoot a b c := by
    rw [nsmul_add, rootPoint_double, add_zero, hQ]
  rcases two_torsion_cases a b c T hT with rfl | rfl | rfl | rfl
  · simp
  · simpa using xMinusFirstRoot_add_first_of_double_first a b c Q hQ
  · simpa [hsecondZero, hsecondFirst] using xMinusFirstRoot_add_second_of_double_first a b c Q hQ
  · simp only [hthirdZero, hthirdFirst, or_self, if_false, neg_one_mul]
    rw [← first_add_second a b c hab, add_comm (firstRoot a b c) (secondRoot a b c),
      ← add_assoc, xMinusFirstRoot_add_first_of_double_first a b c _ hQ',
      xMinusFirstRoot_add_second_of_double_first a b c Q hQ]

end Coordinates


section GaloisAction

variable {F : Type u} {L : Type v} [Field F] [Field L] [Algebra F L]
variable (a b c : F)

theorem xMinusFirstRoot_splitPointMap (σ : L ≃ₐ[F] L)
    (Q : (model (algebraMap F L a) (algebraMap F L b) (algebraMap F L c)).Point) :
    xMinusFirstRoot (algebraMap F L a) (algebraMap F L b) (algebraMap F L c) (splitPointMap a b c σ Q) =
      σ (xMinusFirstRoot (algebraMap F L a) (algebraMap F L b) (algebraMap F L c) Q) := by
  cases Q with
  | zero =>
    change xMinusFirstRoot _ _ _ (splitPointMap a b c σ 0) = σ 0
    rw [map_zero, map_zero]
    rfl
  | some x y h =>
    obtain ⟨h', he⟩ := splitPointMap_some a b c σ h
    rw [he]
    simp [xMinusFirstRoot, map_sub, AlgEquiv.commutes]

variable [NeZero (2 : L)]
  [WeierstrassCurve.IsElliptic (model (algebraMap F L a) (algebraMap F L b) (algebraMap F L c))]

theorem character_of_half_first_root_representation
    (Q : (model (algebraMap F L a) (algebraMap F L b) (algebraMap F L c)).Point)
    (hQ : (2 : ℕ) • Q = firstRoot (algebraMap F L a) (algebraMap F L b) (algebraMap F L c))
    (hfix : ∀ σ : L ≃ₐ[F] L, splitPointMap a b c σ ((2 : ℕ) • Q) = (2 : ℕ) • Q)
    (hab : a ≠ b) (hac : a ≠ c)
    (χ : TwoTorsion (algebraMap F L a) (algebraMap F L b) (algebraMap F L c) →+ ZMod 2)
    (hχ : χ ≠ 0) (hfirst : χ (firstTorsion (algebraMap F L a) (algebraMap F L b) (algebraMap F L c)) = 0) :
    ∃ (u : Fˣ) (z : Lˣ), (u : F) = rootProduct a b c ∧
      BSDQuadraticCharacters.Represents (characterOfHalf a b c Q hfix χ) u z := by
  let A := algebraMap F L a
  let B := algebraMap F L b
  let C := algebraMap F L c
  let t := xMinusFirstRoot A B C Q
  let ψ := characterOfHalf a b c Q hfix χ
  have hab' : A ≠ B := (algebraMap F L).injective.ne hab
  have hac' : A ≠ C := (algebraMap F L).injective.ne hac
  have hbase : rootProduct a b c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac)
  have ht : t ^ 2 = algebraMap F L (rootProduct a b c) := by
    rw [xMinusFirstRoot_sq_of_double_first A B C Q hQ]
    simp [rootProduct, A, B, C]
  have htn : t ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at ht
    exact ((map_ne_zero (algebraMap F L)).mpr hbase) ht.symm
  refine ⟨Units.mk0 _ hbase, Units.mk0 t htn, rfl, ht, ?_⟩
  intro σ
  let T := displacement a b c Q σ (hfix σ)
  have hT : Q + T.val = splitPointMap a b c σ Q := by
    change Q + (splitPointMap a b c σ Q - Q) = _
    abel
  have he : ψ σ = 1 ↔ T.val = 0 ∨ T.val = firstRoot A B C := by
    change Multiplicative.ofAdd (χ T) = Multiplicative.ofAdd (0 : ZMod 2) ↔ _
    rw [Multiplicative.ofAdd.injective.eq_iff, scalar_zero_iff_first A B C hab' χ hχ hfirst]
  change σ t = BSDQuadraticCharacters.sign (L := L) (ψ σ) * t
  calc
    σ t = xMinusFirstRoot A B C (splitPointMap a b c σ Q) :=
      (xMinusFirstRoot_splitPointMap a b c σ Q).symm
    _ = xMinusFirstRoot A B C (Q + T.val) := congrArg _ hT.symm
    _ = (if T.val = 0 ∨ T.val = firstRoot A B C then 1 else -1) * t :=
      xMinusFirstRoot_add_two_torsion_of_double_first A B C Q T.val hQ T.property hab' hac'
    _ = BSDQuadraticCharacters.sign (L := L) (ψ σ) * t := by
      by_cases h : ψ σ = 1
      · simp only [BSDQuadraticCharacters.sign, if_pos h, if_pos (he.mp h)]
      · have hn := fun h' => h (he.mpr h')
        simp only [BSDQuadraticCharacters.sign, if_neg h, if_neg hn]

theorem characterOfHalf_eq_one_of_double_eq_zero
    (Q : (model (algebraMap F L a) (algebraMap F L b) (algebraMap F L c)).Point)
    (hQ : (2 : ℕ) • Q = 0)
    (hfix : ∀ σ : L ≃ₐ[F] L, splitPointMap a b c σ ((2 : ℕ) • Q) = (2 : ℕ) • Q)
    (χ : TwoTorsion (algebraMap F L a) (algebraMap F L b) (algebraMap F L c) →+ ZMod 2) :
    characterOfHalf a b c Q hfix χ = 1 := by
  apply MonoidHom.ext
  intro σ
  have he := splitPointMap_fixes_two_torsion a b c σ ⟨Q, hQ⟩
  have hδ : displacement a b c Q σ (hfix σ) = 0 := by
    apply Subtype.ext
    change splitPointMap a b c σ Q - Q = 0
    rw [he, sub_self]
  change Multiplicative.ofAdd (χ (displacement a b c Q σ (hfix σ))) = 1
  rw [hδ, map_zero]
  rfl


/-- The exceptional root coordinate is a unit at a prime where the root
differences are units. Every representative of its character has even valuation. -/
theorem even_valuation_of_characterOfHalf_first_root [IsGalois F L]
    (Q : (model (algebraMap F L a) (algebraMap F L b) (algebraMap F L c)).Point)
    (hQ : (2 : ℕ) • Q = firstRoot (algebraMap F L a) (algebraMap F L b) (algebraMap F L c))
    (hfix : ∀ σ : L ≃ₐ[F] L, splitPointMap a b c σ ((2 : ℕ) • Q) = (2 : ℕ) • Q)
    (hab : a ≠ b) (hac : a ≠ c)
    (χ : TwoTorsion (algebraMap F L a) (algebraMap F L b) (algebraMap F L c) →+ ZMod 2)
    (hχ : χ ≠ 0) (hfirst : χ (firstTorsion (algebraMap F L a) (algebraMap F L b) (algebraMap F L c)) = 0)
    (u : Fˣ) (z : Lˣ) (hrep : BSDQuadraticCharacters.Represents (characterOfHalf a b c Q hfix χ) u z)
    (v : Valuation F (WithZero (Multiplicative ℤ)))
    (hba : v (b-a) = 1) (hca : v (c-a) = 1) :
    2 ∣ WithZero.log (v (u : F)) := by
  obtain ⟨r, t, hroot, hr⟩ :=
    character_of_half_first_root_representation a b c Q hQ hfix hab hac χ hχ hfirst
  have hclass := BSDQuadraticCharacters.eq_square_class_of_same_character hrep hr
  apply (BSDQuadraticCharacters.even_log_iff_of_eq_square_class v hclass).mpr
  rw [hroot, rootProduct, map_mul, v.map_sub_swap a b, v.map_sub_swap a c, hba, hca, one_mul]
  simp

end GaloisAction

end BSDSplitCubic




namespace BSDSplitCubic

open WeierstrassCurve Affine BSDQuadraticCharacters
open scoped Classical

universe u v

variable {F : Type u} {L : Type v} [Field F] [Field L] [Algebra F L]
  [IsGalois F L] [NeZero (2 : L)]

omit [NeZero (2 : L)] in
private theorem even_valuation_of_trivial_character
    (u : Fˣ) (z : Lˣ) (hrep : Represents (1 : Character F L) u z)
    (v : Valuation F (WithZero (Multiplicative ℤ))) :
    2 ∣ WithZero.log (v (u : F)) := by
  have h₁ : Represents (1 : Character F L) 1 1 := by
    refine ⟨by simp, ?_⟩
    intro σ
    simp [sign]
  have he := eq_square_class_of_same_character hrep h₁
  apply (even_log_iff_of_eq_square_class v he).mpr
  simp

variable (a b c : F)
  [(model (algebraMap F L a) (algebraMap F L b) (algebraMap F L c)).IsElliptic]

set_option maxHeartbeats 1800000 in
/-- At a good split prime the square class of a rational point's local half
has even valuation in the component selected by the first root. -/
theorem even_valuation_of_split_local_half_first
    (P : ((model a b c)⁄F).Point)
    (Q : (model (algebraMap F L a) (algebraMap F L b) (algebraMap F L c)).Point)
    (hQ : (2 : ℕ) • Q = pointModelCongr (model_baseChange a b c)
      (Point.map (W' := model a b c) (Algebra.ofId F L) P))
    (χ : TwoTorsion (algebraMap F L a) (algebraMap F L b) (algebraMap F L c) →+ ZMod 2)
    (hfirst : χ (firstTorsion (algebraMap F L a) (algebraMap F L b) (algebraMap F L c)) = 0)
    (ψ : Character F L) (u : Fˣ) (z : Lˣ) (hrep : Represents ψ u z)
    (hχ : ∀ σ : L ≃ₐ[F] L,
      ∃ T : TwoTorsion (algebraMap F L a) (algebraMap F L b) (algebraMap F L c),
        T.val = splitPointMap a b c σ Q - Q ∧ ψ σ = Multiplicative.ofAdd (χ T))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (v : Valuation F (WithZero (Multiplicative ℤ)))
    (ha : v a ≤ 1) (hb : v b ≤ 1) (hc : v c ≤ 1)
    (hba : v (b-a) = 1) (hca : v (c-a) = 1) :
    2 ∣ WithZero.log (v (u : F)) := by
  by_cases hzero : χ = 0
  · have hz : ψ = 1 := by
      apply MonoidHom.ext
      intro σ
      obtain ⟨T, _, h⟩ := hχ σ
      rw [h, hzero]
      rfl
    exact even_valuation_of_trivial_character u z (hz ▸ hrep) v
  have hfix (σ : L ≃ₐ[F] L) : splitPointMap a b c σ ((2 : ℕ) • Q) = (2 : ℕ) • Q := by
    obtain ⟨T, hT, _⟩ := hχ σ
    have h : (2 : ℕ) • T.val = 0 := T.property
    rw [hT, nsmul_sub, ← map_nsmul, sub_eq_zero] at h
    exact h
  have hrep' : ∀ (h : ∀ σ : L ≃ₐ[F] L,
      splitPointMap a b c σ ((2 : ℕ) • Q) = (2 : ℕ) • Q),
      Represents (characterOfHalf a b c Q h χ) u z := by
    intro h
    have he : ψ = characterOfHalf a b c Q h χ := by
      apply MonoidHom.ext
      intro σ
      obtain ⟨T, hT, hval⟩ := hχ σ
      have ht : T = displacement a b c Q σ (h σ) := Subtype.ext hT
      rw [hval, ht]
      rfl
    exact he ▸ hrep
  cases P with
  | zero =>
    have hQ₀ : (2 : ℕ) • Q = 0 := hQ.trans (by exact map_zero _)
    have hr := hrep' hfix
    rw [characterOfHalf_eq_one_of_double_eq_zero a b c Q hQ₀ hfix χ] at hr
    exact even_valuation_of_trivial_character u z hr v
  | some x y h =>
    rw [Point.map_some, pointModelCongr_some] at hQ
    by_cases hx : x - a = 0
    · have hx' : x = a := sub_eq_zero.mp hx
      subst x
      let f := algebraMap F L
      have h₁ : ((model a b c)⁄L).Nonsingular (f a) (f y) :=
        ((model a b c).baseChange_nonsingular (Algebra.ofId F L).injective a y).mpr h
      have h₂ : (model (f a) (f b) (f c)).Nonsingular (f a) (f y) :=
        (model_baseChange (L := L) a b c) ▸ h₁
      have heq : (f y) ^ 2 = 0 := by
        have he := (model_equation_iff (f a) (f b) (f c) (f a) (f y)).mp h₂.1
        rwa [sub_self, zero_mul, zero_mul] at he
      have hy : f y = 0 := (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp heq
      have hQ₁ : (2 : ℕ) • Q = firstRoot (f a) (f b) (f c) := by
        refine hQ.trans ?_
        exact Point.some.injEq .. |>.mpr ⟨rfl, hy⟩
      exact even_valuation_of_characterOfHalf_first_root a b c Q hQ₁ hfix hab hac χ hzero hfirst
        u z (hrep' hfix) v hba hca
    · exact even_valuation_of_characterOfHalf a b c (p := x) (q := y) _ Q hQ hx hab hac hbc χ hzero hfirst
        u z (hrep' _) v ha hb hc hba hca

end BSDSplitCubic


namespace BSDSplitCubic

open WeierstrassCurve Affine BSDQuadraticCharacters BSDContinuousCohomology
open scoped Classical

universe u v

variable {F : Type u} {L : Type v} [Field F] [Field L] [Algebra F L]

private theorem model_cycle (a b c : F) : model a b c = model b c a := by
  simp only [model]
  congr 1 <;> ring

private noncomputable def reorderSplitPoint {a b c r s t : F}
    (h : model a b c = model r s t) :
    (model (algebraMap F L a) (algebraMap F L b) (algebraMap F L c)).Point ≃+
    (model (algebraMap F L r) (algebraMap F L s) (algebraMap F L t)).Point :=
  ((pointModelCongr (model_baseChange a b c).symm).trans
    (pointModelCongr (congrArg (fun V : Affine F => V⁄L) h))).trans
    (pointModelCongr (model_baseChange r s t))

private theorem reorderSplitPoint_map {a b c r s t : F} (h : model a b c = model r s t)
    (f : F →ₐ[F] L) (P : ((model a b c)⁄F).Point) :
    reorderSplitPoint h (pointModelCongr (model_baseChange a b c) (Point.map (W' := model a b c) f P)) =
      pointModelCongr (model_baseChange r s t) (Point.map (W' := model r s t) f
        (pointModelCongr (congrArg (fun V : Affine F => V⁄F) h) P)) := by
  simp only [reorderSplitPoint, AddEquiv.trans_apply, pointModelCongr_symm_apply]
  exact congrArg (pointModelCongr (model_baseChange r s t)) (pointModelCongr_baseChange_map h f P)

private theorem reorderSplitPoint_galois {a b c r s t : F} (h : model a b c = model r s t)
    (σ : L ≃ₐ[F] L) (P : (model (algebraMap F L a) (algebraMap F L b) (algebraMap F L c)).Point) :
    reorderSplitPoint h (splitPointMap a b c σ P) = splitPointMap r s t σ (reorderSplitPoint h P) := by
  simp only [reorderSplitPoint, splitPointMap, AddEquiv.trans_apply, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom, pointModelCongr_symm_apply]
  exact congrArg (pointModelCongr (model_baseChange r s t)) (pointModelCongr_baseChange_map h σ.toAlgHom
    (pointModelCongr (model_baseChange a b c).symm P))

private theorem reorderSplitPoint_some {a b c r s t : F} (h : model a b c = model r s t)
    {x y : L} (hxy : (model (algebraMap F L a) (algebraMap F L b) (algebraMap F L c)).Nonsingular x y) :
    ∃ h', reorderSplitPoint h (Point.some x y hxy) = Point.some x y h' := by
  let h₁ := (model_baseChange (L := L) a b c).symm
  let h₂ := congrArg (fun V : Affine F => V⁄L) h
  let h₃ := model_baseChange (L := L) r s t
  refine ⟨h₃ ▸ h₂ ▸ h₁ ▸ hxy, ?_⟩
  simp only [reorderSplitPoint, AddEquiv.trans_apply, pointModelCongr_some]

variable [IsGalois F L] [NeZero (2 : L)]
variable (a b c : F)
  [(model (algebraMap F L a) (algebraMap F L b) (algebraMap F L c)).IsElliptic]

set_option maxHeartbeats 1600000 in
private theorem even_valuation_after_reordering
    (P : ((model a b c)⁄F).Point)
    (Q : (model (algebraMap F L a) (algebraMap F L b) (algebraMap F L c)).Point)
    (hQ : (2 : ℕ) • Q = pointModelCongr (model_baseChange a b c)
      (Point.map (W' := model a b c) (Algebra.ofId F L) P))
    (χ : TwoTorsion (algebraMap F L a) (algebraMap F L b) (algebraMap F L c) →+ ZMod 2)
    (ψ : Character F L) (u : Fˣ) (z : Lˣ) (hrep : Represents ψ u z)
    (hχ : ∀ σ : L ≃ₐ[F] L,
      ∃ T : TwoTorsion (algebraMap F L a) (algebraMap F L b) (algebraMap F L c),
        T.val = splitPointMap a b c σ Q - Q ∧ ψ σ = Multiplicative.ofAdd (χ T))
    (r s t : F) (e : model a b c = model r s t)
    (T : TwoTorsion (algebraMap F L a) (algebraMap F L b) (algebraMap F L c))
    (hT : χ T = 0) (hcoords : ∃ h, T.val = Point.some (algebraMap F L r) 0 h)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (v : Valuation F (WithZero (Multiplicative ℤ)))
    (hr : v r ≤ 1) (hs : v s ≤ 1) (ht : v t ≤ 1)
    (hsr : v (s-r) = 1) (htr : v (t-r) = 1) :
    2 ∣ WithZero.log (v (u : F)) := by
  let p := pointModelCongr (congrArg (fun V : Affine F => V⁄F) e) P
  let g := reorderSplitPoint (L := L) e
  let f := algebraMap F L
  have he : model (f a) (f b) (f c) = model (f r) (f s) (f t) :=
    (model_baseChange a b c).symm.trans
      ((congrArg (fun V : Affine F => V⁄L) e).trans (model_baseChange r s t))
  have : (model (f r) (f s) (f t)).IsElliptic :=
    he ▸ inferInstanceAs ((model (f a) (f b) (f c)).IsElliptic)
  let k := torsionKernelCongr g
  let χ' := χ.comp k.symm.toAddMonoidHom
  have hd : (2 : ℕ) • g Q = pointModelCongr (model_baseChange r s t)
      (Point.map (W' := model r s t) (Algebra.ofId F L) p) := by
    rw [← map_nsmul, hQ]
    exact reorderSplitPoint_map e _ P
  have hf : χ' (firstTorsion (f r) (f s) (f t)) = 0 := by
    have hkey : k T = firstTorsion (f r) (f s) (f t) := by
      apply Subtype.ext
      obtain ⟨h, heq⟩ := hcoords
      change g T.val = firstRoot (f r) (f s) (f t)
      rw [heq]
      obtain ⟨h', hh⟩ := reorderSplitPoint_some e h
      exact hh
    rw [← hkey]
    simpa only [χ', AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      AddEquiv.symm_apply_apply] using hT
  have hχ' (σ : L ≃ₐ[F] L) : ∃ T' : TwoTorsion (f r) (f s) (f t),
      T'.val = splitPointMap r s t σ (g Q) - g Q ∧ ψ σ = Multiplicative.ofAdd (χ' T') := by
    obtain ⟨R, hR, hψ⟩ := hχ σ
    refine ⟨k R, ?_, ?_⟩
    · change g R.val = _
      rw [hR, map_sub, reorderSplitPoint_galois]
    · simpa only [χ', AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        AddEquiv.symm_apply_apply] using hψ
  exact even_valuation_of_split_local_half_first r s t p (g Q) hd χ' hf ψ u z hrep hχ'
    hrs hrt hst v hr hs ht hsr htr

set_option maxHeartbeats 1600000 in
/-- At a good split prime every scalar component of the local character
has even valuation, since some root selects that component. -/
theorem even_valuation_of_split_local_half
    (P : ((model a b c)⁄F).Point)
    (Q : (model (algebraMap F L a) (algebraMap F L b) (algebraMap F L c)).Point)
    (hQ : (2 : ℕ) • Q = pointModelCongr (model_baseChange a b c)
      (Point.map (W' := model a b c) (Algebra.ofId F L) P))
    (χ : TwoTorsion (algebraMap F L a) (algebraMap F L b) (algebraMap F L c) →+ ZMod 2)
    (ψ : Character F L) (u : Fˣ) (z : Lˣ) (hrep : Represents ψ u z)
    (hχ : ∀ σ : L ≃ₐ[F] L,
      ∃ T : TwoTorsion (algebraMap F L a) (algebraMap F L b) (algebraMap F L c),
        T.val = splitPointMap a b c σ Q - Q ∧ ψ σ = Multiplicative.ofAdd (χ T))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (v : Valuation F (WithZero (Multiplicative ℤ)))
    (ha : v a ≤ 1) (hb : v b ≤ 1) (hc : v c ≤ 1)
    (hba : v (b-a) = 1) (hca : v (c-a) = 1) (hcb : v (c-b) = 1) :
    2 ∣ WithZero.log (v (u : F)) := by
  let f := algebraMap F L
  rcases scalar_vanishes_at_root (f a) (f b) (f c) (f.injective.ne hab) χ with h | h | h
  · exact even_valuation_of_split_local_half_first a b c P Q hQ χ h ψ u z hrep hχ
      hab hac hbc v ha hb hc hba hca
  · exact even_valuation_after_reordering a b c P Q hQ χ ψ u z hrep hχ b c a (model_cycle a b c)
      (secondTorsion (f a) (f b) (f c)) h ⟨_, rfl⟩ hbc hab.symm hac.symm
      v hb hc ha hcb ((v.map_sub_swap a b).trans hba)
  · exact even_valuation_after_reordering a b c P Q hQ χ ψ u z hrep hχ c a b
      ((model_cycle a b c).trans (model_cycle b c a)) (thirdTorsion (f a) (f b) (f c))
      h ⟨_, rfl⟩ hac.symm hbc.symm hab v hc ha hb
      ((v.map_sub_swap a c).trans hca) ((v.map_sub_swap b c).trans hcb)

end BSDSplitCubic


namespace BSDContinuousCohomology

open WeierstrassCurve Affine NumberField IsDedekindDomain BSDSplitCubic
open scoped Classical Valued

universe u

variable {K : Type u} [Field K] [NumberField K]

set_option synthInstance.maxHeartbeats 280000 in
set_option maxHeartbeats 2200000 in
/-- The registered 2-Selmer group is finite over a number field. The restricted
quadratic characters can ramify only at a finite set of primes determined by
the split model over the two-torsion field. -/
theorem finite_registered_two_selmer (W : Affine K) [W.IsElliptic] :
    Finite (Quotient (dyadicSelmerSetoid W 1)) := by
  let E := twoTorsionField W
  letI : NumberField E := numberField_twoTorsionField W
  obtain ⟨a, b, c, hab, hac, hbc, hnorm⟩ := torsionField_completeSquare_split W
  let Good (w : HeightOneSpectrum (𝓞 E)) : Prop :=
    let N := w.adicCompletion E
    let f := algebraMap E N
    let v : Valuation N (WithZero (Multiplicative ℤ)) := Valued.v
    v (f a) ≤ 1 ∧ v (f b) ≤ 1 ∧ v (f c) ≤ 1 ∧
      v (f b - f a) = 1 ∧ v (f c - f a) = 1 ∧ v (f c - f b) = 1
  have hgood : ∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite, Good w :=
    eventually_split_roots_integral_and_separated hab hac hbc
  let S : Set (HeightOneSpectrum (𝓞 E)) := {w | ¬ Good w}
  have hS : S.Finite := Filter.eventually_cofinite.mp hgood
  apply finite_selmer_of_even_valuations W
  refine ⟨S, hS, ?_⟩
  intro d χ
  obtain ⟨x, y, hrep⟩ := selmer_character_has_square_class W d χ
  refine ⟨x, y, hrep, ?_⟩
  intro w hw
  have hv : Good w := Classical.not_not.mp hw
  obtain ⟨ha, hb, hc, hba, hca, hcb⟩ := hv
  let p := w.under (𝓞 K)
  letI : w.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  let N := w.adicCompletion E
  let L := AlgebraicClosure N
  let f := algebraMap E N
  let g := algebraMap N L
  let V := model (f a) (f b) (f c)
  letI : CharZero N := charZero_of_injective_algebraMap f.injective
  have h₀ : completeSquareChange (W⁄N) • (W⁄N) = V := split_model_in_tower (N := N) W hnorm
  letI : (W⁄N).IsElliptic := inferInstanceAs ((W.map (algebraMap K N)).IsElliptic)
  letI : V.IsElliptic := h₀ ▸ inferInstanceAs ((completeSquareChange (W⁄N) • (W⁄N)).IsElliptic)
  letI : (V⁄L).IsElliptic := inferInstanceAs ((V.map g).IsElliptic)
  letI : (model (g (f a)) (g (f b)) (g (f c))).IsElliptic :=
    (model_baseChange (L := L) (f a) (f b) (f c)) ▸ inferInstanceAs ((V⁄L).IsElliptic)
  obtain ⟨P, Q, χ', ψ, z, hQ, hrep', hχ'⟩ :=
    square_class_at_split_torsion_completion W hnorm p w d χ x y hrep
  have ht := even_valuation_of_split_local_half (f a) (f b) (f c) P Q hQ χ' ψ
    (Units.map f.toMonoidHom x) z hrep' hχ' (f.injective.ne hab) (f.injective.ne hac)
    (f.injective.ne hbc) (Valued.v : Valuation N (WithZero (Multiplicative ℤ)))
    ha hb hc hba hca hcb
  exact (even_valuation_iff_even_completion w x).mpr ht

end BSDContinuousCohomology


/-- The registered first dyadic Tate–Shafarevich layer is finite. -/
theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R3.H4 := by
  intro E _
  have : Finite (Quotient (BSDContinuousCohomology.dyadicSelmerSetoid E 1)) :=
    BSDContinuousCohomology.finite_registered_two_selmer E
  obtain ⟨i⟩ := BSDContinuousCohomology.sha_layer_embeds_in_selmer E 1
  exact Finite.of_injective i i.injective
