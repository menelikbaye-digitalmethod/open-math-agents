import OMAStatements.S_mo_338495
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.DFinsupp.Small
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Logic.Small.List
import Mathlib.Tactic.NormNum

namespace OMA.S_mo_338495

open Polynomial

noncomputable section

universe u v w

private abbrev P := Polynomial ℚ
private abbrev Mat := Matrix (Fin 2) (Fin 2) P

private lemma entry_mul (a b : Mat) (i j : Fin 2) :
    (a * b) i j = a i 0 * b 0 j + a i 1 * b 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- These two triangular representations have one common diagonal character.
The first representation detects that character on a relation. The second
extracts a polynomial from the relation. -/
private def representationAlgebra : Subalgebra ℚ (Mat × Mat) where
  carrier := { a | a.1 1 0 = 0 ∧ a.2 1 0 = 0 ∧ a.1 0 0 = a.2 1 1 ∧
    ∃ q : ℚ, a.2 0 0 = C q }
  add_mem' := by
    rintro a b ⟨ha₁, ha₂, ha₃, q, hq⟩ ⟨hb₁, hb₂, hb₃, r, hr⟩
    exact ⟨by simp [ha₁, hb₁], by simp [ha₂, hb₂], by simp [ha₃, hb₃],
      q + r, by simp [hq, hr]⟩
  mul_mem' := by
    rintro a b ⟨ha₁, ha₂, ha₃, q, hq⟩ ⟨hb₁, hb₂, hb₃, r, hr⟩
    refine ⟨?_, ?_, ?_, q * r, ?_⟩
    · change (a.1 * b.1) 1 0 = _
      simp [entry_mul, ha₁, hb₁]
    · change (a.2 * b.2) 1 0 = _
      simp [entry_mul, ha₂, hb₂]
    · change (a.1 * b.1) 0 0 = (a.2 * b.2) 1 1
      simp [entry_mul, ha₂, hb₁, ha₃, hb₃]
    · change (a.2 * b.2) 0 0 = _
      simp [entry_mul, hb₂, hq, hr]
  algebraMap_mem' q := by
    change ((algebraMap ℚ Mat q) 1 0 = 0 ∧
      (algebraMap ℚ Mat q) 1 0 = 0 ∧
      (algebraMap ℚ Mat q) 0 0 = (algebraMap ℚ Mat q) 1 1 ∧
      ∃ r : ℚ, (algebraMap ℚ Mat q) 0 0 = C r)
    simp [Matrix.algebraMap_matrix_apply, Polynomial.algebraMap_eq]

private abbrev B := ↥representationAlgebra

local instance : LieRing B := LieRing.ofAssociativeRing

private def diagonal : B :=
  ⟨(!![X, 0; 0, 0], !![0, 0; 0, X]), by
    change 0 = 0 ∧ 0 = 0 ∧ X = X ∧ ∃ q : ℚ, 0 = C q
    exact ⟨rfl, rfl, rfl, 0, by simp⟩⟩

private def upper (f g : P) : B :=
  ⟨(!![0, f; 0, 0], !![0, g; 0, 0]), by
    change 0 = 0 ∧ 0 = 0 ∧ (0 : P) = 0 ∧ ∃ q : ℚ, 0 = C q
    exact ⟨rfl, rfl, rfl, 0, by simp⟩⟩

private lemma bracket_diagonal_upper (f g : P) :
    ⁅diagonal, upper f g⁆ = upper (X * f) (-X * g) := by
  apply Subtype.ext
  apply Prod.ext <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Ring.lie_def, diagonal, upper, mul_comm]

private lemma bracket_upper_upper (f g f' g' : P) :
    ⁅upper f g, upper f' g'⁆ = 0 := by
  apply Subtype.ext
  apply Prod.ext <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Ring.lie_def, upper]

private def shift : LieSubalgebra ℚ B :=
  LieSubalgebra.lieSpan ℚ B ({diagonal, upper 1 1} : Set B)

private def h : ↥shift :=
  ⟨diagonal, by
    change diagonal ∈ LieSubalgebra.lieSpan ℚ B ({diagonal, upper 1 1} : Set B)
    exact LieSubalgebra.subset_lieSpan (by simp)⟩

private def e : ℕ → ↥shift
  | 0 => ⟨upper 1 1, by
    change upper 1 1 ∈ LieSubalgebra.lieSpan ℚ B ({diagonal, upper 1 1} : Set B)
    exact LieSubalgebra.subset_lieSpan (by simp)⟩
  | n + 1 => ⁅h, e n⁆

private lemma e_coe (n : ℕ) : (e n : B) = upper (X ^ n) ((-X) ^ n) := by
  induction n with
  | zero => simp [e]
  | succ n ih =>
    rw [e]
    change ⁅diagonal, (e n : B)⁆ = _
    rw [ih, bracket_diagonal_upper, pow_succ', pow_succ']

private lemma e_commutes (n : ℕ) : ⁅e 0, e n⁆ = 0 := by
  apply Subtype.ext
  change ⁅(e 0 : B), (e n : B)⁆ = 0
  rw [e_coe, e_coe, bracket_upper_upper]

private abbrev F := ULift.{u} ℚ
private abbrev G := ULift.{v} ↥shift

local instance : CharZero F.{u} where
  cast_injective := fun _ _ h => Nat.cast_injective (R := ℚ) (congrArg ULift.down h)

local instance : LieRing G.{v} where
  bracket x y := ⟨⁅x.down, y.down⁆⟩
  add_lie x y z := congrArg ULift.up (add_lie x.down y.down z.down)
  lie_add x y z := congrArg ULift.up (lie_add x.down y.down z.down)
  lie_self x := congrArg ULift.up (lie_self x.down)
  leibniz_lie x y z := congrArg ULift.up (leibniz_lie x.down y.down z.down)

local instance : LieAlgebra F.{u} G.{v} where
  lie_smul t x y := congrArg ULift.up (lie_smul t.down x.down y.down)

local instance : Algebra F.{u} B := ULift.algebra' ℚ B

private def forgetLift : G.{v} →ₗ⁅F.{u}⁆ B where
  toFun x := shift.incl x.down
  map_add' _ _ := shift.incl.map_add _ _
  map_smul' _ _ := shift.incl.map_smul _ _
  map_lie' := fun {x y} => shift.incl.map_lie x.down y.down

private abbrev U (k : Type u) [CommRing k] [LieAlgebra k G.{v}] :=
  UniversalEnvelopingAlgebra k G.{v}

local instance : LieRing (U.{u, v} F.{u}) := LieRing.ofAssociativeRing

private def H : (U.{u, v} F.{u}) := UniversalEnvelopingAlgebra.ι F.{u} (ULift.up h)
private def E (n : ℕ) : (U.{u, v} F.{u}) := UniversalEnvelopingAlgebra.ι F.{u} (ULift.up (e n))

private lemma E_succ (n : ℕ) : E (n + 1) = H.{u, v} * E n - E n * H := by
  exact (UniversalEnvelopingAlgebra.ι F.{u}).map_lie (x := ULift.up h) (y := ULift.up (e n))

private lemma E_commutes (n : ℕ) : E 0 * E n = E.{u, v} n * E 0 := by
  apply sub_eq_zero.mp
  change ⁅E 0, E n⁆ = 0
  have hlie : ⁅(ULift.up (e 0) : G.{v}), ULift.up (e n)⁆ = 0 :=
    congrArg ULift.up (e_commutes n)
  simp only [E, ← LieHom.map_lie, hlie, map_zero]

private def rep : (U.{u, v} F.{u}) →ₐ[F.{u}] B :=
  UniversalEnvelopingAlgebra.lift F.{u} forgetLift

private def forward : (U.{u, v} F.{u}) →+* Mat :=
  (AlgHom.fst ℚ Mat Mat).toRingHom.comp (representationAlgebra.val.toRingHom.comp rep.toRingHom)

private def reverse : (U.{u, v} F.{u}) →+* Mat :=
  (AlgHom.snd ℚ Mat Mat).toRingHom.comp (representationAlgebra.val.toRingHom.comp rep.toRingHom)

private lemma rep_H : rep H.{u, v} = diagonal := by
  calc
    rep H = forgetLift.{u, v} (ULift.up h) :=
      UniversalEnvelopingAlgebra.lift_ι_apply F.{u} forgetLift.{u, v} (ULift.up h)
    _ = diagonal := rfl

private lemma rep_E (n : ℕ) : rep (E.{u, v} n) = upper (X ^ n) ((-X) ^ n) := by
  calc
    rep (E n) = forgetLift.{u, v} (ULift.up (e n)) :=
      UniversalEnvelopingAlgebra.lift_ι_apply F.{u} forgetLift.{u, v} (ULift.up (e n))
    _ = _ := by
      change (e n : B) = _
      exact e_coe n

private lemma forward_H : forward H.{u, v} = !![X, 0; 0, 0] := by
  change ((rep H : Mat × Mat)).1 = _
  rw [rep_H]
  rfl

private lemma reverse_H : reverse H.{u, v} = !![0, 0; 0, X] := by
  change ((rep H : Mat × Mat)).2 = _
  rw [rep_H]
  rfl

private lemma forward_E (n : ℕ) : forward (E.{u, v} n) = !![0, X ^ n; 0, 0] := by
  change ((rep (E n) : Mat × Mat)).1 = _
  rw [rep_E]
  rfl

private lemma reverse_E (n : ℕ) : reverse (E.{u, v} n) = !![0, (-X) ^ n; 0, 0] := by
  change ((rep (E n) : Mat × Mat)).2 = _
  rw [rep_E]
  rfl

private lemma shared_diagonal (a : (U.{u, v} F.{u})) : forward a 0 0 = reverse a 1 1 :=
  (rep a).property.2.2.1

private lemma reverse_const (a : (U.{u, v} F.{u})) : ∃ q : ℚ, reverse a 0 0 = C q :=
  (rep a).property.2.2.2


private def relationMap :
    (U.{u, v} F.{u}) × (U.{u, v} F.{u}) →ₗ[U.{u, v} F.{u}] U.{u, v} F.{u} :=
  (LinearMap.mulRight (U.{u, v} F.{u}) H).coprod (LinearMap.mulRight (U.{u, v} F.{u}) (E 0))

private lemma relationMap_apply (x : (U.{u, v} F.{u}) × (U.{u, v} F.{u})) :
    relationMap x = x.1 * H + x.2 * E 0 := rfl

private lemma diagonal_zero_of_relation (x : (U.{u, v} F.{u}) × (U.{u, v} F.{u}))
    (hx : x ∈ LinearMap.ker relationMap) :
    reverse x.2 1 1 = 0 := by
  have eq := congrArg (fun a : (U.{u, v} F.{u}) => forward a 0 1)
    (show relationMap x = 0 from hx)
  simp [relationMap_apply, entry_mul, forward_H, forward_E] at eq
  rwa [← shared_diagonal]

private def extract (x : (U.{u, v} F.{u}) × (U.{u, v} F.{u})) : P := reverse x.2 0 1

private lemma extract_smul (a : U.{u, v} F.{u})
    (x : (U.{u, v} F.{u}) × (U.{u, v} F.{u})) (hx : x ∈ LinearMap.ker relationMap) :
    ∃ q : ℚ, extract (a • x) = C q * extract x := by
  obtain ⟨q, hq⟩ := reverse_const a
  refine ⟨q, ?_⟩
  change reverse (a * x.2) 0 1 = C q * reverse x.2 0 1
  simp [entry_mul, hq, diagonal_zero_of_relation x hx]

/-- Move the powers of H to the right by commuting H past E. -/
private lemma commute_power (n : ℕ) : ∃ c : (U.{u, v} F.{u}), H.{u, v} ^ n * E 0 = c * H + E n := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨H * c + E n, ?_⟩
    rw [pow_succ', mul_assoc, hc, E_succ, mul_add, add_mul, mul_assoc]
    abel

private lemma reverse_pow_H (n : ℕ) : reverse (H.{u, v} ^ n) 1 1 = X ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, map_mul, entry_mul, ih, reverse_H]
    simp [pow_succ]

/-- The kernel contains relations whose extracted polynomials have arbitrarily high degree. -/
private lemma relation_of_power (n : ℕ) :
    ∃ x ∈ LinearMap.ker relationMap.{u, v}, extract x = X ^ n - (-X) ^ n := by
  obtain ⟨c, hc⟩ := commute_power n
  refine ⟨(-(E 0 * c), E 0 * H ^ n - E n), ?_, ?_⟩
  · rw [LinearMap.mem_ker, relationMap_apply]
    change -(E 0 * c) * H + (E 0 * H ^ n - E n) * E 0 = 0
    calc
      -(E 0 * c) * H + (E 0 * H ^ n - E n) * E 0 =
          -(E 0 * c * H) + (E 0 * (H ^ n * E 0) - E n * E 0) := by
        rw [neg_mul, sub_mul, mul_assoc (E 0) (H ^ n)]
      _ = 0 := by
        rw [hc, mul_add, ← mul_assoc (E 0) c, E_commutes]
        abel
  · change reverse (E 0 * H ^ n - E n) 0 1 = _
    rw [map_sub, Matrix.sub_apply, map_mul, entry_mul, reverse_pow_H, reverse_E, reverse_E]
    simp

private lemma relation_kernel_not_fg : ¬ (LinearMap.ker relationMap.{u, v}).FG := by
  classical
  rintro ⟨s, hs⟩
  let N := ∑ x ∈ s, (extract x).natDegree
  let n := 2 * N + 1
  obtain ⟨x, hx, hpoly⟩ := relation_of_power n
  have hn : ∀ y ∈ Submodule.span (U.{u, v} F.{u}) (s : Set _), (extract y).coeff n = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      apply coeff_eq_zero_of_natDegree_lt
      have hbound : (extract y).natDegree ≤ N :=
        Finset.single_le_sum (f := fun z => (extract z).natDegree) (fun _ _ => Nat.zero_le _) hy
      dsimp [n]
      omega
    | zero => simp [extract]
    | add y z _ _ hy hz =>
      have hadd : extract (y + z) = extract y + extract z := by
        simp [extract]
      rw [hadd, coeff_add, hy, hz, add_zero]
    | smul a y hy₀ hy =>
      obtain ⟨q, hq⟩ := extract_smul a y (hs ▸ hy₀)
      rw [hq, coeff_C_mul, hy, mul_zero]
  have hzero := hn x (hs.symm ▸ hx)
  have hodd : Odd n := ⟨N, rfl⟩
  rw [hpoly, hodd.neg_pow, sub_neg_eq_add, coeff_add, coeff_X_pow_self] at hzero
  norm_num at hzero


private lemma not_leftCoherent : ¬ LeftCoherent (U.{u, v} F.{u}) := by
  intro hc
  let eq := LinearEquiv.finTwoArrow (U.{u, v} F.{u}) (U.{u, v} F.{u})
  have hfg := (hc 2 (relationMap.comp eq.toLinearMap)).map eq.toLinearMap
  rw [LinearMap.ker_comp, Submodule.map_comap_eq_of_surjective eq.surjective] at hfg
  exact relation_kernel_not_fg hfg

section Resolution

variable {A : Type*} [Ring A]

private lemma fp_of_perfect {M : ModuleCat A} (hM : FiniteProjectiveResolution A M) :
    Module.FinitePresentation A M := by
  induction hM with
  | projective M hfinite hproj =>
    exact Module.finitePresentation_of_projective A M
  | step M P f hfinite hproj hsurj _ ih =>
    have := Module.finitePresentation_of_projective A P
    have : Module.Finite A (LinearMap.ker f) := inferInstance
    exact Module.finitePresentation_of_surjective f hsurj (Module.Finite.iff_fg.mp inferInstance)

/-- Finite presentation descends to linear retracts. -/
private lemma fp_of_retraction {S T : Type*} [AddCommGroup S] [Module A S]
    [AddCommGroup T] [Module A T] [Module.FinitePresentation A S]
    (i : T →ₗ[A] S) (r : S →ₗ[A] T) (hri : r.comp i = LinearMap.id) :
    Module.FinitePresentation A T := by
  have hri' (x : T) : r (i x) = x := LinearMap.congr_fun hri x
  refine Module.finitePresentation_of_surjective r (fun x => ⟨i x, hri' x⟩) ?_
  have hrange : LinearMap.ker r = LinearMap.range (LinearMap.id - i.comp r) := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hx
      exact ⟨x, by simp [hx]⟩
    · rintro ⟨y, rfl⟩
      simp [hri']
  rw [hrange]
  exact Submodule.fg_range _

/-- The kernel of a projective presentation is a summand of the direct sum
of any other projective presentation's kernel and the first projective. -/
private lemma fp_ker_of_other_presentation
    {F P M : Type*} [AddCommGroup F] [Module A F] [AddCommGroup P] [Module A P]
    [AddCommGroup M] [Module A M] [Module.Projective A F] [Module.Projective A P]
    [Module.FinitePresentation A F]
    (f : F →ₗ[A] M) (g : P →ₗ[A] M)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    [Module.FinitePresentation A (LinearMap.ker g)] :
    Module.FinitePresentation A (LinearMap.ker f) := by
  obtain ⟨u, hu⟩ := Module.projective_lifting_property g f hg
  obtain ⟨v, hv⟩ := Module.projective_lifting_property f g hf
  have hu' (x : F) : g (u x) = f x := LinearMap.congr_fun hu x
  have hv' (x : P) : f (v x) = g x := LinearMap.congr_fun hv x
  let liftKer : LinearMap.ker f →ₗ[A] LinearMap.ker g :=
    (u.comp (LinearMap.ker f).subtype).codRestrict _ (fun x =>
      LinearMap.mem_ker.mpr ((hu' x).trans (LinearMap.mem_ker.mp x.property)))
  let i : LinearMap.ker f →ₗ[A] LinearMap.ker g × F :=
    liftKer.prod (LinearMap.ker f).subtype
  let t : LinearMap.ker g × F →ₗ[A] F :=
    (v.comp (LinearMap.ker g).subtype).coprod (LinearMap.id - v.comp u)
  let r : LinearMap.ker g × F →ₗ[A] LinearMap.ker f :=
    t.codRestrict _ (fun x => by
      have hzero : g x.1 = 0 := LinearMap.mem_ker.mp x.1.property
      simp [t, LinearMap.mem_ker, hv', hu', hzero])
  apply fp_of_retraction i r
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change v (u x) + ((x : F) - v (u x)) = (x : F)
  abel

private lemma fp_ker_of_perfect
    {F : Type*} [AddCommGroup F] [Module A F] [Module.Projective A F]
    [Module.FinitePresentation A F] {M : ModuleCat A}
    (f : F →ₗ[A] M) (hf : Function.Surjective f) (hM : FiniteProjectiveResolution A M) :
    Module.FinitePresentation A (LinearMap.ker f) := by
  cases hM with
  | projective M hfinite hproj =>
    let g : M →ₗ[A] M := LinearMap.id
    have : Module.FinitePresentation A (LinearMap.ker g) := by
      change Module.FinitePresentation A (LinearMap.ker (LinearMap.id : M →ₗ[A] M))
      rw [LinearMap.ker_id]
      infer_instance
    exact fp_ker_of_other_presentation f g hf Function.surjective_id
  | step M P g hfinite hproj hsurj hker =>
    have : Module.FinitePresentation A (LinearMap.ker g) := fp_of_perfect hker
    exact fp_ker_of_other_presentation f g hf hsurj

end Resolution

private lemma toTensor_surjective :
    Function.Surjective (FreeAlgebra.toTensor :
      FreeAlgebra F.{u} G.{v} →ₐ[F.{u}] TensorAlgebra F.{u} G.{v}) := by
  intro x
  induction x using TensorAlgebra.induction with
  | algebraMap r => exact ⟨algebraMap _ _ r, AlgHom.commutes _ r⟩
  | ι x => exact ⟨FreeAlgebra.ι _ x, FreeAlgebra.toTensor_ι x⟩
  | add a b ha hb =>
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    exact ⟨a' + b', map_add _ _ _⟩
  | mul a b ha hb =>
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    exact ⟨a' * b', map_mul _ _ _⟩

/-- The lifted generators and scalars are small in every universe, as is their enveloping algebra. -/
local instance : Small.{w} (U.{u, v} F.{u}) := by
  have : Small.{w} (FreeMonoid G.{v}) := by
    change Small.{w} (List G.{v})
    infer_instance
  have : Small.{w} (MonoidAlgebra F.{u} (FreeMonoid G.{v})) :=
    small_of_injective MonoidAlgebra.coeff_injective
  have : Small.{w} (FreeAlgebra F.{u} G.{v}) :=
    small_of_injective FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
  have : Small.{w} (TensorAlgebra F.{u} G.{v}) :=
    small_of_surjective toTensor_surjective
  exact small_of_surjective (RingCon.mkₐ_surjective (α := F.{u})
    (UniversalEnvelopingAlgebra.ringCon F.{u} G.{v}))

private abbrev cokernel : ModuleCat.{w} (U.{u, v} F.{u}) :=
  ModuleCat.of _ (Shrink.{w} ((U.{u, v} F.{u}) ⧸ LinearMap.range relationMap))

private def quotientMap : (U.{u, v} F.{u}) →ₗ[U.{u, v} F.{u}] cokernel.{u, v, w} :=
  (Shrink.linearEquiv (U.{u, v} F.{u}) _).symm.toLinearMap.comp (LinearMap.range relationMap).mkQ

private lemma quotientMap_surjective : Function.Surjective quotientMap.{u, v, w} :=
  (Shrink.linearEquiv (U.{u, v} F.{u}) _).symm.surjective.comp (LinearMap.range relationMap).mkQ_surjective

private lemma quotientMap_ker : LinearMap.ker quotientMap.{u, v, w} =
    LinearMap.range relationMap := by
  simp [quotientMap]

private lemma cokernel_fp : Module.FinitePresentation (U.{u, v} F.{u}) cokernel.{u, v, w} := by
  apply Module.finitePresentation_of_surjective quotientMap quotientMap_surjective
  rw [quotientMap_ker]
  exact Submodule.fg_range relationMap

private lemma cokernel_not_perfect : ¬ Perfect (U.{u, v} F.{u}) cokernel.{u, v, w} := by
  intro h
  let e : ULift.{max u v} cokernel.{u, v, w} ≃ₗ[U.{u, v} F.{u}] cokernel.{u, v, w} :=
    ULift.moduleEquiv
  let f := e.symm.toLinearMap.comp quotientMap
  have hf : Function.Surjective f := e.symm.surjective.comp quotientMap_surjective
  have hfp := fp_ker_of_perfect (M := ModuleCat.of _ (ULift.{max u v} cokernel.{u, v, w})) f hf h
  have hker : LinearMap.ker f = LinearMap.range relationMap := by
    simpa only [f, LinearEquiv.ker_comp] using quotientMap_ker.{u, v, w}
  rw [hker] at hfp
  have hfg := Module.FinitePresentation.fg_ker relationMap.rangeRestrict
    relationMap.surjective_rangeRestrict
  rw [LinearMap.ker_rangeRestrict] at hfg
  exact relation_kernel_not_fg hfg

/-- The shift Lie algebra refutes each universal assertion. -/
theorem bothNegative : ¬ CoherenceQuestion.{u, v} ∧ ¬ PerfectionQuestion.{u, v, w} := by
  constructor
  · intro hclaim
    exact not_leftCoherent (hclaim F.{u} G.{v})
  · intro hclaim
    exact cokernel_not_perfect (hclaim F.{u} G.{v} cokernel.{u, v, w} cokernel_fp)

end

end OMA.S_mo_338495

open OMA.S_mo_338495 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_338495.main) := by
  intro hclaims
  exact bothNegative.2 hclaims.2
