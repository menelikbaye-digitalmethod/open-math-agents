import OMAStatements.S_mo_513626
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

open MeasureTheory OMA.S_mo_513626

namespace OMA.TorusAnnihilators

universe u

abbrev Torus := ULift.{u} (UnitAddCircle × UnitAddCircle)
abbrev FunAlg := C(Torus.{u}, ℂ)

instance periodPos : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

noncomputable abbrev haar : Measure UnitAddCircle := volume

instance haarProbability : IsProbabilityMeasure haar := ⟨UnitAddCircle.measure_univ⟩

def diagonal : C(UnitAddCircle, Torus.{u}) :=
  ⟨fun x => ⟨(x, x)⟩,
    Homeomorph.ulift.symm.continuous.comp (continuous_id.prodMk continuous_id)⟩

noncomputable def oppositeDiagonal : C(UnitAddCircle, Torus.{u}) :=
  ⟨fun x => ⟨(x, x + (↑(1 / 2 : ℝ) : UnitAddCircle))⟩,
    Homeomorph.ulift.symm.continuous.comp
      (continuous_id.prodMk (continuous_id.add continuous_const))⟩

theorem integrableOnLine (line : C(UnitAddCircle, Torus)) (f : FunAlg) :
    Integrable (fun x => f (line x)) haar :=
  (f.continuous.comp line.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

noncomputable def meanLinear (line : C(UnitAddCircle, Torus)) : FunAlg →ₗ[ℂ] ℂ where
  toFun f := ∫ x, f (line x) ∂haar
  map_add' f g := integral_add (integrableOnLine line f) (integrableOnLine line g)
  map_smul' c f := integral_smul c (fun x => f (line x))

theorem meanBound (line : C(UnitAddCircle, Torus)) (f : FunAlg) :
    ‖meanLinear line f‖ ≤ 1 * ‖f‖ := by
  simpa [meanLinear] using
    (norm_integral_le_of_norm_le_const (μ := haar) (C := ‖f‖)
      (ae_of_all haar fun x => f.norm_coe_le_norm (line x)))

noncomputable def mean (line : C(UnitAddCircle, Torus)) : FunAlg →L[ℂ] ℂ :=
  (meanLinear line).mkContinuous 1 (meanBound line)

theorem mean_apply (line : C(UnitAddCircle, Torus)) (f : FunAlg) :
    mean line f = ∫ x, f (line x) ∂haar := rfl

theorem mean_norm (line : C(UnitAddCircle, Torus)) : ‖mean line‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one (meanBound line)

@[simp] theorem mean_one (line : C(UnitAddCircle, Torus)) : mean line 1 = 1 := by
  simp [mean_apply]

theorem conj_mul_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow]
  exact Complex.conj_mul' z

theorem mean_isState (line : C(UnitAddCircle, Torus)) : IsState (mean line) := by
  refine ⟨mean_one line, fun f => ?_⟩
  have hi := integrableOnLine line (star f * f)
  have him := integral_im hi
  have hre := integral_re hi
  simp only [RCLike.im_eq_complex_im] at him
  simp only [RCLike.re_eq_complex_re] at hre
  rw [mean_apply, ← him, ← hre]
  constructor
  · have hz : (fun x => ((star f * f) (line x)).im) = fun _ => (0 : ℝ) := by
      funext x
      change (star (f (line x)) * f (line x)).im = 0
      rw [conj_mul_eq_norm_sq]
      exact Complex.ofReal_im _
    rw [hz, integral_zero]
  · apply integral_nonneg
    intro x
    change 0 ≤ (star (f (line x)) * f (line x)).re
    rw [conj_mul_eq_norm_sq]
    exact sq_nonneg _

noncomputable def character : C(UnitAddCircle, ℂ) :=
  ⟨fun x => (AddCircle.toCircle x : ℂ), continuous_subtype_val.comp AddCircle.continuous_toCircle⟩

theorem norm_character (x : UnitAddCircle) : ‖character x‖ = 1 :=
  Circle.norm_coe (AddCircle.toCircle x)

theorem character_injective : Function.Injective character := by
  intro x y h
  apply AddCircle.injective_toCircle one_ne_zero
  apply Subtype.ext
  exact h

theorem character_add (x y : UnitAddCircle) : character (x + y) = character x * character y := by
  change (AddCircle.toCircle (x + y) : ℂ) = _
  rw [AddCircle.toCircle_add, Circle.coe_mul]
  rfl

theorem character_half : character (↑(1 / 2 : ℝ) : UnitAddCircle) = -1 := by
  change (AddCircle.toCircle (↑(1 / 2 : ℝ) : UnitAddCircle) : ℂ) = -1
  have hangle : 2 * Real.pi / 1 * (1 / 2) = Real.pi := by ring
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, hangle, Complex.exp_pi_mul_I]

theorem character_shift (x : UnitAddCircle) :
    character (x + (↑(1 / 2 : ℝ) : UnitAddCircle)) = -character x := by
  rw [character_add, character_half, mul_neg, mul_one]

theorem character_pow (x : UnitAddCircle) (k : ℕ) : character x ^ k = character (k • x) := by
  change (AddCircle.toCircle x : ℂ) ^ k = (AddCircle.toCircle (k • x) : ℂ)
  rw [AddCircle.toCircle_nsmul, Circle.coe_pow]

noncomputable def coordFst : FunAlg.{u} :=
  character.comp ⟨fun x => x.down.1, continuous_fst.comp Homeomorph.ulift.continuous⟩
noncomputable def coordSnd : FunAlg.{u} :=
  character.comp ⟨fun x => x.down.2, continuous_snd.comp Homeomorph.ulift.continuous⟩

@[simp] theorem coordFst_apply (x : Torus) : coordFst x = character x.down.1 := rfl
@[simp] theorem coordSnd_apply (x : Torus) : coordSnd x = character x.down.2 := rfl

theorem coordUnitary (f : FunAlg) (hf : ∀ x, ‖f x‖ = 1) : f ∈ unitary FunAlg := by
  constructor
  · ext x
    change star (f x) * f x = 1
    rw [conj_mul_eq_norm_sq, hf]
    norm_num
  · ext x
    change f x * star (f x) = 1
    rw [mul_comm, conj_mul_eq_norm_sq, hf]
    norm_num

theorem generated :
    (StarAlgebra.adjoin ℂ ({coordFst, coordSnd} : Set FunAlg)).topologicalClosure = ⊤ := by
  apply ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
  intro x y hxy
  by_cases hfst : x.down.1 = y.down.1
  · refine ⟨⇑coordSnd, ⟨coordSnd, ?_, rfl⟩, ?_⟩
    · exact StarAlgebra.mem_adjoin_of_mem ℂ (s := ({coordFst, coordSnd} : Set FunAlg))
        (x := coordSnd) (by simp)
    · intro h
      exact hxy (Homeomorph.ulift.injective (Prod.ext hfst (character_injective h)))
  · refine ⟨⇑coordFst, ⟨coordFst, ?_, rfl⟩, ?_⟩
    · exact StarAlgebra.mem_adjoin_of_mem ℂ (s := ({coordFst, coordSnd} : Set FunAlg))
        (x := coordFst) (by simp)
    · intro h
      exact hfst (character_injective h)

noncomputable def separator : FunAlg := (1 / 2 : ℂ) • (1 - star coordFst * coordSnd)

theorem separator_norm : ‖separator‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ zero_le_one).2
  intro x
  change ‖(1 / 2 : ℂ) * (1 - star (character x.down.1) * character x.down.2)‖ ≤ 1
  rw [norm_mul]
  calc
    _ ≤ ‖(1 / 2 : ℂ)‖ * (‖(1 : ℂ)‖ + ‖star (character x.down.1) * character x.down.2‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
    _ = 1 := by norm_num [norm_mul, norm_star, norm_character]

@[simp] theorem separator_diagonal (x : UnitAddCircle) : separator (diagonal x) = 0 := by
  change (1 / 2 : ℂ) * (1 - star (character x) * character x) = 0
  rw [conj_mul_eq_norm_sq, norm_character]
  norm_num

@[simp] theorem separator_oppositeDiagonal (x : UnitAddCircle) :
    separator (oppositeDiagonal x) = 1 := by
  change (1 / 2 : ℂ) *
    (1 - star (character x) * character (x + (↑(1 / 2 : ℝ) : UnitAddCircle))) = 1
  rw [character_shift, mul_neg, conj_mul_eq_norm_sq, norm_character]
  norm_num

theorem moment_zero (k : ℕ) (hk : k ≠ 0) :
    (∫ x : UnitAddCircle, character x ^ k ∂haar) = 0 := by
  let shift : UnitAddCircle := ↑(1 / (2 * (k : ℝ)) : ℝ)
  apply integral_eq_zero_of_add_right_eq_neg (g := shift)
  have hhalf : k • shift = (↑(1 / 2 : ℝ) : UnitAddCircle) := by
    dsimp [shift]
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    congr 1
    field_simp
  intro x
  rw [character_pow, nsmul_add, hhalf, character_add, character_half, mul_neg, mul_one,
    character_pow]

theorem mean_agree_on_monomials (m n : ℕ) (monomial : FunAlg.{u})
    (hmonomial : monomial = coordFst.{u} ^ m * coordSnd.{u} ^ n) :
    mean diagonal.{u} monomial = mean oppositeDiagonal.{u} monomial := by
  subst monomial
  by_cases hzero : m + n = 0
  · have hm : m = 0 := by omega
    have hn : n = 0 := by omega
    simp [hm, hn]
  have hleft (x : UnitAddCircle) :
      (coordFst.{u} ^ m * coordSnd.{u} ^ n) (diagonal.{u} x) = character x ^ (m + n) := by
    change character x ^ m * character x ^ n = _
    rw [pow_add]
  have hright (x : UnitAddCircle) :
      (coordFst.{u} ^ m * coordSnd.{u} ^ n) (oppositeDiagonal.{u} x) =
        (-1 : ℂ) ^ n • (character x ^ (m + n)) := by
    change character x ^ m * character (x + (↑(1 / 2 : ℝ) : UnitAddCircle)) ^ n = _
    rw [character_shift, ← neg_one_mul (character x), mul_pow, pow_add, smul_eq_mul]
    ring
  rw [mean_apply, mean_apply]
  calc
    _ = ∫ x, character x ^ (m + n) ∂haar := integral_congr_ae (ae_of_all haar hleft)
    _ = 0 := moment_zero _ hzero
    _ = ∫ x, (-1 : ℂ) ^ n • (character x ^ (m + n)) ∂haar := by
      rw [integral_smul, moment_zero _ hzero, smul_zero]
    _ = _ := (integral_congr_ae (ae_of_all haar hright)).symm

theorem minus_mean_singular :
    Singular ({mean diagonal} : Set (FunAlg.{u} →L[ℂ] ℂ)) (-mean oppositeDiagonal) := by
  intro ψ hψ
  obtain ⟨δ, hδ, hcl⟩ := hψ
  have heq : δ = mean diagonal := by simpa using hδ
  subst δ
  have hclosed : IsClosed {η : FunAlg →L[ℂ] ℂ | η separator = 0} :=
    isClosed_eq (ContinuousLinearMap.apply ℂ ℂ separator).continuous continuous_const
  have hzero : ψ separator = 0 := closure_minimal (fun η hη => by
    obtain ⟨t, ht⟩ := hη
    change η separator = 0
    rw [ht, mean_apply]
    simp) hclosed hcl
  have hneg : mean oppositeDiagonal.{u} separator.{u} = 1 := by simp [mean_apply]
  have hn : ‖-mean oppositeDiagonal‖ ≤ 1 := by simpa using mean_norm oppositeDiagonal
  refine hn.trans ?_
  have hle := (-mean oppositeDiagonal - ψ).unit_le_opNorm separator separator_norm
  rw [sub_apply, neg_apply, hzero, hneg] at hle
  simpa using hle

end OMA.TorusAnnihilators

open OMA.TorusAnnihilators

universe u

theorem OMA.TorusAnnihilators.disproofInUniverse : ¬ (type_of% @OMA.S_mo_513626.main.{u}) := by
  intro h
  have result := h FunAlg.{u} 1 (by simp)
    ⟨coordFst, coordUnitary coordFst (fun x => norm_character x.down.1)⟩
    ⟨coordSnd, coordUnitary coordSnd (fun x => norm_character x.down.2)⟩
    (by simp [mul_comm]) generated {mean diagonal} isClosed_singleton (convex_singleton _)
    (by
      intro ψ hψ
      simpa [Set.mem_singleton_iff.mp hψ] using mean_isState diagonal)
    (mean diagonal) (-mean oppositeDiagonal)
    (by exact ⟨mean diagonal, by simp, subset_closure ⟨1, fun b => by simp⟩⟩)
    minus_mean_singular
    (by
      intro m n
      rw [← sub_eq_add_neg, sub_apply, sub_eq_zero]
      exact mean_agree_on_monomials.{u} m n _ rfl)
  have bad := result.1 0 0
  simp only [pow_zero, mul_one, mean_one, one_ne_zero] at bad

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_513626.main) := disproofInUniverse
