import OMAStatements.S_mo_415961

/-! Disproof of the spectral factorization assertion on the real line. The statement was formalized by chalu72. -/

section
open MeasureTheory Set Function Filter Complex ComplexConjugate
open scoped FourierTransform Convolution NNReal ENNReal
noncomputable section
namespace FelixLac

def box : ℝ → ℂ := (Ioc (0:ℝ) 1).indicator (fun _ => 1)

lemma box_int : Integrable box := by
  exact (integrableOn_const (measure_Ioc_lt_top : volume (Ioc (0:ℝ) 1) < ⊤).ne).integrable_indicator measurableSet_Ioc

def flipBox (x : ℝ) : ℂ := conj (box (-x))

lemma flipBox_int : Integrable flipBox := by
  exact Complex.conjCLE.toContinuousLinearMap.integrable_comp box_int.comp_neg

def window : ℝ → ℂ := box ⋆[ContinuousLinearMap.mul ℂ ℂ] flipBox

lemma window_int : Integrable window := box_int.integrable_convolution _ flipBox_int

lemma fourier_flip (ξ : ℝ) : 𝓕 flipBox ξ = conj (𝓕 box ξ) := by
  simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul, flipBox]
  rw [← integral_conj, ← integral_neg_eq_self (f := fun x : ℝ =>
    Complex.exp ((-2 * Real.pi * x * ξ : ℝ) * I) * conj (box (-x)))]
  congr 1 with x
  simp only [neg_neg, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
  congr 2
  push_cast
  ring

lemma window_hat (ξ : ℝ) :
    𝓕 window ξ = ((‖𝓕 box ξ‖^2 : ℝ) : ℂ) := by
  rw [window, Real.fourier_mul_convolution_eq box_int flipBox_int, fourier_flip,
    Complex.mul_conj, Complex.sq_norm]

lemma box_hat_int (k : ℤ) : 𝓕 box (k:ℝ) = if k=0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T:=1) 0) k
  rw [fourierCoeff_eq_intervalIntegral _ _ 0] at h
  simp only [div_one, one_smul, zero_add, fourier_zero, smul_eq_mul, mul_one] at h
  rw [Real.fourier_real_eq_integral_exp_smul]
  change (∫ x : ℝ, Complex.exp (((-2*Real.pi*x*(k:ℝ)):ℝ) * I) * box x) = _
  rw [show (fun x : ℝ => Complex.exp (((-2*Real.pi*x*(k:ℝ)):ℝ) * I) * box x) =
      (Ioc (0:ℝ) 1).indicator (fun x : ℝ => fourier (-k) (x:UnitAddCircle)) by
    funext x
    by_cases hx : x ∈ Ioc (0:ℝ) 1
    · simp only [box, indicator_of_mem hx, mul_one, fourier_coe_apply]
      congr 1
      push_cast
      ring
    · simp [box,hx]]
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  rw [h]
  by_cases hk : k=0 <;> simp [hk]

lemma modulate_hat (g : ℝ → ℂ) (n : ℤ) (ξ : ℝ) :
    𝓕 (fun x : ℝ => fourier n (x:UnitAddCircle) * g x) ξ = 𝓕 g (ξ-n) := by
  simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul, fourier_coe_apply]
  congr 1 with x
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

lemma box_norm (x : ℝ) : ‖box x‖ ≤ 1 := by
  by_cases hx : x ∈ Ioc (0:ℝ) 1 <;> simp [box,hx]

lemma window_norm (x : ℝ) : ‖window x‖ ≤ 1 := by
  change ‖∫ t, box t * flipBox (x-t)‖ ≤ 1
  calc
    _ ≤ ∫ t : ℝ, ‖box t‖ := norm_integral_le_of_norm_le box_int.norm <|
      Eventually.of_forall fun t => by
        rw [norm_mul, flipBox, RCLike.norm_conj]
        exact mul_le_of_le_one_right (norm_nonneg _) (box_norm _)
    _ = 1 := by
      simp [box, norm_indicator_eq_indicator_norm, integral_indicator measurableSet_Ioc]

lemma window_zero {x : ℝ} (hx : x ∉ Ioc (-1:ℝ) 1) : window x = 0 := by
  change (∫ t : ℝ, box t * flipBox (x-t)) = 0
  apply integral_eq_zero_of_ae
  filter_upwards [] with t
  by_cases ht : t ∈ Ioc (0:ℝ) 1
  · have hn : -(x-t) ∉ Ioc (0:ℝ) 1 := by
      intro h
      apply hx
      constructor <;> linarith [ht.1, ht.2, h.1, h.2]
    rw [flipBox,box,indicator_of_notMem hn]
    simp
  · simp [box,ht]

end FelixLac
end

section
open MeasureTheory Set Function Filter Complex AddCircle
open scoped FourierTransform ENNReal
noncomputable section
namespace FelixLac

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
abbrev Tor := UnitAddCircle
abbrev Htwo := Lp ℂ 2 (@haarAddCircle 1 _)
abbrev Lreal := Lp ℂ 1 (volume : Measure ℝ)

lemma qmeasure : (volume : Measure Tor) = haarAddCircle := by
  rw [volume_eq_smul_haarAddCircle]
  simp

def slice (a : ℝ) (h : Tor → ℂ) (x : ℝ) : ℂ :=
  (Ioc a (a+1)).indicator (fun t : ℝ => window t * h (t:Tor)) x

lemma slice_int (a : ℝ) (h : Htwo) : Integrable (slice a h) := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Ioc
  have h1 : Integrable (h : Tor → ℂ) volume := by
    rw [qmeasure]
    exact (Lp.memLp h).integrable (by norm_num)
  exact ((UnitAddCircle.measurePreserving_mk a).integrable_comp_of_integrable h1).bdd_mul
    window_int.aestronglyMeasurable.restrict (ae_of_all _ window_norm)

lemma slice_congr (a : ℝ) {h u : Tor → ℂ} (he : h =ᵐ[haarAddCircle] u) :
    slice a h =ᵐ[volume] slice a u := by
  apply (ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ioc).mp
  rw [← qmeasure] at he
  filter_upwards [(UnitAddCircle.measurePreserving_mk a).quasiMeasurePreserving.ae he] with x hx
  exact congrArg (window x * ·) hx

lemma slice_add (a : ℝ) (f g : Tor → ℂ) : slice a (f+g) = slice a f + slice a g := by
  funext x
  by_cases h : x ∈ Ioc a (a+1) <;> simp [slice,h,mul_add]

lemma slice_smul (a : ℝ) (c : ℂ) (f : Tor → ℂ) : slice a (c • f) = c • slice a f := by
  funext x
  by_cases h : x ∈ Ioc a (a+1) <;> simp [slice,h,mul_left_comm]

def sliceLin (a : ℝ) : Htwo →ₗ[ℂ] Lreal where
  toFun h := (slice_int a h).toL1 _
  map_add' f g := by
    apply Lp.ext
    exact ((slice_int a (f + g)).coeFn_toL1.trans <| (slice_congr a (Lp.coeFn_add f g)).trans <|
      (EventuallyEq.rfl (f := slice a ((f:Tor→ℂ)+(g:Tor→ℂ)))).trans <|
      (EventuallyEq.of_eq (slice_add a f g)).trans <|
      ((slice_int a f).coeFn_toL1.add (slice_int a g).coeFn_toL1).symm).trans (Lp.coeFn_add _ _).symm
  map_smul' c f := by
    apply Lp.ext
    exact ((slice_int a (c • f)).coeFn_toL1.trans <| (slice_congr a (Lp.coeFn_smul c f)).trans <|
      (EventuallyEq.of_eq (slice_smul a c f)).trans <|
      ((slice_int a f).coeFn_toL1.const_smul c).symm).trans (Lp.coeFn_smul c _).symm

lemma norm_sliceLin (a : ℝ) (h : Htwo) : ‖sliceLin a h‖ ≤ 1 * ‖h‖ := by
  rw [one_mul]
  change ‖(slice_int a h).toL1 _‖ ≤ _
  rw [Integrable.norm_toL1_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm (slice_int a h).aestronglyMeasurable]
  have h1 : Integrable (h:Tor→ℂ) (volume : Measure Tor) := by
    rw [qmeasure]
    exact (Lp.memLp h).integrable (by norm_num)
  have h2 := (UnitAddCircle.measurePreserving_mk a).integrable_comp_of_integrable h1
  calc
    _ ≤ ∫ x : ℝ, (Ioc a (a+1)).indicator (fun t : ℝ => ‖h (t:Tor)‖) x := by
      apply integral_mono (slice_int a h).norm (IntegrableOn.integrable_indicator h2.norm measurableSet_Ioc)
      intro x
      by_cases hx : x ∈ Ioc a (a+1)
      · simp only [slice,indicator_of_mem hx,norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (window_norm x)
      · simp [slice,hx]
    _ = ∫ v : Tor, ‖h v‖ ∂haarAddCircle := by
      rw [integral_indicator measurableSet_Ioc, UnitAddCircle.integral_preimage a (fun v => ‖h v‖),
        qmeasure]
    _ ≤ ‖h‖ := by
      rw [Lp.norm_def, integral_norm_eq_lintegral_enorm (Lp.memLp h).aestronglyMeasurable,
        ← eLpNorm_one_eq_lintegral_enorm]
      exact ENNReal.toReal_mono (Lp.memLp h).2.ne <|
        eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (Lp.memLp h).1

def sliceCLM (a : ℝ) : Htwo →L[ℂ] Lreal :=
  (sliceLin a).mkContinuous 1 (norm_sliceLin a)

def extend : Htwo →L[ℂ] Lreal := sliceCLM (-1) + sliceCLM 0

end FelixLac
end

section
open MeasureTheory Set Function Filter Complex AddCircle
open scoped FourierTransform ENNReal
noncomputable section
namespace FelixLac

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def mode (j : ℕ) : Htwo := fourierLp 2 ((3:ℤ)^j)
def coef (j : ℕ) : ℝ := 1 / (j:ℝ)

lemma freq_inj : Function.Injective (fun j:ℕ => (3:ℤ)^j) :=
  (pow_right_strictMono₀ (by norm_num : 1 < (3:ℤ))).injective

lemma mode_sum : Summable (fun j : ℕ => (coef j : ℂ) • mode j) := by
  have ho : Orthonormal ℂ mode :=
    (orthonormal_fourier (T:=1)).comp _ freq_inj
  apply (ho.orthogonalFamily.summable_iff_norm_sq_summable
    (fun j : ℕ => (coef j : ℂ))).2
  simp [coef,one_div]

lemma extend_fourier (n : ℤ) :
    (extend (fourierLp 2 n) : ℝ → ℂ) =ᵐ[volume]
      (fun x : ℝ => fourier n (x:Tor) * window x) := by
  let v : Htwo := fourierLp 2 n
  have hs (a : ℝ) : (sliceCLM a v : ℝ→ℂ) =ᵐ[volume] slice a (fourier n) :=
    (slice_int a v).coeFn_toL1.trans (slice_congr a (coeFn_fourierLp 2 n))
  refine (Lp.coeFn_add (sliceCLM (-1) v) (sliceCLM 0 v)).trans ?_
  filter_upwards [hs (-1), hs 0] with x h₁ h₂
  simp only [Pi.add_apply,h₁,h₂,slice]
  by_cases hl : x ∈ Ioc (-1:ℝ) (-1+1)
  · have hr : x ∉ Ioc (0:ℝ) (0+1) := fun hx => by linarith [hl.2,hx.1]
    rw [indicator_of_mem hl, indicator_of_notMem hr,add_zero,mul_comm]
  · by_cases hr : x ∈ Ioc (0:ℝ) (0+1)
    · rw [indicator_of_notMem hl,indicator_of_mem hr,zero_add,mul_comm]
    · have hx : x ∉ Ioc (-1:ℝ) 1 := by
        intro hx
        rcases le_or_gt x 0 with hh|hh
        · exact hl ⟨hx.1,by linarith⟩
        · exact hr ⟨hh,by linarith [hx.2]⟩
      rw [indicator_of_notMem hl,indicator_of_notMem hr,window_zero hx,add_zero,mul_zero]

def fWitness : Lreal := extend (∑' j : ℕ, (coef j : ℂ) • mode j)

def spectralEval (ξ : ℝ) : Htwo →L[ℂ] ℂ :=
  (BoundedContinuousFunction.evalCLM ℂ ξ).comp ((Real.Lp.fourierTransformCLM ℝ ℂ).comp extend)

lemma eval_mode (ξ : ℝ) (j : ℕ) :
    spectralEval ξ (mode j) = (‖𝓕 box (ξ - ((3:ℤ)^j:ℤ))‖^2 : ℝ) := by
  change 𝓕 (extend (fourierLp 2 ((3:ℤ)^j)) : ℝ→ℂ) ξ = _
  rw [Real.fourier_congr_ae (extend_fourier _) ξ, modulate_hat, window_hat]

def spectralTerm (ξ : ℝ) (j : ℕ) : ℝ :=
  coef j * ‖𝓕 box (ξ - ((3:ℤ)^j : ℤ))‖^2

lemma witness_hasSum (ξ : ℝ) :
    HasSum (fun j:ℕ => (spectralTerm ξ j : ℂ)) (𝓕 (fWitness : ℝ→ℂ) ξ) := by
  have h := (spectralEval ξ).hasSum mode_sum.hasSum
  convert! h using 1
  funext j
  rw [map_smul,eval_mode,smul_eq_mul]
  simp [spectralTerm]

lemma term_int (k : ℤ) (j : ℕ) :
    spectralTerm k j = if k = (3:ℤ)^j then coef j else 0 := by
  rw [spectralTerm, ← Int.cast_sub, box_hat_int]
  by_cases he : k = (3:ℤ)^j <;> simp [sub_eq_zero,he]

theorem exists_witness : ∃ f : ℝ → ℂ, Integrable f ∧
    (∀ ξ : ℝ, 0 ≤ (𝓕 f ξ).re ∧ (𝓕 f ξ).im = 0) ∧
    (∀ k : ℤ, k ∉ Set.range (fun j : ℕ => (3:ℤ)^j) → 𝓕 f (k:ℝ) = 0) ∧
    ∀ j : ℕ, 𝓕 f ((3:ℝ)^j) = ((1 / (j:ℝ) : ℝ) : ℂ) := by
  refine ⟨fWitness, L1.integrable_coeFn _, ?_, ?_, ?_⟩
  · intro ξ
    have hr := Complex.reCLM.hasSum (witness_hasSum ξ)
    have hi := Complex.imCLM.hasSum (witness_hasSum ξ)
    constructor
    · change 0 ≤ reCLM _
      rw [← hr.tsum_eq]
      apply tsum_nonneg
      intro j
      change 0 ≤ spectralTerm ξ j
      exact mul_nonneg (by positivity : 0 ≤ 1 / (j:ℝ)) (sq_nonneg _)
    · symm
      simpa using hi.tsum_eq
  · intro k hk
    rw [← (witness_hasSum k).tsum_eq]
    have ht (j : ℕ) : spectralTerm k j = 0 := by
      rw [term_int,if_neg (fun he => hk ⟨j,he.symm⟩)]
    simp [ht]
  · intro j
    rw [show (3:ℝ)^j = ((3:ℤ)^j:ℤ) by norm_cast, ← (witness_hasSum _).tsum_eq,
      tsum_eq_single j]
    · rw [term_int ((3:ℤ)^j) j, if_pos rfl]
      rfl
    · intro b hb
      rw [term_int,if_neg (fun he => hb (freq_inj he).symm),Complex.ofReal_zero]

end FelixLac
end

section
namespace FelixLacunary
open MeasureTheory AddCircle ComplexConjugate Finset
open scoped FourierTransform Real
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
private abbrev FCircle := AddCircle (1:ℝ)
private noncomputable abbrev fm : Measure FCircle := AddCircle.haarAddCircle

noncomputable def fejerGrid (m : ℕ) (g : ℝ → ℂ) (x : FCircle) : ℂ :=
  ∑ i : Fin m,∑ j : Fin m, (𝓕 g ((i.val:ℝ)-j.val))*fourier ((i.val:ℤ)-j.val) x

private noncomputable def mode (r : ℤ) (x : FCircle) (t : ℝ) :=
  fourier r x * fourier (-r) (t : FCircle)

private theorem mode_sub (i j : ℤ) (x : FCircle) (t : ℝ) :
    mode (i-j) x t = mode i x t*conj (mode j x t) := by
  simp only [mode,sub_eq_add_neg,neg_add_rev,neg_neg,fourier_add,fourier_neg,map_mul,
    RingHomCompTriple.comp_apply,RingHom.id_apply]
  ring

private noncomputable def K (m : ℕ) (x : FCircle) (t : ℝ) : ℝ :=
  ‖∑i : Fin m,mode (i.val:ℤ) x t‖^2

private theorem K_expand (m : ℕ) (x : FCircle) (t : ℝ) :
    (K m x t : ℂ) = ∑i : Fin m,∑j : Fin m,mode ((i.val:ℤ)-j.val) x t := by
  simp_rw [mode_sub]
  rw [K,Complex.sq_norm,←Complex.mul_conj,map_sum,Finset.sum_mul]
  simp only [Finset.mul_sum]

private theorem integer_mode (r : ℤ) (g : ℝ → ℂ) : 𝓕 g (r:ℝ) =
    ∫ t : ℝ, fourier (-r) (t : FCircle) * g t := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with t
  rw [fourier_coe_apply, smul_eq_mul]
  congr 2
  push_cast
  ring

private theorem term_int (g : ℝ → ℂ) (hg : Integrable g) (r : ℤ) (x : FCircle) :
    Integrable (fun t : ℝ => mode r x t * g t) := by
  have h1 : Continuous (fun t : ℝ => mode r x t) := continuous_const.mul
    ((fourier (-r)).continuous.comp (by fun_prop))
  apply hg.bdd_mul h1.aestronglyMeasurable (c:=1)
  filter_upwards with t
  simp only [mode,norm_mul,fourier_apply,Circle.norm_coe,one_mul,le_refl]

private theorem grid_eq (m : ℕ) (g : ℝ → ℂ) (hg : Integrable g) (x : FCircle) :
    fejerGrid m g x = ∫ t : ℝ, (K m x t:ℂ) * g t := by
  unfold fejerGrid
  simp_rw [K_expand,Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => term_int g hg _ x)]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => term_int g hg _ x)]
  apply sum_congr rfl
  intro j _
  have hc : (i.val:ℝ)-j.val=(((i.val:ℤ)-j.val:ℤ):ℝ) := by push_cast;rfl
  rw [hc,integer_mode,mul_comm]
  simp only [mode,mul_assoc,integral_const_mul]

private lemma K_int {g : ℝ → ℂ} (hg : Integrable g) (m : ℕ) (x : FCircle) :
    Integrable (fun t : ℝ => (K m x t:ℂ)*g t) := by
  simp_rw [K_expand,Finset.sum_mul]
  exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => term_int g hg _ x))

private theorem fejer_majorant (m : ℕ) (g : ℝ → ℂ) (hg : Integrable g) (x : FCircle) :
    ‖fejerGrid m g x‖ ≤ (fejerGrid m (fun t => (‖g t‖:ℂ)) x).re := by
  have hi : Integrable (fun t => (‖g t‖:ℂ)) := hg.norm.ofReal
  rw [grid_eq m g hg,grid_eq m _ hi]
  simp_rw [←Complex.ofReal_mul]
  rw [integral_complex_ofReal,Complex.ofReal_re]
  apply (norm_integral_le_integral_norm _).trans
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with t
  have hn : 0≤K m x t := sq_nonneg _
  simp [abs_of_nonneg hn]

private theorem fourier_mean (r : ℤ) : (∫ x : FCircle,fourier r x ∂fm) = if r=0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T:=1) r) 0
  simpa [fourierCoeff,Pi.single_apply,eq_comm] using h

private theorem grid_cont (m : ℕ) (g : ℝ → ℂ) : Continuous (fejerGrid m g) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul (fourier ((i.val:ℤ)-j.val)).continuous

private theorem grid_mean (m : ℕ) (g : ℝ → ℂ) :
    (∫ x : FCircle,fejerGrid m g x ∂fm) = (m:ℂ)*𝓕 g 0 := by
  unfold fejerGrid
  have hint (i j : Fin m) : Integrable (fun x : FCircle => 𝓕 g ((i.val:ℝ)-j.val)*fourier ((i.val:ℤ)-j.val) x) fm :=
    (continuous_const.mul (fourier _).continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hint _ j),integral_const_mul,fourier_mean]
  have he (i j : Fin m) : ((i.val:ℤ)-j.val=0) ↔ i=j := by simp [sub_eq_zero,Fin.ext_iff]
  simp [he,mul_ite]

/-- The positive Fejér kernel transfers the L¹ bound on ℝ directly to its
integer frequency samples on the torus. The proof only interchanges finite sums. -/
theorem fejer_grid_bound (m : ℕ) (hm : 0 < m) (g : ℝ → ℂ) (hg : Integrable g) :
    (∫ x : FCircle, ‖fejerGrid m g x/(m:ℂ)‖ ∂fm) ≤ ∫ t,‖g t‖ := by
  have hi (f : ℝ→ℂ) : Integrable (fejerGrid m f) fm :=
    (grid_cont m f).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := integral_mono (hi g).norm (hi (fun t => (‖g t‖:ℂ))).re (fejer_majorant m g hg)
  rw [integral_re,grid_mean] at h
  · have hφ : 𝓕 (fun t => (‖g t‖:ℂ)) (0:ℝ) = (Complex.ofReal (∫t,‖g t‖)) := by
      rw [Real.fourier_real_eq_integral_exp_smul];simp [integral_complex_ofReal]
    rw [hφ] at h
    change _ ≤ ((m:ℂ)*(Complex.ofReal (∫t,‖g t‖))).re at h
    simp only [Complex.mul_re,Complex.natCast_re,Complex.ofReal_re,Complex.natCast_im,zero_mul,sub_zero] at h
    simp_rw [norm_div,Complex.norm_natCast,integral_div]
    apply (div_le_iff₀ (by exact_mod_cast hm : 0 < (m:ℝ))).mpr
    linarith
  · exact hi _

end FelixLacunary
end

section
namespace FelixLacunary
open MeasureTheory AddCircle ComplexConjugate

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
abbrev Torus := AddCircle (1:ℝ)
private noncomputable abbrev μ : Measure Torus := AddCircle.haarAddCircle

private theorem freq_ordered {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d)
    (h : (3:ℤ)^a + 3^b = 3^c + 3^d) : a = c ∧ b = d := by
  have hm : StrictMono (fun n : ℕ => (3:ℤ)^n) := pow_right_strictMono₀ (by norm_num)
  have not_lt (i j k : ℕ) (hij : i ≤ j) (hjk : j < k) : (3:ℤ)^i + 3^j < 3^k := by
    have h1 := hm.monotone hij
    have h2 := hm.monotone (show j+1 ≤ k from hjk)
    simp only [pow_succ] at h2
    linarith [show (0:ℤ) < 3^j by positivity]
  have e : b = d := by
    rcases lt_trichotomy b d with hlt|he|hgt
    · linarith [not_lt a b d hab hlt, show (0:ℤ) < 3^c by positivity]
    · exact he
    · linarith [not_lt c d b hcd hgt, show (0:ℤ) < 3^a by positivity]
  subst d
  exact ⟨hm.injective (add_right_cancel h),rfl⟩

private theorem freq_pair {a b c d : ℕ} (h : (3:ℤ)^a + 3^b = 3^c + 3^d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  rcases le_total a b with ab|ba <;> rcases le_total c d with cd|dc
  · exact Or.inl (freq_ordered ab cd h)
  · exact Or.inr (freq_ordered ab dc (by simpa only [add_comm ((3:ℤ)^d)] using h))
  · exact Or.inr (freq_ordered ba cd (by simpa only [add_comm ((3:ℤ)^b)] using h)).symm
  · exact Or.inl (freq_ordered ba dc (by simpa only [add_comm ((3:ℤ)^b),add_comm ((3:ℤ)^d)] using h)).symm

noncomputable def trigPoly {ι : Type*} (s : Finset ι) (c : ι → ℂ) (v : ι → ℤ) (x : Torus) : ℂ :=
  ∑ i ∈ s, c i * fourier (v i) x

private lemma trig_cont {ι : Type*} (s : Finset ι) (c : ι → ℂ) (v : ι → ℤ) :
    Continuous (trigPoly s c v) := continuous_finsetSum _ fun i _ =>
  continuous_const.mul (fourier (v i)).continuous

private lemma ortho (i j : ℤ) :
    (∫ x : Torus, fourier i x * conj (fourier j x) ∂μ) = if i=j then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T:=1) i) j
  simpa only [fourierCoeff, smul_eq_mul, fourier_neg, mul_comm (conj _), Pi.single_apply,
    eq_comm] using h

private lemma inner_term (a b : ℂ) (i j : ℤ) :
    (∫ x : Torus, (a * fourier i x) * conj (b * fourier j x) ∂μ) =
      if i=j then a*conj b else 0 := by
  simp only [map_mul]
  simp_rw [show ∀ x : Torus, a*fourier i x*(conj b*conj (fourier j x)) =
      (a*conj b)*(fourier i x*conj (fourier j x)) by intro; ring]
  rw [integral_const_mul, ortho]
  split <;> simp

private lemma gram_complex {ι : Type*} (s : Finset ι) (c : ι → ℂ) (v : ι → ℤ) :
    (((∫ x : Torus, ‖trigPoly s c v x‖^2 ∂μ) : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, if v i=v j then (c i*conj (c j)) else 0 := by
  classical
  have h (z : ℂ) : (‖z‖^2 : ℂ) = z*conj z := by rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.mul_conj]
  rw [← integral_complex_ofReal]
  simp_rw [Complex.ofReal_pow, h, trigPoly, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl (fun j _ => inner_term _ _ _ _)
    · intro j _
      exact ((continuous_const.mul (fourier (v i)).continuous).mul
        (Complex.continuous_conj.comp (continuous_const.mul (fourier (v j)).continuous))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
  · intro i _
    apply integrable_finsetSum
    intro j _
    exact ((continuous_const.mul (fourier (v i)).continuous).mul
      (Complex.continuous_conj.comp (continuous_const.mul (fourier (v j)).continuous))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

private lemma gram {ι : Type*} (s : Finset ι) (c : ι → ℂ) (v : ι → ℤ) :
    (∫ x : Torus, ‖trigPoly s c v x‖^2 ∂μ) =
      ∑ i ∈ s, ∑ j ∈ s, if v i=v j then (c i*conj (c j)).re else 0 := by
  have h := congrArg Complex.re (gram_complex s c v)
  simpa only [Complex.ofReal_re,Complex.re_sum,apply_ite,Complex.zero_re] using h

private lemma diag (z : ℂ) : (z*conj z).re = ‖z‖^2 := by
  rw [Complex.mul_conj, Complex.ofReal_re,Complex.sq_norm]

theorem lac_second (s : Finset ℕ) (c : ℕ → ℂ) :
    (∫ x : Torus, ‖trigPoly s c (fun j => (3:ℤ)^j) x‖^2 ∂μ) = ∑ i ∈ s, ‖c i‖^2 := by
  rw [gram]
  have hm : Function.Injective (fun j : ℕ => (3:ℤ)^j) := (pow_right_strictMono₀ (by norm_num : (1:ℤ)<3)).injective
  apply Finset.sum_congr rfl
  intro i hi
  simp only [hm.eq_iff]
  rw [Finset.sum_eq_single_of_mem i hi (fun j _ hji => if_neg hji.symm)]
  simp only [ite_true,diag]

private lemma square_poly (s : Finset ℕ) (c : ℕ → ℂ) (x : Torus) :
    (trigPoly s c (fun j => (3:ℤ)^j) x)^2 =
    trigPoly (s ×ˢ s) (fun u => c u.1*c u.2)
      (fun u => (3:ℤ)^u.1 + 3^u.2) x := by
  simp only [trigPoly, pow_two, Finset.sum_mul, Finset.mul_sum, Finset.sum_product, fourier_add]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem lac_fourth (s : Finset ℕ) (c : ℕ → ℂ) :
    (∫ x : Torus, ‖trigPoly s c (fun j => (3:ℤ)^j) x‖^4 ∂μ) ≤
      2*(∑ i ∈ s, ‖c i‖^2)^2 := by
  classical
  let S := s ×ˢ s
  let v := fun u : ℕ × ℕ => (3:ℤ)^u.1+3^u.2
  let A := fun u : ℕ × ℕ => c u.1*c u.2
  rw [show (fun x => ‖trigPoly s c (fun j => (3:ℤ)^j) x‖^4) =
      fun x => ‖trigPoly S A v x‖^2 by
        funext x
        rw [← square_poly s c x, norm_pow]; ring, gram]
  have hrow (u : ℕ×ℕ) (hu : u ∈ S) :
      (∑ j ∈ S, if v u=v j then (A u*conj (A j)).re else 0) ≤ 2*‖A u‖^2 := by
    have hswap : u.swap ∈ S := Finset.mem_product.mpr (Finset.mem_product.mp hu).symm
    calc
      _ ≤ ∑ j ∈ S, ((if u=j then ‖A u‖^2 else 0) +
                    (if u.swap=j then ‖A u‖^2 else 0)) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases h : v u=v j
        · rw [if_pos h]
          obtain h'|h' := freq_pair h
          · have e : u=j := Prod.ext h'.1 h'.2
            subst j
            rw [diag, if_pos rfl]
            split <;> linarith [sq_nonneg ‖A u‖]
          · have e : u.swap=j := Prod.ext h'.2 h'.1
            subst j
            have hA : A u.swap = A u := mul_comm _ _
            rw [hA, diag, if_pos rfl]
            split <;> linarith [sq_nonneg ‖A u‖]
        · rw [if_neg h]
          split <;> split <;> positivity
      _ = _ := by simp [Finset.sum_add_distrib,hu,hswap,two_mul]
  calc
    _ ≤ ∑ u ∈ S, 2*‖A u‖^2 := Finset.sum_le_sum hrow
    _ = _ := by
      rw [← Finset.mul_sum, pow_two, Finset.sum_mul]
      congr 1
      simp only [S, A, Finset.sum_product, norm_mul, mul_pow, Finset.mul_sum]

/-- A quantitative L¹ estimate, uniform in the finite set of frequencies. -/
theorem lac_moment (s : Finset ℕ) (c : ℕ → ℂ) :
    ∑ j ∈ s, ‖c j‖^2 ≤ 2*(∫ x : Torus, ‖trigPoly s c (fun j => (3:ℤ)^j) x‖ ∂μ)^2 := by
  let G : Torus → ℝ := fun x => ‖trigPoly s c (fun j => (3:ℤ)^j) x‖
  let S := ∑ j ∈ s, ‖c j‖^2
  let a := Real.sqrt (2*S)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have ha2 : a^2 = 2*S := Real.sq_sqrt (by positivity)
  have hG : Continuous G := (trig_cont s c _).norm
  have hInt {F : Torus → ℝ} (hf : Continuous F) : Integrable F μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : (∫ x, G x^2 ∂μ) = S := lac_second s c
  have h4 : (∫ x, G x^4 ∂μ) ≤ 2*S^2 := lac_fourth s c
  have hbound : (∫ x, 3*a^2*G x^2 ∂μ) ≤ ∫ x, G x^4 + 2*a^3*G x ∂μ := by
    apply integral_mono (hInt (continuous_const.mul (hG.pow 2)))
      (hInt ((hG.pow 4).add (continuous_const.mul hG)))
    intro x
    change 3*a^2*G x^2 ≤ G x^4 + 2*a^3*G x
    have hx : 0 ≤ G x := norm_nonneg _
    nlinarith only [mul_nonneg (mul_nonneg hx (sq_nonneg (G x-a))) (add_nonneg hx
      (mul_nonneg (show (0:ℝ)≤2 by norm_num) (show 0≤a from Real.sqrt_nonneg _)))]
  have i4 : Integrable (fun x => G x^4) μ := hInt (hG.pow 4)
  have i1 : Integrable (fun x => 2*a^3*G x) μ := hInt (continuous_const.mul hG)
  rw [integral_const_mul, h2, integral_add i4 i1,
    integral_const_mul] at hbound
  change S ≤ 2*(∫ x, G x ∂μ)^2
  by_cases hzero : S=0
  · rw [hzero]; positivity
  have ha : 0 < a := Real.sqrt_pos.mpr (mul_pos (by norm_num) (lt_of_le_of_ne hS (Ne.symm hzero)))
  have e : S = a^2/2 := by linarith
  rw [e] at hbound h4
  have hmul : a^3*a ≤ a^3*(2*(∫ x, G x ∂μ)) := by nlinarith only [hbound,h4]
  have hle := (le_of_mul_le_mul_left hmul (pow_pos ha 3))
  have hh := pow_le_pow_left₀ ha.le hle 2
  nlinarith only [hh,ha2]

/-- A uniformly L¹-bounded family that retains at least half of the first N+1
coefficients forces square summability of the original coefficients. -/
theorem lac_summable_of_windows (c : ℕ → ℂ) (w : ℕ → ℕ → ℂ) (A : ℝ)
    (hw : ∀ n j, j ≤ n → (1:ℝ)/2 ≤ ‖w n j‖)
    (hb : ∀ n, (∫ x : Torus, ‖trigPoly (Finset.range (n+1)) (fun j => w n j*c j)
      (fun j => (3:ℤ)^j) x‖ ∂μ) ≤ A) : Summable (fun j => ‖c j‖^2) := by
  apply summable_of_sum_range_le (c := 8*A^2) (fun j => sq_nonneg _)
  intro n
  have h := lac_moment (Finset.range (n+1)) (fun j => w n j*c j)
  have hle := pow_le_pow_left₀ (integral_nonneg (fun _ => norm_nonneg _)) (hb n) 2
  have h1 : ∑ j ∈ Finset.range n, ‖c j‖^2 ≤ ∑ j ∈ Finset.range (n+1), ‖c j‖^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => sq_nonneg _)
  have h2 : ∑ j ∈ Finset.range (n+1), ‖c j‖^2 ≤
      4*∑ j ∈ Finset.range (n+1), ‖w n j*c j‖^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have h3 := hw n j (by simpa using hj)
    have h4 := mul_le_mul_of_nonneg_right h3 (norm_nonneg (c j))
    have h5 := pow_le_pow_left₀ (mul_nonneg (by norm_num) (norm_nonneg (c j))) h4 2
    rw [norm_mul]
    linarith only [h5]
  linarith only [h1,h2,h,hle]

end FelixLacunary
end

section
namespace FelixLacunary
open Finset MeasureTheory
open scoped FourierTransform

/-- Integer-difference diagonals of an m-by-m square give the triangular weights. -/
theorem sum_integer_diag (m : ℕ) (f : ℤ → ℂ) (hn : ∀ k, k < 0 → f k=0) :
    (∑i ∈ range m,∑j ∈ range m, f ((i:ℤ)-j)) =
      ∑ k ∈ range m, ((m:ℂ)-(k:ℂ))*f (k:ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    have row (i : ℕ) (hi : i∈range m) :
        (∑j ∈ range (m+1),f ((i:ℤ)-j)) = ∑j ∈ range m,f ((i:ℤ)-j) := by
      rw [sum_range_succ,hn _ (by exact sub_neg.mpr (by exact_mod_cast mem_range.mp hi)),add_zero]
    have last : (∑j ∈ range (m+1),f ((m:ℤ)-j))=∑j ∈ range (m+1),f (j:ℤ) := by
      refine Eq.trans (sum_congr rfl (fun j hj => ?_)) (sum_range_reflect (fun j : ℕ => f j) (m+1))
      rw [Nat.add_one_sub_one,Nat.cast_sub (show j ≤ m by simpa using hj)]
    rw [sum_congr rfl row,ih,last,sum_range_succ (f:=fun j => f (j:ℤ)),
      sum_range_succ (f:=fun k => (((m+1:ℕ):ℂ)-(k:ℂ))*f (k:ℤ))]
    push_cast
    have H (k : ℕ) : ((m:ℂ)+1-k)*f k = ((m:ℂ)-k)*f k + f k := by ring
    simp only [H,sum_add_distrib]
    ring

def gridWidth (N : ℕ) : ℕ := 2*3^N

noncomputable def gridWeight (N j : ℕ) : ℂ := ((gridWidth N:ℂ)-(3:ℂ)^j)/(gridWidth N:ℂ)

theorem grid_lacunary (N : ℕ) (g : ℝ→ℂ)
    (hE : ∀ k : ℤ,k ∉ Set.range (fun j : ℕ => (3:ℤ)^j) → 𝓕 g (k:ℝ)=0) (x : Torus) :
    fejerGrid (gridWidth N) g x/(gridWidth N:ℂ) =
      trigPoly (range (N+1)) (fun j => gridWeight N j * 𝓕 g ((3:ℝ)^j)) (fun j => (3:ℤ)^j) x := by
  classical
  let M := gridWidth N
  let F (k : ℤ) := 𝓕 g (k:ℝ)*fourier k x
  have vanish (k : ℤ) (hk : k∉Set.range (fun j : ℕ => (3:ℤ)^j)) : F k=0 := by simp [F,hE k hk]
  have hn (k : ℤ) (hk : k < 0) : F k=0 := by
    apply vanish
    rintro ⟨j,rfl⟩
    exact hk.not_ge (by positivity)
  have eqgrid : fejerGrid M g x = ∑i ∈ range M,∑j ∈ range M,F ((i:ℤ)-j) := by
    rw [←Fin.sum_univ_eq_sum_range (fun i : ℕ => ∑j ∈ range M,F ((i:ℤ)-j))]
    apply sum_congr rfl
    intro i _
    rw [←Fin.sum_univ_eq_sum_range (fun j : ℕ => F ((i.val:ℤ)-j))]
    simp only [F,Int.cast_sub,Int.cast_natCast]
  let S := (range (N+1)).image (fun j : ℕ => 3^j)
  have hmono : StrictMono (fun j : ℕ => (3:ℕ)^j) := pow_right_strictMono₀ (by norm_num)
  have hsub : S ⊆ range M := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    have h1 := hmono.monotone (show j≤N by simpa using hj)
    change 3^j∈range (2*3^N)
    have hpos : 0 < (3:ℕ)^N := by positivity
    exact mem_range.mpr (by omega)
  let A (k : ℕ) := ((M:ℂ)-(k:ℂ))*F k
  have hcollapse : (∑k ∈ range M,A k) = ∑k∈S,A k := by
    symm
    apply sum_subset hsub
    intro k hk hnot
    have hnrange : (k:ℤ)∉Set.range (fun j : ℕ => (3:ℤ)^j) := by
      rintro ⟨j,hj⟩
      change (3:ℤ)^j=(k:ℤ) at hj
      have he : 3^j=k := by exact_mod_cast hj
      have hjN : j≤N := by
        by_contra hgt
        have hp := hmono.monotone (show N+1≤j by omega)
        have hm : k < 2*3^N := mem_range.mp hk
        change 3^(N+1)≤3^j at hp
        rw [pow_succ,he] at hp
        omega
      exact hnot (mem_image.mpr ⟨j,mem_range.mpr (by omega),he⟩)
    simp [A,vanish _ hnrange]
  change fejerGrid M g x / (M:ℂ) = _
  rw [eqgrid,sum_integer_diag M F hn,hcollapse,show (∑k∈S,A k)=∑j∈range (N+1),A (3^j) from sum_image (fun i _ j _ h => hmono.injective h)]
  unfold trigPoly
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro j _
  simp only [A,F,Nat.cast_pow,Nat.cast_ofNat,Int.cast_pow,Int.cast_ofNat,gridWeight,M]
  ring

end FelixLacunary
end

section
namespace FelixLacunary
open MeasureTheory AddCircle
open scoped FourierTransform
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem taper_half {n j : ℕ} (h : j ≤ n) : (1:ℝ)/2 ≤ ‖gridWeight n j‖ := by
  have hpow : 3^j ≤ (3:ℕ)^n := Nat.pow_le_pow_right (by decide) h
  have hm : 0 < (2*3^n : ℕ) := by positivity
  have hcount : 2*3^n ≤ 2*(2*3^n-3^j) := by omega
  have he : (((2*3^n : ℕ):ℂ)-(3:ℂ)^j) = ((2*3^n-3^j : ℕ):ℂ) := by
    rw [Nat.cast_sub (by omega : (3:ℕ)^j ≤ 2*3^n),Nat.cast_pow,Nat.cast_ofNat]
  rw [gridWeight,gridWidth,he,norm_div]
  simp only [Complex.norm_natCast]
  apply (div_le_div_iff₀ (by norm_num) (by exact_mod_cast hm)).mpr
  exact_mod_cast (by omega : 1*(2*3^n) ≤ (2*3^n-3^j)*2)

/-- If the sampled Fourier transform of an integrable function vanishes at all integers
except the powers of three, its values on those powers are square summable. -/
theorem real_lacunary (g : ℝ → ℂ) (hg : Integrable g)
    (hE : ∀ k : ℤ, k ∉ Set.range (fun j : ℕ => (3:ℤ)^j) → 𝓕 g (k:ℝ) = 0) :
    Summable (fun j : ℕ => ‖𝓕 g ((3:ℝ)^j)‖^2) := by
  apply lac_summable_of_windows _ gridWeight (∫ t, ‖g t‖) (fun _ _ hj => taper_half hj)
  intro n
  simpa only [← grid_lacunary n g hE] using fejer_grid_bound (gridWidth n) (by unfold gridWidth; positivity) g hg

end FelixLacunary
end

section
open MeasureTheory
open scoped FourierTransform

theorem FelixLac.disproof_of_witness (H : ∃ f : ℝ → ℂ, Integrable f ∧ (∀ ξ : ℝ, 0 ≤ (𝓕 f ξ).re ∧ (𝓕 f ξ).im = 0) ∧ (∀ k : ℤ, k ∉ Set.range (fun j : ℕ => (3:ℤ)^j) → 𝓕 f (k:ℝ) = 0) ∧ ∀ j : ℕ, 𝓕 f ((3:ℝ)^j) = ((1/(j:ℝ):ℝ):ℂ)) : ¬ (type_of% @OMA.S_mo_415961.main) := by
  intro h
  obtain ⟨f,hf,hpos,hoff,hpow⟩ := H
  obtain ⟨g,hg,he⟩ := h f hf hpos
  have hzero (k : ℤ) (hk : k ∉ Set.range (fun j : ℕ => (3:ℤ)^j)) : 𝓕 g (k:ℝ) = 0 := by
    have H := he (k:ℝ)
    rw [hoff k hk] at H
    have hr : ‖𝓕 g (k:ℝ)‖^2 = 0 := by exact_mod_cast H
    simpa using hr
  have hbad := FelixLacunary.real_lacunary g hg hzero
  have eqn (j : ℕ) : ‖𝓕 g ((3:ℝ)^j)‖^2 = 1/(j:ℝ) := by
    have H := he ((3:ℝ)^j)
    rw [hpow j] at H
    exact_mod_cast H
  exact Real.not_summable_one_div_natCast (hbad.congr eqn)
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_415961.main) :=
  FelixLac.disproof_of_witness FelixLac.exists_witness
