import OMAStatements.S_mo_140056
import Mathlib

namespace ZetaAux

open MeasureTheory ProbabilityTheory OMA.S_mo_140056 Set

abbrev E2 := EuclideanSpace ℝ (Fin 2)

def box (m : ℕ) (c : Fin 2 → Fin m) : Set E2 :=
  {x | ∀ k, x k ∈ Icc ((c k : ℝ) / m) (((c k : ℝ) + 1) / m)}

lemma box_eq (m : ℕ) (c : Fin 2 → Fin m) :
    box m c = (fun x : E2 => x.ofLp) ⁻¹'
      (Icc (fun k => (c k : ℝ) / m) (fun k => ((c k : ℝ) + 1) / m)) := by
  ext x
  simp only [box, mem_ofPred_eq, mem_preimage, mem_Icc, Pi.le_def, forall_and]

lemma measurableSet_box (m : ℕ) (c : Fin 2 → Fin m) : MeasurableSet (box m c) := by
  rw [box_eq]
  exact measurableSet_Icc.preimage (PiLp.volume_preserving_ofLp (Fin 2)).measurable

lemma volume_box (m : ℕ) (hm : 0 < m) (c : Fin 2 → Fin m) :
    volume (box m c) = ENNReal.ofReal (1 / m) ^ 2 := by
  rw [box_eq, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have : ∀ k, ((c k : ℝ) + 1) / m - (c k : ℝ) / m = 1 / m := by
    intro k; field_simp; ring
  simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma unitSquare_eq : unitSquare = (fun x : E2 => x.ofLp) ⁻¹' Icc 0 1 := by
  ext x
  simp only [unitSquare, mem_ofPred_eq, mem_preimage, mem_Icc, Pi.le_def, forall_and]
  rfl

lemma measurableSet_unitSquare : MeasurableSet unitSquare := by
  rw [unitSquare_eq]
  exact measurableSet_Icc.preimage (PiLp.volume_preserving_ofLp (Fin 2)).measurable

lemma volume_unitSquare : volume unitSquare = 1 := by
  rw [unitSquare_eq, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp

noncomputable def μ0 : Measure E2 := volume.restrict unitSquare

instance : IsProbabilityMeasure μ0 :=
  ⟨by simp [μ0, volume_unitSquare]⟩

lemma cond_eq : ProbabilityTheory.cond volume unitSquare = μ0 := by
  simp [ProbabilityTheory.cond, volume_unitSquare, μ0]

/-- Euclidean distance from coordinate bounds. -/
lemma dist_le_of_coord (x y : E2) (r : ℝ) (hr : 0 ≤ r) (h : ∀ k, dist (x k) (y k) ≤ r) :
    dist x y ≤ Real.sqrt 2 * r := by
  rw [EuclideanSpace.dist_eq]
  have h2 : ∑ k, dist (x k) (y k) ^ 2 ≤ 2 * r ^ 2 := by
    rw [Fin.sum_univ_two]
    have a := h 0
    have b := h 1
    have a0 := dist_nonneg (x := x 0) (y := y 0)
    have b0 := dist_nonneg (x := x 1) (y := y 1)
    nlinarith
  calc Real.sqrt (∑ k, dist (x k) (y k) ^ 2) ≤ Real.sqrt (2 * r ^ 2) := Real.sqrt_le_sqrt h2
    _ = Real.sqrt 2 * r := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hr]

lemma dist_le_box {m : ℕ} (c : Fin 2 → Fin m) (x y : E2) (hx : x ∈ box m c)
    (hy : y ∈ box m c) : dist x y ≤ Real.sqrt 2 / m := by
  have := dist_le_of_coord x y (1 / m) (by positivity) (fun k => by
    have h := Real.dist_le_of_mem_Icc (hx k) (hy k)
    have e : ((c k : ℝ) + 1) / m - (c k : ℝ) / m = 1 / m := by ring
    linarith)
  simpa [div_eq_mul_inv] using this

lemma dist_le_square (x y : E2) (hx : x ∈ unitSquare) (hy : y ∈ unitSquare) :
    dist x y ≤ Real.sqrt 2 := by
  have := dist_le_of_coord x y 1 (by norm_num) (fun k => by
    have h := Real.dist_le_of_mem_Icc (hx k) (hy k)
    linarith)
  simpa using this

lemma minDist_le {n : ℕ} (x : Fin n → E2) (i j : Fin n) (hij : i ≠ j) :
    minDist x ≤ dist (x i) (x j) :=
  ciInf_le (Finite.bddBelow_range _) (⟨(i, j), hij⟩ : {p : Fin n × Fin n // p.1 ≠ p.2})

/-- index of a grid cell containing `y ∈ [0,1]` -/
noncomputable def cellIdx (m : ℕ) (hm : 0 < m) (y : ℝ) : Fin m :=
  ⟨min ⌊(m : ℝ) * y⌋₊ (m - 1), by omega⟩

lemma mem_cell (m : ℕ) (hm : 0 < m) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
    y ∈ Icc (((cellIdx m hm y : ℕ) : ℝ) / m) ((((cellIdx m hm y : ℕ) : ℝ) + 1) / m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  simp only [cellIdx]
  constructor
  · rw [div_le_iff₀ hm']
    have h1 : ((min ⌊(m : ℝ) * y⌋₊ (m - 1) : ℕ) : ℝ) ≤ (⌊(m : ℝ) * y⌋₊ : ℝ) := by
      exact_mod_cast min_le_left _ _
    have h2 : (⌊(m : ℝ) * y⌋₊ : ℝ) ≤ (m : ℝ) * y :=
      Nat.floor_le (mul_nonneg hm'.le hy.1)
    linarith
  · rw [le_div_iff₀ hm']
    rcases le_total ⌊(m : ℝ) * y⌋₊ (m - 1) with h | h
    · rw [min_eq_left h]
      have := Nat.lt_floor_add_one ((m : ℝ) * y)
      linarith
    · rw [min_eq_right h]
      have : ((m - 1 : ℕ) : ℝ) + 1 = m := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [this]
      nlinarith [hy.2]

/-- The event that the points lie in pairwise distinct (closed) cells. -/
def U (n m : ℕ) : Set (Fin n → E2) :=
  ⋃ f : (Fin n ↪ (Fin 2 → Fin m)), Set.univ.pi (fun i => box m (f i))

lemma measurableSet_U (n m : ℕ) : MeasurableSet (U n m) :=
  MeasurableSet.iUnion fun f => MeasurableSet.univ_pi fun i => measurableSet_box m (f i)

lemma pointwise (n m : ℕ) (hn : 2 ≤ n) (hm : 0 < m) (ω : Fin n → E2)
    (hω : ∀ i, ω i ∈ unitSquare) :
    minDist ω ≤ Real.sqrt 2 / m + Real.sqrt 2 * (U n m).indicator 1 ω := by
  by_cases hU : ω ∈ U n m
  · rw [indicator_of_mem hU]
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    have := minDist_le ω _ _ h01
    have := dist_le_square _ _ (hω ⟨0, by omega⟩) (hω ⟨1, by omega⟩)
    have : 0 ≤ Real.sqrt 2 / m := by positivity
    simp only [Pi.one_apply, mul_one]
    linarith
  · rw [indicator_of_notMem hU]
    let g : Fin n → (Fin 2 → Fin m) := fun i k => cellIdx m hm (ω i k)
    have hg : ∀ i, ω i ∈ box m (g i) := fun i k => mem_cell m hm _ (hω i k)
    have hni : ¬ Function.Injective g := by
      intro hinj
      apply hU
      exact mem_iUnion.2 ⟨⟨g, hinj⟩, fun i _ => hg i⟩
    simp only [Function.Injective, not_forall] at hni
    obtain ⟨i, j, hgij, hij⟩ := hni
    have := minDist_le ω i j hij
    have h2 := dist_le_box (g i) (ω i) (ω j) (hg i) (by rw [hgij]; exact hg j)
    simp only [mul_zero, add_zero]
    linarith

lemma prob_U (n m : ℕ) (hm : 0 < m) :
    (Measure.pi fun _ : Fin n => μ0) (U n m) ≤
      ((m ^ 2).descFactorial n : ENNReal) * (ENNReal.ofReal (1 / m) ^ 2) ^ n := by
  calc (Measure.pi fun _ : Fin n => μ0) (U n m)
      ≤ ∑ f : (Fin n ↪ (Fin 2 → Fin m)),
          (Measure.pi fun _ : Fin n => μ0) (Set.univ.pi (fun i => box m (f i))) :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ f : (Fin n ↪ (Fin 2 → Fin m)), (ENNReal.ofReal (1 / m) ^ 2) ^ n := by
        apply Finset.sum_le_sum
        intro f _
        rw [Measure.pi_pi]
        calc ∏ i, μ0 (box m (f i)) ≤ ∏ _i : Fin n, ENNReal.ofReal (1 / m) ^ 2 := by
              apply Finset.prod_le_prod'
              intro i _
              calc μ0 (box m (f i)) ≤ volume (box m (f i)) := Measure.restrict_apply_le _ _
                _ = _ := volume_box m hm _
          _ = _ := by simp
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, nsmul_eq_mul]
        simp

lemma descFactorial_add (K h : ℕ) : ∀ k, K.descFactorial (h + k) =
    K.descFactorial h * (K - h).descFactorial k
  | 0 => by simp
  | k + 1 => by
      rw [← add_assoc, Nat.descFactorial_succ, descFactorial_add K h k,
        Nat.descFactorial_succ, Nat.sub_sub]
      ring

lemma ratio_bound (K h : ℕ) (hh : 1 ≤ h) (hK : h ≤ K) :
    ((K.descFactorial (2 * h) : ℕ) : ℝ) / (K : ℝ) ^ (2 * h) ≤ (K : ℝ) / (h : ℝ) ^ 2 := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hh0 : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have e : 2 * h = h + h := by ring
  rw [e, descFactorial_add]
  have b1 : ((K.descFactorial h : ℕ) : ℝ) ≤ (K : ℝ) ^ h := by
    exact_mod_cast Nat.descFactorial_le_pow K h
  have b2 : (((K - h).descFactorial h : ℕ) : ℝ) ≤ ((K : ℝ) - h) ^ h := by
    have := Nat.descFactorial_le_pow (K - h) h
    have c : ((K - h : ℕ) : ℝ) = (K : ℝ) - h := by rw [Nat.cast_sub hK]
    rw [← c]; exact_mod_cast this
  set x : ℝ := (h : ℝ) / K with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one hK0]; exact_mod_cast hK
  have hKh : (K : ℝ) - h = K * (1 - x) := by rw [hx]; field_simp
  have key : (1 - x) ^ h * (h * x) ≤ 1 := by
    have h1 : 1 + (h : ℝ) * x ≤ (1 + x) ^ h := one_add_mul_le_pow (by linarith) h
    have h2 : (1 - x) ^ h * (1 + x) ^ h = (1 - x ^ 2) ^ h := by rw [← mul_pow]; ring
    have h3 : (1 - x ^ 2) ^ h ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
    have h4 : 0 ≤ (1 - x) ^ h := pow_nonneg (by linarith) h
    have h5 : 0 ≤ (h : ℝ) * x := by positivity
    nlinarith
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc ((K.descFactorial h : ℝ) * ((K - h).descFactorial h : ℝ)) * (h : ℝ) ^ 2
      ≤ ((K : ℝ) ^ h * ((K : ℝ) - h) ^ h) * (h : ℝ) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul b1 b2 (by positivity) (by positivity)
    _ = (K : ℝ) ^ (h + h) * ((1 - x) ^ h * (h * x)) * K := by
        rw [hKh, hx, mul_pow, pow_add]; field_simp
    _ ≤ (K : ℝ) ^ (h + h) * 1 * K := by gcongr
    _ = (K : ℝ) * (K : ℝ) ^ (h + h) := by ring

end ZetaAux

namespace ZetaAux

open MeasureTheory ProbabilityTheory OMA.S_mo_140056 Set

lemma final_ineq (T c : ℝ) (hT : 1 ≤ T) (hc : 1 < c * T) :
    Real.sqrt 2 / (800 * T ^ 4) + Real.sqrt 2 * ((800 * T ^ 4) ^ 2 / (20000 * T ^ 6) ^ 2)
      < c / (200 * T ^ 3) := by
  have hT0 : 0 < T := by linarith
  have s2 : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have s0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have e1 : (800 * T ^ 4) ^ 2 / (20000 * T ^ 6) ^ 2 = 1 / (625 * T ^ 4) := by
    field_simp; ring
  have e2 : Real.sqrt 2 / (800 * T ^ 4) + Real.sqrt 2 * (1 / (625 * T ^ 4))
      = (Real.sqrt 2 * (1 / 800 + 1 / 625)) / T ^ 4 := by
    field_simp
  have e3 : c / (200 * T ^ 3) = (c * T / 200) / T ^ 4 := by
    field_simp
  rw [e1, e2, e3]
  apply div_lt_div_of_pos_right _ (by positivity)
  nlinarith

end ZetaAux

open MeasureTheory ProbabilityTheory OMA.S_mo_140056 Set ZetaAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_140056.main) := by
  rintro ⟨c, hc, H⟩
  obtain ⟨t, ht⟩ := exists_nat_gt (1 / c)
  have ht0 : (0 : ℝ) < t := lt_trans (by positivity) ht
  have ht1 : 1 ≤ t := by
    have : 0 < t := by exact_mod_cast ht0
    omega
  have hT1 : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have hct : 1 < c * t := by
    rw [div_lt_iff₀ hc] at ht; linarith
  obtain ⟨h, hh⟩ : ∃ h : ℕ, h = 20000 * t ^ 6 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 * h := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 800 * t ^ 4 := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; positivity
  have hh1 : 1 ≤ h := by rw [hh]; have := Nat.one_le_pow 6 t (by omega); omega
  have hn2 : 2 ≤ n := by omega
  have hhK : h ≤ m ^ 2 := by
    rw [hh, hm, mul_pow, ← pow_mul]
    exact Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right ht1 (by norm_num))
  let P : Measure (Fin n → E2) := Measure.pi fun _ => μ0
  have hind : iIndepFun (fun (i : Fin n) (ω : Fin n → E2) => ω i) P :=
    iIndepFun_pi (X := fun _ x => x) (fun _ => aemeasurable_id)
  have hunif : ∀ i, pdf.IsUniform (fun ω : Fin n → E2 => ω i) unitSquare P := by
    intro i
    show Measure.map (Function.eval i) P = _
    rw [(measurePreserving_eval (fun _ : Fin n => μ0) i).map_eq, cond_eq]
  have H1 := H n hn2 (Fin n → E2) P inferInstance (fun i ω => ω i) hind hunif
  have hae : ∀ᵐ ω ∂P, ∀ i, ω i ∈ unitSquare :=
    ae_all_iff.2 fun i => (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => μ0) i).ae
      (ae_restrict_mem (μ := volume) measurableSet_unitSquare : ∀ᵐ x ∂μ0, x ∈ unitSquare)
  have hInd : Integrable (fun ω => Real.sqrt 2 * (U n m).indicator 1 ω) P :=
    ((integrable_const (1 : ℝ)).indicator (measurableSet_U n m)).const_mul _
  have hGi : Integrable (fun ω => Real.sqrt 2 / m + Real.sqrt 2 * (U n m).indicator 1 ω) P :=
    (integrable_const _).add hInd
  have hGint : ∫ ω, (Real.sqrt 2 / m + Real.sqrt 2 * (U n m).indicator 1 ω) ∂P
      = Real.sqrt 2 / m + Real.sqrt 2 * P.real (U n m) := by
    rw [integral_add (integrable_const _) hInd, integral_const, integral_const_mul,
      integral_indicator_one (measurableSet_U n m)]
    simp
  have hbound : ∫ ω, minDist (fun i => ω i) ∂P
      ≤ max 0 (Real.sqrt 2 / m + Real.sqrt 2 * P.real (U n m)) := by
    by_cases hI : Integrable (fun ω : Fin n → E2 => minDist (fun i => ω i)) P
    · have := integral_mono_ae hI hGi (hae.mono fun ω hω => pointwise n m hn2 hm0 ω hω)
      rw [hGint] at this
      exact le_max_of_le_right this
    · rw [integral_undef hI]; exact le_max_left _ _
  have hPU : P.real (U n m) ≤ ((m : ℝ) ^ 2) / (h : ℝ) ^ 2 := by
    have h1 := prob_U n m hm0
    have hfin : (((m ^ 2).descFactorial n : ℕ) : ENNReal) * (ENNReal.ofReal (1 / m) ^ 2) ^ n
        ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.pow_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
    have h2 : P.real (U n m) ≤ ((m ^ 2).descFactorial n : ℝ) * ((1 / (m : ℝ)) ^ 2) ^ n := by
      rw [measureReal_def]
      calc (P (U n m)).toReal
          ≤ ((((m ^ 2).descFactorial n : ℕ) : ENNReal)
              * (ENNReal.ofReal (1 / m) ^ 2) ^ n).toReal := ENNReal.toReal_mono hfin h1
        _ = _ := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
            ENNReal.toReal_ofReal (by positivity)]
          simp
    have h3 := ratio_bound (m ^ 2) h hh1 hhK
    rw [← hn] at h3
    simp only [Nat.cast_pow] at h3
    have e : ((1 / (m : ℝ)) ^ 2) ^ n = 1 / ((m : ℝ) ^ 2) ^ n := by
      rw [one_div_pow, one_div_pow]
    rw [e, mul_one_div] at h2
    linarith
  have hsq : Real.sqrt (n : ℝ) = 200 * (t : ℝ) ^ 3 := by
    rw [show (n : ℝ) = (200 * (t : ℝ) ^ 3) ^ 2 by
      rw [hn, hh]; push_cast; ring]
    exact Real.sqrt_sq (by positivity)
  have hfin := final_ineq (t : ℝ) c hT1 hct
  have hmR : (m : ℝ) = 800 * (t : ℝ) ^ 4 := by rw [hm]; push_cast; ring
  have hhR : (h : ℝ) = 20000 * (t : ℝ) ^ 6 := by rw [hh]; push_cast; ring
  rw [hsq] at H1
  rw [hmR, hhR] at hPU
  rw [hmR] at hbound
  have hpos : 0 < c / (200 * (t : ℝ) ^ 3) := by positivity
  have s0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have : Real.sqrt 2 * P.real (U n m)
      ≤ Real.sqrt 2 * ((800 * (t : ℝ) ^ 4) ^ 2 / (20000 * (t : ℝ) ^ 6) ^ 2) :=
    mul_le_mul_of_nonneg_left hPU s0
  rcases le_total 0 (Real.sqrt 2 / (800 * (t : ℝ) ^ 4) + Real.sqrt 2 * P.real (U n m))
    with hle | hle
  · rw [max_eq_right hle] at hbound; linarith
  · rw [max_eq_left hle] at hbound; linarith
