import OMAReductions.R_mo_249969_R1

/-!
# A lower bound on the Gaussian matrix product orthant probability

Source: Daniel Soudry, https://mathoverflow.net/questions/249969.
Credit: @mariebks.

Plant the first coordinate of each row and column in the interval [L,L+1].
Markov's inequality keeps each residual row norm below √(2n) with probability
at least one half. Conditional on such rows, a Gaussian linear-form tail and
a union bound give probability at least one half for a residual column to
satisfy every row constraint. The remaining scalar Gaussian integral and the
choice L=(8n log n)^(1/4) give the required cost for comparable dimensions.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators NNReal
open OMA.S_mo_249969

namespace GaussianMatrixMeasure

noncomputable abbrev G := gaussianReal 0 1
noncomputable abbrev vector (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi (fun _ => G)

instance matrixLaw_probability (m n : ℕ) : IsProbabilityMeasure (matrixLaw m n) := by
  unfold matrixLaw
  infer_instance

theorem product_lower {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure U) (ν : Measure V) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Set (U × V)} (hE : MeasurableSet E) {S : Set U} (hS : MeasurableSet S)
    {b : ℝ} (hb : 0 ≤ b) (hf : ∀ x ∈ S, b ≤ ν.real (Prod.mk x ⁻¹' E)) :
    μ.real S * b ≤ (μ.prod ν).real E := by
  have hbound : ENNReal.ofReal b * μ S ≤ (μ.prod ν) E := by
    rw [Measure.prod_apply hE,← setLIntegral_const]
    calc
      _ ≤ ∫⁻ x in S, ν (Prod.mk x ⁻¹' E) ∂μ := by
        apply setLIntegral_mono_ae' hS
        filter_upwards with x hx
        exact (ENNReal.ofReal_le_ofReal (hf x hx)).trans_eq (ofReal_measureReal (measure_ne_top _ _))
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
  have h := ENNReal.toReal_mono (measure_ne_top _ _) hbound
  simpa [measureReal_def,ENNReal.toReal_ofReal hb,mul_comm] using h

theorem rows_preserving (m n : ℕ) :
    MeasurePreserving (fun X : (Fin m × Fin n → ℝ) => fun i t => X (i,t))
      (matrixLaw m n) (Measure.pi (fun _ : Fin m => vector n)) := by
  refine ⟨by fun_prop,?_⟩
  have hh := Measure.infinitePi_map_curry (fun (_ : Fin m) (_ : Fin n) => G)
  simp only [Measure.infinitePi_eq_pi] at hh
  exact hh

theorem cols_preserving (n k : ℕ) :
    MeasurePreserving (fun Y : (Fin n × Fin k → ℝ) => fun j t => Y (t,j))
      (matrixLaw n k) (Measure.pi (fun _ : Fin k => vector n)) := by
  let e := Equiv.prodComm (Fin n) (Fin k)
  have h := (rows_preserving k n).comp (measurePreserving_piCongrLeft
    (α := fun _ : Fin k × Fin n => ℝ) (fun _ => G) e)
  exact h

theorem split_row (n : ℕ) (A : Set ℝ) (B : Set (Fin n → ℝ))
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (vector (n+1)).real {x | x 0 ∈ A ∧ (fun t => x t.succ) ∈ B} = G.real A * (vector n).real B := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (0 : Fin (n+1))
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => G) (0 : Fin (n+1))
  have he : (vector (n+1)).real (e ⁻¹' (A ×ˢ B)) = (G.prod (vector n)).real (A ×ˢ B) := by
    rw [← map_measureReal_apply e.measurable (hA.prod hB),h.map_eq]
  exact he.trans (measureReal_prod_prod A B)

theorem all_rows {m n : ℕ} {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
    (matrixLaw m n).real {X | ∀ i : Fin m, (fun t => X (i,t)) ∈ S} = ((vector n).real S)^m := by
  let T := Set.univ.pi fun _ : Fin m => S
  have hT : MeasurableSet T := MeasurableSet.univ_pi fun _ => hS
  have h := rows_preserving m n
  calc
    _ = (matrixLaw m n).real ((fun X i t => X (i,t)) ⁻¹' T) := by
      congr 1; ext; simp [T]
    _ = _ := by
      rw [← map_measureReal_apply h.measurable hT,h.map_eq]
      simp [T,measureReal_def,Measure.pi_pi]

theorem all_cols {n k : ℕ} {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
    (matrixLaw n k).real {Y | ∀ j : Fin k, (fun t => Y (t,j)) ∈ S} = ((vector n).real S)^k := by
  let T := Set.univ.pi fun _ : Fin k => S
  have hT : MeasurableSet T := MeasurableSet.univ_pi fun _ => hS
  have h := cols_preserving n k
  calc
    _ = (matrixLaw n k).real ((fun Y j t => Y (t,j)) ⁻¹' T) := by
      congr 1; ext; simp [T]
    _ = _ := by
      rw [← map_measureReal_apply h.measurable hT,h.map_eq]
      simp [T,measureReal_def,Measure.pi_pi]

end GaussianMatrixMeasure



open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators NNReal

namespace GaussianPlanting

open GaussianMatrixMeasure

lemma gaussian_subG (v : ℝ≥0) : HasSubgaussianMGF id v (gaussianReal 0 v) := by
  constructor
  · intro t; exact integrable_exp_mul_gaussianReal t
  · intro t; simp [mgf_id_gaussianReal]

lemma linear_tail {n : ℕ} (a : Fin n → ℝ) (v : ℝ≥0) (hv : ∑ t, (a t)^2 ≤ (v:ℝ))
    {u : ℝ} (hu : 0 ≤ u) :
    (vector n).real {y | u ≤ ∑ t, a t * y t} ≤ Real.exp (-u^2/(2*(v:ℝ))) := by
  let c (t : Fin n) : ℝ≥0 := ⟨(a t)^2, sq_nonneg _⟩
  have hterm (t : Fin n) : HasSubgaussianMGF (fun y : Fin n → ℝ => a t * y t) (c t) (vector n) := by
    have hmap : (vector n).map (fun y => a t * y t) = gaussianReal 0 (c t) := by
      have he : HasLaw (fun y : Fin n → ℝ => y t) G (vector n) :=
        ⟨(measurable_pi_apply t).aemeasurable,(measurePreserving_eval (fun _ : Fin n => G) t).map_eq⟩
      have hh := (gaussianReal_const_mul he (a t)).map_eq
      change (vector n).map (fun y => a t*y t) = gaussianReal (a t*0) ((NNReal.mk ((a t)^2) (sq_nonneg _))*1) at hh
      rw [mul_zero,mul_one] at hh
      exact hh
    apply (HasSubgaussianMGF.id_map_iff (measurable_const.mul (measurable_pi_apply t)).aemeasurable).1
    rw [hmap]
    exact gaussian_subG _
  have hInd := iIndepFun_pi (μ := fun _ : Fin n => G) (X := fun t x => a t*x) (by intro; fun_prop)
  have h := HasSubgaussianMGF.sum_of_iIndepFun hInd (s := Finset.univ) (fun t _ => hterm t)
  have h' : HasSubgaussianMGF (fun y : Fin n → ℝ => ∑ t, a t * y t) v (vector n) := by
    refine ⟨h.integrable_exp_mul,fun s => (h.mgf_le s).trans ?_⟩
    apply Real.exp_le_exp.mpr
    have hc : ((∑ t, c t : ℝ≥0) : ℝ) ≤ (v:ℝ) := by
      rw [NNReal.coe_sum]; exact hv
    gcongr
  exact h'.measure_ge_le hu

lemma residual_energy {n : ℕ} :
    (1/2 : ℝ) ≤ (vector n).real {x | ∑ t, (x t)^2 < 2*((n:ℝ)+1)} := by
  have hG : Integrable (fun x : ℝ => x^2) G :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (by fun_prop)] at hv
  have hmoment : ∫ x, x^2 ∂G = 1 := by simpa using hv
  have hI (t : Fin n) : Integrable (fun x : Fin n → ℝ => (x t)^2) (vector n) :=
    (measurePreserving_eval (fun _ : Fin n => G) t).integrable_comp_of_integrable hG
  have hE (t : Fin n) : ∫ x : Fin n → ℝ, (x t)^2 ∂vector n = 1 := by
    have he := (measurePreserving_eval (fun _ : Fin n => G) t).map_eq
    rw [← he, integral_map (measurable_pi_apply t).aemeasurable (by fun_prop : AEStronglyMeasurable (fun z : ℝ => z^2) _)] at hmoment
    exact hmoment
  let f := fun x : Fin n → ℝ => ∑ t, (x t)^2
  have hsum : ∫ x, f x ∂vector n = n := by
    unfold f
    rw [integral_finsetSum _ (fun t _ => hI t)]
    simp [hE]
  have h := mul_meas_ge_le_integral_of_nonneg (μ := vector n) (f := f)
    (ae_of_all _ fun x => Finset.sum_nonneg fun t _ => sq_nonneg (x t))
    (integrable_finsetSum _ (fun t _ => hI t)) (2*((n:ℝ)+1))
  rw [hsum] at h
  have hm : MeasurableSet {x | 2*((n:ℝ)+1) ≤ f x} := by dsimp [f]; exact measurableSet_le (by fun_prop) (by fun_prop)
  have hcompl : {x | ∑ t, (x t)^2 < 2*((n:ℝ)+1)} = ({x | 2*((n:ℝ)+1) ≤ f x})ᶜ := by ext; simp [f]
  rw [hcompl,measureReal_compl hm,probReal_univ]
  have hpos : (0:ℝ) < 2*((n:ℝ)+1) := by positivity
  by_contra! h'
  have := mul_lt_mul_of_pos_left (show (1/2:ℝ) < (vector n).real {x | 2*((n:ℝ)+1) ≤ f x} by linarith) hpos
  linarith

lemma planted_scalar {L : ℝ} (hL : 0 ≤ L) :
    (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(L+1)^2/2) ≤ G.real (Icc L (L+1)) := by
  let c := (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(L+1)^2/2)
  have hpos : 0 ≤ ∫ z in Icc L (L+1), gaussianPDFReal 0 1 z :=
    integral_nonneg fun x => gaussianPDFReal_nonneg 0 1 x
  rw [measureReal_def,gaussianReal_apply_eq_integral 0 (by norm_num : (1:ℝ≥0) ≠ 0),
    ENNReal.toReal_ofReal hpos]
  calc
    _ = ∫ _ in Icc L (L+1), c := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith)]
      simp [c]
    _ ≤ _ := by
      apply setIntegral_mono_on (by simp) (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc
      intro x hx
      dsimp [c,gaussianPDFReal]
      simp only [mul_one, sub_zero]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have hx0 := hL.trans hx.1
      have hsq := sq_le_sq' (by linarith : -(L+1) ≤ x) hx.2
      linarith

end GaussianPlanting

namespace GaussianFiniteBound

open OMA.S_mo_249969 GaussianMatrixMeasure

lemma residual_column {m n : ℕ} (X : Fin m → Fin n → ℝ) (L : ℝ)
    (hX : ∀ i, ∑ t, X i t ^ 2 < 2*((n:ℝ)+1))
    (hbudget : (m:ℝ) * Real.exp (-(L^2)^2/(4*((n:ℝ)+1))) ≤ 1/2) :
    (1/2:ℝ) ≤ (vector n).real {y | ∀ i, -(L^2) < ∑ t, X i t * y t} := by
  let bad := fun i : Fin m => {y : Fin n → ℝ | L^2 ≤ ∑ t, (-X i t)*y t}
  have hm : MeasurableSet (⋃ i, bad i) := MeasurableSet.iUnion fun i =>
    measurableSet_le measurable_const (Finset.measurable_fun_sum _ (fun _ _ => measurable_const.mul (measurable_pi_apply _)))
  have hb (i : Fin m) : (vector n).real (bad i) ≤ Real.exp (-(L^2)^2/(4*((n:ℝ)+1))) := by
    let v : ℝ≥0 := ⟨2*((n:ℝ)+1),by positivity⟩
    have h := GaussianPlanting.linear_tail (fun t => -X i t) v
      (by change ∑ t, (-X i t)^2 ≤ 2*((n:ℝ)+1); simpa only [neg_sq] using (hX i).le) (sq_nonneg L)
    change _ ≤ Real.exp (-(L^2)^2/(2*(2*((n:ℝ)+1)))) at h
    convert h using 3; ring
  have hu := measureReal_iUnion_fintype_le (μ := vector n) bad
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) (fun i _ => hb i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have hgood : {y : Fin n → ℝ | ∀ i, -(L^2) < ∑ t, X i t * y t} = (⋃ i, bad i)ᶜ := by
    ext y
    simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists, not_le, bad, neg_mul, Finset.sum_neg_distrib]
    exact forall_congr' fun i => by constructor <;> intro h <;> linarith
  rw [hgood,measureReal_compl hm,probReal_univ]
  linarith

lemma finite_lower (m n k : ℕ) {L : ℝ} (hL : 0 ≤ L)
    (hbudget : (m:ℝ)*Real.exp (-(L^2)^2/(4*((n:ℝ)+1))) ≤ 1/2) :
    ((G.real (Icc L (L+1)))/2)^(m+k) ≤ orthantProbability m (n+1) k := by
  let A := Icc L (L+1)
  let B := {x : Fin n → ℝ | ∑ t, (x t)^2 < 2*((n:ℝ)+1)}
  have hB : MeasurableSet B := measurableSet_lt (Finset.measurable_fun_sum _ (fun t _ => (measurable_pi_apply t).pow_const 2)) measurable_const
  let R := {x : Fin (n+1) → ℝ | x 0 ∈ A ∧ (fun t => x t.succ) ∈ B}
  have hR : MeasurableSet R := (measurableSet_Icc.preimage (measurable_pi_apply 0)).inter
    (hB.preimage (by fun_prop : Measurable (fun x : Fin (n+1) → ℝ => fun t : Fin n => x t.succ)))
  let S := {X : (Fin m × Fin (n+1) → ℝ) | ∀ i, (fun t => X (i,t)) ∈ R}
  have hS : MeasurableSet S := by
    simp only [S, Set.ofPred_forall]
    exact MeasurableSet.iInter fun _ => hR.preimage (by fun_prop)
  let E := {Z : ((Fin m × Fin (n+1) → ℝ) × (Fin (n+1) × Fin k → ℝ)) |
    ∀ (i : Fin m) (j : Fin k), 0 < ∑ t : Fin (n+1), Z.1 (i,t) * Z.2 (t,j)}
  have hE : MeasurableSet E := by
    simp only [E,Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => measurableSet_lt
      measurable_const (Finset.measurable_fun_sum _ (fun t _ => by fun_prop))
  -- Each row can be planted independently at cost at most one scalar interval and a factor two.
  let q := G.real A / 2
  have hq : 0 ≤ q := div_nonneg measureReal_nonneg (by positivity)
  have hrow : q ≤ (vector (n+1)).real R := by
    change _ ≤ (vector (n+1)).real {x | x 0 ∈ A ∧ (fun t => x t.succ) ∈ B}
    rw [split_row n A B measurableSet_Icc hB]
    calc
      _ = G.real A * (1/2) := by dsimp [q]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left GaussianPlanting.residual_energy measureReal_nonneg
  have hrows : q^m ≤ (matrixLaw m (n+1)).real S := by
    change _ ≤ (matrixLaw m (n+1)).real {X | ∀ i, (fun t => X (i,t)) ∈ R}
    rw [all_rows hR]; gcongr
  -- Once the rows are fixed, the column events are independent.
  have hcols (X) (hX : X ∈ S) : q^k ≤ (matrixLaw (n+1) k).real (Prod.mk X ⁻¹' E) := by
    let F := {y : Fin n → ℝ | ∀ i : Fin m, -(L^2) < ∑ t, X (i,t.succ)*y t}
    have hF : MeasurableSet F := by
      simp only [F,Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const
        (Finset.measurable_fun_sum _ fun t _ => measurable_const.mul (measurable_pi_apply t))
    let C := {y : Fin (n+1) → ℝ | y 0 ∈ A ∧ (fun t => y t.succ) ∈ F}
    have hC : MeasurableSet C := (measurableSet_Icc.preimage (measurable_pi_apply 0)).inter
      (hF.preimage (by fun_prop : Measurable (fun y : Fin (n+1) → ℝ => fun t : Fin n => y t.succ)))
    have hc : q ≤ (vector (n+1)).real C := by
      rw [show C = _ by rfl,split_row n A F measurableSet_Icc hF]
      change G.real A / 2 ≤ G.real A * (vector n).real F
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
      simpa only [one_div, F] using residual_column (fun i t => X (i,t.succ)) L (fun i => (hX i).2) hbudget
    calc
      _ ≤ ((vector (n+1)).real C)^k := by gcongr
      _ = (matrixLaw (n+1) k).real {Y | ∀ j : Fin k, (fun t => Y (t,j)) ∈ C} := (all_cols hC).symm
      _ ≤ _ := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro Y hY i j
        rw [Fin.sum_univ_succ]
        have hx : L ≤ X (i,0) := (hX i).1.1
        have hy : L ≤ Y (0,j) := (hY j).1.1
        have ht : -(L^2) < ∑ t : Fin n, X (i,t.succ)*Y (t.succ,j) := (hY j).2 i
        have hxy : L^2 ≤ X (i,0)*Y (0,j) := by rw [sq]; exact mul_le_mul hx hy hL (hL.trans hx)
        linarith
  rw [pow_add]
  exact (mul_le_mul_of_nonneg_right hrows (pow_nonneg hq k)).trans
    (product_lower (matrixLaw m (n+1)) (matrixLaw (n+1) k) hE hS (pow_nonneg hq k) hcols)

end GaussianFiniteBound

namespace GaussianAsymptotic

open OMA.S_mo_249969 GaussianMatrixMeasure GaussianFiniteBound

noncomputable abbrev D : ℝ := (Real.sqrt (2*Real.pi))⁻¹ / 2

lemma D_pos : 0 < D := by unfold D; positivity

lemma finite_log_cost (m n k : ℕ) {L : ℝ} (hL : 0 ≤ L)
    (hbudget : (m:ℝ)*Real.exp (-(L^2)^2/(4*((n:ℝ)+1))) ≤ 1/2) :
    -Real.logb 2 (orthantProbability m (n+1) k) ≤
      ((m:ℝ)+k) * ((L+1)^2/2 - Real.log D) / Real.log 2 := by
  let p := orthantProbability m (n+1) k
  have hscalar : D * Real.exp (-(L+1)^2/2) ≤ G.real (Icc L (L+1)) / 2 := by
    calc
      _ = ((Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(L+1)^2/2))/2 := by unfold D; ring
      _ ≤ _ := by gcongr; exact GaussianPlanting.planted_scalar hL
  have hb : (D * Real.exp (-(L+1)^2/2))^(m+k) ≤ p :=
    (pow_le_pow_left₀ (mul_nonneg D_pos.le (Real.exp_pos _).le) hscalar _).trans (finite_lower m n k hL hbudget)
  have h := Real.log_le_log (pow_pos (mul_pos D_pos (Real.exp_pos _)) _) hb
  rw [Real.log_pow,Real.log_mul D_pos.ne' (Real.exp_pos _).ne',Real.log_exp,Nat.cast_add] at h
  change -Real.logb 2 p ≤ _
  rw [Real.logb,← neg_div]
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  linarith

lemma dimension_bound (m n k : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hm : α*(m:ℝ) = (n:ℝ)+1) (hk : β*(k:ℝ) = (n:ℝ)+1)
    (hlarge : 2/α ≤ (n:ℝ)+1) (hlog : 1 ≤ Real.log ((n:ℝ)+1)) :
    -Real.logb 2 (orthantProbability m (n+1) k) ≤
      ((1/α + 1/β)*(Real.sqrt 8 + 1 + |Real.log D|)/Real.log 2) *
      ((n:ℝ)+1)^(3/2:ℝ) * Real.sqrt (Real.log ((n:ℝ)+1)) := by
  let N := (n:ℝ)+1
  let L := Real.sqrt (Real.sqrt (8*N*Real.log N))
  have hN : 0 < N := by dsimp [N]; positivity
  have hlog' : 1 ≤ Real.log N := hlog
  have hNN : 1 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hL2 : L^2 = Real.sqrt (8*N*Real.log N) := Real.sq_sqrt (Real.sqrt_nonneg _)
  -- This makes the one-row tail bound exactly N⁻².
  have hL4 : (L^2)^2 = 8*N*Real.log N := by rw [hL2,Real.sq_sqrt (by positivity)]
  have hm' : (m:ℝ) = N/α := (eq_div_iff hα.ne').2 (by linarith)
  have hk' : (k:ℝ) = N/β := (eq_div_iff hβ.ne').2 (by linarith)
  have hbudget : (m:ℝ)*Real.exp (-(L^2)^2/(4*N)) ≤ 1/2 := by
    rw [hL4, show -(8*N*Real.log N)/(4*N) = -(Real.log N + Real.log N) by field_simp; ring,
      Real.exp_neg,Real.exp_add,Real.exp_log hN, hm']
    have hlarge' : 2 ≤ N*α := (div_le_iff₀ hα).mp hlarge
    field_simp [hα,hN]
    nlinarith [mul_nonneg hN.le (sub_nonneg.mpr hlarge')]
  have hcost := finite_log_cost m n k hL hbudget
  let W := Real.sqrt N * Real.sqrt (Real.log N)
  have hW : 1 ≤ W := by
    have h1 : 1 ≤ Real.sqrt N := (Real.one_le_sqrt).2 hNN
    have h2 : 1 ≤ Real.sqrt (Real.log N) := Real.one_le_sqrt.2 hlog'
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hL2' : L^2 = Real.sqrt 8 * W := by
    rw [hL2, Real.sqrt_mul (by positivity),Real.sqrt_mul (by norm_num)]
    dsimp [W]; ring
  have hfactor : (L+1)^2/2 - Real.log D ≤ (Real.sqrt 8 + 1 + |Real.log D|)*W := by
    have hAbs := neg_le_abs (Real.log D)
    nlinarith [sq_nonneg (L-1),hL2',mul_nonneg (abs_nonneg (Real.log D)) (sub_nonneg.mpr hW)]
  have hpow : N^(3/2:ℝ) = N * Real.sqrt N := by
    rw [show (3/2:ℝ) = 1 + (1/2:ℝ) by norm_num,Real.rpow_add hN,Real.rpow_one,← Real.sqrt_eq_rpow]
  apply hcost.trans
  calc
    _ ≤ ((m:ℝ)+k) * ((Real.sqrt 8 + 1 + |Real.log D|)*W) / Real.log 2 := by gcongr
    _ = _ := by
      change _ = _ * N^(3/2:ℝ) * Real.sqrt (Real.log N)
      rw [hpow,hm',hk']
      dsimp [W]
      ring

theorem full_lower : OMA.R_mo_249969_R1.H2 := by
  intro α β hα hβ _
  let C := (1/α + 1/β)*(Real.sqrt 8 + 1 + |Real.log D|)/Real.log 2
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  have hn : Tendsto (fun d : ℕ × ℕ × ℕ => (d.2.1 : ℝ)) (dimensionFilter α β) atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_comap.mono_left inf_le_left)
  have hmem : ∀ᶠ d in dimensionFilter α β, 0 < d.1 ∧ 0 < d.2.1 ∧ 0 < d.2.2 ∧
      α*(d.1:ℝ) = (d.2.1:ℝ) ∧ β*(d.2.2:ℝ) = (d.2.1:ℝ) :=
    Filter.mem_of_superset ((show dimensionFilter α β ≤ 𝓟 _ from inf_le_right) (Filter.mem_principal_self _)) (by rfl)
  filter_upwards [hmem,hn.eventually_ge_atTop (2/α),(Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 1] with d hd hbig hlog
  rcases d with ⟨m,n,k⟩
  rcases n with _ | n
  · exact (Nat.not_lt_zero _ hd.2.1).elim
  · simp only [Function.comp_apply, Nat.cast_succ] at *
    exact dimension_bound m n k hα hβ hd.2.2.2.1 hd.2.2.2.2 hbig hlog

end GaussianAsymptotic

theorem OMA.solution : OMA.R_mo_249969_R1.H2 := GaussianAsymptotic.full_lower
