import OMAStatements.S_mo_262295

/- The source answer by Jason (2017-03-12) suggests that density may fail.
The affirmative construction below uses two periodic flattening maps. -/
namespace OMA.S_mo_262295

open MeasureTheory AddCircle Filter Function Set Real
open scoped Topology ENNReal BigOperators

private noncomputable abbrev P : ℝ := 2 * Real.pi
private abbrev X := AddCircle (2 * Real.pi)
local instance : Fact (0 < P) := ⟨by dsimp [P]; positivity⟩
private theorem Ppos : 0 < P := Fact.out

private theorem cf_le (v : C(X,ℂ)) (n : ℤ) : ‖fourierCoeff v n‖ ≤ ‖v‖ := by
  unfold fourierCoeff
  have h := norm_integral_le_of_norm_le_const (μ := @haarAddCircle P _) (C := ‖v‖)
    (f := fun t : X => fourier (-n) t • v t) (ae_of_all _ fun t => by
      rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]; exact v.norm_coe_le_norm _)
  simpa using h

private noncomputable def cf (n : ℤ) : C(X,ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun v => fourierCoeff (T := P) (v : C(X,ℂ)) n
      map_add' := fun f g => congrFun (fourierCoeff.add (f.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (g.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))) n
      map_smul' := fun c f => fourierCoeff.const_smul f c n }
    1 (fun v => by simpa using cf_le v n)

private noncomputable def cost (s : Finset ℤ) (v : C(X,ℂ)) : ℝ := ∑ n ∈ s, ‖cf n v‖
private theorem cost_add (s : Finset ℤ) (v w : C(X,ℂ)) :
    cost s (v+w) ≤ cost s v + cost s w := by
  simp only [cost, map_add, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => norm_add_le _ _
private theorem cost_neg (s : Finset ℤ) (v : C(X,ℂ)) : cost s (-v) = cost s v := by simp [cost]
private theorem cost_cont (s : Finset ℤ) : Continuous (cost s) :=
  continuous_finsetSum _ fun n _ => (cf n).continuous.norm
private noncomputable def embed : C(X,ℝ) →L[ℝ] C(X,ℂ) := Complex.ofRealCLM.compLeftContinuous ℝ X

private theorem embed_norm (f : C(X,ℝ)) : ‖embed f‖ ≤ ‖f‖ := by
  apply ((embed f).norm_le (norm_nonneg f)).2
  intro x; change ‖(f x : ℂ)‖ ≤ ‖f‖
  simpa using f.norm_coe_le_norm x

private def Along (f d : C(X,ℂ)) : Prop :=
  ∀ t : ℝ, HasDerivAt (fun x : ℝ => f (x:X)) (d (t:X)) t

private theorem cf_on (v : C(X,ℂ)) (n : ℤ) :
    fourierCoeffOn Ppos (fun x : ℝ => v (x:X)) n = cf n v := by
  change _ = fourierCoeff v n
  rw [fourierCoeffOn_eq_integral, fourierCoeff_eq_intervalIntegral _ _ 0]
  simp only [P,sub_zero,zero_add]
  congr 2
  funext x
  simp only [fourier_coe_apply, sub_zero]

private theorem freq_deriv {f d : C(X,ℂ)} (hd : Along f d) {n : ℤ} (hn : n ≠ 0) :
    ‖cf n f‖ = ‖cf n d‖ / |(n:ℝ)| := by
  have h := fourierCoeffOn_of_hasDerivAt Ppos (n := n) hn (fun x _ => hd x)
    ((d.continuous.comp (AddCircle.continuous_mk' P)).intervalIntegrable 0 P)
  rw [cf_on,cf_on] at h
  have h0 : (P : X) = ((0:ℝ):X) := by simp [P]
  rw [h0, sub_self, mul_zero, zero_sub, Complex.ofReal_zero, sub_zero] at h
  rw [h]
  simp only [norm_mul,norm_div,norm_one,norm_neg,Complex.norm_I,mul_one,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_intCast, P, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.norm_ofNat, abs_of_pos Real.pi_pos]
  have hn' : |(n:ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast hn)
  field_simp [Real.pi_ne_zero, hn']

private theorem Parseval_bound (d : C(X,ℂ)) (s : Finset ℤ) :
    (∑ n ∈ s, ‖cf n d‖^2) ≤ ‖d‖^2 := by
  have h := hasSum_sq_fourierCoeff (ContinuousMap.toLp (E := ℂ) 2 (@haarAddCircle P _) ℂ d)
  simp_rw [fourierCoeff_toLp] at h
  have hI : (∫ t : X, ‖(ContinuousMap.toLp (E := ℂ) 2 (@haarAddCircle P _) ℂ d) t‖^2 ∂haarAddCircle) =
      ∫ t : X, ‖d t‖^2 ∂haarAddCircle := by
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (@haarAddCircle P _) d] with t ht
    rw [ht]
  rw [hI] at h
  apply (sum_le_hasSum s (fun i _ => sq_nonneg _) h).trans
  apply le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (integrable_const (‖d‖^2)) (ae_of_all _ fun t => pow_le_pow_left₀ (norm_nonneg _) (d.norm_coe_le_norm t) 2))
  simp

/- A finite set controls the low frequencies by the uniform norm. On its
complement, Cauchy–Schwarz and Parseval control the sum by the derivative. -/
private theorem small_cost (K η : ℝ) (hK : 0 < K) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (f d : C(X,ℂ)), Along f d → ‖d‖ ≤ K →
      ‖f‖ ≤ δ → ∀ s, cost s f ≤ η := by
  classical
  have hs := (Real.summable_one_div_int_pow (p := 2)).2 (by decide)
  obtain ⟨u, hu⟩ := (summable_iff_vanishing_norm.1 hs) ((η/(2*K))^2) (by positivity)
  let v := insert (0:ℤ) u
  refine ⟨η/(2*(v.card+1)), by positivity, ?_⟩
  intro f d hd hdk hf s
  let lo := s ∩ v
  let hi := s \ v
  have split : cost s f = cost lo f + cost hi f := by
    have hdis : Disjoint lo hi := Finset.disjoint_left.2 fun i h1 h2 =>
      (Finset.mem_sdiff.1 h2).2 (Finset.mem_inter.1 h1).2
    have he : lo ∪ hi = s := by ext i; simp [lo,hi]; tauto
    unfold cost; rw [← Finset.sum_union hdis, he]
  have hl : cost lo f ≤ η/2 := by
    have hc : (lo.card:ℝ) ≤ v.card := by exact_mod_cast Finset.card_le_card (Finset.inter_subset_right (s₂:=v) (s₁:=s))
    calc
      _ ≤ ∑ _i ∈ lo, ‖f‖ := Finset.sum_le_sum fun i _ => cf_le _ _
      _ = (lo.card:ℝ)*‖f‖ := by simp [nsmul_eq_mul]
      _ ≤ (v.card+1:ℝ)*(η/(2*(v.card+1))) := mul_le_mul (by linarith) hf (norm_nonneg _) (by positivity)
      _ = _ := by field_simp
  have hhi {i} (hi' : i ∈ hi) : i ≠ 0 := by
    intro he; exact (Finset.mem_sdiff.1 hi').2 (by simp [v,he])
  have hv : Disjoint hi u := Finset.disjoint_left.2 fun i hi' hiu =>
    (Finset.mem_sdiff.1 hi').2 (Finset.mem_insert_of_mem hiu)
  have htail : (∑ i ∈ hi, (|(i:ℝ)|⁻¹)^2) ≤ (η/(2*K))^2 := by
    have ht := (hu hi hv).le
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg (fun i _ => by positivity))] at ht
    simpa [one_div, inv_pow, sq_abs] using ht
  have hS : cost hi f = ∑ i ∈ hi, |(i:ℝ)|⁻¹ * ‖cf i d‖ := by
    apply Finset.sum_congr rfl; intro i hi'
    rw [freq_deriv hd (hhi hi'), div_eq_inv_mul]
  have hsq := (Finset.sum_mul_sq_le_sq_mul_sq hi (fun i : ℤ => |(i:ℝ)|⁻¹) (fun i => ‖cf i d‖)).trans
    (mul_le_mul htail ((Parseval_bound d hi).trans (pow_le_pow_left₀ (norm_nonneg _) hdk 2))
      (Finset.sum_nonneg fun i _ => sq_nonneg _) (sq_nonneg _))
  rw [← hS] at hsq
  have hcalc : (η/(2*K))^2 * K^2 = (η/2)^2 := by field_simp
  rw [hcalc] at hsq
  have hle := (abs_le_of_sq_le_sq' hsq (by positivity)).2
  rw [split]; linarith

/- A primitive of the normalized cutoff has mean slope one. Its displacement
from the identity is bounded, and it is constant wherever the cutoff vanishes locally. -/
private noncomputable def cut (t : ℝ) := max 0 (Real.cos t - 1/2)
private theorem cut_cont : Continuous cut := continuous_const.max (Real.continuous_cos.sub continuous_const)
private theorem cut_period : Periodic cut P := fun t => by simp only [cut, Real.cos_periodic t]
private noncomputable def total := ∫ t in (0:ℝ)..P, cut t
private theorem total_pos : 0 < total := by
  apply (intervalIntegral.integral_pos_iff_support_of_nonneg_ae (f := cut) (a := 0) (b := P)
    (ae_of_all volume (fun x => le_max_left (0:ℝ) (Real.cos x-1/2))) (cut_cont.intervalIntegrable _ _)).2
  refine ⟨Ppos, (show 0 < volume (Ioo (0:ℝ) (Real.pi/3)) from
    (Measure.measure_Ioo_pos _).mpr (by positivity)).trans_le (measure_mono ?_)⟩
  intro y hy
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi hy.1.le (by linarith [Real.pi_pos] : Real.pi/3 ≤ Real.pi) hy.2
  rw [Real.cos_pi_div_three] at h
  refine ⟨(lt_of_lt_of_le (by linarith : 0 < Real.cos y - 1/2) (le_max_right _ _)).ne',hy.1,?_⟩
  dsimp [P]; linarith [hy.2,Real.pi_pos]

private noncomputable def slope (t : ℝ) := (P/total)*cut t
private noncomputable def stair (x : ℝ) := (P/total)*(∫ t in (0:ℝ)..x, cut t)
private theorem stair_deriv (x : ℝ) : HasDerivAt stair (slope x) x :=
  (intervalIntegral.integral_hasDerivAt_right (cut_cont.intervalIntegrable 0 x)
    cut_cont.stronglyMeasurable.stronglyMeasurableAtFilter cut_cont.continuousAt).const_mul _
private theorem stair_cont : Continuous stair := continuous_iff_continuousAt.mpr fun x => (stair_deriv x).continuousAt
private theorem slope_cont : Continuous slope := continuous_const.mul cut_cont
private theorem stair_bounds : ∃ B : ℝ, 0 < B ∧ ∀ s, |stair s-s| ≤ B ∧ |slope s| ≤ B := by
  have hp : Periodic (fun s => stair s-s) P := by
    intro s; dsimp [stair]
    rw [cut_period.intervalIntegral_add_eq_add 0 s (cut_cont.intervalIntegrable)]
    rw [zero_add]
    change P/total * ((∫ t in (0:ℝ)..s, cut t) + total) - (s+P) = _
    field_simp [total_pos.ne']; ring
  obtain ⟨b,hb⟩ := (hp.isBounded_of_continuous Ppos.ne' (stair_cont.sub continuous_id)).exists_norm_le
  refine ⟨|b| + P/total + 1, by have := total_pos; have := Ppos; positivity, fun s => ⟨?_,?_⟩⟩
  · have h := hb _ ⟨s,rfl⟩
    change |stair s-s| ≤ b at h
    linarith [le_abs_self b, div_pos Ppos total_pos]
  · have hc : cut s ≤ 1 := max_le (by norm_num) (by linarith [Real.cos_le_one s])
    have hc0 : 0 ≤ cut s := le_max_left _ _
    rw [slope, abs_of_nonneg (mul_nonneg (div_pos Ppos total_pos).le hc0)]
    nlinarith [mul_le_mul_of_nonneg_left hc (div_pos Ppos total_pos).le, abs_nonneg b]

private def Flat {E : Type*} (f : ℝ → E) (x : ℝ) : Prop := ∀ᶠ y in 𝓝 x, f y = f x
private theorem stair_flat {x : ℝ} (hx : Real.cos x < 1/2) : Flat stair x := by
  let s := {y : ℝ | Real.cos y < 1/2}
  have ho : IsOpen s := isOpen_lt Real.continuous_cos continuous_const
  have he : s.EqOn (fderiv ℝ stair) 0 := by
    intro y hy
    have hz : slope y = 0 := by rw [slope,cut,max_eq_left (sub_nonpos.mpr (le_of_lt hy)), mul_zero]
    rw [(stair_deriv y).hasFDerivAt.fderiv, hz]; simp
  have hopen := ho.isOpen_inter_preimage_of_fderiv_eq_zero
    (fun y _ => (stair_deriv y).differentiableAt.differentiableWithinAt) he {stair x}
  exact (show ∀ᶠ y in 𝓝 x, y ∈ s ∩ stair ⁻¹' {stair x} from hopen.mem_nhds ⟨hx,rfl⟩).mono fun _ hy => hy.2

private def RealAlong (u d : C(X,ℝ)) : Prop :=
  ∀ t : ℝ, HasDerivAt (fun x : ℝ => u (x:X)) (d (t:X)) t
private def Regular (u : C(X,ℝ)) := ∃ d, RealAlong u d
private noncomputable def bad (u : C(X,ℝ)) := {t : ℝ | ¬ Flat (fun y : ℝ => u (y:X)) t}
private def Refines (u v : C(X,ℝ)) := ∀ x y : X, u x = u y → v x = v y
private theorem bad_meas (u : C(X,ℝ)) : MeasurableSet (bad u) := by
  apply IsClosed.measurableSet
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro t ht
  have h : Flat (fun y : ℝ => u (y:X)) t := not_not.mp ht
  filter_upwards [h, eventually_eventually_nhds.mpr h] with x hx hx'
  exact fun hn => hn (hx'.mono fun y hy => hy.trans hx.symm)
private theorem bad_mono {u v} (h : Refines u v) : bad v ⊆ bad u := by
  intro t hn hu
  exact hn (hu.mono fun y hy => h _ _ hy)
private noncomputable abbrev μ := volume.restrict (Icc 0 P)

private noncomputable def modify (r a : ℝ) (u : C(X,ℝ)) : C(X,ℝ) :=
  ⟨fun x => (stair (r*u x+a)-a)/r,
    ((stair_cont.comp ((continuous_const.mul u.continuous).add continuous_const)).sub continuous_const).div_const _⟩
private noncomputable def ds (r a : ℝ) (u d : C(X,ℝ)) : C(X,ℝ) :=
  ⟨fun x => slope (r*u x+a)*d x,
    (slope_cont.comp ((continuous_const.mul u.continuous).add continuous_const)).mul d.continuous⟩
private theorem modify_deriv {u d} (h : RealAlong u d) {r : ℝ} (hr : 0 < r) (a : ℝ) :
    RealAlong (modify r a u) (ds r a u d) := by
  intro t
  have hh := (((stair_deriv _).comp t (((h t).const_mul r).add_const a)).sub_const a).div_const r
  convert hh using 1
  all_goals try rfl
  change slope _ * d _ = slope _ * (r * d _) / r
  field_simp
private theorem modify_ref (r a : ℝ) (u : C(X,ℝ)) : Refines u (modify r a u) := by
  intro x y h; dsimp [modify]; rw [h]
private theorem bad_disjoint (r : ℝ) (u : C(X,ℝ)) :
    Disjoint (bad (modify r 0 u)) (bad (modify r Real.pi u)) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have good (a : ℝ) (hcos : Real.cos (r*u (x:X)+a) < 1/2) : x ∉ bad (modify r a u) := by
    intro hn
    apply hn
    have hc : Continuous (fun t : ℝ => r*u (t:X)+a) :=
      (continuous_const.mul (u.continuous.comp (AddCircle.continuous_mk' P))).add continuous_const
    exact ((hc.continuousAt (x:=x)).tendsto.eventually (stair_flat hcos)).mono
      fun y hy => by dsimp [modify]; rw [hy]
  by_cases h : Real.cos (r*u (x:X)) < 1/2
  · exact good 0 (by simpa using h) hx
  · exact good Real.pi (by rw [Real.cos_add_pi]; linarith) hy

private theorem step {u : C(X,ℝ)} (hu : Regular u) {η : ℝ} (hη : 0 < η) :
    ∃ v : C(X,ℝ), Regular v ∧ Refines u v ∧ ‖v-u‖ ≤ η ∧
      (∀ s, cost s (embed (v-u)) ≤ η) ∧ μ.real (bad v) ≤ μ.real (bad u)/2 := by
  obtain ⟨d,hd⟩ := hu
  obtain ⟨B,hB,hBnd⟩ := stair_bounds
  let K := B*‖d‖+‖d‖+1
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨δ,hδ,hsmall⟩ := small_cost K η hK hη
  let r := B / min η δ
  have hr : 0 < r := div_pos hB (lt_min hη hδ)
  have hm (a : ℝ) : ‖modify r a u - u‖ ≤ min η δ := by
    apply ((modify r a u-u).norm_le (lt_min hη hδ).le).2
    intro x
    change |(stair (r*u x+a)-a)/r-u x| ≤ min η δ
    rw [div_sub' hr.ne',abs_div,abs_of_pos hr, div_le_iff₀ hr]
    rw [show stair (r*u x+a)-a-r*u x = stair (r*u x+a)-(r*u x+a) by ring]
    have he : min η δ * r = B := by dsimp [r]; field_simp [(lt_min hη hδ).ne']
    rw [he]; exact (hBnd _).1
  have hcost (a : ℝ) : ∀ s, cost s (embed (modify r a u-u)) ≤ η := by
    apply hsmall _ (embed (ds r a u d-d))
    · intro t
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ((modify_deriv hd hr a t).sub (hd t))
    · apply (embed_norm _).trans
      apply ((ds r a u d-d).norm_le hK.le).2
      intro x
      change ‖slope (r*u x+a)*d x-d x‖ ≤ K
      calc
        _ ≤ ‖slope (r*u x+a)*d x‖ + ‖d x‖ := norm_sub_le _ _
        _ ≤ B*‖d‖+‖d‖ := by
          rw [norm_mul]; exact add_le_add (mul_le_mul (hBnd _).2 (d.norm_coe_le_norm x) (norm_nonneg _) hB.le) (d.norm_coe_le_norm x)
        _ ≤ _ := by dsimp [K]; linarith
    · exact (embed_norm _).trans ((hm a).trans (min_le_right _ _))
  have hadd : μ.real (bad (modify r 0 u)) + μ.real (bad (modify r Real.pi u)) ≤ μ.real (bad u) := by
    rw [← measureReal_union (bad_disjoint r u) (bad_meas _)]
    exact measureReal_mono (union_subset (bad_mono (modify_ref _ _ _)) (bad_mono (modify_ref _ _ _)))
  have hchoice : ∃ a : ℝ, μ.real (bad (modify r a u)) ≤ μ.real (bad u)/2 := by
    by_cases h : μ.real (bad (modify r 0 u)) ≤ μ.real (bad u)/2
    · exact ⟨0,h⟩
    · exact ⟨Real.pi,by linarith⟩
  obtain ⟨a,ha⟩ := hchoice
  exact ⟨_, ⟨_,modify_deriv hd hr a⟩, modify_ref _ _ _, (hm a).trans (min_le_left _ _), hcost a, ha⟩

/- The bad measure halves at each step. Every later map preserves all equalities
of the preceding one, so the uniform limit is locally constant on the growing good sets. -/
private theorem approximate_real (u : C(X,ℝ)) (hu : Regular u) {η : ℝ} (hη : 0 < η) :
    ∃ v : C(X,ℝ), (∀ᵐ t ∂μ, Flat (fun y : ℝ => v (y:X)) t) ∧
      ∀ s, cost s (embed (v-u)) ≤ η := by
  classical
  let err := fun n : ℕ => (η/2)*(1/2 : ℝ)^n
  have herr n : 0 < err n := by dsimp [err]; positivity
  have hsum : HasSum err η := by
    have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left (η/2)
    convert hg using 1 <;> try rfl
    norm_num
  let U := {v : C(X,ℝ) // Regular v}
  have hh (n : ℕ) (v : U) : ∃ w : U, Refines v.val w.val ∧ ‖w.val-v.val‖ ≤ err n ∧
      (∀ s, cost s (embed (w.val-v.val)) ≤ err n) ∧ μ.real (bad w.val) ≤ μ.real (bad v.val)/2 := by
    obtain ⟨w,hw,h⟩ := step v.property (herr n)
    exact ⟨⟨w,hw⟩,h⟩
  let seq : ℕ → U := Nat.rec ⟨u,hu⟩ (fun n v => (hh n v).choose)
  let v := fun n => (seq n).val
  have hv0 : v 0 = u := rfl
  have hv n : Refines (v n) (v (n+1)) ∧ ‖v (n+1)-v n‖ ≤ err n ∧
      (∀ s, cost s (embed (v (n+1)-v n)) ≤ err n) ∧ μ.real (bad (v (n+1))) ≤ μ.real (bad (v n))/2 :=
    (hh n (seq n)).choose_spec
  have hc : CauchySeq v := cauchySeq_of_dist_le_of_summable err
    (fun n => by rw [dist_comm,dist_eq_norm]; exact (hv n).2.1) hsum.summable
  obtain ⟨limit,hlim⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨limit, ?_, ?_⟩
  · have hdec n : μ.real (bad (v n)) ≤ μ.real (bad u)*(1/2:ℝ)^n := by
      induction n with
      | zero => simp [hv0]
      | succ n ih => rw [pow_succ, ← mul_assoc]; linarith [(hv n).2.2.2]
    have hall : μ.real (⋂ n, bad (v n)) = 0 := by
      apply le_antisymm _ measureReal_nonneg
      have ht : Tendsto (fun n : ℕ => μ.real (bad u)*(1/2:ℝ)^n) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (μ.real (bad u))
      exact ge_of_tendsto' ht (fun n => (measureReal_mono (iInter_subset _ n)).trans (hdec n))
    have hae : ∀ᵐ t ∂μ, t ∉ ⋂ n, bad (v n) := by
      rw [ae_iff]
      convert (measureReal_eq_zero_iff (by finiteness)).mp hall using 2
      ext z
      simp only [mem_ofPred_eq, not_not]
    filter_upwards [hae] with t ht
    simp only [mem_iInter,not_forall, bad,mem_ofPred_eq,not_not] at ht
    obtain ⟨n,hn⟩ := ht
    apply hn.mono
    intro y hy
    have hnext (k : ℕ) (hk : n ≤ k) : v k (y:X) = v k (t:X) := by
      induction k, hk using Nat.le_induction with
      | base => exact hy
      | succ k hk ih => exact (hv k).1 _ _ ih
    exact tendsto_nhds_unique_of_eventuallyEq
      ((continuous_eval_const (F := C(X,ℝ)) (y:X)).continuousAt.tendsto.comp hlim)
      ((continuous_eval_const (F := C(X,ℝ)) (t:X)).continuousAt.tendsto.comp hlim)
      (eventually_atTop.2 ⟨n,hnext⟩)
  · intro s
    have hpart n : cost s (embed (v n-u)) ≤ ∑ j ∈ Finset.range n, err j := by
      induction n with
      | zero => simp [hv0,cost]
      | succ n ih =>
        have he : v (n+1)-u = (v (n+1)-v n)+(v n-u) := by abel
        rw [he, map_add, Finset.sum_range_succ]
        linarith [cost_add s (embed (v (n+1)-v n)) (embed (v n-u)),(hv n).2.2.1 s]
    apply le_of_tendsto' ((cost_cont s).continuousAt.tendsto.comp (embed.continuous.continuousAt.tendsto.comp
      (hlim.sub_const u)))
    exact fun n => (hpart n).trans (sum_le_hasSum _ (fun j _ => (herr j).le) hsum)

private theorem approximate_C1 {p d : C(X,ℂ)} (hd : Along p d) {η : ℝ} (hη : 0 < η) :
    ∃ g : C(X,ℂ), (∀ᵐ t ∂μ, Flat (fun y : ℝ => g (y:X)) t) ∧ ∀ s, cost s (g-p) ≤ 2*η := by
  let R := Complex.reCLM.compLeftContinuous ℝ X
  let J := Complex.imCLM.compLeftContinuous ℝ X
  have hR : Regular (R p) := ⟨R d,fun t => Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd t)⟩
  have hJ : Regular (J p) := ⟨J d,fun t => Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd t)⟩
  obtain ⟨v,hv,hev⟩ := approximate_real _ hR hη
  obtain ⟨w,hw,hew⟩ := approximate_real _ hJ hη
  let g := embed v + Complex.I • embed w
  refine ⟨g,?_,?_⟩
  · filter_upwards [hv,hw] with t ht ht'
    exact (ht.and ht').mono fun y hy => by
      change (v (y:X):ℂ) + Complex.I * (w (y:X):ℂ) = _
      change v (y:X) = v (t:X) ∧ w (y:X) = w (t:X) at hy
      rw [hy.1,hy.2]; rfl
  · intro s
    have hp : p = embed (R p) + Complex.I • embed (J p) := by
      ext x; change p x = ((p x).re:ℂ) + Complex.I * ((p x).im:ℂ)
      simpa only [mul_comm Complex.I] using (Complex.re_add_im (p x)).symm
    have he : g-p = embed (v-R p) + Complex.I • embed (w-J p) := by
      change embed v + Complex.I • embed w - p = _
      rw [map_sub,map_sub,smul_sub]; nth_rw 1 [hp]; abel
    have hI (f : C(X,ℂ)) : cost s (Complex.I • f) = cost s f := by
      simp only [cost,map_smul,norm_smul, Complex.norm_I,one_mul]
    rw [he]
    have h := cost_add s (embed (v-R p)) (Complex.I • embed (w-J p))
    rw [hI] at h
    linarith [hev s, hew s]

private noncomputable def trig (s : Finset ℤ) (a : ℤ → ℂ) : C(X,ℂ) :=
  ∑ k ∈ s, a k • fourier k
private theorem trig_cf (s : Finset ℤ) (a : ℤ → ℂ) (n : ℤ) :
    cf n (trig s a) = if n ∈ s then a n else 0 := by
  classical
  simp only [trig,map_sum,map_smul]
  have he (k : ℤ) : cf n (fourier k) = if n=k then 1 else 0 := by
    change fourierCoeff (T:=P) (fourier k) n = _
    rw [fourierCoeff_fourier,Pi.single_apply]
  simp only [he, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
private theorem trig_diff (s : Finset ℤ) (a : ℤ → ℂ) :
    ∃ d : C(X,ℂ), Along (trig s a) d := by
  let c := fun k : ℤ => 2 * (Real.pi:ℂ) * Complex.I * k / (P:ℂ)
  refine ⟨trig s (fun k => a k*c k), fun t => ?_⟩
  have h := HasDerivAt.fun_sum (u := s) (fun k _ =>
    (hasDerivAt_fourier P k t).const_mul (a k))
  simpa only [trig, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, c, mul_assoc] using h

private theorem poly_approx (f : C(X,ℂ)) (hs : Summable (fun n => ‖cf n f‖)) {η : ℝ} (hη : 0 < η) :
    ∃ p d : C(X,ℂ), Along p d ∧ ∀ s, cost s (f-p) ≤ η := by
  classical
  obtain ⟨u,hu⟩ := summable_iff_vanishing_norm.1 hs η hη
  let p := trig u (fun k => cf k f)
  obtain ⟨d,hd⟩ := trig_diff u (fun k => cf k f)
  refine ⟨p,d,hd,fun s => ?_⟩
  have he : cost s (f-p) = ∑ k ∈ s \ u, ‖cf k f‖ := by
    rw [← Finset.filter_notMem_eq_sdiff, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hu : i ∈ u <;> simp [p, map_sub, trig_cf, hu]
  rw [he]
  have hdis : Disjoint (s \ u) u := Finset.disjoint_left.2 fun i hi h => (Finset.mem_sdiff.mp hi).2 h
  have h := (hu _ hdis).le
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))] using h

end OMA.S_mo_262295

open MeasureTheory AddCircle OMA.S_mo_262295 in
theorem OMA.solution : type_of% @OMA.S_mo_262295.main := by
  intro f hf hs ε hε
  let F : C(X,ℂ) := ⟨f,hf⟩
  let : Fact (0 < P) := ⟨Ppos⟩
  have hη : 0 < ε/4 := by positivity
  obtain ⟨p,d,hd,hp⟩ := poly_approx F hs hη
  obtain ⟨g,hflat,hg⟩ := approximate_C1 hd hη
  have hcost (s) : cost s (F-g) ≤ 3*(ε/4) := by
    have he : F-g = (F-p) + -(g-p) := by abel
    rw [he]
    have h := cost_add s (F-p) (-(g-p))
    rw [cost_neg] at h; linarith [hp s,hg s]
  have hs' : Summable (fun n => ‖cf n (F-g)‖) := summable_of_sum_le (fun _ => norm_nonneg _) hcost
  have hsg : Summable (fun n => cf n g) := by
    have hF : Summable (fun n => cf n F) := hs.of_norm
    have := hF.sub hs'.of_norm
    apply this.congr; intro n; simp [map_sub]
  refine ⟨g,g.continuous,hsg.norm,?_,?_⟩
  · filter_upwards [hflat] with t ht
    exact (hasDerivAt_const t (g (t:X))).congr_of_eventuallyEq ht
  · exact (Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) hcost).trans_lt (by linarith)

