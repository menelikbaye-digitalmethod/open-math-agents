import OMAStatements.S_mo_70275
import Mathlib

namespace MO70275
open MeasureTheory ProbabilityTheory Filter Asymptotics OMA.S_mo_70275

abbrev Ω := ℕ → Fin 3

noncomputable def μ3 : Measure (Fin 3) := (PMF.uniformOfFintype (Fin 3)).toMeasure
instance : IsProbabilityMeasure μ3 := by unfold μ3; infer_instance

noncomputable def P : Measure Ω := Measure.infinitePi (fun _ : ℕ => μ3)
instance : IsProbabilityMeasure P := by unfold P; infer_instance

/-- `ξ = +1` with probability `2/3`, `-1` with probability `1/3`. -/
def g (k : Fin 3) : ℝ := if k = 2 then -1 else 1

/-- `X_i = ξ_i ξ_{i+1}`: a 1-dependent stationary `±1` sequence. -/
def X (i : ℕ) (ω : Ω) : ℝ := g (ω i) * g (ω (i + 1))

lemma g_sq (k : Fin 3) : g k * g k = 1 := by unfold g; split_ifs <;> norm_num
lemma g_pm (k : Fin 3) : g k = 1 ∨ g k = -1 := by unfold g; split_ifs <;> simp
lemma abs_g (k : Fin 3) : |g k| ≤ 1 := by unfold g; split_ifs <;> norm_num

lemma meas_coord (k : ℕ) : Measurable (fun ω : Ω => ω k) := measurable_pi_apply k
lemma meas_gk (k : ℕ) : Measurable (fun ω : Ω => g (ω k)) :=
  (Measurable.of_discrete (f := g)).comp (meas_coord k)
lemma meas_X (i : ℕ) : Measurable (X i) := (meas_gk i).mul (meas_gk (i + 1))

lemma X_pm (i : ℕ) (ω : Ω) : X i ω = 1 ∨ X i ω = -1 := by
  unfold X
  rcases g_pm (ω i) with h1 | h1 <;> rcases g_pm (ω (i + 1)) with h2 | h2 <;>
    simp [h1, h2]

lemma integrable_bdd {f : Ω → ℝ} (hf : Measurable f) (C : ℝ) (h : ∀ ω, |f ω| ≤ C) :
    Integrable f P :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using h ω)

lemma int_gk (k : ℕ) : Integrable (fun ω : Ω => g (ω k)) P :=
  integrable_bdd (meas_gk k) 1 (fun ω => abs_g _)

lemma iindep : iIndepFun (fun (i : ℕ) (ω : Ω) => ω i) P :=
  iIndepFun_infinitePi (P := fun _ : ℕ => μ3) (X := fun _ (b : Fin 3) => b)
    (fun _ => measurable_id)

lemma E_g (k : ℕ) : ∫ ω, g (ω k) ∂P = 1 / 3 := by
  have hmap : Measure.map (fun ω : Ω => ω k) P = μ3 := Measure.infinitePi_map_eval _ k
  have h := integral_map (μ := P) (meas_coord k).aemeasurable
    (f := g) (Measurable.of_discrete.aestronglyMeasurable)
  rw [hmap] at h
  rw [← h, integral_fintype Integrable.of_finite]
  simp [μ3, Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply, Fin.sum_univ_three, g]

lemma E_gg {a b : ℕ} (hab : a ≠ b) :
    ∫ ω, g (ω a) * g (ω b) ∂P = 1 / 9 := by
  have hi : IndepFun (fun ω : Ω => ω a) (fun ω : Ω => ω b) P := iindep.indepFun hab
  have hi2 : IndepFun (fun ω : Ω => g (ω a)) (fun ω : Ω => g (ω b)) P :=
    hi.comp (Measurable.of_discrete (f := g)) (Measurable.of_discrete (f := g))
  have := hi2.integral_mul_eq_mul_integral (int_gk a).aestronglyMeasurable
    (int_gk b).aestronglyMeasurable
  simp only [Pi.mul_apply] at this
  rw [this, E_g, E_g]; norm_num

lemma E_X (i : ℕ) : ∫ ω, X i ω ∂P = 1 / 9 := E_gg (by omega)

/-- telescoping: `∏_{i<n} ξ_i ξ_{i+1} = ξ_0 ξ_n` -/
lemma prod_X (n : ℕ) (ω : Ω) :
    ∏ i ∈ Finset.range n, X i ω = g (ω 0) * g (ω n) := by
  induction n with
  | zero => simp [g_sq]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    unfold X
    have := g_sq (ω n)
    calc g (ω 0) * g (ω n) * (g (ω n) * g (ω (n + 1)))
        = g (ω 0) * g (ω (n + 1)) * (g (ω n) * g (ω n)) := by ring
      _ = _ := by rw [this, mul_one]

lemma P_n {n : ℕ} (hn : 1 ≤ n) : ∫ ω, ∏ i ∈ Finset.range n, X i ω ∂P = 1 / 9 := by
  simp_rw [prod_X]
  exact E_gg (by omega)

/-- `X 0` and `X j` are independent for `j ≥ 2` -/
lemma E_X0Xj {j : ℕ} (hj : 2 ≤ j) : ∫ ω, X 0 ω * X j ω ∂P = 1 / 81 := by
  have hd : Disjoint ({0, 1} : Finset ℕ) {j, j + 1} := by
    rw [Finset.disjoint_left]; intro a ha hb; simp at ha hb; omega
  have h := iindep.indepFun_finset {0, 1} {j, j + 1} hd (fun i => meas_coord i)
  let F0 : (({0, 1} : Finset ℕ) → Fin 3) → ℝ := fun t =>
    g (t ⟨0, by simp⟩) * g (t ⟨1, by simp⟩)
  let Fj : (({j, j + 1} : Finset ℕ) → Fin 3) → ℝ := fun t =>
    g (t ⟨j, by simp⟩) * g (t ⟨j + 1, by simp⟩)
  have mF0 : Measurable F0 :=
    ((Measurable.of_discrete (f := g)).comp
      (measurable_pi_apply (⟨0, by simp⟩ : ({0, 1} : Finset ℕ)))).mul
      ((Measurable.of_discrete (f := g)).comp
        (measurable_pi_apply (⟨1, by simp⟩ : ({0, 1} : Finset ℕ))))
  have mFj : Measurable Fj :=
    ((Measurable.of_discrete (f := g)).comp
      (measurable_pi_apply (⟨j, by simp⟩ : ({j, j + 1} : Finset ℕ)))).mul
      ((Measurable.of_discrete (f := g)).comp
        (measurable_pi_apply (⟨j + 1, by simp⟩ : ({j, j + 1} : Finset ℕ))))
  have h2 := h.comp mF0 mFj
  have e0 : (F0 ∘ fun (ω : Ω) (i : ({0, 1} : Finset ℕ)) => ω i) = X 0 := rfl
  have ej : (Fj ∘ fun (ω : Ω) (i : ({j, j + 1} : Finset ℕ)) => ω i) = X j := rfl
  rw [e0, ej] at h2
  have := h2.integral_mul_eq_mul_integral (meas_X 0).aestronglyMeasurable
    (meas_X j).aestronglyMeasurable
  simp only [Pi.mul_apply] at this
  rw [this, E_X, E_X]; norm_num

lemma rho_eq {j : ℕ} (hj : 2 ≤ j) : rho P X j = 0 := by
  unfold rho; rw [E_X0Xj hj, E_X, E_X]; norm_num

/-- shift invariance of the product measure -/
def sh (ω : Ω) : Ω := fun k => ω (k + 1)

lemma meas_sh : Measurable sh := measurable_pi_lambda _ fun k => meas_coord (k + 1)

lemma map_sh : Measure.map sh P = P := by
  unfold P
  refine Measure.eq_infinitePi _ (fun s t ht => ?_)
  rw [Measure.map_apply meas_sh (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  let e : ℕ ↪ ℕ := ⟨fun k => k + 1, fun a b h => by simpa using h⟩
  have hpre : sh ⁻¹' (Set.pi (↑s) t) = Set.pi (↑(s.map e)) (fun j => t (j - 1)) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.coe_map, Set.mem_image, Finset.mem_coe,
      forall_exists_index, and_imp, sh]
    constructor
    · rintro h _ i hi rfl
      have := h i hi
      show ω (i + 1) ∈ t (i + 1 - 1)
      simpa using this
    · intro h i hi
      have := h (e i) i hi rfl
      change ω (i + 1) ∈ t (i + 1 - 1) at this
      simpa using this
  have hpi := Measure.infinitePi_pi (μ := fun _ : ℕ => μ3) (s := s.map e)
    (t := fun j => t (j - 1)) (fun i _ => ht _)
  rw [hpre, hpi, Finset.prod_map]
  rfl

lemma stationary :
    Measure.map (fun ω i => X (i + 1) ω) P = Measure.map (fun ω i => X i ω) P := by
  have mXf : Measurable (fun (ω : Ω) (i : ℕ) => X i ω) := measurable_pi_lambda _ meas_X
  have : (fun (ω : Ω) (i : ℕ) => X (i + 1) ω) = (fun (ω : Ω) (i : ℕ) => X i ω) ∘ sh := rfl
  rw [this, ← Measure.map_map mXf meas_sh, map_sh]

lemma prob_one (i : ℕ) : P.real {ω | X i ω = 1} = 5 / 9 := by
  have hs : MeasurableSet {ω | X i ω = 1} := meas_X i (measurableSet_singleton 1)
  have hpt : X i = fun ω => 2 * ({ω | X i ω = 1} : Set Ω).indicator (1 : Ω → ℝ) ω - 1 := by
    funext ω
    rcases X_pm i ω with h | h
    · simp [Set.indicator, h]; norm_num
    · simp [Set.indicator, h]; norm_num
  have hE := E_X i
  rw [hpt, integral_sub, integral_const_mul, integral_indicator_one hs] at hE
  · simp at hE; linarith
  · exact ((integrable_const (1 : ℝ)).indicator hs).const_mul 2
  · exact integrable_const _

theorem disproof : ¬ (type_of% @OMA.S_mo_70275.main) := by
  intro h
  have hrho : rho P X =O[atTop] fun j : ℕ => Real.exp (-1 * j) := by
    have hev : rho P X =ᶠ[atTop] (fun _ => (0 : ℝ)) :=
      eventually_atTop.2 ⟨2, fun j hj => rho_eq hj⟩
    exact hev.trans_isBigO (isBigO_zero _ _)
  obtain ⟨lam, hlam, c, hc, hprod⟩ := h Ω P X (5 / 9) meas_X X_pm stationary (by norm_num)
    (by norm_num) prob_one ⟨1, one_pos, hrho⟩
  · -- `c n = 8/9` for every `n ≥ 1`, contradicting `c → 0`
    have hcn : ∀ n, 1 ≤ n → c n = 8 / 9 := by
      intro n hn
      have h1 := hprod n
      have h2 := hprod (n + 1)
      rw [P_n hn] at h1
      rw [P_n (by omega), Finset.prod_range_succ, ← h1] at h2
      linarith
    have hto : Tendsto c atTop (nhds 0) := by
      refine hc.trans_tendsto ?_
      have : Tendsto (fun n : ℕ => -lam * (n : ℝ)) atTop atBot :=
        (tendsto_natCast_atTop_atTop).const_mul_atTop_of_neg (by linarith)
      exact Real.tendsto_exp_atBot.comp this
    have hev : ∀ᶠ n in atTop, c n = 8 / 9 := eventually_atTop.2 ⟨1, hcn⟩
    have := tendsto_nhds_unique (hto.congr' hev) tendsto_const_nhds
    norm_num at this

end MO70275

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_70275.main) := MO70275.disproof
