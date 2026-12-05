import OMAStatements.S_mo_337540
import Mathlib

namespace OMA.P250b

/-- forget the last coordinate -/
noncomputable def pr (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 => y i.castSucc)

lemma pr_apply (y : EuclideanSpace ℝ (Fin 4)) (i : Fin 3) : pr y i = y i.castSucc := rfl

lemma continuous_pr : Continuous pr := by
  unfold pr
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => (PiLp.continuous_apply 2 _ _).comp continuous_id)

lemma norm_pr_le (y : EuclideanSpace ℝ (Fin 4)) : ‖pr y‖ ≤ ‖y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_castSucc (fun i : Fin 4 => ‖y i‖ ^ 2)]
  simp only [pr_apply]
  have : 0 ≤ ‖y (Fin.last 3)‖ ^ 2 := by positivity
  linarith

lemma pr_sub (y z : EuclideanSpace ℝ (Fin 4)) : pr z - pr y = pr (z - y) := by
  ext i; simp [pr_apply]

/-- the domain -/
def Xs : Set (EuclideanSpace ℝ (Fin 4)) := {y | 1 < ‖pr y‖ * y (Fin.last 3)}

noncomputable def lift (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp x) t)

lemma pr_lift (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : pr (lift x t) = x := by
  ext i; simp [pr_apply, lift]

lemma lift_last (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : lift x t (Fin.last 3) = t := by
  show Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp x) t (Fin.last 3) = t
  exact Fin.snoc_last _ _

lemma lift_pr (y : EuclideanSpace ℝ (Fin 4)) : lift (pr y) (y (Fin.last 3)) = y := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact lift_last _ _
  · simp [lift, pr_apply]

lemma isOpen_Xs : IsOpen Xs :=
  isOpen_lt continuous_const
    ((continuous_norm.comp continuous_pr).mul (PiLp.continuous_apply 2 _ _))

lemma isConnected_Xs : IsConnected Xs := by
  have hS : IsConnected (({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) ×ˢ Set.Ioi (0:ℝ)) := by
    refine (isConnected_compl_singleton_of_one_lt_rank ?_ 0).prod isConnected_Ioi
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace]; norm_num
  have himg : (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => lift p.1 (1 / ‖p.1‖ + p.2)) ''
      (({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) ×ˢ Set.Ioi (0:ℝ)) = Xs := by
    ext y
    constructor
    · rintro ⟨⟨x, u⟩, ⟨hx, hu⟩, rfl⟩
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_Ioi] at hx hu
      have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
      show 1 < ‖pr _‖ * _
      rw [pr_lift, lift_last, mul_add, mul_one_div_cancel hn.ne']
      have := mul_pos hn hu
      linarith
    · intro hy
      have hy' : 1 < ‖pr y‖ * y (Fin.last 3) := hy
      have hn : 0 < ‖pr y‖ := by
        by_contra h
        have : ‖pr y‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
        rw [this, zero_mul] at hy'; linarith
      refine ⟨⟨pr y, y (Fin.last 3) - 1 / ‖pr y‖⟩, ⟨?_, ?_⟩, ?_⟩
      · simpa using hn.ne'
      · show 0 < y (Fin.last 3) - 1 / ‖pr y‖
        rw [sub_pos, div_lt_iff₀ hn]; linarith
      · simp only
        rw [add_sub_cancel, lift_pr]
  rw [← himg]
  refine hS.image _ ?_
  have hc : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ =>
      (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp p.1) (1 / ‖p.1‖ + p.2)))
      (({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) ×ˢ Set.Ioi (0:ℝ)) := by
    refine ContinuousOn.finSnoc ?_ ?_
    · exact ((PiLp.continuous_ofLp 2 _).comp continuous_fst).continuousOn
    · refine ContinuousOn.add ?_ continuous_snd.continuousOn
      refine ContinuousOn.div continuousOn_const
        (continuous_norm.comp continuous_fst).continuousOn ?_
      rintro ⟨x, u⟩ ⟨hx, -⟩
      simpa using hx
  exact (PiLp.continuous_toLp 2 _).comp_continuousOn hc

lemma lip (c : ℝ) (hc : 0 < c) :
    LipschitzWith (Real.toNNReal (1 / c ^ 2))
      (fun x : EuclideanSpace ℝ (Fin 3) => 1 / max ‖x‖ c) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  have ha : c ≤ max ‖a‖ c := le_max_right _ _
  have hb : c ≤ max ‖b‖ c := le_max_right _ _
  have ha0 : 0 < max ‖a‖ c := lt_of_lt_of_le hc ha
  have hb0 : 0 < max ‖b‖ c := lt_of_lt_of_le hc hb
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, div_sub_div _ _ ha0.ne' hb0.ne',
    abs_div, abs_of_pos (mul_pos ha0 hb0)]
  have h1 : |1 * max ‖b‖ c - max ‖a‖ c * 1| ≤ dist a b := by
    rw [one_mul, mul_one, abs_sub_comm]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [dist_eq_norm]
    exact abs_norm_sub_norm_le a b
  have h2 : c ^ 2 ≤ max ‖a‖ c * max ‖b‖ c := by
    rw [sq]; exact mul_le_mul ha hb hc.le ha0.le
  rw [div_le_iff₀ (mul_pos ha0 hb0)]
  calc |1 * max ‖b‖ c - max ‖a‖ c * 1| ≤ dist a b := h1
    _ = 1 / c ^ 2 * dist a b * c ^ 2 := by field_simp
    _ ≤ 1 / c ^ 2 * dist a b * (max ‖a‖ c * max ‖b‖ c) := by
        apply mul_le_mul_of_nonneg_left h2; positivity

lemma lipDom_Xs : OMA.S_mo_337540.IsLipschitzDomain Xs := by
  refine ⟨isOpen_Xs, isConnected_Xs, ?_⟩
  intro y hy
  rw [isOpen_Xs.frontier_eq] at hy
  have hcl : y ∈ {y : EuclideanSpace ℝ (Fin 4) | 1 ≤ ‖pr y‖ * y (Fin.last 3)} :=
    closure_lt_subset_le continuous_const
      ((continuous_norm.comp continuous_pr).mul (PiLp.continuous_apply 2 _ _)) hy.1
  have hcl' : 1 ≤ ‖pr y‖ * y (Fin.last 3) := hcl
  have hn : 0 < ‖pr y‖ := by
    by_contra h
    have : ‖pr y‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [this, zero_mul] at hcl'; linarith
  set c := ‖pr y‖ / 2 with hcdef
  have hc : 0 < c := by positivity
  refine ⟨c, hc, fun x => 1 / max ‖x‖ c, Real.toNNReal (1 / c ^ 2), lip c hc,
    LinearIsometryEquiv.refl ℝ _, ?_⟩
  ext z
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, LinearIsometryEquiv.coe_refl, id]
  constructor
  · rintro ⟨hz, hzb⟩
    refine ⟨?_, hzb⟩
    have hz' : 1 < ‖pr z‖ * z (Fin.last 3) := hz
    have hd : ‖pr z - pr y‖ < c := by
      rw [pr_sub]; exact lt_of_le_of_lt (norm_pr_le _) (by simpa [dist_eq_norm] using hzb)
    have hpz : c < ‖pr z‖ := by
      have := norm_sub_norm_le (pr y) (pr z)
      rw [norm_sub_rev] at this
      linarith
    have hm : max ‖pr z‖ c = ‖pr z‖ := max_eq_left hpz.le
    show 1 / max ‖pr z‖ c < z (Fin.last 3)
    rw [hm, div_lt_iff₀ (hc.trans hpz)]; linarith
  · rintro ⟨hz, hzb⟩
    refine ⟨?_, hzb⟩
    have hd : ‖pr z - pr y‖ < c := by
      rw [pr_sub]; exact lt_of_le_of_lt (norm_pr_le _) (by simpa [dist_eq_norm] using hzb)
    have hpz : c < ‖pr z‖ := by
      have := norm_sub_norm_le (pr y) (pr z)
      rw [norm_sub_rev] at this
      linarith
    have hm : max ‖pr z‖ c = ‖pr z‖ := max_eq_left hpz.le
    have hz' : 1 / max ‖pr z‖ c < z (Fin.last 3) := hz
    show 1 < ‖pr z‖ * z (Fin.last 3)
    rw [hm, div_lt_iff₀ (hc.trans hpz)] at hz'; linarith

lemma image_Xs : pr '' Xs = {0}ᶜ := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩ h
    have hy' : 1 < ‖pr y‖ * y (Fin.last 3) := hy
    simp only [Set.mem_singleton_iff] at h
    rw [h, norm_zero, zero_mul] at hy'; linarith
  · intro hx
    have hn : 0 < ‖x‖ := norm_pos_iff.2 (by simpa using hx)
    refine ⟨lift x (2 / ‖x‖), ?_, pr_lift _ _⟩
    show 1 < ‖pr _‖ * _
    rw [pr_lift, lift_last, mul_div_cancel₀ _ hn.ne']; norm_num

lemma not_lipDom : ¬ OMA.S_mo_337540.IsLipschitzDomain ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := by
  rintro ⟨-, -, h⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ frontier ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [frontier_compl, frontier, closure_singleton, interior_singleton]; simp
  obtain ⟨r, hr, F, K, -, Q, hQ⟩ := h 0 h0
  set e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (Fin.last 2) 1
  set q : EuclideanSpace ℝ (Fin 3) := Q.symm (-(r / 2) • e)
  have hQq : Q q = -(r / 2) • e := by simp [q]
  have hqn : ‖q‖ = r / 2 := by
    simp only [q, LinearIsometryEquiv.norm_map, norm_smul, e, EuclideanSpace.norm_single,
      norm_one, mul_one, norm_neg, Real.norm_eq_abs]
    exact abs_of_pos (by positivity)
  have hqb : q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r := by
    rw [mem_ball_zero_iff, hqn]; linarith
  have hq0 : q ≠ 0 := by
    intro h; rw [h, norm_zero] at hqn; linarith
  have hq : q ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) ∩ Metric.ball 0 r := ⟨hq0, hqb⟩
  have h0b : (0 : EuclideanSpace ℝ (Fin 3)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r :=
    Metric.mem_ball_self hr
  rw [hQ] at hq
  have hn0 : (0 : EuclideanSpace ℝ (Fin 3)) ∉
      {y | F (WithLp.toLp 2 fun i : Fin 2 => Q y i.castSucc) < Q y (Fin.last 2)} ∩
        Metric.ball 0 r := by
    rw [← hQ]; simp
  have hq1 := hq.1
  simp only [Set.mem_setOf_eq, hQq] at hq1
  apply hn0
  refine ⟨?_, h0b⟩
  have e1 : (WithLp.toLp 2 fun i : Fin 2 => ((-(r / 2) • e) i.castSucc)) =
      (WithLp.toLp 2 fun _ : Fin 2 => (0:ℝ)) := by
    ext i
    fin_cases i <;> simp [e]
  have e2 : (-(r / 2) • e) (Fin.last 2) = -(r / 2) := by simp [e]
  rw [e1, e2] at hq1
  have hz : (WithLp.toLp 2 fun i : Fin 2 => (Q 0) i.castSucc) =
      (WithLp.toLp 2 fun _ : Fin 2 => (0:ℝ)) := by
    ext i; simp
  have hz2 : (Q 0) (Fin.last 2) = 0 := by simp
  show F (WithLp.toLp 2 fun i : Fin 2 => (Q 0) i.castSucc) < (Q 0) (Fin.last 2)
  rw [hz, hz2]
  linarith

end OMA.P250b

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337540.main) := by
  intro h
  let W : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of fun i j => if i = j.castSucc then 1 else 0
  have hW : W.transpose * W = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]
  have key := h 3 2 (by norm_num) (by norm_num) OMA.P250b.Xs OMA.P250b.lipDom_Xs W hW
  have hf : (fun x : EuclideanSpace ℝ (Fin (3 + 1)) =>
      (WithLp.toLp 2 (W.transpose.mulVec (WithLp.ofLp x)) : EuclideanSpace ℝ (Fin (2 + 1)))) =
      OMA.P250b.pr := by
    funext x
    ext j
    fin_cases j <;> simp [W, Matrix.mulVec, dotProduct, Fin.sum_univ_four, OMA.P250b.pr_apply]
  rw [hf, OMA.P250b.image_Xs] at key
  exact OMA.P250b.not_lipDom key
