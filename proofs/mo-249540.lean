import OMAStatements.S_mo_249540
import Mathlib

namespace MO249540

open Metric Filter Topology

lemma opbound {n m : ℕ} (L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (Λ₀ : ℝ)
    (R : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (A B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hc : ‖A - B‖ * ‖R‖ ≤ 1/2) (hR : ∀ u, A (R u) = u) (w : EuclideanSpace ℝ (Fin n))
    (hΛv : ∀ v, L (B v) = -(Λ₀ * (2 * inner ℝ w v))) :
    ‖L‖ ≤ 4 * |Λ₀| * ‖R‖ * ‖w‖ := by
  have h1 : ‖L‖ ≤ 2 * |Λ₀| * ‖R‖ * ‖w‖ + ‖L‖ * (1/2) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    have hu : u = B (R u) + (A - B) (R u) := by
      first | (rw [ContinuousLinearMap.sub_apply, hR]; abel) | simp [hR]
    have hsplit : L u = -(Λ₀ * (2 * inner ℝ w (R u))) + L ((A - B) (R u)) := by
      conv_lhs => rw [hu]
      rw [map_add, hΛv]
    rw [hsplit]
    have a1 : |inner ℝ w (R u)| ≤ ‖w‖ * ‖R u‖ := abs_real_inner_le_norm _ _
    have a2 : ‖R u‖ ≤ ‖R‖ * ‖u‖ := R.le_opNorm u
    have a3 : ‖L ((A - B) (R u))‖ ≤ ‖L‖ * ‖(A - B) (R u)‖ := L.le_opNorm _
    have a4 : ‖(A - B) (R u)‖ ≤ ‖A - B‖ * ‖R u‖ := (A - B).le_opNorm _
    have hRu0 := norm_nonneg (R u)
    have hu0 := norm_nonneg u
    have hL0 := norm_nonneg L
    have hD0 := norm_nonneg (A - B)
    have hw0 := norm_nonneg w
    have b1 : |-(Λ₀ * (2 * inner ℝ w (R u)))| ≤ 2 * |Λ₀| * ‖R‖ * ‖w‖ * ‖u‖ := by
      rw [abs_neg, abs_mul, abs_mul, abs_two]
      have : |inner ℝ w (R u)| ≤ ‖w‖ * (‖R‖ * ‖u‖) :=
        a1.trans (mul_le_mul_of_nonneg_left a2 hw0)
      have hl := abs_nonneg Λ₀
      nlinarith [mul_le_mul_of_nonneg_left this hl]
    have b2 : ‖L ((A - B) (R u))‖ ≤ ‖L‖ * (1/2) * ‖u‖ := by
      have c1 : ‖(A - B) (R u)‖ ≤ ‖A - B‖ * (‖R‖ * ‖u‖) :=
        a4.trans (mul_le_mul_of_nonneg_left a2 hD0)
      have c2 : ‖A - B‖ * (‖R‖ * ‖u‖) ≤ 1/2 * ‖u‖ := by
        have := mul_le_mul_of_nonneg_right hc hu0
        linarith [show ‖A - B‖ * (‖R‖ * ‖u‖) = ‖A - B‖ * ‖R‖ * ‖u‖ by ring]
      have := mul_le_mul_of_nonneg_left (c1.trans c2) hL0
      linarith [show ‖L‖ * (1/2 * ‖u‖) = ‖L‖ * (1/2) * ‖u‖ by ring]
    have b3 : ‖-(Λ₀ * (2 * inner ℝ w (R u))) + L ((A - B) (R u))‖ ≤
        |-(Λ₀ * (2 * inner ℝ w (R u)))| + ‖L ((A - B) (R u))‖ := by
      have := norm_add_le (-(Λ₀ * (2 * inner ℝ w (R u)))) (L ((A - B) (R u)))
      rwa [Real.norm_eq_abs (-(Λ₀ * (2 * inner ℝ w (R u))))] at this
    nlinarith
  linarith

lemma remb {n m : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (K : NNReal)
    (hlip : LipschitzOnWith K (fderiv ℝ F) (ball x₀ r)) (y y' : EuclideanSpace ℝ (Fin n))
    (hyb : y ∈ ball x₀ r) (hy'b : y' ∈ ball x₀ r) :
    ‖F y' - F y - fderiv ℝ F y (y' - y)‖ ≤ (K * ‖y' - y‖) * ‖y' - y‖ := by
  have hdiff : Differentiable ℝ F := hF.differentiable (by simp)
  apply Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f' := fderiv ℝ F)
    (s := closedBall y ‖y' - y‖ ∩ ball x₀ r)
  · intro z _
    exact (hdiff z).hasFDerivAt.hasFDerivWithinAt
  · intro z hz
    have h1 := hlip.dist_le_mul z hz.2 y hyb
    rw [dist_eq_norm] at h1
    have h2 : dist z y ≤ ‖y' - y‖ := hz.1
    calc ‖fderiv ℝ F z - fderiv ℝ F y‖ ≤ K * dist z y := h1
      _ ≤ K * ‖y' - y‖ := by gcongr
  · exact (convex_closedBall _ _).inter (convex_ball _ _)
  · exact ⟨mem_closedBall_self (norm_nonneg _), hyb⟩
  · exact ⟨by rw [mem_closedBall, dist_eq_norm], hy'b⟩

lemma key {n m : ℕ} (M W : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hsurj : ∀ y ∈ M ∩ W, Function.Surjective (fderiv ℝ F y))
    (hMW : M ∩ W = {y | F y = 0} ∩ W)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (R : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hR : ∀ u, fderiv ℝ F x₀ (R u) = u)
    (r : ℝ) (K : NNReal) (hball : ball x₀ r ⊆ W)
    (hlip : LipschitzOnWith K (fderiv ℝ F) (ball x₀ r))
    (hclose : ∀ z ∈ ball x₀ r, ‖fderiv ℝ F z - fderiv ℝ F x₀‖ * ‖R‖ ≤ 1/2)
    (x y y' : EuclideanSpace ℝ (Fin n)) (hy : y ∈ M) (hyb : y ∈ ball x₀ r)
    (hy' : y' ∈ M) (hy'b : y' ∈ ball x₀ r)
    (hmin : IsLocalMinOn (fun z => dist x z) M y) :
    inner ℝ (x - y) (y' - y) ≤ 2 * ‖R‖ * K * ‖x - y‖ * ‖y' - y‖ ^ 2 := by
  set D := fderiv ℝ F with hDdef
  have hyW : y ∈ W := hball hyb
  have hy'W : y' ∈ W := hball hy'b
  have hFy : F y = 0 := by
    have : y ∈ {y | F y = 0} ∩ W := hMW ▸ ⟨hy, hyW⟩
    exact this.1
  have hFy' : F y' = 0 := by
    have : y' ∈ {y | F y = 0} ∩ W := hMW ▸ ⟨hy', hy'W⟩
    exact this.1
  have hWn : W ∈ 𝓝 y := mem_of_superset (isOpen_ball.mem_nhds hyb) hball
  have hext : IsLocalMinOn (fun z => ‖z - x‖ ^ 2) {z | F z = F y} y := by
    show ∀ᶠ z in 𝓝[{z | F z = F y}] y, ‖y - x‖ ^ 2 ≤ ‖z - x‖ ^ 2
    have h1 : ∀ᶠ z in 𝓝[M] y, dist x y ≤ dist x z := hmin
    rw [eventually_nhdsWithin_iff] at h1 ⊢
    filter_upwards [h1, hWn] with z hz hzW hzF
    have hzM : z ∈ M := by
      have : z ∈ M ∩ W := hMW ▸ ⟨(show F z = 0 by first | (rw [hzF, hFy]; done) | (simpa [hFy] using hzF) | exact (show F z = F y from hzF).trans hFy), hzW⟩
      exact this.1
    have := hz hzM
    rw [dist_comm x y, dist_comm x z, dist_eq_norm, dist_eq_norm] at this
    first | nlinarith [norm_nonneg (y - x)] | exact tagE0
  have hFd : HasStrictFDerivAt F (D y) y := hF.contDiffAt.hasStrictFDerivAt (by simp)
  have hφ : HasStrictFDerivAt (fun z => ‖z - x‖ ^ 2)
      ((2 • innerSL ℝ (y - x)).comp (ContinuousLinearMap.id ℝ _)) y :=
    (hasStrictFDerivAt_norm_sq (y - x)).comp y ((hasStrictFDerivAt_id y).sub_const x)
  obtain ⟨Λ, Λ₀, hne, hΛ⟩ := IsLocalExtrOn.exists_linear_map_of_hasStrictFDerivAt (Or.inl hext) hFd hφ
  have hΛv : ∀ v, Λ (D y v) = -(Λ₀ * (2 * inner ℝ (y - x) v)) := by
    intro v
    have := hΛ v
    have e : ((2 • innerSL ℝ (y - x)).comp (ContinuousLinearMap.id ℝ _)) v
        = 2 * inner ℝ (y - x) v := by
      first
        | (simp; done)
        | (simp; ring1)
        | (simp [two_smul]; ring1)
        | (simp; rw [nsmul_eq_mul]; norm_num; done)
        | (change (2:ℕ) • inner ℝ (y - x) v = _; rw [nsmul_eq_mul]; norm_num; done)
        | (change (2:ℝ) • inner ℝ (y - x) v = _; rw [smul_eq_mul])
        | (rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
            ContinuousLinearMap.smul_apply, two_smul, two_mul]; rfl)
    rw [e, smul_eq_mul] at this
    first | linarith | exact tagE1b
  have hΛ₀ : Λ₀ ≠ 0 := by
    intro h0
    apply hne
    have : Λ = 0 := by
      refine LinearMap.ext fun u => ?_
      obtain ⟨v, rfl⟩ := hsurj y ⟨hy, hyW⟩ u
      first | (simpa [h0] using hΛv v) | exact tagE3
    first | (rw [this, h0]; done) | (rw [this, h0]; rfl) | (simp [this, h0]; done) | exact tagE2
  set L := LinearMap.toContinuousLinearMap Λ with hL
  have hLapp : ∀ u, L u = Λ u := fun u => rfl
  have hLb : ‖L‖ ≤ 4 * |Λ₀| * ‖R‖ * ‖x - y‖ := by
    have hc : ‖D x₀ - D y‖ * ‖R‖ ≤ 1/2 := by
      rw [norm_sub_rev]; exact hclose y hyb
    have := opbound L Λ₀ R (D x₀) (D y) hc hR (y - x) (fun v => by rw [hLapp]; exact hΛv v)
    rwa [norm_sub_rev] at this
  have hw : ‖F y' - F y - D y (y' - y)‖ ≤ (K * ‖y' - y‖) * ‖y' - y‖ :=
    remb F hF x₀ r K hlip y y' hyb hy'b
  rw [hFy, hFy', sub_zero, zero_sub, norm_neg] at hw
  have hk := hΛv (y' - y)
  have hLk : |Λ (D y (y' - y))| ≤ ‖L‖ * ‖D y (y' - y)‖ := by
    have := L.le_opNorm (D y (y' - y))
    first | (rwa [hLapp, Real.norm_eq_abs] at this) | exact tagE6
  rw [hk, abs_neg, abs_mul, abs_mul, abs_two] at hLk
  have hpos : 0 < |Λ₀| := abs_pos.2 hΛ₀
  have hR0 := norm_nonneg R
  have hxy0 := norm_nonneg (x - y)
  have hK0 : (0:ℝ) ≤ K := K.2
  have c1 : ‖L‖ * ‖D y (y' - y)‖ ≤ (4 * |Λ₀| * ‖R‖ * ‖x - y‖) * ((K * ‖y' - y‖) * ‖y' - y‖) :=
    mul_le_mul hLb hw (norm_nonneg _) (by positivity)
  have c2 : |Λ₀| * (2 * |inner ℝ (y - x) (y' - y)|) ≤
      |Λ₀| * (4 * ‖R‖ * ‖x - y‖ * K * ‖y' - y‖ ^ 2) := by
    have := hLk.trans c1
    have e2 : (4 * |Λ₀| * ‖R‖ * ‖x - y‖) * ((K * ‖y' - y‖) * ‖y' - y‖) =
        |Λ₀| * (4 * ‖R‖ * ‖x - y‖ * K * ‖y' - y‖ ^ 2) := by ring1
    linarith
  have c3 := le_of_mul_le_mul_left c2 hpos
  have c4 : inner ℝ (x - y) (y' - y) = -inner ℝ (y - x) (y' - y) := by
    first | (rw [← inner_neg_left, neg_sub]; done) | (rw [← inner_neg_left, neg_sub]; rfl) | (rw [← neg_sub y x, inner_neg_left]; done) | exact tagE8
  rw [c4]
  have := neg_abs_le (inner ℝ (y - x) (y' - y))
  first | nlinarith [abs_nonneg (inner ℝ (y - x) (y' - y))] | exact tagE7

end MO249540

open Metric Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_249540.main := by
  intro n M hM x₀ hx₀
  obtain ⟨W, hW, m, F, hF, hsurj, hMW⟩ := hM x₀ hx₀
  have hx₀W := mem_of_mem_nhds hW
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective
    (fderiv ℝ F x₀ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (LinearMap.range_eq_top.2 (hsurj x₀ ⟨hx₀, hx₀W⟩))
  set R := LinearMap.toContinuousLinearMap g with hRdef
  have hR : ∀ u, fderiv ℝ F x₀ (R u) = u := fun u => by
    have := LinearMap.congr_fun hg u
    simpa [R] using this
  have hD : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by first | exact WithTop.coe_le_coe.2 le_top | (simp; done) | exact_mod_cast (le_top : ((1+1 : ℕ) : ℕ∞) ≤ ⊤))
  obtain ⟨K, t, ht, hK⟩ := (hD.contDiffAt (x := x₀)).exists_lipschitzOnWith
  have hcont : ∀ᶠ z in 𝓝 x₀, ‖fderiv ℝ F z - fderiv ℝ F x₀‖ * ‖R‖ ≤ 1/2 := by
    have hc : Continuous (fderiv ℝ F) := hD.continuous
    have : Tendsto (fun z => ‖fderiv ℝ F z - fderiv ℝ F x₀‖ * ‖R‖) (𝓝 x₀) (𝓝 0) := by
      have := ((hc.tendsto x₀).sub_const (fderiv ℝ F x₀)).norm.mul_const ‖R‖
      simpa using this
    exact this.eventually (ge_mem_nhds (by norm_num))
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem hW ht) hcont)
  have hball : ball x₀ r ⊆ W := fun z hz => (hrsub hz).1.1
  have hlip : LipschitzOnWith K (fderiv ℝ F) (ball x₀ r) := hK.mono (fun z hz => (hrsub hz).1.2)
  have hclose : ∀ z ∈ ball x₀ r, ‖fderiv ℝ F z - fderiv ℝ F x₀‖ * ‖R‖ ≤ 1/2 :=
    fun z hz => (hrsub hz).2
  set A : ℝ := 2 * ‖R‖ * (K : ℝ) with hA
  have hA0 : 0 ≤ A := by positivity
  set ρ : ℝ := min (r / 4) (1 / (4 * A + 4)) with hρdef
  have hρ : 0 < ρ := lt_min (by linarith) (by positivity)
  have hρ1 : ρ ≤ r / 4 := min_le_left _ _
  have hρ2 : ρ * (4 * A + 4) ≤ 1 := by
    have := min_le_right (r / 4) (1 / (4 * A + 4))
    rw [← hρdef] at this
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  refine ⟨ball x₀ ρ, ball_mem_nhds _ hρ, ?_⟩
  intro x hx
  have hxx₀ : dist x x₀ < ρ := hx
  have huniq : ∀ y1 y2, y1 ∈ M → y1 ∈ ball x₀ r → dist x y1 < 2 * ρ →
      IsLocalMinOn (fun z => dist x z) M y1 → y2 ∈ M → y2 ∈ ball x₀ r → dist x y2 < 2 * ρ →
      IsLocalMinOn (fun z => dist x z) M y2 → y1 = y2 := by
    intro y1 y2 h1M h1b h1d h1min h2M h2b h2d h2min
    have k1 := MO249540.key M W F hF hsurj hMW x₀ R hR r K hball hlip hclose x y1 y2 h1M h1b h2M h2b
      h1min
    have k2 := MO249540.key M W F hF hsurj hMW x₀ R hR r K hball hlip hclose x y2 y1 h2M h2b h1M h1b
      h2min
    have hid : ‖y2 - y1‖ ^ 2 = inner ℝ (x - y1) (y2 - y1) + inner ℝ (x - y2) (y1 - y2) := by
      have : y1 - y2 = -(y2 - y1) := by abel
      rw [this, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left, sub_sub_sub_cancel_left,
        real_inner_self_eq_norm_sq]
    rw [norm_sub_rev y1 y2] at k2
    rw [dist_eq_norm] at h1d h2d
    have hs := sq_nonneg ‖y2 - y1‖
    have hfac : A * (‖x - y1‖ + ‖x - y2‖) < 1 := by
      have : A * (‖x - y1‖ + ‖x - y2‖) ≤ A * (4 * ρ) := mul_le_mul_of_nonneg_left (by linarith) hA0
      nlinarith
    have : ‖y2 - y1‖ ^ 2 ≤ A * (‖x - y1‖ + ‖x - y2‖) * ‖y2 - y1‖ ^ 2 := by
      have e3 : 2 * ‖R‖ * ↑K * ‖x - y1‖ * ‖y2 - y1‖ ^ 2 + 2 * ‖R‖ * ↑K * ‖x - y2‖ * ‖y2 - y1‖ ^ 2
          = A * (‖x - y1‖ + ‖x - y2‖) * ‖y2 - y1‖ ^ 2 := by rw [hA]; ring1
      calc ‖y2 - y1‖ ^ 2 = _ := hid
        _ ≤ _ := add_le_add k1 k2
        _ = _ := e3
    have h0' : ‖y2 - y1‖ ^ 2 ≤ 0 := by nlinarith
    have h0 : ‖y2 - y1‖ ^ 2 = 0 := le_antisymm h0' hs
    have : y2 - y1 = 0 := by
      rw [← norm_eq_zero]; exact pow_eq_zero_iff (by norm_num) |>.1 h0
    exact (sub_eq_zero.1 this).symm
  have hcpt : IsCompact (M ∩ closedBall x₀ (r / 2)) := by
    have hsub : closedBall x₀ (r / 2) ⊆ ball x₀ r := closedBall_subset_ball (by linarith)
    have : M ∩ closedBall x₀ (r / 2) = {y | F y = 0} ∩ closedBall x₀ (r / 2) := by
      ext z
      constructor
      · rintro ⟨hz, hzb⟩
        have : z ∈ {y | F y = 0} ∩ W := hMW ▸ ⟨hz, hball (hsub hzb)⟩
        exact ⟨this.1, hzb⟩
      · rintro ⟨hz, hzb⟩
        have : z ∈ M ∩ W := hMW ▸ ⟨hz, hball (hsub hzb)⟩
        exact ⟨this.1, hzb⟩
    rw [this]
    exact (isCompact_closedBall _ _).inter_left (isClosed_eq hF.continuous continuous_const)
  have hx₀B : x₀ ∈ closedBall x₀ (r / 2) := mem_closedBall_self (by linarith)
  obtain ⟨xb, ⟨hxbM, hxbB⟩, hxbmin⟩ := hcpt.exists_isMinOn ⟨x₀, hx₀, hx₀B⟩
    ((continuous_const.dist continuous_id : Continuous fun z => dist x z).continuousOn)
  have h1 : dist x xb ≤ dist x x₀ := isMinOn_iff.1 hxbmin _ ⟨hx₀, hx₀B⟩
  have hglob : ∀ z ∈ M, dist x xb ≤ dist x z := by
    intro z hz
    by_cases hzb : z ∈ closedBall x₀ (r / 2)
    · exact isMinOn_iff.1 hxbmin _ ⟨hz, hzb⟩
    · have : r / 2 < dist z x₀ := not_le.1 hzb
      have := dist_triangle z x x₀
      rw [dist_comm z x] at this
      linarith
  have hloc : ∀ z ∈ M, dist x z ≤ dist x xb → IsLocalMinOn (fun z => dist x z) M z := by
    intro z _ hz
    exact Filter.eventually_of_mem self_mem_nhdsWithin (fun w hw => le_trans hz (hglob w hw))
  have hinball : ∀ z, dist x z < 2 * ρ → z ∈ ball x₀ r := by
    intro z hz
    show dist z x₀ < r
    have := dist_triangle z x x₀
    rw [dist_comm z x] at this
    linarith
  have hxbd : dist x xb < 2 * ρ := by linarith
  refine ⟨xb, hxbM, ?_, ?_⟩
  · intro z hz hne
    by_contra hle
    push_neg at hle
    have hzd : dist x z < 2 * ρ := by linarith
    exact hne (huniq z xb hz (hinball z hzd) hzd (hloc z hz hle) hxbM (hinball xb hxbd) hxbd
      (hloc xb hxbM le_rfl))
  · rintro y ⟨hyM, hyU⟩ hmin
    have hyd : dist x y < 2 * ρ := by
      have := dist_triangle x x₀ y
      have h2 : dist x₀ y < ρ := by rw [dist_comm]; exact hyU
      linarith
    exact huniq y xb hyM (hinball y hyd) hyd hmin hxbM (hinball xb hxbd) hxbd
      (hloc xb hxbM le_rfl)
