import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H1_R2

namespace ProjChartR2H1

open EuclideanGeometry
open scoped Classical

def normSq (a b : ℝ²) : ℝ := (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2

def X (a b r : ℝ²) : ℝ := (b 0 - a 0) * (r 0 - b 0) + (b 1 - a 1) * (r 1 - b 1)

def Y (a b r : ℝ²) : ℝ := (b 0 - a 0) * (r 0 - a 0) + (b 1 - a 1) * (r 1 - a 1)

def Z (a b r : ℝ²) : ℝ := (b 1 - a 1) * (r 0 - a 0) - (b 0 - a 0) * (r 1 - a 1)

noncomputable def Phi (a b r : ℝ²) : ℝ × ℝ := (X a b r / Z a b r, Y a b r / Z a b r)

lemma normSq_pos {a b : ℝ²} (hab : a ≠ b) : 0 < normSq a b := by
  unfold normSq
  by_contra hle
  push Not at hle
  have h0 : b 0 - a 0 = 0 := by nlinarith [sq_nonneg (b 0 - a 0), sq_nonneg (b 1 - a 1)]
  have h1 : b 1 - a 1 = 0 := by nlinarith [sq_nonneg (b 0 - a 0), sq_nonneg (b 1 - a 1)]
  exact hab (OMA.R_Erdos101_erdos_101_R7.r2_ext (by linarith) (by linarith))

lemma Y_sub_X (a b r : ℝ²) : Y a b r - X a b r = normSq a b := by
  unfold Y X normSq
  ring

lemma X_self_snd (a b : ℝ²) : X a b b = 0 := by
  unfold X
  ring

lemma Y_self_fst (a b : ℝ²) : Y a b a = 0 := by
  unfold Y
  ring

lemma Z_self_fst (a b : ℝ²) : Z a b a = 0 := by
  unfold Z
  ring

lemma Z_self_snd (a b : ℝ²) : Z a b b = 0 := by
  unfold Z
  ring

lemma Z_eq_zero_iff {a b r : ℝ²} (hab : a ≠ b) : Z a b r = 0 ↔ r ∈ line[ℝ, a, b] := by
  rw [OMA.R_Erdos101_erdos_101_R7.mem_line_iff_collinear_triple hab,
    OMA.R_Erdos101_erdos_101_R7.collinear_triple_iff_det_zero]
  have hZ : Z a b r = -((b 0 - a 0) * (r 1 - a 1) - (b 1 - a 1) * (r 0 - a 0)) := by
    unfold Z
    ring
  rw [hZ, neg_eq_zero]

lemma Phi_injOn {a b : ℝ²} (hab : a ≠ b) : Set.InjOn (Phi a b) {r : ℝ² | Z a b r ≠ 0} := by
  intro r₁ hr₁ r₂ hr₂ heq
  have hZ₁ : Z a b r₁ ≠ 0 := hr₁
  have hZ₂ : Z a b r₂ ≠ 0 := hr₂
  have h1 : X a b r₁ / Z a b r₁ = X a b r₂ / Z a b r₂ := congrArg Prod.fst heq
  have h2 : Y a b r₁ / Z a b r₁ = Y a b r₂ / Z a b r₂ := congrArg Prod.snd heq
  have hdiff : (Y a b r₁ - X a b r₁) / Z a b r₁ = (Y a b r₂ - X a b r₂) / Z a b r₂ := by
    rw [sub_div, sub_div, h1, h2]
  rw [Y_sub_X, Y_sub_X] at hdiff
  have hns : normSq a b ≠ 0 := (normSq_pos hab).ne'
  have hZeq : Z a b r₁ = Z a b r₂ := by
    have hmul := (div_eq_div_iff hZ₁ hZ₂).mp hdiff
    exact (mul_left_cancel₀ hns hmul).symm
  have hYeq : Y a b r₁ = Y a b r₂ := by
    rw [← hZeq] at h2
    exact (div_eq_div_iff hZ₁ hZ₁).mp h2 |>.symm |> (mul_right_cancel₀ hZ₁ ·) |> Eq.symm
  have hx0 : normSq a b * (r₁ 0 - r₂ 0) = 0 := by
    have id0 : normSq a b * (r₁ 0 - r₂ 0) =
        (b 0 - a 0) * (Y a b r₁ - Y a b r₂) + (b 1 - a 1) * (Z a b r₁ - Z a b r₂) := by
      unfold normSq Y Z
      ring
    rw [id0, hYeq, hZeq]
    ring
  have hx1 : normSq a b * (r₁ 1 - r₂ 1) = 0 := by
    have id1 : normSq a b * (r₁ 1 - r₂ 1) =
        (b 1 - a 1) * (Y a b r₁ - Y a b r₂) - (b 0 - a 0) * (Z a b r₁ - Z a b r₂) := by
      unfold normSq Y Z
      ring
    rw [id1, hYeq, hZeq]
    ring
  have hr0 : r₁ 0 = r₂ 0 := sub_eq_zero.mp ((mul_eq_zero.mp hx0).resolve_left hns)
  have hr1 : r₁ 1 = r₂ 1 := sub_eq_zero.mp ((mul_eq_zero.mp hx1).resolve_left hns)
  exact OMA.R_Erdos101_erdos_101_R7.r2_ext hr0 hr1

lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ x ∈ s, (if p x then 1 else 0) + (if ¬ p x then 1 else 0) = 1 := by
    intro x _
    by_cases hx : p x <;> simp [hx]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]

lemma card_le_four_of_collinear {W A : Finset ℝ²}
    (hnc : NonCollinearFor 5 (W : Set ℝ²)) (hAW : A ⊆ W) (hcol : Collinear ℝ (A : Set ℝ²)) :
    A.card ≤ 4 := by
  by_contra hlt
  have h5 : 5 ≤ A.card := by omega
  obtain ⟨B, hBA, hBcard⟩ := Finset.exists_subset_card_eq h5
  have hBW : (B : Set ℝ²) ⊆ (W : Set ℝ²) := by
    intro x hx
    exact hAW (hBA hx)
  have hBcol : Collinear ℝ (B : Set ℝ²) := hcol.subset (by exact_mod_cast hBA)
  have hBnc : (B : Set ℝ²).ncard = 5 := by rw [Set.ncard_coe_finset, hBcard]
  exact hnc (B : Set ℝ²) hBW B.finite_toSet hBnc hBcol

lemma collinear_of_linear_eq {A : Finset ℝ²} (c0 c1 d : ℝ) (hc : c0 ≠ 0 ∨ c1 ≠ 0)
    (hA : ∀ r ∈ A, c0 * r 0 + c1 * r 1 = d) : Collinear ℝ (A : Set ℝ²) := by
  by_cases hne : A.Nonempty
  · obtain ⟨p0, hp0⟩ := hne
    rw [collinear_iff_of_mem (Finset.mem_coe.mpr hp0)]
    refine ⟨WithLp.toLp 2 ![-c1, c0], ?_⟩
    intro r hr
    have hrA : r ∈ A := Finset.mem_coe.mp hr
    have hp0eq := hA p0 hp0
    have hreq := hA r hrA
    rcases hc with hc0 | hc1
    · refine ⟨(r 1 - p0 1) / c0, ?_⟩
      symm
      apply OMA.R_Erdos101_erdos_101_R7.r2_ext
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change (r 1 - p0 1) / c0 * (-c1) + p0 0 = r 0
        have hmul : c0 * ((r 1 - p0 1) / c0 * (-c1) + p0 0) = c0 * r 0 := by
          have hdiv : c0 * ((r 1 - p0 1) / c0) = r 1 - p0 1 := mul_div_cancel₀ _ hc0
          calc
            c0 * ((r 1 - p0 1) / c0 * (-c1) + p0 0)
                = -(c1 * (c0 * ((r 1 - p0 1) / c0))) + c0 * p0 0 := by ring
            _ = -(c1 * (r 1 - p0 1)) + c0 * p0 0 := by rw [hdiv]
            _ = c0 * r 0 := by linarith
        exact mul_left_cancel₀ hc0 hmul
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change (r 1 - p0 1) / c0 * c0 + p0 1 = r 1
        rw [div_mul_cancel₀ _ hc0]
        ring
    · refine ⟨-(r 0 - p0 0) / c1, ?_⟩
      symm
      apply OMA.R_Erdos101_erdos_101_R7.r2_ext
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change -(r 0 - p0 0) / c1 * (-c1) + p0 0 = r 0
        have hneg : -(r 0 - p0 0) / c1 * (-c1) = (r 0 - p0 0) / c1 * c1 := by ring
        rw [hneg, div_mul_cancel₀ _ hc1]
        ring
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change -(r 0 - p0 0) / c1 * c0 + p0 1 = r 1
        have hmul : c1 * (-(r 0 - p0 0) / c1 * c0 + p0 1) = c1 * r 1 := by
          have hdiv : c1 * (-(r 0 - p0 0) / c1) = -(r 0 - p0 0) := mul_div_cancel₀ _ hc1
          calc
            c1 * (-(r 0 - p0 0) / c1 * c0 + p0 1)
                = c0 * (c1 * (-(r 0 - p0 0) / c1)) + c1 * p0 1 := by ring
            _ = c0 * (-(r 0 - p0 0)) + c1 * p0 1 := by rw [hdiv]
            _ = c1 * r 1 := by linarith
        exact mul_left_cancel₀ hc1 hmul
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.coe_empty]
    exact collinear_empty ℝ ℝ²

lemma line_eq_of_four {W : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (W : Set ℝ²))
    (q : Fin 4 → ℝ²) (hq : ∀ i, q i ∈ W ∧ q i ∈ L)
    (hqinj : Function.Injective (fun i => q i 0)) :
    (∀ r ∈ W, r ∈ L ↔ ∃ i : Fin 4, q i = r) ∧
      (let sl := (q 1 1 - q 0 1) / (q 1 0 - q 0 0)
       let ic := q 0 1 - sl * q 0 0
       ∀ r : ℝ², r ∈ L ↔ r 1 = sl * r 0 + ic) := by
  constructor
  · have hsub : Finset.univ.image q ⊆ W.filter (fun p => p ∈ L) := by
      intro p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_filter.mpr (hq i)
    have hq_pt_inj : Function.Injective q := by
      intro i j hij
      exact hqinj (congrArg (fun p : ℝ² => p 0) hij)
    have hcard_eq : (Finset.univ.image q).card = (W.filter (fun p => p ∈ L)).card := by
      rw [Finset.card_image_of_injective _ hq_pt_inj, Finset.card_fin,
        OMA.R_Erdos101_erdos_101_R7.four_points hL]
    have himg_eq : Finset.univ.image q = W.filter (fun p => p ∈ L) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard_eq])
    intro r hrW
    constructor
    · intro hrL
      have hmem : r ∈ Finset.univ.image q := by
        rw [himg_eq]
        exact Finset.mem_filter.mpr ⟨hrW, hrL⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      exact ⟨i, hi⟩
    · rintro ⟨i, rfl⟩
      exact (hq i).2
  · dsimp only
    set sl := (q 1 1 - q 0 1) / (q 1 0 - q 0 0)
    set ic := q 0 1 - sl * q 0 0
    have hdx : q 1 0 - q 0 0 ≠ 0 := by
      intro h0
      have h10 : (0 : Fin 4) ≠ 1 := by decide
      exact h10 (hqinj (by linarith))
    have hq01 : q 0 ≠ q 1 := by
      intro h0
      exact hdx (congrArg (fun p : ℝ² => p 0) h0 ▸ sub_self (q 1 0))
    have hLine : L = line[ℝ, q 0, q 1] :=
      (OMA.R_Erdos101_erdos_101_R7.line_through hL (hq 0).2 (hq 1).2 hq01).symm
    have hsl : sl * (q 1 0 - q 0 0) = q 1 1 - q 0 1 := div_mul_cancel₀ _ hdx
    intro r
    rw [hLine, OMA.R_Erdos101_erdos_101_R7.mem_line_iff_collinear_triple hq01,
      OMA.R_Erdos101_erdos_101_R7.collinear_triple_iff_det_zero]
    constructor
    · intro hdet
      have hmul : (q 1 0 - q 0 0) * (r 1 - (sl * r 0 + ic)) = 0 := by
        calc
          (q 1 0 - q 0 0) * (r 1 - (sl * r 0 + ic))
              = (q 1 0 - q 0 0) * (r 1 - q 0 1) - (sl * (q 1 0 - q 0 0)) * (r 0 - q 0 0) := by
                dsimp only [ic]
                ring
          _ = (q 1 0 - q 0 0) * (r 1 - q 0 1) - (q 1 1 - q 0 1) * (r 0 - q 0 0) := by rw [hsl]
          _ = 0 := hdet
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hdx)
    · intro hr1
      calc
        (q 1 0 - q 0 0) * (r 1 - q 0 1) - (q 1 1 - q 0 1) * (r 0 - q 0 0)
            = (q 1 0 - q 0 0) * (sl * r 0 + ic - q 0 1) - (sl * (q 1 0 - q 0 0)) * (r 0 - q 0 0) := by
              rw [hr1, hsl]
        _ = 0 := by
          dsimp only [ic]
          ring

lemma line_eq_X (a b r : ℝ²) (sl ic : ℝ) (hr : r 1 = sl * r 0 + ic) :
    X a b r = ((b 0 - a 0) + (b 1 - a 1) * sl) * r 0 +
      ((b 1 - a 1) * ic - ((b 0 - a 0) * b 0 + (b 1 - a 1) * b 1)) := by
  unfold X
  rw [hr]
  ring

lemma line_eq_Y (a b r : ℝ²) (sl ic : ℝ) (hr : r 1 = sl * r 0 + ic) :
    Y a b r = ((b 0 - a 0) + (b 1 - a 1) * sl) * r 0 +
      ((b 1 - a 1) * ic - ((b 0 - a 0) * a 0 + (b 1 - a 1) * a 1)) := by
  unfold Y
  rw [hr]
  ring

lemma line_eq_Z (a b r : ℝ²) (sl ic : ℝ) (hr : r 1 = sl * r 0 + ic) :
    Z a b r = ((b 1 - a 1) - (b 0 - a 0) * sl) * r 0 +
      (-(b 0 - a 0) * ic - ((b 1 - a 1) * a 0 - (b 0 - a 0) * a 1)) := by
  unfold Z
  rw [hr]
  ring

lemma det_X_Z (a b : ℝ²) (sl ic : ℝ) :
    ((b 0 - a 0) + (b 1 - a 1) * sl) *
        (-(b 0 - a 0) * ic - ((b 1 - a 1) * a 0 - (b 0 - a 0) * a 1)) -
      ((b 1 - a 1) * ic - ((b 0 - a 0) * b 0 + (b 1 - a 1) * b 1)) *
        ((b 1 - a 1) - (b 0 - a 0) * sl) =
      -(normSq a b) * (sl * b 0 + ic - b 1) := by
  unfold normSq
  ring

lemma det_Y_Z (a b : ℝ²) (sl ic : ℝ) :
    ((b 0 - a 0) + (b 1 - a 1) * sl) *
        (-(b 0 - a 0) * ic - ((b 1 - a 1) * a 0 - (b 0 - a 0) * a 1)) -
      ((b 1 - a 1) * ic - ((b 0 - a 0) * a 0 + (b 1 - a 1) * a 1)) *
        ((b 1 - a 1) - (b 0 - a 0) * sl) =
      -(normSq a b) * (sl * a 0 + ic - a 1) := by
  unfold normSq
  ring

lemma master_line_id (a b r : ℝ²) (sl ic : ℝ) :
    (sl * b 0 + ic - b 1) * Y a b r - (sl * a 0 + ic - a 1) * X a b r +
        ((b 0 - a 0) + (b 1 - a 1) * sl) * Z a b r =
      -(normSq a b) * (r 1 - (sl * r 0 + ic)) := by
  unfold X Y Z normSq
  ring

lemma J_iff_on_line {a b r : ℝ²} (hab : a ≠ b) (sl ic : ℝ)
    (heb : sl * b 0 + ic - b 1 ≠ 0) (hZr : Z a b r ≠ 0) :
    Y a b r / Z a b r =
        ((sl * a 0 + ic - a 1) / (sl * b 0 + ic - b 1)) * (X a b r / Z a b r) +
          (-((b 0 - a 0) + (b 1 - a 1) * sl) / (sl * b 0 + ic - b 1)) ↔
      r 1 = sl * r 0 + ic := by
  have hns : normSq a b ≠ 0 := (normSq_pos hab).ne'
  set ea := sl * a 0 + ic - a 1
  set eb := sl * b 0 + ic - b 1
  set aX := (b 0 - a 0) + (b 1 - a 1) * sl
  have hid := master_line_id a b r sl ic
  change eb * Y a b r - ea * X a b r + aX * Z a b r = -(normSq a b) * (r 1 - (sl * r 0 + ic)) at hid
  constructor
  · intro hJ
    have hmul : (eb * Z a b r) * (Y a b r / Z a b r) =
        (eb * Z a b r) * ((ea / eb) * (X a b r / Z a b r) + (-aX / eb)) := by
      rw [hJ]
    have hlhs : (eb * Z a b r) * (Y a b r / Z a b r) = eb * Y a b r := by
      calc
        (eb * Z a b r) * (Y a b r / Z a b r) = eb * (Z a b r * (Y a b r / Z a b r)) := by ring
        _ = eb * Y a b r := by rw [mul_div_cancel₀ _ hZr]
    have hrhs : (eb * Z a b r) * ((ea / eb) * (X a b r / Z a b r) + (-aX / eb)) =
        ea * X a b r - aX * Z a b r := by
      have h1 : eb * (ea / eb) = ea := mul_div_cancel₀ _ heb
      have h2 : Z a b r * (X a b r / Z a b r) = X a b r := mul_div_cancel₀ _ hZr
      have h3 : eb * (-aX / eb) = -aX := mul_div_cancel₀ _ heb
      calc
        (eb * Z a b r) * ((ea / eb) * (X a b r / Z a b r) + (-aX / eb))
            = (eb * (ea / eb)) * (Z a b r * (X a b r / Z a b r)) +
                (eb * (-aX / eb)) * Z a b r := by ring
        _ = ea * X a b r - aX * Z a b r := by rw [h1, h2, h3]; ring
    have hzero : -(normSq a b) * (r 1 - (sl * r 0 + ic)) = 0 := by
      rw [← hid, hlhs.symm, hmul, hrhs]
      ring
    have hrzero : r 1 - (sl * r 0 + ic) = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (neg_ne_zero.mpr hns)
    exact sub_eq_zero.mp hrzero
  · intro hr1
    have hzero : eb * Y a b r - ea * X a b r + aX * Z a b r = 0 := by
      rw [hid, hr1]
      ring
    apply (div_eq_iff hZr).mpr
    have hmul : eb * (Y a b r) =
        eb * (((ea / eb) * (X a b r / Z a b r) + (-aX / eb)) * Z a b r) := by
      have h1 : eb * (ea / eb) = ea := mul_div_cancel₀ _ heb
      have h2 : Z a b r * (X a b r / Z a b r) = X a b r := mul_div_cancel₀ _ hZr
      have h3 : eb * (-aX / eb) = -aX := mul_div_cancel₀ _ heb
      calc
        eb * Y a b r = ea * X a b r - aX * Z a b r := by linarith
        _ = (eb * (ea / eb)) * (Z a b r * (X a b r / Z a b r)) +
              (eb * (-aX / eb)) * Z a b r := by rw [h1, h2, h3]; ring
        _ = eb * (((ea / eb) * (X a b r / Z a b r) + (-aX / eb)) * Z a b r) := by ring
    exact mul_left_cancel₀ heb hmul

lemma y_const_of_ea_zero {a b r : ℝ²} (sl ic : ℝ) (hr : r 1 = sl * r 0 + ic)
    (hea : sl * a 0 + ic - a 1 = 0) (heb : sl * b 0 + ic - b 1 ≠ 0) (hZr : Z a b r ≠ 0) :
    Y a b r / Z a b r = -((b 0 - a 0) + (b 1 - a 1) * sl) / (sl * b 0 + ic - b 1) := by
  have hid := master_line_id a b r sl ic
  rw [hea, hr] at hid
  have heq : (sl * b 0 + ic - b 1) * Y a b r = -((b 0 - a 0) + (b 1 - a 1) * sl) * Z a b r := by
    linarith
  apply (div_eq_div_iff hZr heb).mpr
  linarith

lemma x_const_of_eb_zero {a b r : ℝ²} (sl ic : ℝ) (hr : r 1 = sl * r 0 + ic)
    (heb : sl * b 0 + ic - b 1 = 0) (hea : sl * a 0 + ic - a 1 ≠ 0) (hZr : Z a b r ≠ 0) :
    X a b r / Z a b r = ((b 0 - a 0) + (b 1 - a 1) * sl) / (sl * a 0 + ic - a 1) := by
  have hid := master_line_id a b r sl ic
  rw [heb, hr] at hid
  have heq : (sl * a 0 + ic - a 1) * X a b r = ((b 0 - a 0) + (b 1 - a 1) * sl) * Z a b r := by
    linarith
  apply (div_eq_div_iff hZr hea).mpr
  linarith

lemma mem_range_of_inj_ne {s : Fin 3 → Fin 4} {u j : Fin 4}
    (hs : Function.Injective s) (hne : ∀ i, s i ≠ u) (hju : j ≠ u) :
    j ∈ Set.range s := by
  have hsub : Finset.univ.image s ⊆ Finset.univ.erase u := by
    intro k hk
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_erase.mpr ⟨hne i, Finset.mem_univ _⟩
  have hcard : (Finset.univ.erase u : Finset (Fin 4)).card ≤ (Finset.univ.image s).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin,
      Finset.card_image_of_injective _ hs, Finset.card_fin]
  have heq : Finset.univ.image s = Finset.univ.erase u :=
    Finset.eq_of_subset_of_card_le hsub hcard
  have hmem : j ∈ Finset.univ.image s := by
    rw [heq]
    exact Finset.mem_erase.mpr ⟨hju, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
  exact ⟨i, hi⟩

end ProjChartR2H1

open EuclideanGeometry ProjChartR2H1
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H1_R2.H1 := by
  intro K V hK_mob hK_pole W U F a b D hnc haW hbW hab hUW hF hU
  let S : Finset ℝ² := W.filter (fun r => r ∈ line[ℝ, a, b])
  let W' : Finset ℝ² := W.filter (fun r => r ∉ line[ℝ, a, b])
  let P : Finset (ℝ × ℝ) := W'.image (Phi a b)
  let T : Finset (ℝ × ℝ) := (U.filter (fun r => r ∉ line[ℝ, a, b])).image (Phi a b)
  let Fgood : Finset (AffineSubspace ℝ ℝ²) := F.filter (fun L => ∀ s ∈ S, s ∉ L)
  let lineOf : AffineSubspace ℝ ℝ² → ℝ × ℝ := fun L =>
    if h : L ∈ F then
      let q := (hF L h).2.choose
      let sl := (q 1 1 - q 0 1) / (q 1 0 - q 0 0)
      let ic := q 0 1 - sl * q 0 0
      let ea := sl * a 0 + ic - a 1
      let eb := sl * b 0 + ic - b 1
      let aX := (b 0 - a 0) + (b 1 - a 1) * sl
      (ea / eb, -aX / eb)
    else (0, 0)
  let G : Finset (ℝ × ℝ) := Fgood.image lineOf
  have hns_pos : 0 < normSq a b := normSq_pos hab
  have hns_ne : normSq a b ≠ 0 := hns_pos.ne'
  have haS : a ∈ S := Finset.mem_filter.mpr ⟨haW, left_mem_affineSpan_pair ℝ a b⟩
  have hbS : b ∈ S := Finset.mem_filter.mpr ⟨hbW, right_mem_affineSpan_pair ℝ a b⟩
  have hS_col : Collinear ℝ (S : Set ℝ²) := by
    apply collinear_of_linear_eq (b 1 - a 1) (-(b 0 - a 0))
        ((b 1 - a 1) * a 0 - (b 0 - a 0) * a 1)
    · by_contra hc
      push Not at hc
      exact hab (OMA.R_Erdos101_erdos_101_R7.r2_ext (by linarith) (by linarith))
    · intro r hr
      have hrL : r ∈ line[ℝ, a, b] := (Finset.mem_filter.mp hr).2
      have hZr : Z a b r = 0 := (Z_eq_zero_iff hab).mpr hrL
      unfold Z at hZr
      linarith
  have hS_card : S.card ≤ 4 :=
    card_le_four_of_collinear hnc (Finset.filter_subset _ _) hS_col
  have hW'_Z : ∀ r ∈ W', Z a b r ≠ 0 := fun r hr =>
    mt (Z_eq_zero_iff hab).mp (Finset.mem_filter.mp hr).2
  have hU'_sub_W' : U.filter (fun r => r ∉ line[ℝ, a, b]) ⊆ W' := by
    intro r hr
    obtain ⟨hrU, hrnL⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨hUW hrU, hrnL⟩
  have hU'_Z : ∀ r ∈ U.filter (fun r => r ∉ line[ℝ, a, b]), Z a b r ≠ 0 := fun r hr =>
    hW'_Z r (hU'_sub_W' hr)
  refine ⟨P, G, T, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.card_image_le.trans (Finset.card_le_card (Finset.filter_subset _ _))
  · have hTcard : T.card = (U.filter (fun r => r ∉ line[ℝ, a, b])).card :=
      Finset.card_image_of_injOn (Phi_injOn hab |>.mono hU'_Z)
    have hUL_sub_S : U.filter (fun r => r ∈ line[ℝ, a, b]) ⊆ S := by
      intro r hr
      obtain ⟨hrU, hrL⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨hUW hrU, hrL⟩
    have hUL_card : (U.filter (fun r => r ∈ line[ℝ, a, b])).card ≤ 4 :=
      (Finset.card_le_card hUL_sub_S).trans hS_card
    have hsplit := card_filter_add_card_filter_not U (fun r => r ∈ line[ℝ, a, b])
    omega
  · exact Finset.image_subset_image hU'_sub_W'
  · intro x
    constructor
    · let Ax : Finset ℝ² := W'.filter (fun r => (Phi a b r).1 = x)
      have hAx_sub : insert b Ax ⊆ W := by
        intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hrAx
        · exact hbW
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hrAx).1).1
      have hAx_col : Collinear ℝ ((insert b Ax : Finset ℝ²) : Set ℝ²) := by
        apply collinear_of_linear_eq ((b 0 - a 0) - x * (b 1 - a 1))
            ((b 1 - a 1) + x * (b 0 - a 0))
            (((b 0 - a 0) - x * (b 1 - a 1)) * b 0 + ((b 1 - a 1) + x * (b 0 - a 0)) * b 1)
        · by_contra hc
          push Not at hc
          have hsq : ((b 0 - a 0) - x * (b 1 - a 1)) ^ 2 +
              ((b 1 - a 1) + x * (b 0 - a 0)) ^ 2 = (1 + x ^ 2) * normSq a b := by
            unfold normSq
            ring
          have hlhs : ((b 0 - a 0) - x * (b 1 - a 1)) ^ 2 +
              ((b 1 - a 1) + x * (b 0 - a 0)) ^ 2 = 0 := by
            rw [hc.1, hc.2]
            norm_num
          have hrhs : 0 < (1 + x ^ 2) * normSq a b := mul_pos (by positivity) hns_pos
          linarith
        · intro r hr
          rcases Finset.mem_insert.mp hr with rfl | hrAx
          · ring
          · have hrW' := (Finset.mem_filter.mp hrAx).1
            have hZr : Z a b r ≠ 0 := hW'_Z r hrW'
            have hfst : X a b r / Z a b r = x := (Finset.mem_filter.mp hrAx).2
            have hXZ : X a b r - x * Z a b r = 0 := by
              have := (div_eq_iff hZr).mp hfst
              linarith
            have hid : ((b 0 - a 0) - x * (b 1 - a 1)) * r 0 +
                ((b 1 - a 1) + x * (b 0 - a 0)) * r 1 -
                (((b 0 - a 0) - x * (b 1 - a 1)) * b 0 +
                  ((b 1 - a 1) + x * (b 0 - a 0)) * b 1) =
                X a b r - x * Z a b r := by
              unfold X Z
              ring
            linarith
      have hcard4 : (insert b Ax).card ≤ 4 :=
        card_le_four_of_collinear hnc hAx_sub hAx_col
      have hb_not : b ∉ Ax := by
        intro hbAx
        have hbW' := (Finset.mem_filter.mp hbAx).1
        exact (Finset.mem_filter.mp hbW').2 (right_mem_affineSpan_pair ℝ a b)
      rw [Finset.card_insert_of_notMem hb_not] at hcard4
      have hPsub : P.filter (fun p => p.1 = x) ⊆ Ax.image (Phi a b) := by
        intro p hp
        obtain ⟨hpP, hpx⟩ := Finset.mem_filter.mp hp
        obtain ⟨r, hrW', rfl⟩ := Finset.mem_image.mp hpP
        exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hrW', hpx⟩, rfl⟩
      exact (Finset.card_le_card hPsub).trans (Finset.card_image_le.trans (by omega))
    · let Ay : Finset ℝ² := W'.filter (fun r => (Phi a b r).2 = x)
      have hAy_sub : insert a Ay ⊆ W := by
        intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hrAy
        · exact haW
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hrAy).1).1
      have hAy_col : Collinear ℝ ((insert a Ay : Finset ℝ²) : Set ℝ²) := by
        apply collinear_of_linear_eq ((b 0 - a 0) - x * (b 1 - a 1))
            ((b 1 - a 1) + x * (b 0 - a 0))
            (((b 0 - a 0) - x * (b 1 - a 1)) * a 0 + ((b 1 - a 1) + x * (b 0 - a 0)) * a 1)
        · by_contra hc
          push Not at hc
          have hsq : ((b 0 - a 0) - x * (b 1 - a 1)) ^ 2 +
              ((b 1 - a 1) + x * (b 0 - a 0)) ^ 2 = (1 + x ^ 2) * normSq a b := by
            unfold normSq
            ring
          have hlhs : ((b 0 - a 0) - x * (b 1 - a 1)) ^ 2 +
              ((b 1 - a 1) + x * (b 0 - a 0)) ^ 2 = 0 := by
            rw [hc.1, hc.2]
            norm_num
          have hrhs : 0 < (1 + x ^ 2) * normSq a b := mul_pos (by positivity) hns_pos
          linarith
        · intro r hr
          rcases Finset.mem_insert.mp hr with rfl | hrAy
          · ring
          · have hrW' := (Finset.mem_filter.mp hrAy).1
            have hZr : Z a b r ≠ 0 := hW'_Z r hrW'
            have hsnd : Y a b r / Z a b r = x := (Finset.mem_filter.mp hrAy).2
            have hYZ : Y a b r - x * Z a b r = 0 := by
              have := (div_eq_iff hZr).mp hsnd
              linarith
            have hid : ((b 0 - a 0) - x * (b 1 - a 1)) * r 0 +
                ((b 1 - a 1) + x * (b 0 - a 0)) * r 1 -
                (((b 0 - a 0) - x * (b 1 - a 1)) * a 0 +
                  ((b 1 - a 1) + x * (b 0 - a 0)) * a 1) =
                Y a b r - x * Z a b r := by
              unfold Y Z
              ring
            linarith
      have hcard4 : (insert a Ay).card ≤ 4 :=
        card_le_four_of_collinear hnc hAy_sub hAy_col
      have ha_not : a ∉ Ay := by
        intro haAy
        have haW' := (Finset.mem_filter.mp haAy).1
        exact (Finset.mem_filter.mp haW').2 (left_mem_affineSpan_pair ℝ a b)
      rw [Finset.card_insert_of_notMem ha_not] at hcard4
      have hPsub : P.filter (fun p => p.2 = x) ⊆ Ay.image (Phi a b) := by
        intro p hp
        obtain ⟨hpP, hpx⟩ := Finset.mem_filter.mp hp
        obtain ⟨r, hrW', rfl⟩ := Finset.mem_image.mp hpP
        exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hrW', hpx⟩, rfl⟩
      exact (Finset.card_le_card hPsub).trans (Finset.card_image_le.trans (by omega))
  · intro l
    by_cases hdiag : l.1 = 1 ∧ l.2 = 0
    · have hempty : P.filter (fun p => p.2 = l.1 * p.1 + l.2) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hpP hJ
        obtain ⟨r, hrW', rfl⟩ := Finset.mem_image.mp hpP
        have hZr : Z a b r ≠ 0 := hW'_Z r hrW'
        have hYX : Y a b r / Z a b r = X a b r / Z a b r := by
          dsimp only [Phi] at hJ
          rw [hdiag.1, hdiag.2, one_mul, add_zero] at hJ
          exact hJ
        have hYX' : Y a b r = X a b r := by
          have := (div_eq_div_iff hZr hZr).mp hYX
          exact mul_right_cancel₀ hZr this
        have hdiff := Y_sub_X a b r
        rw [hYX', sub_self] at hdiff
        exact hns_ne hdiff.symm
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le 4
    · have hcpos : 0 < (1 - l.1) ^ 2 + l.2 ^ 2 := by
        by_contra hle
        push Not at hle
        have h1 : 1 - l.1 = 0 := by nlinarith [sq_nonneg (1 - l.1), sq_nonneg l.2]
        have h2 : l.2 = 0 := by nlinarith [sq_nonneg (1 - l.1), sq_nonneg l.2]
        exact hdiag ⟨by linarith, h2⟩
      let Al : Finset ℝ² := W'.filter (fun r => (Phi a b r).2 = l.1 * (Phi a b r).1 + l.2)
      let c0 := (1 - l.1) * (b 0 - a 0) - l.2 * (b 1 - a 1)
      let c1 := (1 - l.1) * (b 1 - a 1) + l.2 * (b 0 - a 0)
      have hAl_col : Collinear ℝ (Al : Set ℝ²) := by
        apply collinear_of_linear_eq c0 c1 (c0 * a 0 + c1 * a 1 - l.1 * normSq a b)
        · by_contra hc
          push Not at hc
          have hsq : c0 ^ 2 + c1 ^ 2 = ((1 - l.1) ^ 2 + l.2 ^ 2) * normSq a b := by
            dsimp only [c0, c1]
            unfold normSq
            ring
          have hlhs : c0 ^ 2 + c1 ^ 2 = 0 := by
            rw [hc.1, hc.2]
            norm_num
          have hrhs : 0 < ((1 - l.1) ^ 2 + l.2 ^ 2) * normSq a b := mul_pos hcpos hns_pos
          linarith
        · intro r hrAl
          have hrW' := (Finset.mem_filter.mp hrAl).1
          have hZr : Z a b r ≠ 0 := hW'_Z r hrW'
          have hJ : Y a b r / Z a b r = l.1 * (X a b r / Z a b r) + l.2 :=
            (Finset.mem_filter.mp hrAl).2
          have hmul : Z a b r * (Y a b r / Z a b r) =
              Z a b r * (l.1 * (X a b r / Z a b r) + l.2) := congrArg (Z a b r * ·) hJ
          have hlin : Y a b r = l.1 * X a b r + l.2 * Z a b r := by
            have h1 : Z a b r * (Y a b r / Z a b r) = Y a b r := mul_div_cancel₀ _ hZr
            have h2 : Z a b r * (X a b r / Z a b r) = X a b r := mul_div_cancel₀ _ hZr
            calc
              Y a b r = Z a b r * (Y a b r / Z a b r) := h1.symm
              _ = Z a b r * (l.1 * (X a b r / Z a b r) + l.2) := hmul
              _ = l.1 * (Z a b r * (X a b r / Z a b r)) + l.2 * Z a b r := by ring
              _ = l.1 * X a b r + l.2 * Z a b r := by rw [h2]
          have hYX := Y_sub_X a b r
          have hid : c0 * r 0 + c1 * r 1 - (c0 * a 0 + c1 * a 1 - l.1 * normSq a b) =
              (1 - l.1) * Y a b r - l.2 * Z a b r + l.1 * (Y a b r - X a b r) := by
            dsimp only [c0, c1]
            unfold X Y Z normSq
            ring
          have hzero : (1 - l.1) * Y a b r - l.2 * Z a b r + l.1 * (Y a b r - X a b r) = 0 := by
            linarith
          linarith
      have hcard4 : Al.card ≤ 4 :=
        card_le_four_of_collinear hnc ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
          hAl_col
      have hPsub : P.filter (fun p => p.2 = l.1 * p.1 + l.2) ⊆ Al.image (Phi a b) := by
        intro p hp
        obtain ⟨hpP, hpJ⟩ := Finset.mem_filter.mp hp
        obtain ⟨r, hrW', rfl⟩ := Finset.mem_image.mp hpP
        exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hrW', hpJ⟩, rfl⟩
      exact (Finset.card_le_card hPsub).trans (Finset.card_image_le.trans hcard4)
  · intro l hlG
    obtain ⟨L, hLFgood, hlineOf⟩ := Finset.mem_image.mp hlG
    obtain ⟨hLF, hdisj⟩ := Finset.mem_filter.mp hLFgood
    have hL4 : L ∈ linesWithPointsFor 4 (W : Set ℝ²) := (hF L hLF).1
    have hqex : ∃ q : Fin 4 → ℝ², (∀ i, q i ∈ W ∧ q i ∈ L) ∧
        Function.Injective (fun i => q i 0) ∧ K (fun i => q i 0) := (hF L hLF).2
    let q : Fin 4 → ℝ² := hqex.choose
    have hq_spec := hqex.choose_spec
    have hqW : ∀ i, q i ∈ W ∧ q i ∈ L := hq_spec.1
    have hqinj : Function.Injective (fun i => q i 0) := hq_spec.2.1
    have hqK : K (fun i => q i 0) := hq_spec.2.2
    obtain ⟨_, hL_eq⟩ := line_eq_of_four hL4 q hqW hqinj
    dsimp only at hL_eq
    set sl := (q 1 1 - q 0 1) / (q 1 0 - q 0 0)
    set ic := q 0 1 - sl * q 0 0
    set ea := sl * a 0 + ic - a 1
    set eb := sl * b 0 + ic - b 1
    set aX := (b 0 - a 0) + (b 1 - a 1) * sl
    set bX := (b 1 - a 1) * ic - ((b 0 - a 0) * b 0 + (b 1 - a 1) * b 1)
    set gZ := (b 1 - a 1) - (b 0 - a 0) * sl
    set dZ := -(b 0 - a 0) * ic - ((b 1 - a 1) * a 0 - (b 0 - a 0) * a 1)
    have hl_eq : l = (ea / eb, -aX / eb) := by
      have h1 : lineOf L = (ea / eb, -aX / eb) := by
        dsimp only [lineOf]
        rw [dif_pos hLF]
      exact hlineOf.symm.trans h1
    have heb : eb ≠ 0 := by
      intro h0
      have hbL : b ∈ L := (hL_eq b).mpr (by dsimp only [eb] at h0; linarith)
      exact hdisj b hbS hbL
    have hdet : aX * dZ - bX * gZ ≠ 0 := by
      rw [det_X_Z]
      exact mul_ne_zero (neg_ne_zero.mpr hns_ne) heb
    have hqW' : ∀ i, q i ∈ W' := by
      intro i
      refine Finset.mem_filter.mpr ⟨(hqW i).1, ?_⟩
      intro hmem
      have hqiS : q i ∈ S := Finset.mem_filter.mpr ⟨(hqW i).1, hmem⟩
      exact hdisj (q i) hqiS (hqW i).2
    have hq_lin : ∀ i, q i 1 = sl * q i 0 + ic := fun i => (hL_eq (q i)).mp (hqW i).2
    have hq_Z : ∀ i, gZ * q i 0 + dZ ≠ 0 := by
      intro i
      rw [← line_eq_Z a b (q i) sl ic (hq_lin i)]
      exact hW'_Z (q i) (hqW' i)
    have hq_fst : ∀ i, (Phi a b (q i)).1 = (aX * q i 0 + bX) / (gZ * q i 0 + dZ) := by
      intro i
      dsimp only [Phi]
      rw [line_eq_X a b (q i) sl ic (hq_lin i), line_eq_Z a b (q i) sl ic (hq_lin i)]
    refine ⟨fun i => Phi a b (q i), ?_, ?_, ?_⟩
    · intro i
      refine ⟨Finset.mem_image.mpr ⟨q i, hqW' i, rfl⟩, ?_⟩
      dsimp only [Phi]
      rw [hl_eq]
      exact (J_iff_on_line hab sl ic heb (hW'_Z (q i) (hqW' i))).mpr (hq_lin i)
    · intro i j hij
      have hij' : (aX * q i 0 + bX) / (gZ * q i 0 + dZ) =
          (aX * q j 0 + bX) / (gZ * q j 0 + dZ) := by
        simpa only [hq_fst] using hij
      by_contra hne
      have hqne : q i 0 ≠ q j 0 := hqinj.ne hne
      have hnd := div_ne_zero (mul_ne_zero hdet (sub_ne_zero.mpr hqne))
        (mul_ne_zero (hq_Z i) (hq_Z j))
      apply hnd
      rw [← RatioPencil101.difference (q i 0) (q j 0) aX bX gZ dZ (hq_Z i) (hq_Z j)]
      exact sub_eq_zero.mpr hij'
    · have hK_mapped := hK_mob (fun i => q i 0) aX bX gZ dZ hdet hq_Z hqK
      have hfun : (fun i => (Phi a b (q i)).1) =
          (fun i => (aX * q i 0 + bX) / (gZ * q i 0 + dZ)) := funext hq_fst
      rw [hfun]
      exact hK_mapped
  · intro p hpT
    obtain ⟨r, hrU', rfl⟩ := Finset.mem_image.mp hpT
    obtain ⟨hrU, hrnL⟩ := Finset.mem_filter.mp hrU'
    have hrW : r ∈ W := hUW hrU
    have hrW' : r ∈ W' := Finset.mem_filter.mpr ⟨hrW, hrnL⟩
    have hZr : Z a b r ≠ 0 := hW'_Z r hrW'
    have hra : r ≠ a := fun h => hrnL (h ▸ left_mem_affineSpan_pair ℝ a b)
    have hrb : r ≠ b := fun h => hrnL (h ▸ right_mem_affineSpan_pair ℝ a b)
    obtain ⟨⟨La, hLaF, haLa, hrLa⟩, ⟨Lb, hLbF, hbLb, hrLb⟩, hdeg⟩ := hU r hrU
    constructor
    · -- Row witness x via La (a ∈ La, r ∈ La)
      have hLa4 : La ∈ linesWithPointsFor 4 (W : Set ℝ²) := (hF La hLaF).1
      obtain ⟨qa, hqaW, hqainj, hqaK⟩ := (hF La hLaF).2
      obtain ⟨hqa_mem, hLa_eq⟩ := line_eq_of_four hLa4 qa hqaW hqainj
      dsimp only at hLa_eq
      set sla := (qa 1 1 - qa 0 1) / (qa 1 0 - qa 0 0)
      set ica := qa 0 1 - sla * qa 0 0
      set eaa := sla * a 0 + ica - a 1
      set eba := sla * b 0 + ica - b 1
      set aXa := (b 0 - a 0) + (b 1 - a 1) * sla
      set bXa := (b 1 - a 1) * ica - ((b 0 - a 0) * b 0 + (b 1 - a 1) * b 1)
      set gZa := (b 1 - a 1) - (b 0 - a 0) * sla
      set dZa := -(b 0 - a 0) * ica - ((b 1 - a 1) * a 0 - (b 0 - a 0) * a 1)
      have heaa : eaa = 0 := by
        have ha_eq := (hLa_eq a).mp haLa
        dsimp only [eaa]
        linarith
      have hb_not_La : b ∉ La := by
        intro hbLa
        have hLab : La = line[ℝ, a, b] :=
          (OMA.R_Erdos101_erdos_101_R7.line_through hLa4 haLa hbLa hab).symm
        exact hrnL (hLab ▸ hrLa)
      have heba : eba ≠ 0 := by
        intro h0
        exact hb_not_La ((hLa_eq b).mpr (by dsimp only [eba] at h0; linarith))
      have hdeta : aXa * dZa - bXa * gZa ≠ 0 := by
        rw [det_X_Z]
        exact mul_ne_zero (neg_ne_zero.mpr hns_ne) heba
      obtain ⟨u, hu⟩ := (hqa_mem a haW).mp haLa
      obtain ⟨jr, hjr⟩ := (hqa_mem r hrW).mp hrLa
      have hjr_ne : jr ≠ u := fun h => hra (hjr.symm.trans (h ▸ hu))
      have hqa_lin : ∀ i, qa i 1 = sla * qa i 0 + ica := fun i => (hLa_eq (qa i)).mp (hqaW i).2
      have hqa_not_ab : ∀ i, i ≠ u → qa i ∉ line[ℝ, a, b] := by
        intro i hiu hiab
        have hqia : qa i ≠ a := by
          intro heq
          apply hiu
          exact hqainj (congrArg (fun q : ℝ² => q 0) (heq.trans hu.symm))
        have hLa_eq_ab : La = line[ℝ, a, b] := by
          have h1 : line[ℝ, a, qa i] = La :=
            OMA.R_Erdos101_erdos_101_R7.line_through hLa4 haLa (hqaW i).2 hqia.symm
          have h2 : line[ℝ, a, qa i] = line[ℝ, a, b] :=
            affineSpan_pair_eq_of_mem_of_mem_of_ne
              (left_mem_affineSpan_pair ℝ a b) hiab hqia.symm
          exact h1.symm.trans h2
        exact hrnL (hLa_eq_ab ▸ hrLa)
      have hpolea : gZa * qa u 0 + dZa = 0 := by
        rw [← line_eq_Z a b (qa u) sla ica (hqa_lin u), hu, Z_self_fst]
      have hfina : ∀ i, i ≠ u → gZa * qa i 0 + dZa ≠ 0 := by
        intro i hiu
        rw [← line_eq_Z a b (qa i) sla ica (hqa_lin i)]
        exact mt (Z_eq_zero_iff hab).mp (hqa_not_ab i hiu)
      obtain ⟨sa, hsa_inj, hsanu, hVx⟩ := hK_pole (fun i => qa i 0) hqainj u aXa bXa gZa dZa
        hdeta hpolea hfina hqaK
      have hsa_Z : ∀ i, Z a b (qa (sa i)) ≠ 0 := by
        intro i
        rw [line_eq_Z a b (qa (sa i)) sla ica (hqa_lin (sa i))]
        exact hfina (sa i) (hsanu i)
      have hx_eq : ∀ i, (aXa * qa (sa i) 0 + bXa) / (gZa * qa (sa i) 0 + dZa) =
          (Phi a b (qa (sa i))).1 := by
        intro i
        dsimp only [Phi]
        rw [line_eq_X a b (qa (sa i)) sla ica (hqa_lin (sa i)),
          line_eq_Z a b (qa (sa i)) sla ica (hqa_lin (sa i))]
      have hr_lin : r 1 = sla * r 0 + ica := (hLa_eq r).mp hrLa
      have hy_const_r : (Phi a b r).2 = -aXa / eba := by
        dsimp only [Phi]
        exact y_const_of_ea_zero sla ica hr_lin heaa heba hZr
      have hy_const_sa : ∀ i, (Phi a b (qa (sa i))).2 = (Phi a b r).2 := by
        intro i
        rw [hy_const_r]
        dsimp only [Phi]
        exact y_const_of_ea_zero sla ica (hqa_lin (sa i)) heaa heba (hsa_Z i)
      -- Now column witness y via Lb (b ∈ Lb, r ∈ Lb)
      have hLb4 : Lb ∈ linesWithPointsFor 4 (W : Set ℝ²) := (hF Lb hLbF).1
      obtain ⟨qb, hqbW, hqbinj, hqbK⟩ := (hF Lb hLbF).2
      obtain ⟨hqb_mem, hLb_eq⟩ := line_eq_of_four hLb4 qb hqbW hqbinj
      dsimp only at hLb_eq
      set slb := (qb 1 1 - qb 0 1) / (qb 1 0 - qb 0 0)
      set icb := qb 0 1 - slb * qb 0 0
      set eab := slb * a 0 + icb - a 1
      set ebb := slb * b 0 + icb - b 1
      set aYb := (b 0 - a 0) + (b 1 - a 1) * slb
      set bYb := (b 1 - a 1) * icb - ((b 0 - a 0) * a 0 + (b 1 - a 1) * a 1)
      set gZb := (b 1 - a 1) - (b 0 - a 0) * slb
      set dZb := -(b 0 - a 0) * icb - ((b 1 - a 1) * a 0 - (b 0 - a 0) * a 1)
      have hebb : ebb = 0 := by
        have hb_eq := (hLb_eq b).mp hbLb
        dsimp only [ebb]
        linarith
      have ha_not_Lb : a ∉ Lb := by
        intro haLb
        have hLab : Lb = line[ℝ, a, b] :=
          (OMA.R_Erdos101_erdos_101_R7.line_through hLb4 haLb hbLb hab).symm
        exact hrnL (hLab ▸ hrLb)
      have heab : eab ≠ 0 := by
        intro h0
        exact ha_not_Lb ((hLb_eq a).mpr (by dsimp only [eab] at h0; linarith))
      have hdetb : aYb * dZb - bYb * gZb ≠ 0 := by
        rw [det_Y_Z]
        exact mul_ne_zero (neg_ne_zero.mpr hns_ne) heab
      obtain ⟨ub, hub⟩ := (hqb_mem b hbW).mp hbLb
      obtain ⟨jrb, hjrb⟩ := (hqb_mem r hrW).mp hrLb
      have hjrb_ne : jrb ≠ ub := fun h => hrb (hjrb.symm.trans (h ▸ hub))
      have hqb_lin : ∀ i, qb i 1 = slb * qb i 0 + icb := fun i => (hLb_eq (qb i)).mp (hqbW i).2
      have hqb_not_ab : ∀ i, i ≠ ub → qb i ∉ line[ℝ, a, b] := by
        intro i hiu hiab
        have hqib : qb i ≠ b := by
          intro heq
          apply hiu
          exact hqbinj (congrArg (fun q : ℝ² => q 0) (heq.trans hub.symm))
        have hLb_eq_ab : Lb = line[ℝ, a, b] := by
          have h1 : line[ℝ, qb i, b] = Lb :=
            OMA.R_Erdos101_erdos_101_R7.line_through hLb4 (hqbW i).2 hbLb hqib
          have h2 : line[ℝ, qb i, b] = line[ℝ, a, b] :=
            affineSpan_pair_eq_of_mem_of_mem_of_ne
              hiab (right_mem_affineSpan_pair ℝ a b) hqib
          exact h1.symm.trans h2
        exact hrnL (hLb_eq_ab ▸ hrLb)
      have hpoleb : gZb * qb ub 0 + dZb = 0 := by
        rw [← line_eq_Z a b (qb ub) slb icb (hqb_lin ub), hub, Z_self_snd]
      have hfinb : ∀ i, i ≠ ub → gZb * qb i 0 + dZb ≠ 0 := by
        intro i hiu
        rw [← line_eq_Z a b (qb i) slb icb (hqb_lin i)]
        exact mt (Z_eq_zero_iff hab).mp (hqb_not_ab i hiu)
      obtain ⟨sb, hsb_inj, hsbnu, hVy⟩ := hK_pole (fun i => qb i 0) hqbinj ub aYb bYb gZb dZb
        hdetb hpoleb hfinb hqbK
      have hsb_Z : ∀ i, Z a b (qb (sb i)) ≠ 0 := by
        intro i
        rw [line_eq_Z a b (qb (sb i)) slb icb (hqb_lin (sb i))]
        exact hfinb (sb i) (hsbnu i)
      have hy_eq : ∀ i, (aYb * qb (sb i) 0 + bYb) / (gZb * qb (sb i) 0 + dZb) =
          (Phi a b (qb (sb i))).2 := by
        intro i
        dsimp only [Phi]
        rw [line_eq_Y a b (qb (sb i)) slb icb (hqb_lin (sb i)),
          line_eq_Z a b (qb (sb i)) slb icb (hqb_lin (sb i))]
      have hr_linb : r 1 = slb * r 0 + icb := (hLb_eq r).mp hrLb
      have hx_const_r : (Phi a b r).1 = aYb / eab := by
        dsimp only [Phi]
        exact x_const_of_eb_zero slb icb hr_linb hebb heab hZr
      have hx_const_sb : ∀ i, (Phi a b (qb (sb i))).1 = (Phi a b r).1 := by
        intro i
        rw [hx_const_r]
        dsimp only [Phi]
        exact x_const_of_eb_zero slb icb (hqb_lin (sb i)) hebb heab (hsb_Z i)
      refine ⟨fun i => (aXa * qa (sa i) 0 + bXa) / (gZa * qa (sa i) 0 + dZa),
        fun i => (aYb * qb (sb i) 0 + bYb) / (gZb * qb (sb i) 0 + dZb),
        hVx, hVy, ?_, ?_, ?_⟩
      · intro i
        constructor
        · have hpair : ((aXa * qa (sa i) 0 + bXa) / (gZa * qa (sa i) 0 + dZa), (Phi a b r).2) =
              Phi a b (qa (sa i)) := by
            ext
            · exact hx_eq i
            · exact (hy_const_sa i).symm
          rw [hpair]
          exact Finset.mem_image.mpr
            ⟨qa (sa i), Finset.mem_filter.mpr ⟨(hqaW (sa i)).1, hqa_not_ab (sa i) (hsanu i)⟩, rfl⟩
        · have hpair : ((Phi a b r).1, (aYb * qb (sb i) 0 + bYb) / (gZb * qb (sb i) 0 + dZb)) =
              Phi a b (qb (sb i)) := by
            ext
            · exact (hx_const_sb i).symm
            · exact hy_eq i
          rw [hpair]
          exact Finset.mem_image.mpr
            ⟨qb (sb i), Finset.mem_filter.mpr ⟨(hqbW (sb i)).1, hqb_not_ab (sb i) (hsbnu i)⟩, rfl⟩
      · obtain ⟨ia, hia⟩ := mem_range_of_inj_ne hsa_inj hsanu hjr_ne
        refine ⟨ia, ?_⟩
        dsimp only
        rw [hx_eq ia, hia, hjr]
      · obtain ⟨ib, hib⟩ := mem_range_of_inj_ne hsb_inj hsbnu hjrb_ne
        refine ⟨ib, ?_⟩
        dsimp only
        rw [hy_eq ib, hib, hjrb]
    · -- Degree bound D ≤ (G.filter (fun l => Phi a b r ∈ l)).card + 4
      let Fr := F.filter (fun L => r ∈ L)
      let Fr_good := Fr.filter (fun L => ∀ s ∈ S, s ∉ L)
      let Fr_bad := Fr.filter (fun L => ¬ ∀ s ∈ S, s ∉ L)
      have hFr_split := card_filter_add_card_filter_not Fr (fun L => ∀ s ∈ S, s ∉ L)
      have hgood_le : Fr_good.card ≤
          (G.filter (fun l => (Phi a b r).2 = l.1 * (Phi a b r).1 + l.2)).card := by
        apply Finset.card_le_card_of_injOn lineOf
        · intro L hL
          obtain ⟨hLFr, hdisj⟩ := Finset.mem_filter.mp hL
          obtain ⟨hLF, hrL⟩ := Finset.mem_filter.mp hLFr
          have hLFgood : L ∈ Fgood := Finset.mem_filter.mpr ⟨hLF, hdisj⟩
          have hlG : lineOf L ∈ G := Finset.mem_image.mpr ⟨L, hLFgood, rfl⟩
          have hL4 : L ∈ linesWithPointsFor 4 (W : Set ℝ²) := (hF L hLF).1
          have hqex : ∃ q : Fin 4 → ℝ², (∀ i, q i ∈ W ∧ q i ∈ L) ∧
              Function.Injective (fun i => q i 0) ∧ K (fun i => q i 0) := (hF L hLF).2
          let q := hqex.choose
          have hqW := hqex.choose_spec.1
          have hqinj := hqex.choose_spec.2.1
          obtain ⟨_, hL_eq⟩ := line_eq_of_four hL4 q hqW hqinj
          dsimp only at hL_eq
          set sl := (q 1 1 - q 0 1) / (q 1 0 - q 0 0)
          set ic := q 0 1 - sl * q 0 0
          set eb := sl * b 0 + ic - b 1
          have heb : eb ≠ 0 := by
            intro h0
            exact hdisj b hbS ((hL_eq b).mpr (by dsimp only [eb] at h0; linarith))
          have hlineOf_eq : lineOf L =
              ((sl * a 0 + ic - a 1) / eb, -((b 0 - a 0) + (b 1 - a 1) * sl) / eb) := by
            dsimp only [lineOf]
            rw [dif_pos hLF]
          refine Finset.mem_filter.mpr ⟨hlG, ?_⟩
          rw [hlineOf_eq]
          dsimp only [Phi]
          exact (J_iff_on_line hab sl ic heb hZr).mpr ((hL_eq r).mp hrL)
        · intro L₁ hL₁ L₂ hL₂ hlineEq
          have hLF₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hL₁).1).1
          have hdisj₁ := (Finset.mem_filter.mp hL₁).2
          have hLF₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hL₂).1).1
          have hdisj₂ := (Finset.mem_filter.mp hL₂).2
          have hL4₁ := (hF L₁ hLF₁).1
          have hqex₁ : ∃ q : Fin 4 → ℝ², (∀ i, q i ∈ W ∧ q i ∈ L₁) ∧
              Function.Injective (fun i => q i 0) ∧ K (fun i => q i 0) := (hF L₁ hLF₁).2
          let q₁ := hqex₁.choose
          have hqW₁ := hqex₁.choose_spec.1
          have hqinj₁ := hqex₁.choose_spec.2.1
          obtain ⟨_, hL₁_eq⟩ := line_eq_of_four hL4₁ q₁ hqW₁ hqinj₁
          dsimp only at hL₁_eq
          set sl₁ := (q₁ 1 1 - q₁ 0 1) / (q₁ 1 0 - q₁ 0 0)
          set ic₁ := q₁ 0 1 - sl₁ * q₁ 0 0
          set eb₁ := sl₁ * b 0 + ic₁ - b 1
          have heb₁ : eb₁ ≠ 0 := by
            intro h0
            exact hdisj₁ b hbS ((hL₁_eq b).mpr (by dsimp only [eb₁] at h0; linarith))
          have hL4₂ := (hF L₂ hLF₂).1
          have hqex₂ : ∃ q : Fin 4 → ℝ², (∀ i, q i ∈ W ∧ q i ∈ L₂) ∧
              Function.Injective (fun i => q i 0) ∧ K (fun i => q i 0) := (hF L₂ hLF₂).2
          let q₂ := hqex₂.choose
          have hqW₂ := hqex₂.choose_spec.1
          have hqinj₂ := hqex₂.choose_spec.2.1
          obtain ⟨_, hL₂_eq⟩ := line_eq_of_four hL4₂ q₂ hqW₂ hqinj₂
          dsimp only at hL₂_eq
          set sl₂ := (q₂ 1 1 - q₂ 0 1) / (q₂ 1 0 - q₂ 0 0)
          set ic₂ := q₂ 0 1 - sl₂ * q₂ 0 0
          set eb₂ := sl₂ * b 0 + ic₂ - b 1
          have heb₂ : eb₂ ≠ 0 := by
            intro h0
            exact hdisj₂ b hbS ((hL₂_eq b).mpr (by dsimp only [eb₂] at h0; linarith))
          have hqZ₁ : ∀ k : Fin 4, Z a b (q₁ k) ≠ 0 := fun k hZ =>
            hdisj₁ (q₁ k) (Finset.mem_filter.mpr ⟨(hqW₁ k).1, (Z_eq_zero_iff hab).mp hZ⟩) (hqW₁ k).2
          have hJ_both : ∀ k : Fin 4,
              (Phi a b (q₁ k)).2 = (lineOf L₂).1 * (Phi a b (q₁ k)).1 + (lineOf L₂).2 := by
            intro k
            rw [← hlineEq]
            have hlineOf₁ : lineOf L₁ =
                ((sl₁ * a 0 + ic₁ - a 1) / eb₁, -((b 0 - a 0) + (b 1 - a 1) * sl₁) / eb₁) := by
              dsimp only [lineOf]
              rw [dif_pos hLF₁]
            rw [hlineOf₁]
            dsimp only [Phi]
            exact (J_iff_on_line hab sl₁ ic₁ heb₁ (hqZ₁ k)).mpr ((hL₁_eq (q₁ k)).mp (hqW₁ k).2)
          have hmem₂ : ∀ k : Fin 4, q₁ k ∈ L₂ := by
            intro k
            have hlineOf₂ : lineOf L₂ =
                ((sl₂ * a 0 + ic₂ - a 1) / eb₂, -((b 0 - a 0) + (b 1 - a 1) * sl₂) / eb₂) := by
              dsimp only [lineOf]
              rw [dif_pos hLF₂]
            have hJk := hJ_both k
            rw [hlineOf₂] at hJk
            dsimp only [Phi] at hJk
            exact (hL₂_eq (q₁ k)).mpr ((J_iff_on_line hab sl₂ ic₂ heb₂ (hqZ₁ k)).mp hJk)
          have hq01 : q₁ 0 ≠ q₁ 1 := by
            intro h0
            have hne : (0 : Fin 4) ≠ 1 := by decide
            exact hne (hqinj₁ (congrArg (fun p : ℝ² => p 0) h0))
          exact (OMA.R_Erdos101_erdos_101_R7.line_through hL4₁ (hqW₁ 0).2 (hqW₁ 1).2 hq01).symm.trans
            (OMA.R_Erdos101_erdos_101_R7.line_through hL4₂ (hmem₂ 0) (hmem₂ 1) hq01)
      have hbad_le : Fr_bad.card ≤ 4 := by
        have hpick : ∀ L, L ∈ Fr_bad → ∃ s ∈ S, s ∈ L := by
          intro L hL
          have hnot := (Finset.mem_filter.mp hL).2
          push Not at hnot
          exact hnot
        let pickS : AffineSubspace ℝ ℝ² → ℝ² := fun L =>
          if h : L ∈ Fr_bad then (hpick L h).choose else a
        have pickS_spec : ∀ L (hL : L ∈ Fr_bad), pickS L ∈ S ∧ pickS L ∈ L := by
          intro L hL
          dsimp only [pickS]
          rw [dif_pos hL]
          exact (hpick L hL).choose_spec
        have hleS : Fr_bad.card ≤ S.card := by
          apply Finset.card_le_card_of_injOn pickS
          · intro L hL
            exact (pickS_spec L (Finset.mem_coe.mp hL)).1
          · intro L₁ hL₁ L₂ hL₂ heq
            have hs₁ := pickS_spec L₁ (Finset.mem_coe.mp hL₁)
            have hs₂ := pickS_spec L₂ (Finset.mem_coe.mp hL₂)
            have hs₁_S : pickS L₁ ∈ S := hs₁.1
            have hs₁_L₁ : pickS L₁ ∈ L₁ := hs₁.2
            have hs₁_L₂ : pickS L₁ ∈ L₂ := heq.symm ▸ hs₂.2
            have hr_ne_s : r ≠ pickS L₁ := by
              intro h
              exact hrnL (h ▸ (Finset.mem_filter.mp hs₁_S).2)
            have hL₁F := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hL₁)).1).1
            have hrL₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hL₁)).1).2
            have hL₂F := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hL₂)).1).1
            have hrL₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hL₂)).1).2
            exact (OMA.R_Erdos101_erdos_101_R7.line_through (hF L₁ hL₁F).1 hrL₁ hs₁_L₁ hr_ne_s).symm.trans
              (OMA.R_Erdos101_erdos_101_R7.line_through (hF L₂ hL₂F).1 hrL₂ hs₁_L₂ hr_ne_s)
        exact hleS.trans hS_card
      change Fr_good.card + Fr_bad.card = Fr.card at hFr_split
      change D ≤ Fr.card at hdeg
      dsimp only
      omega
