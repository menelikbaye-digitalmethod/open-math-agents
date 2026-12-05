import OMAStatements.S_mo_54568

/-!
# Proof of MathOverflow 54568: Open map D⁴ → S²

We construct an explicit topological embedding `f : Disk4 → Sphere2 × EuclideanSpace ℝ (Fin 2)`
whose first-coordinate projection `Prod.fst ∘ f : Disk4 → Sphere2` is an open map.

Outline:
1. Build an explicit homeomorphism `hProd : Disk4 ≃ₜ Disk2 × Disk2` via radial rescaling between
   the `ℓ²` norm on `ℝ⁴` and the product `max` norm on `ℝ² × ℝ²`.
2. Build an explicit homeomorphism `hCap : Disk2 ≃ₜ Cap` onto the closed spherical cap
   `Cap = {w ∈ S² | w 2 ≤ 99/100}` by `w 2 = (199/100) ‖u‖² - 1` and radial scaling in `(w 0, w 1)`.
3. For each `v ∈ Disk2`, define `ψ(v) = (v 0 / 2, v 1 / 2, √(1 - ‖v‖² / 4)) ∈ S²` and an explicit
   continuous orthogonal matrix `R(v) ∈ SO(3)` mapping `(0, 0, 1)` to `ψ(v)`.
4. Define `Φ : Cap × Disk2 → Sphere2 × ℝ²` by `Φ(u, v) = (R(v) u, v)`. Since `Cap × Disk2` is
   compact and `Φ` is continuous and injective, `Φ` is a topological embedding, and hence so is
   `f = Φ ∘ (hCap × id) ∘ hProd`.
5. Its image is `{(w, v) ∈ S² × Disk2 | ⟨w, ψ(v)⟩ ≤ 99/100}`. Strict concavity of `v ↦ ⟨w₀, ψ(v)⟩`
   on the interior of `Disk2` and strict decrease along small rotations on `∂Disk2` (where
   `⟨w₀, ψ(v₀)⟩ = 99/100 > √3 / 2` forces positive horizontal dot product) show that every
   neighborhood of `v₀` in `Disk2` contains `v₁` with `⟨w₀, ψ(v₁)⟩ < 99/100`, yielding openness of
   `Prod.fst ∘ Φ` and therefore of `Prod.fst ∘ f`.
-/

namespace MO54568Proof

open OMA.S_mo_54568

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev Disk2 := ↥(Metric.closedBall (0 : E2) 1)

noncomputable def capBound : ℝ := 99 / 100
noncomputable def capCoeff : ℝ := 199 / 100

abbrev Cap := {w : Sphere2 // w.1.ofLp 2 ≤ capBound}

/-! ### Helper constructors and norm formulas for EuclideanSpace -/

def mkE2 (a b : ℝ) : E2 := WithLp.toLp 2 ![a, b]
def mkE3 (a b c : ℝ) : E3 := WithLp.toLp 2 ![a, b, c]
def mkE4 (a b c d : ℝ) : E4 := WithLp.toLp 2 ![a, b, c, d]

@[simp] lemma mkE2_0 (a b : ℝ) : (mkE2 a b).ofLp 0 = a := rfl
@[simp] lemma mkE2_1 (a b : ℝ) : (mkE2 a b).ofLp 1 = b := rfl
@[simp] lemma mkE3_0 (a b c : ℝ) : (mkE3 a b c).ofLp 0 = a := rfl
@[simp] lemma mkE3_1 (a b c : ℝ) : (mkE3 a b c).ofLp 1 = b := rfl
@[simp] lemma mkE3_2 (a b c : ℝ) : (mkE3 a b c).ofLp 2 = c := rfl
@[simp] lemma mkE4_0 (a b c d : ℝ) : (mkE4 a b c d).ofLp 0 = a := rfl
@[simp] lemma mkE4_1 (a b c d : ℝ) : (mkE4 a b c d).ofLp 1 = b := rfl
@[simp] lemma mkE4_2 (a b c d : ℝ) : (mkE4 a b c d).ofLp 2 = c := rfl
@[simp] lemma mkE4_3 (a b c d : ℝ) : (mkE4 a b c d).ofLp 3 = d := rfl

lemma norm_sq_E2 (x : E2) : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

lemma norm_sq_E3 (x : E3) : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

lemma norm_sq_E4 (x : E4) :
    ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 + x.ofLp 3 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]

lemma norm_E2_le_one_iff (x : E2) : x ∈ Metric.closedBall (0 : E2) 1 ↔ x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 ≤ 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  constructor
  · intro h
    rw [← norm_sq_E2]
    nlinarith [norm_nonneg x]
  · intro h
    rw [← norm_sq_E2] at h
    nlinarith [norm_nonneg x]

lemma norm_E3_eq_one_iff (x : E3) :
    x ∈ Metric.sphere (0 : E3) 1 ↔ x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 = 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  constructor
  · intro h
    rw [← norm_sq_E3, h]; norm_num
  · intro h
    rw [← norm_sq_E3] at h
    nlinarith [norm_nonneg x]

lemma norm_E4_le_one_iff (x : E4) :
    x ∈ Metric.closedBall (0 : E4) 1 ↔
      x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 + x.ofLp 3 ^ 2 ≤ 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  constructor
  · intro h
    rw [← norm_sq_E4]
    nlinarith [norm_nonneg x]
  · intro h
    rw [← norm_sq_E4] at h
    nlinarith [norm_nonneg x]

lemma continuous_coord_E2 (i : Fin 2) : Continuous (fun x : E2 => x.ofLp i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i)

lemma continuous_coord_E3 (i : Fin 3) : Continuous (fun x : E3 => x.ofLp i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i)

lemma continuous_coord_E4 (i : Fin 4) : Continuous (fun x : E4 => x.ofLp i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i)

lemma continuous_mkE2 {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun a => mkE2 (f a) (g a)) := by
  unfold mkE2
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact hf
  · exact hg

lemma continuous_mkE3 {α : Type*} [TopologicalSpace α] {f g h : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun a => mkE3 (f a) (g a) (h a)) := by
  unfold mkE3
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact hf
  · exact hg
  · exact hh

lemma continuous_mkE4 {α : Type*} [TopologicalSpace α] {f g h k : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) (hk : Continuous k) :
    Continuous (fun a => mkE4 (f a) (g a) (h a) (k a)) := by
  unfold mkE4
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact hf
  · exact hg
  · exact hh
  · exact hk

lemma ext_E2 {x y : E2} (h0 : x.ofLp 0 = y.ofLp 0) (h1 : x.ofLp 1 = y.ofLp 1) : x = y := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1

lemma ext_E3 {x y : E3} (h0 : x.ofLp 0 = y.ofLp 0) (h1 : x.ofLp 1 = y.ofLp 1)
    (h2 : x.ofLp 2 = y.ofLp 2) : x = y := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma ext_E4 {x y : E4} (h0 : x.ofLp 0 = y.ofLp 0) (h1 : x.ofLp 1 = y.ofLp 1)
    (h2 : x.ofLp 2 = y.ofLp 2) (h3 : x.ofLp 3 = y.ofLp 3) : x = y := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-! ### Step 1: Homeomorphism `Disk4 ≃ₜ Disk2 × Disk2` -/

def proj1 (x : E4) : E2 := mkE2 (x.ofLp 0) (x.ofLp 1)
def proj2 (x : E4) : E2 := mkE2 (x.ofLp 2) (x.ofLp 3)
def join22 (u v : E2) : E4 := mkE4 (u.ofLp 0) (u.ofLp 1) (v.ofLp 0) (v.ofLp 1)

lemma norm_sq_join22 (u v : E2) : ‖join22 u v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [norm_sq_E4, norm_sq_E2, norm_sq_E2]
  simp only [join22, mkE4_0, mkE4_1, mkE4_2, mkE4_3]
  ring

lemma norm_sq_proj_sum (x : E4) : ‖proj1 x‖ ^ 2 + ‖proj2 x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [norm_sq_E4, norm_sq_E2, norm_sq_E2]
  simp only [proj1, proj2, mkE2_0, mkE2_1]
  ring

lemma max_norm_le_norm_E4 (x : E4) : max ‖proj1 x‖ ‖proj2 x‖ ≤ ‖x‖ := by
  have hsum := norm_sq_proj_sum x
  have h1 : ‖proj1 x‖ ≤ ‖x‖ := by nlinarith [norm_nonneg (proj1 x), norm_nonneg (proj2 x), norm_nonneg x]
  have h2 : ‖proj2 x‖ ≤ ‖x‖ := by nlinarith [norm_nonneg (proj1 x), norm_nonneg (proj2 x), norm_nonneg x]
  exact max_le h1 h2

lemma max_norm_eq_zero_iff (x : E4) : max ‖proj1 x‖ ‖proj2 x‖ = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h1 : ‖proj1 x‖ = 0 := le_antisymm (le_trans (le_max_left _ _) (le_of_eq h)) (norm_nonneg _)
    have h2 : ‖proj2 x‖ = 0 := le_antisymm (le_trans (le_max_right _ _) (le_of_eq h)) (norm_nonneg _)
    have hsum := norm_sq_proj_sum x
    rw [h1, h2] at hsum
    have hx : ‖x‖ = 0 := by nlinarith [norm_nonneg x]
    exact norm_eq_zero.mp hx
  · rintro rfl
    have h1 : ‖proj1 0‖ = 0 := by
      have : ‖proj1 0‖ ^ 2 = 0 := by rw [norm_sq_E2]; simp [proj1]
      nlinarith [norm_nonneg (proj1 0)]
    have h2 : ‖proj2 0‖ = 0 := by
      have : ‖proj2 0‖ ^ 2 = 0 := by rw [norm_sq_E2]; simp [proj2]
      nlinarith [norm_nonneg (proj2 0)]
    simp [h1, h2]

noncomputable def prodFwdRaw (x : E4) : E2 × E2 :=
  let M := max ‖proj1 x‖ ‖proj2 x‖
  if M = 0 then (0, 0) else ((‖x‖ / M) • proj1 x, (‖x‖ / M) • proj2 x)

noncomputable def prodInvRaw (p : E2 × E2) : E4 :=
  let R := ‖join22 p.1 p.2‖
  if R = 0 then 0 else ((max ‖p.1‖ ‖p.2‖) / R) • join22 p.1 p.2

lemma prodFwdRaw_norm_le (x : E4) :
    ‖(prodFwdRaw x).1‖ ≤ ‖x‖ ∧ ‖(prodFwdRaw x).2‖ ≤ ‖x‖ := by
  unfold prodFwdRaw
  dsimp only
  split_ifs with hM
  · simp [norm_nonneg]
  · have hMpos : 0 < max ‖proj1 x‖ ‖proj2 x‖ :=
      lt_of_le_of_ne (le_trans (norm_nonneg _) (le_max_left _ _)) (Ne.symm hM)
    have hrnonneg : 0 ≤ ‖x‖ / max ‖proj1 x‖ ‖proj2 x‖ := div_nonneg (norm_nonneg _) hMpos.le
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hrnonneg]
    constructor
    · calc ‖x‖ / max ‖proj1 x‖ ‖proj2 x‖ * ‖proj1 x‖
          ≤ ‖x‖ / max ‖proj1 x‖ ‖proj2 x‖ * max ‖proj1 x‖ ‖proj2 x‖ :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) hrnonneg
        _ = ‖x‖ := div_mul_cancel₀ _ hM
    · calc ‖x‖ / max ‖proj1 x‖ ‖proj2 x‖ * ‖proj2 x‖
          ≤ ‖x‖ / max ‖proj1 x‖ ‖proj2 x‖ * max ‖proj1 x‖ ‖proj2 x‖ :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) hrnonneg
        _ = ‖x‖ := div_mul_cancel₀ _ hM

lemma prodInvRaw_norm (p : E2 × E2) : ‖prodInvRaw p‖ = max ‖p.1‖ ‖p.2‖ := by
  unfold prodInvRaw
  dsimp only
  split_ifs with hR
  · have hsum := norm_sq_join22 p.1 p.2
    rw [hR] at hsum
    have h1 : ‖p.1‖ = 0 := by nlinarith [norm_nonneg p.1, norm_nonneg p.2]
    have h2 : ‖p.2‖ = 0 := by nlinarith [norm_nonneg p.1, norm_nonneg p.2]
    simp [h1, h2]
  · have hRpos : 0 < ‖join22 p.1 p.2‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hR)
    have hm : 0 ≤ max ‖p.1‖ ‖p.2‖ := le_trans (norm_nonneg _) (le_max_left _ _)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hm hRpos.le)]
    exact div_mul_cancel₀ _ hR

lemma prodInv_prodFwd (x : E4) : prodInvRaw (prodFwdRaw x) = x := by
  by_cases hx : x = 0
  · subst hx
    have hM : max ‖proj1 0‖ ‖proj2 0‖ = 0 := (max_norm_eq_zero_iff 0).mpr rfl
    simp only [prodFwdRaw, hM, ↓reduceIte, prodInvRaw]
    have hR : ‖join22 0 0‖ = 0 := by
      have h := norm_sq_join22 0 0
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h
      nlinarith [norm_nonneg (join22 0 0)]
    simp [hR]
  · have hMne : max ‖proj1 x‖ ‖proj2 x‖ ≠ 0 := fun h => hx ((max_norm_eq_zero_iff x).mp h)
    have hMpos : 0 < max ‖proj1 x‖ ‖proj2 x‖ :=
      lt_of_le_of_ne (le_trans (norm_nonneg _) (le_max_left _ _)) (Ne.symm hMne)
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set c : ℝ := ‖x‖ / max ‖proj1 x‖ ‖proj2 x‖
    have hcpos : 0 < c := div_pos hxpos hMpos
    have hfwd : prodFwdRaw x = (c • proj1 x, c • proj2 x) := by
      simp [prodFwdRaw, hMne, c]
    rw [hfwd]
    have hjoin : join22 (c • proj1 x) (c • proj2 x) = c • x := by
      apply ext_E4 <;> simp [join22, proj1, proj2]
    have hR : ‖join22 (c • proj1 x) (c • proj2 x)‖ = c * ‖x‖ := by
      rw [hjoin, norm_smul, Real.norm_of_nonneg hcpos.le]
    have hmax : max ‖c • proj1 x‖ ‖c • proj2 x‖ = ‖x‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hcpos.le, ← mul_max_of_nonneg _ _ hcpos.le]
      exact div_mul_cancel₀ _ hMne
    have hRne : ‖join22 (c • proj1 x) (c • proj2 x)‖ ≠ 0 := by
      rw [hR]; exact mul_ne_zero hcpos.ne' hxpos.ne'
    rw [prodInvRaw, if_neg hRne, hmax, hR, hjoin, smul_smul]
    have hcancel : ‖x‖ / (c * ‖x‖) * c = 1 := by
      field_simp [hcpos.ne', hxpos.ne']
    rw [hcancel, one_smul]

lemma prodFwd_prodInv (p : E2 × E2) : prodFwdRaw (prodInvRaw p) = p := by
  by_cases hp : p = (0, 0)
  · subst hp
    have hR : ‖join22 0 0‖ = 0 := by
      have h := norm_sq_join22 0 0
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h
      nlinarith [norm_nonneg (join22 0 0)]
    have hM : max ‖proj1 0‖ ‖proj2 0‖ = 0 := (max_norm_eq_zero_iff 0).mpr rfl
    simp [prodInvRaw, hR, prodFwdRaw, hM]
  · have hRne : ‖join22 p.1 p.2‖ ≠ 0 := by
      intro hR
      have hsum := norm_sq_join22 p.1 p.2
      rw [hR] at hsum
      have h1 : ‖p.1‖ = 0 := by nlinarith [norm_nonneg p.1, norm_nonneg p.2]
      have h2 : ‖p.2‖ = 0 := by nlinarith [norm_nonneg p.1, norm_nonneg p.2]
      exact hp (Prod.ext (norm_eq_zero.mp h1) (norm_eq_zero.mp h2))
    have hRpos : 0 < ‖join22 p.1 p.2‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hRne)
    have hMne : max ‖p.1‖ ‖p.2‖ ≠ 0 := by
      intro hM
      have h1 : ‖p.1‖ = 0 := le_antisymm (le_trans (le_max_left _ _) (le_of_eq hM)) (norm_nonneg _)
      have h2 : ‖p.2‖ = 0 := le_antisymm (le_trans (le_max_right _ _) (le_of_eq hM)) (norm_nonneg _)
      exact hp (Prod.ext (norm_eq_zero.mp h1) (norm_eq_zero.mp h2))
    have hMpos : 0 < max ‖p.1‖ ‖p.2‖ :=
      lt_of_le_of_ne (le_trans (norm_nonneg _) (le_max_left _ _)) (Ne.symm hMne)
    set c : ℝ := max ‖p.1‖ ‖p.2‖ / ‖join22 p.1 p.2‖
    have hcpos : 0 < c := div_pos hMpos hRpos
    have hinv : prodInvRaw p = c • join22 p.1 p.2 := by
      simp [prodInvRaw, hRne, c]
    rw [hinv]
    have hp1 : proj1 (c • join22 p.1 p.2) = c • p.1 := by
      apply ext_E2 <;> simp [proj1, join22]
    have hp2 : proj2 (c • join22 p.1 p.2) = c • p.2 := by
      apply ext_E2 <;> simp [proj2, join22]
    have hnorm : ‖c • join22 p.1 p.2‖ = max ‖p.1‖ ‖p.2‖ := by
      rw [norm_smul, Real.norm_of_nonneg hcpos.le]
      exact div_mul_cancel₀ _ hRne
    have hmax : max ‖proj1 (c • join22 p.1 p.2)‖ ‖proj2 (c • join22 p.1 p.2)‖ =
        c * max ‖p.1‖ ‖p.2‖ := by
      rw [hp1, hp2, norm_smul, norm_smul, Real.norm_of_nonneg hcpos.le,
        ← mul_max_of_nonneg _ _ hcpos.le]
    have hmaxne : max ‖proj1 (c • join22 p.1 p.2)‖ ‖proj2 (c • join22 p.1 p.2)‖ ≠ 0 := by
      rw [hmax]; exact mul_ne_zero hcpos.ne' hMpos.ne'
    rw [prodFwdRaw, if_neg hmaxne, hnorm, hmax, hp1, hp2, smul_smul, smul_smul]
    have hcancel : max ‖p.1‖ ‖p.2‖ / (c * max ‖p.1‖ ‖p.2‖) * c = 1 := by
      field_simp [hcpos.ne', hMpos.ne']
    rw [hcancel, one_smul, one_smul]

lemma continuous_proj1 : Continuous proj1 :=
  continuous_mkE2 (continuous_coord_E4 0) (continuous_coord_E4 1)

lemma continuous_proj2 : Continuous proj2 :=
  continuous_mkE2 (continuous_coord_E4 2) (continuous_coord_E4 3)

lemma continuous_join22 : Continuous (fun p : E2 × E2 => join22 p.1 p.2) :=
  continuous_mkE4 ((continuous_coord_E2 0).comp continuous_fst)
    ((continuous_coord_E2 1).comp continuous_fst)
    ((continuous_coord_E2 0).comp continuous_snd)
    ((continuous_coord_E2 1).comp continuous_snd)

lemma continuous_prodFwdRaw : Continuous prodFwdRaw := by
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases hx : x₀ = 0
  · subst hx
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun x hx => ?_⟩
    have h0 : prodFwdRaw 0 = (0, 0) := by
      have hM : max ‖proj1 0‖ ‖proj2 0‖ = 0 := (max_norm_eq_zero_iff 0).mpr rfl
      simp [prodFwdRaw, hM]
    rw [h0, Prod.dist_eq, dist_zero_right, dist_zero_right]
    rw [dist_zero_right] at hx
    have hle := prodFwdRaw_norm_le x
    exact max_lt (lt_of_le_of_lt hle.1 hx) (lt_of_le_of_lt hle.2 hx)
  · have hMne : max ‖proj1 x₀‖ ‖proj2 x₀‖ ≠ 0 := fun h => hx ((max_norm_eq_zero_iff x₀).mp h)
    have hMcont : Continuous (fun x : E4 => max ‖proj1 x‖ ‖proj2 x‖) :=
      (continuous_norm.comp continuous_proj1).max (continuous_norm.comp continuous_proj2)
    have hev : ∀ᶠ x in nhds x₀, prodFwdRaw x =
        ((‖x‖ / max ‖proj1 x‖ ‖proj2 x‖) • proj1 x, (‖x‖ / max ‖proj1 x‖ ‖proj2 x‖) • proj2 x) := by
      filter_upwards [hMcont.continuousAt.eventually_ne hMne] with x hne
      simp [prodFwdRaw, hne]
    rw [continuousAt_congr hev]
    have hratio : ContinuousAt (fun x : E4 => ‖x‖ / max ‖proj1 x‖ ‖proj2 x‖) x₀ :=
      continuous_norm.continuousAt.div hMcont.continuousAt hMne
    exact (hratio.smul continuous_proj1.continuousAt).prodMk
      (hratio.smul continuous_proj2.continuousAt)

lemma continuous_prodInvRaw : Continuous prodInvRaw := by
  rw [continuous_iff_continuousAt]
  intro p₀
  by_cases hp : p₀ = (0, 0)
  · subst hp
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun p hp => ?_⟩
    have h0 : prodInvRaw (0, 0) = 0 := by
      have hR : ‖join22 0 0‖ = 0 := by
        have h := norm_sq_join22 0 0
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h
        nlinarith [norm_nonneg (join22 0 0)]
      simp [prodInvRaw, hR]
    rw [h0, dist_zero_right, prodInvRaw_norm]
    rw [Prod.dist_eq, dist_zero_right, dist_zero_right] at hp
    exact hp
  · have hRne : ‖join22 p₀.1 p₀.2‖ ≠ 0 := by
      intro hR
      have hsum := norm_sq_join22 p₀.1 p₀.2
      rw [hR] at hsum
      have h1 : ‖p₀.1‖ = 0 := by nlinarith [norm_nonneg p₀.1, norm_nonneg p₀.2]
      have h2 : ‖p₀.2‖ = 0 := by nlinarith [norm_nonneg p₀.1, norm_nonneg p₀.2]
      exact hp (Prod.ext (norm_eq_zero.mp h1) (norm_eq_zero.mp h2))
    have hRcont : Continuous (fun p : E2 × E2 => ‖join22 p.1 p.2‖) :=
      continuous_norm.comp continuous_join22
    have hMcont : Continuous (fun p : E2 × E2 => max ‖p.1‖ ‖p.2‖) :=
      (continuous_norm.comp continuous_fst).max (continuous_norm.comp continuous_snd)
    have hev : ∀ᶠ p in nhds p₀, prodInvRaw p =
        (max ‖p.1‖ ‖p.2‖ / ‖join22 p.1 p.2‖) • join22 p.1 p.2 := by
      filter_upwards [hRcont.continuousAt.eventually_ne hRne] with p hne
      simp [prodInvRaw, hne]
    rw [continuousAt_congr hev]
    exact (hMcont.continuousAt.div hRcont.continuousAt hRne).smul continuous_join22.continuousAt

noncomputable def hProd : Disk4 ≃ₜ Disk2 × Disk2 where
  toFun x :=
    (⟨(prodFwdRaw x.1).1, by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact le_trans (prodFwdRaw_norm_le x.1).1 (mem_closedBall_zero_iff.mp x.2)⟩,
     ⟨(prodFwdRaw x.1).2, by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact le_trans (prodFwdRaw_norm_le x.1).2 (mem_closedBall_zero_iff.mp x.2)⟩)
  invFun p :=
    ⟨prodInvRaw (p.1.1, p.2.1), by
      rw [Metric.mem_closedBall, dist_zero_right, prodInvRaw_norm]
      exact max_le (mem_closedBall_zero_iff.mp p.1.2) (mem_closedBall_zero_iff.mp p.2.2)⟩
  left_inv x := by
    apply Subtype.ext
    exact prodInv_prodFwd x.1
  right_inv p := by
    apply Prod.ext <;> apply Subtype.ext
    · exact congr_arg Prod.fst (prodFwd_prodInv (p.1.1, p.2.1))
    · exact congr_arg Prod.snd (prodFwd_prodInv (p.1.1, p.2.1))
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_fst.comp (continuous_prodFwdRaw.comp continuous_subtype_val)).subtype_mk _
    · exact (continuous_snd.comp (continuous_prodFwdRaw.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := by
    refine (continuous_prodInvRaw.comp ?_).subtype_mk _
    exact (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)

/-! ### Step 2: Homeomorphism `Disk2 ≃ₜ Cap` -/

noncomputable def capFwdRaw (u : E2) : E3 :=
  let r2 := u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2
  let s := Real.sqrt (capCoeff * (2 - capCoeff * r2))
  mkE3 (s * u.ofLp 0) (s * u.ofLp 1) (capCoeff * r2 - 1)

noncomputable def capInvRaw (w : E3) : E2 :=
  let d := Real.sqrt (capCoeff * (1 - w.ofLp 2))
  mkE2 (w.ofLp 0 / d) (w.ofLp 1 / d)

lemma capFwdRaw_mem_cap (u : Disk2) :
    capFwdRaw u.1 ∈ Metric.sphere (0 : E3) 1 ∧ (capFwdRaw u.1).ofLp 2 ≤ capBound := by
  have hu : u.1.ofLp 0 ^ 2 + u.1.ofLp 1 ^ 2 ≤ 1 := (norm_E2_le_one_iff u.1).mp u.2
  have hr2_nn : 0 ≤ u.1.ofLp 0 ^ 2 + u.1.ofLp 1 ^ 2 := by positivity
  have harg : 0 ≤ capCoeff * (2 - capCoeff * (u.1.ofLp 0 ^ 2 + u.1.ofLp 1 ^ 2)) := by
    unfold capCoeff; nlinarith
  have hsq : Real.sqrt (capCoeff * (2 - capCoeff * (u.1.ofLp 0 ^ 2 + u.1.ofLp 1 ^ 2))) ^ 2 =
      capCoeff * (2 - capCoeff * (u.1.ofLp 0 ^ 2 + u.1.ofLp 1 ^ 2)) := Real.sq_sqrt harg
  constructor
  · rw [norm_E3_eq_one_iff]
    simp only [capFwdRaw, mkE3_0, mkE3_1, mkE3_2]
    calc (Real.sqrt (capCoeff * (2 - capCoeff * (u.1.ofLp 0 ^ 2 + u.1.ofLp 1 ^ 2))) * u.1.ofLp 0) ^ 2 +
         (Real.sqrt (capCoeff * (2 - capCoeff * (u.1.ofLp 0 ^ 2 + u.1.ofLp 1 ^ 2))) * u.1.ofLp 1) ^ 2 +
         (capCoeff * (u.1.ofLp 0 ^ 2 + u.1.ofLp 1 ^ 2) - 1) ^ 2
        = Real.sqrt (capCoeff * (2 - capCoeff * (u.1.ofLp 0 ^ 2 + u.1.ofLp 1 ^ 2))) ^ 2 *
            (u.1.ofLp 0 ^ 2 + u.1.ofLp 1 ^ 2) +
          (capCoeff * (u.1.ofLp 0 ^ 2 + u.1.ofLp 1 ^ 2) - 1) ^ 2 := by ring
      _ = capCoeff * (2 - capCoeff * (u.1.ofLp 0 ^ 2 + u.1.ofLp 1 ^ 2)) *
            (u.1.ofLp 0 ^ 2 + u.1.ofLp 1 ^ 2) +
          (capCoeff * (u.1.ofLp 0 ^ 2 + u.1.ofLp 1 ^ 2) - 1) ^ 2 := by rw [hsq]
      _ = 1 := by ring
  · simp only [capFwdRaw, mkE3_2, capCoeff, capBound]; nlinarith

lemma capInvRaw_mem_disk (w : Cap) : capInvRaw w.1.1 ∈ Metric.closedBall (0 : E2) 1 := by
  have hw1 : w.1.1.ofLp 0 ^ 2 + w.1.1.ofLp 1 ^ 2 + w.1.1.ofLp 2 ^ 2 = 1 :=
    (norm_E3_eq_one_iff w.1.1).mp w.1.2
  have hw2 : w.1.1.ofLp 2 ≤ capBound := w.2
  have h1m : 0 < 1 - w.1.1.ofLp 2 := by unfold capBound at hw2; linarith
  have harg : 0 < capCoeff * (1 - w.1.1.ofLp 2) := by unfold capCoeff; linarith
  have hsq : Real.sqrt (capCoeff * (1 - w.1.1.ofLp 2)) ^ 2 = capCoeff * (1 - w.1.1.ofLp 2) :=
    Real.sq_sqrt harg.le
  rw [norm_E2_le_one_iff]
  simp only [capInvRaw, mkE2_0, mkE2_1]
  rw [div_pow, div_pow, ← add_div, hsq]
  have hnum : w.1.1.ofLp 0 ^ 2 + w.1.1.ofLp 1 ^ 2 = (1 - w.1.1.ofLp 2) * (1 + w.1.1.ofLp 2) := by
    nlinarith
  rw [hnum, div_le_one harg]
  unfold capCoeff capBound at *; nlinarith

lemma capInv_capFwd (u : Disk2) : capInvRaw (capFwdRaw u.1) = u.1 := by
  have hu : u.1.ofLp 0 ^ 2 + u.1.ofLp 1 ^ 2 ≤ 1 := (norm_E2_le_one_iff u.1).mp u.2
  have harg : 0 < capCoeff * (2 - capCoeff * (u.1.ofLp 0 ^ 2 + u.1.ofLp 1 ^ 2)) := by
    unfold capCoeff; nlinarith
  have hspos : 0 < Real.sqrt (capCoeff * (2 - capCoeff * (u.1.ofLp 0 ^ 2 + u.1.ofLp 1 ^ 2))) :=
    Real.sqrt_pos.mpr harg
  apply ext_E2
  · simp only [capInvRaw, capFwdRaw, mkE2_0, mkE3_0, mkE3_2]
    have heq : 1 - (capCoeff * (u.1.ofLp 0 ^ 2 + u.1.ofLp 1 ^ 2) - 1) =
        2 - capCoeff * (u.1.ofLp 0 ^ 2 + u.1.ofLp 1 ^ 2) := by ring
    rw [heq]
    exact mul_div_cancel_left₀ _ hspos.ne'
  · simp only [capInvRaw, capFwdRaw, mkE2_1, mkE3_1, mkE3_2]
    have heq : 1 - (capCoeff * (u.1.ofLp 0 ^ 2 + u.1.ofLp 1 ^ 2) - 1) =
        2 - capCoeff * (u.1.ofLp 0 ^ 2 + u.1.ofLp 1 ^ 2) := by ring
    rw [heq]
    exact mul_div_cancel_left₀ _ hspos.ne'

lemma capFwd_capInv (w : Cap) : capFwdRaw (capInvRaw w.1.1) = w.1.1 := by
  have hw1 : w.1.1.ofLp 0 ^ 2 + w.1.1.ofLp 1 ^ 2 + w.1.1.ofLp 2 ^ 2 = 1 :=
    (norm_E3_eq_one_iff w.1.1).mp w.1.2
  have hw2 : w.1.1.ofLp 2 ≤ capBound := w.2
  have h1m : 0 < 1 - w.1.1.ofLp 2 := by unfold capBound at hw2; linarith
  have harg : 0 < capCoeff * (1 - w.1.1.ofLp 2) := by unfold capCoeff; linarith
  have hdpos : 0 < Real.sqrt (capCoeff * (1 - w.1.1.ofLp 2)) := Real.sqrt_pos.mpr harg
  have hdsq : Real.sqrt (capCoeff * (1 - w.1.1.ofLp 2)) ^ 2 = capCoeff * (1 - w.1.1.ofLp 2) :=
    Real.sq_sqrt harg.le
  have hr2 : (capInvRaw w.1.1).ofLp 0 ^ 2 + (capInvRaw w.1.1).ofLp 1 ^ 2 =
      (1 + w.1.1.ofLp 2) / capCoeff := by
    simp only [capInvRaw, mkE2_0, mkE2_1]
    rw [div_pow, div_pow, ← add_div, hdsq]
    have hnum : w.1.1.ofLp 0 ^ 2 + w.1.1.ofLp 1 ^ 2 = (1 - w.1.1.ofLp 2) * (1 + w.1.1.ofLp 2) := by
      nlinarith
    rw [hnum]
    have hcne : capCoeff ≠ 0 := by unfold capCoeff; norm_num
    field_simp [h1m.ne', hcne]
  have hcr2 : capCoeff * ((capInvRaw w.1.1).ofLp 0 ^ 2 + (capInvRaw w.1.1).ofLp 1 ^ 2) =
      1 + w.1.1.ofLp 2 := by
    rw [hr2]
    have hcne : capCoeff ≠ 0 := by unfold capCoeff; norm_num
    exact mul_div_cancel₀ _ hcne
  have h2m : 2 - capCoeff * ((capInvRaw w.1.1).ofLp 0 ^ 2 + (capInvRaw w.1.1).ofLp 1 ^ 2) =
      1 - w.1.1.ofLp 2 := by linarith
  apply ext_E3
  · simp only [capFwdRaw, mkE3_0]
    rw [h2m]
    simp only [capInvRaw, mkE2_0]
    exact mul_div_cancel₀ _ hdpos.ne'
  · simp only [capFwdRaw, mkE3_1]
    rw [h2m]
    simp only [capInvRaw, mkE2_1]
    exact mul_div_cancel₀ _ hdpos.ne'
  · simp only [capFwdRaw, mkE3_2]
    rw [hcr2]; ring

noncomputable def hCap : Disk2 ≃ₜ Cap where
  toFun u := ⟨⟨capFwdRaw u.1, (capFwdRaw_mem_cap u).1⟩, (capFwdRaw_mem_cap u).2⟩
  invFun w := ⟨capInvRaw w.1.1, capInvRaw_mem_disk w⟩
  left_inv u := Subtype.ext (capInv_capFwd u)
  right_inv w := Subtype.ext (Subtype.ext (capFwd_capInv w))
  continuous_toFun := by
    have h0 : Continuous (fun u : Disk2 => u.1.ofLp 0) :=
      (continuous_coord_E2 0).comp continuous_subtype_val
    have h1 : Continuous (fun u : Disk2 => u.1.ofLp 1) :=
      (continuous_coord_E2 1).comp continuous_subtype_val
    have hr2 : Continuous (fun u : Disk2 => u.1.ofLp 0 ^ 2 + u.1.ofLp 1 ^ 2) :=
      (h0.pow 2).add (h1.pow 2)
    have hs : Continuous (fun u : Disk2 =>
        Real.sqrt (capCoeff * (2 - capCoeff * (u.1.ofLp 0 ^ 2 + u.1.ofLp 1 ^ 2)))) :=
      Real.continuous_sqrt.comp (continuous_const.mul (continuous_const.sub (continuous_const.mul hr2)))
    have hraw : Continuous (fun u : Disk2 => capFwdRaw u.1) :=
      continuous_mkE3 (hs.mul h0) (hs.mul h1) ((continuous_const.mul hr2).sub continuous_const)
    exact (hraw.subtype_mk _).subtype_mk _
  continuous_invFun := by
    have h0 : Continuous (fun w : Cap => w.1.1.ofLp 0) :=
      (continuous_coord_E3 0).comp (continuous_subtype_val.comp continuous_subtype_val)
    have h1 : Continuous (fun w : Cap => w.1.1.ofLp 1) :=
      (continuous_coord_E3 1).comp (continuous_subtype_val.comp continuous_subtype_val)
    have h2 : Continuous (fun w : Cap => w.1.1.ofLp 2) :=
      (continuous_coord_E3 2).comp (continuous_subtype_val.comp continuous_subtype_val)
    have hd : Continuous (fun w : Cap => Real.sqrt (capCoeff * (1 - w.1.1.ofLp 2))) :=
      Real.continuous_sqrt.comp (continuous_const.mul (continuous_const.sub h2))
    have hdne : ∀ w : Cap, Real.sqrt (capCoeff * (1 - w.1.1.ofLp 2)) ≠ 0 := fun w => by
      have hw2 : w.1.1.ofLp 2 ≤ capBound := w.2
      exact (Real.sqrt_pos.mpr (by unfold capCoeff capBound at *; linarith)).ne'
    have hraw : Continuous (fun w : Cap => capInvRaw w.1.1) :=
      continuous_mkE2 (h0.div hd hdne) (h1.div hd hdne)
    exact hraw.subtype_mk _

/-! ### Step 3: Continuous family of rotations `R(v) ∈ SO(3)` mapping `(0, 0, 1)` to `ψ(v)` -/

noncomputable def psiS (v : E2) : ℝ :=
  Real.sqrt (1 - (v.ofLp 0 / 2) ^ 2 - (v.ofLp 1 / 2) ^ 2)

noncomputable def psi (v : E2) : E3 :=
  mkE3 (v.ofLp 0 / 2) (v.ofLp 1 / 2) (psiS v)

def dot3 (x y : E3) : ℝ :=
  x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 + x.ofLp 2 * y.ofLp 2

lemma psiS_pos (v : Disk2) : 0 < psiS v.1 := by
  have hv : v.1.ofLp 0 ^ 2 + v.1.ofLp 1 ^ 2 ≤ 1 := (norm_E2_le_one_iff v.1).mp v.2
  exact Real.sqrt_pos.mpr (by nlinarith)

lemma psiS_ge (v : Disk2) : Real.sqrt 3 / 2 ≤ psiS v.1 := by
  have hv : v.1.ofLp 0 ^ 2 + v.1.ofLp 1 ^ 2 ≤ 1 := (norm_E2_le_one_iff v.1).mp v.2
  have h1 : Real.sqrt (3 / 4) = Real.sqrt 3 / 2 := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [← h1]
  exact Real.sqrt_le_sqrt (by nlinarith)

lemma psiS_sq (v : Disk2) : psiS v.1 ^ 2 = 1 - (v.1.ofLp 0 / 2) ^ 2 - (v.1.ofLp 1 / 2) ^ 2 := by
  have hv : v.1.ofLp 0 ^ 2 + v.1.ofLp 1 ^ 2 ≤ 1 := (norm_E2_le_one_iff v.1).mp v.2
  exact Real.sq_sqrt (by nlinarith)

lemma psi_norm_sq (v : Disk2) :
    (psi v.1).ofLp 0 ^ 2 + (psi v.1).ofLp 1 ^ 2 + (psi v.1).ofLp 2 ^ 2 = 1 := by
  simp only [psi, mkE3_0, mkE3_1, mkE3_2]
  rw [psiS_sq v]; ring

lemma one_add_psiS_pos (v : Disk2) : 0 < 1 + psiS v.1 := by
  linarith [psiS_pos v]

/-- Apply `R(v)` to `u ∈ E3`. -/
noncomputable def rotApplyRaw (v : E2) (u : E3) : E3 :=
  let a := v.ofLp 0 / 2
  let b := v.ofLp 1 / 2
  let s := psiS v
  let d := 1 + s
  mkE3
    ((1 - a ^ 2 / d) * u.ofLp 0 - (a * b / d) * u.ofLp 1 + a * u.ofLp 2)
    (-(a * b / d) * u.ofLp 0 + (1 - b ^ 2 / d) * u.ofLp 1 + b * u.ofLp 2)
    (-a * u.ofLp 0 - b * u.ofLp 1 + s * u.ofLp 2)

/-- Apply `R(v)ᵀ` to `w ∈ E3`. -/
noncomputable def rotInvRaw (v : E2) (w : E3) : E3 :=
  let a := v.ofLp 0 / 2
  let b := v.ofLp 1 / 2
  let s := psiS v
  let d := 1 + s
  mkE3
    ((1 - a ^ 2 / d) * w.ofLp 0 - (a * b / d) * w.ofLp 1 - a * w.ofLp 2)
    (-(a * b / d) * w.ofLp 0 + (1 - b ^ 2 / d) * w.ofLp 1 - b * w.ofLp 2)
    (a * w.ofLp 0 + b * w.ofLp 1 + s * w.ofLp 2)

lemma rotInvRaw_coord2 (v : E2) (w : E3) : (rotInvRaw v w).ofLp 2 = dot3 w (psi v) := by
  simp only [rotInvRaw, dot3, psi, mkE3_0, mkE3_1, mkE3_2]; ring

lemma rotApplyRaw_norm_sq (v : Disk2) (u : E3) :
    (rotApplyRaw v.1 u).ofLp 0 ^ 2 + (rotApplyRaw v.1 u).ofLp 1 ^ 2 +
      (rotApplyRaw v.1 u).ofLp 2 ^ 2 =
    u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 + u.ofLp 2 ^ 2 := by
  have hs2 : psiS v.1 ^ 2 = 1 - (v.1.ofLp 0 / 2) ^ 2 - (v.1.ofLp 1 / 2) ^ 2 := psiS_sq v
  have hd : 1 + psiS v.1 ≠ 0 := (one_add_psiS_pos v).ne'
  set a : ℝ := v.1.ofLp 0 / 2
  set b : ℝ := v.1.ofLp 1 / 2
  set s : ℝ := psiS v.1
  have hrel : a ^ 2 + b ^ 2 + s ^ 2 - 1 = 0 := by linarith [hs2]
  simp only [rotApplyRaw, mkE3_0, mkE3_1, mkE3_2]
  change ((1 - a ^ 2 / (1 + s)) * u.ofLp 0 - a * b / (1 + s) * u.ofLp 1 + a * u.ofLp 2) ^ 2 +
      (-(a * b / (1 + s)) * u.ofLp 0 + (1 - b ^ 2 / (1 + s)) * u.ofLp 1 + b * u.ofLp 2) ^ 2 +
      (-a * u.ofLp 0 - b * u.ofLp 1 + s * u.ofLp 2) ^ 2 =
      u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 + u.ofLp 2 ^ 2
  field_simp [hd]
  linear_combination (a * u.ofLp 0 + b * u.ofLp 1 - (1 + s) * u.ofLp 2) ^ 2 * hrel

lemma rotInvRaw_norm_sq (v : Disk2) (w : E3) :
    (rotInvRaw v.1 w).ofLp 0 ^ 2 + (rotInvRaw v.1 w).ofLp 1 ^ 2 +
      (rotInvRaw v.1 w).ofLp 2 ^ 2 =
    w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 + w.ofLp 2 ^ 2 := by
  have hs2 : psiS v.1 ^ 2 = 1 - (v.1.ofLp 0 / 2) ^ 2 - (v.1.ofLp 1 / 2) ^ 2 := psiS_sq v
  have hd : 1 + psiS v.1 ≠ 0 := (one_add_psiS_pos v).ne'
  set a : ℝ := v.1.ofLp 0 / 2
  set b : ℝ := v.1.ofLp 1 / 2
  set s : ℝ := psiS v.1
  have hrel : a ^ 2 + b ^ 2 + s ^ 2 - 1 = 0 := by linarith [hs2]
  simp only [rotInvRaw, mkE3_0, mkE3_1, mkE3_2]
  change ((1 - a ^ 2 / (1 + s)) * w.ofLp 0 - a * b / (1 + s) * w.ofLp 1 - a * w.ofLp 2) ^ 2 +
      (-(a * b / (1 + s)) * w.ofLp 0 + (1 - b ^ 2 / (1 + s)) * w.ofLp 1 - b * w.ofLp 2) ^ 2 +
      (a * w.ofLp 0 + b * w.ofLp 1 + s * w.ofLp 2) ^ 2 =
      w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 + w.ofLp 2 ^ 2
  field_simp [hd]
  linear_combination (a * w.ofLp 0 + b * w.ofLp 1 + (1 + s) * w.ofLp 2) ^ 2 * hrel

lemma rotInv_rotApply (v : Disk2) (u : E3) : rotInvRaw v.1 (rotApplyRaw v.1 u) = u := by
  have hs2 : psiS v.1 ^ 2 = 1 - (v.1.ofLp 0 / 2) ^ 2 - (v.1.ofLp 1 / 2) ^ 2 := psiS_sq v
  have hd : 1 + psiS v.1 ≠ 0 := (one_add_psiS_pos v).ne'
  set a : ℝ := v.1.ofLp 0 / 2
  set b : ℝ := v.1.ofLp 1 / 2
  set s : ℝ := psiS v.1
  have hrel : a ^ 2 + b ^ 2 + s ^ 2 - 1 = 0 := by linarith [hs2]
  apply ext_E3
  · simp only [rotInvRaw, rotApplyRaw, mkE3_0, mkE3_1, mkE3_2]
    change (1 - a ^ 2 / (1 + s)) * ((1 - a ^ 2 / (1 + s)) * u.ofLp 0 - a * b / (1 + s) * u.ofLp 1 + a * u.ofLp 2) -
        a * b / (1 + s) * (-(a * b / (1 + s)) * u.ofLp 0 + (1 - b ^ 2 / (1 + s)) * u.ofLp 1 + b * u.ofLp 2) -
        a * (-a * u.ofLp 0 - b * u.ofLp 1 + s * u.ofLp 2) = u.ofLp 0
    field_simp [hd]
    linear_combination (a ^ 2 * u.ofLp 0 + a * b * u.ofLp 1 - a * (1 + s) * u.ofLp 2) * hrel
  · simp only [rotInvRaw, rotApplyRaw, mkE3_0, mkE3_1, mkE3_2]
    change -(a * b / (1 + s)) * ((1 - a ^ 2 / (1 + s)) * u.ofLp 0 - a * b / (1 + s) * u.ofLp 1 + a * u.ofLp 2) +
        (1 - b ^ 2 / (1 + s)) * (-(a * b / (1 + s)) * u.ofLp 0 + (1 - b ^ 2 / (1 + s)) * u.ofLp 1 + b * u.ofLp 2) -
        b * (-a * u.ofLp 0 - b * u.ofLp 1 + s * u.ofLp 2) = u.ofLp 1
    field_simp [hd]
    linear_combination (a * b * u.ofLp 0 + b ^ 2 * u.ofLp 1 - b * (1 + s) * u.ofLp 2) * hrel
  · simp only [rotInvRaw, rotApplyRaw, mkE3_0, mkE3_1, mkE3_2]
    change a * ((1 - a ^ 2 / (1 + s)) * u.ofLp 0 - a * b / (1 + s) * u.ofLp 1 + a * u.ofLp 2) +
        b * (-(a * b / (1 + s)) * u.ofLp 0 + (1 - b ^ 2 / (1 + s)) * u.ofLp 1 + b * u.ofLp 2) +
        s * (-a * u.ofLp 0 - b * u.ofLp 1 + s * u.ofLp 2) = u.ofLp 2
    field_simp [hd]
    linear_combination (-a * u.ofLp 0 - b * u.ofLp 1 + (1 + s) * u.ofLp 2) * hrel

lemma rotApply_rotInv (v : Disk2) (w : E3) : rotApplyRaw v.1 (rotInvRaw v.1 w) = w := by
  have hs2 : psiS v.1 ^ 2 = 1 - (v.1.ofLp 0 / 2) ^ 2 - (v.1.ofLp 1 / 2) ^ 2 := psiS_sq v
  have hd : 1 + psiS v.1 ≠ 0 := (one_add_psiS_pos v).ne'
  set a : ℝ := v.1.ofLp 0 / 2
  set b : ℝ := v.1.ofLp 1 / 2
  set s : ℝ := psiS v.1
  have hrel : a ^ 2 + b ^ 2 + s ^ 2 - 1 = 0 := by linarith [hs2]
  apply ext_E3
  · simp only [rotInvRaw, rotApplyRaw, mkE3_0, mkE3_1, mkE3_2]
    change (1 - a ^ 2 / (1 + s)) * ((1 - a ^ 2 / (1 + s)) * w.ofLp 0 - a * b / (1 + s) * w.ofLp 1 - a * w.ofLp 2) -
        a * b / (1 + s) * (-(a * b / (1 + s)) * w.ofLp 0 + (1 - b ^ 2 / (1 + s)) * w.ofLp 1 - b * w.ofLp 2) +
        a * (a * w.ofLp 0 + b * w.ofLp 1 + s * w.ofLp 2) = w.ofLp 0
    field_simp [hd]
    linear_combination (a ^ 2 * w.ofLp 0 + a * b * w.ofLp 1 + a * (1 + s) * w.ofLp 2) * hrel
  · simp only [rotInvRaw, rotApplyRaw, mkE3_0, mkE3_1, mkE3_2]
    change -(a * b / (1 + s)) * ((1 - a ^ 2 / (1 + s)) * w.ofLp 0 - a * b / (1 + s) * w.ofLp 1 - a * w.ofLp 2) +
        (1 - b ^ 2 / (1 + s)) * (-(a * b / (1 + s)) * w.ofLp 0 + (1 - b ^ 2 / (1 + s)) * w.ofLp 1 - b * w.ofLp 2) +
        b * (a * w.ofLp 0 + b * w.ofLp 1 + s * w.ofLp 2) = w.ofLp 1
    field_simp [hd]
    linear_combination (a * b * w.ofLp 0 + b ^ 2 * w.ofLp 1 + b * (1 + s) * w.ofLp 2) * hrel
  · simp only [rotInvRaw, rotApplyRaw, mkE3_0, mkE3_1, mkE3_2]
    change -a * ((1 - a ^ 2 / (1 + s)) * w.ofLp 0 - a * b / (1 + s) * w.ofLp 1 - a * w.ofLp 2) -
        b * (-(a * b / (1 + s)) * w.ofLp 0 + (1 - b ^ 2 / (1 + s)) * w.ofLp 1 - b * w.ofLp 2) +
        s * (a * w.ofLp 0 + b * w.ofLp 1 + s * w.ofLp 2) = w.ofLp 2
    field_simp [hd]
    linear_combination (a * w.ofLp 0 + b * w.ofLp 1 + (1 + s) * w.ofLp 2) * hrel

lemma continuous_psiS : Continuous (fun v : Disk2 => psiS v.1) := by
  have h0 : Continuous (fun v : Disk2 => v.1.ofLp 0 / 2) :=
    ((continuous_coord_E2 0).comp continuous_subtype_val).div_const 2
  have h1 : Continuous (fun v : Disk2 => v.1.ofLp 1 / 2) :=
    ((continuous_coord_E2 1).comp continuous_subtype_val).div_const 2
  exact Real.continuous_sqrt.comp ((continuous_const.sub (h0.pow 2)).sub (h1.pow 2))

lemma continuous_rotApplyRaw : Continuous (fun p : E3 × Disk2 => rotApplyRaw p.2.1 p.1) := by
  have ha : Continuous (fun p : E3 × Disk2 => p.2.1.ofLp 0 / 2) :=
    (((continuous_coord_E2 0).comp continuous_subtype_val).comp continuous_snd).div_const 2
  have hb : Continuous (fun p : E3 × Disk2 => p.2.1.ofLp 1 / 2) :=
    (((continuous_coord_E2 1).comp continuous_subtype_val).comp continuous_snd).div_const 2
  have hs : Continuous (fun p : E3 × Disk2 => psiS p.2.1) := continuous_psiS.comp continuous_snd
  have hd : Continuous (fun p : E3 × Disk2 => 1 + psiS p.2.1) := continuous_const.add hs
  have hdne : ∀ p : E3 × Disk2, 1 + psiS p.2.1 ≠ 0 := fun p => (one_add_psiS_pos p.2).ne'
  have hu0 : Continuous (fun p : E3 × Disk2 => p.1.ofLp 0) :=
    (continuous_coord_E3 0).comp continuous_fst
  have hu1 : Continuous (fun p : E3 × Disk2 => p.1.ofLp 1) :=
    (continuous_coord_E3 1).comp continuous_fst
  have hu2 : Continuous (fun p : E3 × Disk2 => p.1.ofLp 2) :=
    (continuous_coord_E3 2).comp continuous_fst
  refine continuous_mkE3 ?_ ?_ ?_
  · exact (((continuous_const.sub ((ha.pow 2).div hd hdne)).mul hu0).sub
      (((ha.mul hb).div hd hdne).mul hu1)).add (ha.mul hu2)
  · exact (((((ha.mul hb).div hd hdne).neg).mul hu0).add
      ((continuous_const.sub ((hb.pow 2).div hd hdne)).mul hu1)).add (hb.mul hu2)
  · exact (((ha.neg).mul hu0).sub (hb.mul hu1)).add (hs.mul hu2)

lemma continuous_rotInvRaw : Continuous (fun p : E3 × Disk2 => rotInvRaw p.2.1 p.1) := by
  have ha : Continuous (fun p : E3 × Disk2 => p.2.1.ofLp 0 / 2) :=
    (((continuous_coord_E2 0).comp continuous_subtype_val).comp continuous_snd).div_const 2
  have hb : Continuous (fun p : E3 × Disk2 => p.2.1.ofLp 1 / 2) :=
    (((continuous_coord_E2 1).comp continuous_subtype_val).comp continuous_snd).div_const 2
  have hs : Continuous (fun p : E3 × Disk2 => psiS p.2.1) := continuous_psiS.comp continuous_snd
  have hd : Continuous (fun p : E3 × Disk2 => 1 + psiS p.2.1) := continuous_const.add hs
  have hdne : ∀ p : E3 × Disk2, 1 + psiS p.2.1 ≠ 0 := fun p => (one_add_psiS_pos p.2).ne'
  have hw0 : Continuous (fun p : E3 × Disk2 => p.1.ofLp 0) :=
    (continuous_coord_E3 0).comp continuous_fst
  have hw1 : Continuous (fun p : E3 × Disk2 => p.1.ofLp 1) :=
    (continuous_coord_E3 1).comp continuous_fst
  have hw2 : Continuous (fun p : E3 × Disk2 => p.1.ofLp 2) :=
    (continuous_coord_E3 2).comp continuous_fst
  refine continuous_mkE3 ?_ ?_ ?_
  · exact (((continuous_const.sub ((ha.pow 2).div hd hdne)).mul hw0).sub
      (((ha.mul hb).div hd hdne).mul hw1)).sub (ha.mul hw2)
  · exact (((((ha.mul hb).div hd hdne).neg).mul hw0).add
      ((continuous_const.sub ((hb.pow 2).div hd hdne)).mul hw1)).sub (hb.mul hw2)
  · exact ((ha.mul hw0).add (hb.mul hw1)).add (hs.mul hw2)

/-! ### Step 4: The embedding `Φ : Cap × Disk2 → Sphere2 × E2` and concavity/openness -/

noncomputable def Phi (p : Cap × Disk2) : Sphere2 × E2 :=
  (⟨rotApplyRaw p.2.1 p.1.1.1, by
      rw [norm_E3_eq_one_iff, rotApplyRaw_norm_sq p.2]
      exact (norm_E3_eq_one_iff p.1.1.1).mp p.1.1.2⟩,
   p.2.1)

lemma continuous_Phi : Continuous Phi := by
  have hcap : Continuous (fun c : Cap => c.1.1) :=
    continuous_subtype_val.comp continuous_subtype_val
  have ha : Continuous (fun p : Cap × Disk2 => p.2.1.ofLp 0 / 2) :=
    (((continuous_coord_E2 0).comp continuous_subtype_val).comp continuous_snd).div_const 2
  have hb : Continuous (fun p : Cap × Disk2 => p.2.1.ofLp 1 / 2) :=
    (((continuous_coord_E2 1).comp continuous_subtype_val).comp continuous_snd).div_const 2
  have hs : Continuous (fun p : Cap × Disk2 => psiS p.2.1) := continuous_psiS.comp continuous_snd
  have hd : Continuous (fun p : Cap × Disk2 => 1 + psiS p.2.1) := continuous_const.add hs
  have hdne : ∀ p : Cap × Disk2, 1 + psiS p.2.1 ≠ 0 := fun p => (one_add_psiS_pos p.2).ne'
  have hu0 : Continuous (fun p : Cap × Disk2 => p.1.1.1.ofLp 0) :=
    (continuous_coord_E3 0).comp (hcap.comp continuous_fst)
  have hu1 : Continuous (fun p : Cap × Disk2 => p.1.1.1.ofLp 1) :=
    (continuous_coord_E3 1).comp (hcap.comp continuous_fst)
  have hu2 : Continuous (fun p : Cap × Disk2 => p.1.1.1.ofLp 2) :=
    (continuous_coord_E3 2).comp (hcap.comp continuous_fst)
  have h1 : Continuous (fun p : Cap × Disk2 => rotApplyRaw p.2.1 p.1.1.1) := by
    refine continuous_mkE3 ?_ ?_ ?_
    · exact (((continuous_const.sub ((ha.pow 2).div hd hdne)).mul hu0).sub
        (((ha.mul hb).div hd hdne).mul hu1)).add (ha.mul hu2)
    · exact (((((ha.mul hb).div hd hdne).neg).mul hu0).add
        ((continuous_const.sub ((hb.pow 2).div hd hdne)).mul hu1)).add (hb.mul hu2)
    · exact (((ha.neg).mul hu0).sub (hb.mul hu1)).add (hs.mul hu2)
  have h2 : Continuous (fun p : Cap × Disk2 => (Phi p).1) := h1.subtype_mk _
  have h3 : Continuous (fun p : Cap × Disk2 => (Phi p).2) :=
    continuous_subtype_val.comp continuous_snd
  exact h2.prodMk h3

lemma injective_Phi : Function.Injective Phi := by
  intro p q hpq
  have hv : p.2 = q.2 := Subtype.ext (congr_arg Prod.snd hpq)
  have hw : rotApplyRaw p.2.1 p.1.1.1 = rotApplyRaw q.2.1 q.1.1.1 :=
    congr_arg (fun z : Sphere2 × E2 => z.1.1) hpq
  rw [hv] at hw
  have hu : p.1.1.1 = q.1.1.1 := by
    have := congr_arg (rotInvRaw q.2.1) hw
    rwa [rotInv_rotApply q.2, rotInv_rotApply q.2] at this
  exact Prod.ext (Subtype.ext (Subtype.ext hu)) hv

lemma dot3_sub_le_dist (w w₀ : E3) (v : Disk2) :
    dot3 w (psi v.1) - dot3 w₀ (psi v.1) ≤ dist w w₀ := by
  have h1 : dot3 w (psi v.1) - dot3 w₀ (psi v.1) =
      (w.ofLp 0 - w₀.ofLp 0) * (psi v.1).ofLp 0 +
      (w.ofLp 1 - w₀.ofLp 1) * (psi v.1).ofLp 1 +
      (w.ofLp 2 - w₀.ofLp 2) * (psi v.1).ofLp 2 := by
    unfold dot3; ring
  have hcs : ((w.ofLp 0 - w₀.ofLp 0) * (psi v.1).ofLp 0 +
      (w.ofLp 1 - w₀.ofLp 1) * (psi v.1).ofLp 1 +
      (w.ofLp 2 - w₀.ofLp 2) * (psi v.1).ofLp 2) ^ 2 ≤
      ((w.ofLp 0 - w₀.ofLp 0) ^ 2 + (w.ofLp 1 - w₀.ofLp 1) ^ 2 + (w.ofLp 2 - w₀.ofLp 2) ^ 2) *
      ((psi v.1).ofLp 0 ^ 2 + (psi v.1).ofLp 1 ^ 2 + (psi v.1).ofLp 2 ^ 2) := by
    nlinarith [sq_nonneg ((w.ofLp 0 - w₀.ofLp 0) * (psi v.1).ofLp 1 - (w.ofLp 1 - w₀.ofLp 1) * (psi v.1).ofLp 0),
      sq_nonneg ((w.ofLp 0 - w₀.ofLp 0) * (psi v.1).ofLp 2 - (w.ofLp 2 - w₀.ofLp 2) * (psi v.1).ofLp 0),
      sq_nonneg ((w.ofLp 1 - w₀.ofLp 1) * (psi v.1).ofLp 2 - (w.ofLp 2 - w₀.ofLp 2) * (psi v.1).ofLp 1)]
  rw [psi_norm_sq v, mul_one] at hcs
  have hdist : dist w w₀ ^ 2 =
      (w.ofLp 0 - w₀.ofLp 0) ^ 2 + (w.ofLp 1 - w₀.ofLp 1) ^ 2 + (w.ofLp 2 - w₀.ofLp 2) ^ 2 := by
    rw [dist_eq_norm, norm_sq_E3]; rfl
  rw [h1]
  nlinarith [dist_nonneg (x := w) (y := w₀)]

set_option maxHeartbeats 1000000 in
lemma exists_strict_decrease (w₀ : Sphere2) (v₀ : Disk2) (hle : dot3 w₀.1 (psi v₀.1) ≤ capBound)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ v₁ : Disk2, dist v₁ v₀ < δ ∧ dot3 w₀.1 (psi v₁.1) < capBound := by
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact ⟨v₀, by simpa using hδ, hlt⟩
  · have hw1 : w₀.1.ofLp 0 ^ 2 + w₀.1.ofLp 1 ^ 2 + w₀.1.ofLp 2 ^ 2 = 1 :=
      (norm_E3_eq_one_iff w₀.1).mp w₀.2
    have hv0_le : v₀.1.ofLp 0 ^ 2 + v₀.1.ofLp 1 ^ 2 ≤ 1 := (norm_E2_le_one_iff v₀.1).mp v₀.2
    have hlin_bd : |w₀.1.ofLp 0 * (v₀.1.ofLp 0 / 2) + w₀.1.ofLp 1 * (v₀.1.ofLp 1 / 2)| ≤ 1 / 2 := by
      have hsq : (w₀.1.ofLp 0 * v₀.1.ofLp 0 + w₀.1.ofLp 1 * v₀.1.ofLp 1) ^ 2 ≤ 1 := by
        have hcs : (w₀.1.ofLp 0 * v₀.1.ofLp 0 + w₀.1.ofLp 1 * v₀.1.ofLp 1) ^ 2 ≤
            (w₀.1.ofLp 0 ^ 2 + w₀.1.ofLp 1 ^ 2) * (v₀.1.ofLp 0 ^ 2 + v₀.1.ofLp 1 ^ 2) := by
          nlinarith [sq_nonneg (w₀.1.ofLp 0 * v₀.1.ofLp 1 - w₀.1.ofLp 1 * v₀.1.ofLp 0)]
        have hw01 : w₀.1.ofLp 0 ^ 2 + w₀.1.ofLp 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (w₀.1.ofLp 2)]
        nlinarith [sq_nonneg (v₀.1.ofLp 0), sq_nonneg (v₀.1.ofLp 1)]
      rw [abs_le]
      constructor <;> nlinarith
    have hw2_pos : 0 < w₀.1.ofLp 2 := by
      have hdot : dot3 w₀.1 (psi v₀.1) =
          w₀.1.ofLp 0 * (v₀.1.ofLp 0 / 2) + w₀.1.ofLp 1 * (v₀.1.ofLp 1 / 2) +
            w₀.1.ofLp 2 * psiS v₀.1 := rfl
      have hlin_le : w₀.1.ofLp 0 * (v₀.1.ofLp 0 / 2) + w₀.1.ofLp 1 * (v₀.1.ofLp 1 / 2) ≤ 1 / 2 :=
        (abs_le.mp hlin_bd).2
      have hprod : 0 < w₀.1.ofLp 2 * psiS v₀.1 := by
        unfold capBound at heq; linarith
      exact pos_of_mul_pos_left hprod (psiS_pos v₀).le
    by_cases hbdry : v₀.1.ofLp 0 ^ 2 + v₀.1.ofLp 1 ^ 2 < 1
    · -- Interior of Disk2: strictly concave along the first coordinate
      have hv0_lt : ‖v₀.1‖ < 1 := by
        rw [← norm_sq_E2] at hbdry
        nlinarith [norm_nonneg v₀.1]
      set t : ℝ := min (δ / 2) ((1 - ‖v₀.1‖) / 2)
      have ht_pos : 0 < t := lt_min (half_pos hδ) (half_pos (by linarith))
      have ht_lt_δ : t < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
      have ht_bd : ‖v₀.1‖ + t ≤ 1 := by
        have : t ≤ (1 - ‖v₀.1‖) / 2 := min_le_right _ _
        linarith
      let vp_raw : E2 := mkE2 (v₀.1.ofLp 0 + t) (v₀.1.ofLp 1)
      let vm_raw : E2 := mkE2 (v₀.1.ofLp 0 - t) (v₀.1.ofLp 1)
      have hvp_diff : dist vp_raw v₀.1 = t := by
        rw [dist_eq_norm]
        have hsq : ‖vp_raw - v₀.1‖ ^ 2 = t ^ 2 := by
          rw [norm_sq_E2]
          change ((v₀.1.ofLp 0 + t) - v₀.1.ofLp 0) ^ 2 + (v₀.1.ofLp 1 - v₀.1.ofLp 1) ^ 2 = t ^ 2
          ring
        nlinarith [norm_nonneg (vp_raw - v₀.1), ht_pos]
      have hvm_diff : dist vm_raw v₀.1 = t := by
        rw [dist_eq_norm]
        have hsq : ‖vm_raw - v₀.1‖ ^ 2 = t ^ 2 := by
          rw [norm_sq_E2]
          change ((v₀.1.ofLp 0 - t) - v₀.1.ofLp 0) ^ 2 + (v₀.1.ofLp 1 - v₀.1.ofLp 1) ^ 2 = t ^ 2
          ring
        nlinarith [norm_nonneg (vm_raw - v₀.1), ht_pos]
      have hvp_mem : vp_raw ∈ Metric.closedBall (0 : E2) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have htri := dist_triangle vp_raw v₀.1 0
        rw [dist_zero_right, dist_zero_right, hvp_diff] at htri
        linarith
      have hvm_mem : vm_raw ∈ Metric.closedBall (0 : E2) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have htri := dist_triangle vm_raw v₀.1 0
        rw [dist_zero_right, dist_zero_right, hvm_diff] at htri
        linarith
      let vp : Disk2 := ⟨vp_raw, hvp_mem⟩
      let vm : Disk2 := ⟨vm_raw, hvm_mem⟩
      have hrad_sum : psiS vp.1 + psiS vm.1 < 2 * psiS v₀.1 := by
        have hA := psiS_sq vp
        have hB := psiS_sq vm
        have hC := psiS_sq v₀
        have hsum_sq : psiS vp.1 ^ 2 + psiS vm.1 ^ 2 < 2 * psiS v₀.1 ^ 2 := by
          rw [hA, hB, hC]
          simp only [vp, vm, vp_raw, vm_raw, mkE2_0, mkE2_1]
          nlinarith [sq_pos_of_pos ht_pos]
        have hsq_lt : (psiS vp.1 + psiS vm.1) ^ 2 < (2 * psiS v₀.1) ^ 2 := by
          nlinarith [sq_nonneg (psiS vp.1 - psiS vm.1), hsum_sq]
        nlinarith [psiS_pos vp, psiS_pos vm, psiS_pos v₀]
      have hFsum : dot3 w₀.1 (psi vp.1) + dot3 w₀.1 (psi vm.1) < 2 * dot3 w₀.1 (psi v₀.1) := by
        simp only [dot3, psi, vp, vm, vp_raw, vm_raw, mkE3_0, mkE3_1, mkE3_2, mkE2_0, mkE2_1]
        have hmul : w₀.1.ofLp 2 * (psiS vp.1 + psiS vm.1) < w₀.1.ofLp 2 * (2 * psiS v₀.1) :=
          mul_lt_mul_of_pos_left hrad_sum hw2_pos
        simp only [vp, vm, vp_raw, vm_raw] at hmul
        linarith
      by_cases hltp : dot3 w₀.1 (psi vp.1) < capBound
      · exact ⟨vp, by simpa [Subtype.dist_eq, vp, hvp_diff] using ht_lt_δ, hltp⟩
      · exact ⟨vm, by simpa [Subtype.dist_eq, vm, hvm_diff] using ht_lt_δ, by linarith⟩
    · -- Boundary of Disk2: rotate slightly along the unit circle
      have hv0_eq : v₀.1.ofLp 0 ^ 2 + v₀.1.ofLp 1 ^ 2 = 1 := le_antisymm hv0_le (not_lt.mp hbdry)
      have hpsi0 : psiS v₀.1 = Real.sqrt 3 / 2 := by
        have hsq := psiS_sq v₀
        have hval : psiS v₀.1 ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
          have hs3sq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
            rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
          rw [hsq, hs3sq]
          have halg : 1 - (v₀.1.ofLp 0 / 2) ^ 2 - (v₀.1.ofLp 1 / 2) ^ 2 =
              1 - (v₀.1.ofLp 0 ^ 2 + v₀.1.ofLp 1 ^ 2) / 4 := by ring
          rw [halg, hv0_eq]; norm_num
        have hs3 : 0 < Real.sqrt 3 / 2 := by positivity
        nlinarith [psiS_pos v₀, hs3]
      have hL_pos : 0 < w₀.1.ofLp 0 * v₀.1.ofLp 0 + w₀.1.ofLp 1 * v₀.1.ofLp 1 := by
        have hw2_le : w₀.1.ofLp 2 ≤ 1 := by
          nlinarith [sq_nonneg (w₀.1.ofLp 0), sq_nonneg (w₀.1.ofLp 1), hw1]
        have hsqrt3_lt : Real.sqrt 3 / 2 < capBound := by
          unfold capBound
          have hsq3 : (Real.sqrt 3 / 2) ^ 2 < (99 / 100 : ℝ) ^ 2 := by
            rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
            norm_num
          nlinarith [Real.sqrt_nonneg 3]
        have hdot : dot3 w₀.1 (psi v₀.1) =
            (w₀.1.ofLp 0 * v₀.1.ofLp 0 + w₀.1.ofLp 1 * v₀.1.ofLp 1) / 2 +
              w₀.1.ofLp 2 * (Real.sqrt 3 / 2) := by
          simp only [dot3, psi, mkE3_0, mkE3_1, mkE3_2, hpsi0]; ring
        have hprod_le : w₀.1.ofLp 2 * (Real.sqrt 3 / 2) ≤ Real.sqrt 3 / 2 := by
          nlinarith [Real.sqrt_nonneg 3]
        linarith
      set t : ℝ := min (δ / 2) 1
      have ht_pos : 0 < t := lt_min (half_pos hδ) zero_lt_one
      have ht_lt_δ : t < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
      have ht_le_one : t ≤ 1 := min_le_right _ _
      let vp_raw : E2 := mkE2 (Real.cos t * v₀.1.ofLp 0 - Real.sin t * v₀.1.ofLp 1)
        (Real.sin t * v₀.1.ofLp 0 + Real.cos t * v₀.1.ofLp 1)
      let vm_raw : E2 := mkE2 (Real.cos t * v₀.1.ofLp 0 + Real.sin t * v₀.1.ofLp 1)
        (-Real.sin t * v₀.1.ofLp 0 + Real.cos t * v₀.1.ofLp 1)
      have hsc : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
      have hvp_sq : vp_raw.ofLp 0 ^ 2 + vp_raw.ofLp 1 ^ 2 = 1 := by
        simp only [vp_raw, mkE2_0, mkE2_1]
        calc (Real.cos t * v₀.1.ofLp 0 - Real.sin t * v₀.1.ofLp 1) ^ 2 +
             (Real.sin t * v₀.1.ofLp 0 + Real.cos t * v₀.1.ofLp 1) ^ 2
            = (Real.sin t ^ 2 + Real.cos t ^ 2) * (v₀.1.ofLp 0 ^ 2 + v₀.1.ofLp 1 ^ 2) := by ring
          _ = 1 := by rw [hsc, hv0_eq, mul_one]
      have hvm_sq : vm_raw.ofLp 0 ^ 2 + vm_raw.ofLp 1 ^ 2 = 1 := by
        simp only [vm_raw, mkE2_0, mkE2_1]
        calc (Real.cos t * v₀.1.ofLp 0 + Real.sin t * v₀.1.ofLp 1) ^ 2 +
             (-Real.sin t * v₀.1.ofLp 0 + Real.cos t * v₀.1.ofLp 1) ^ 2
            = (Real.sin t ^ 2 + Real.cos t ^ 2) * (v₀.1.ofLp 0 ^ 2 + v₀.1.ofLp 1 ^ 2) := by ring
          _ = 1 := by rw [hsc, hv0_eq, mul_one]
      have hvp_mem : vp_raw ∈ Metric.closedBall (0 : E2) 1 := (norm_E2_le_one_iff vp_raw).mpr hvp_sq.le
      have hvm_mem : vm_raw ∈ Metric.closedBall (0 : E2) 1 := (norm_E2_le_one_iff vm_raw).mpr hvm_sq.le
      let vp : Disk2 := ⟨vp_raw, hvp_mem⟩
      let vm : Disk2 := ⟨vm_raw, hvm_mem⟩
      have hone_sub_cos : 2 * (1 - Real.cos t) ≤ t ^ 2 := by
        have hsin := Real.abs_sin_le_abs (x := t / 2)
        have hhalf : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
          have hc := Real.cos_two_mul (t / 2)
          rw [show 2 * (t / 2) = t by ring] at hc
          nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
        have hsin_sq : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
          rw [← sq_abs (Real.sin (t / 2)), ← sq_abs (t / 2)]
          exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
        linarith
      have hvp_dist : dist vp v₀ < δ := by
        rw [Subtype.dist_eq, dist_eq_norm]
        have hsq : ‖vp_raw - v₀.1‖ ^ 2 = 2 * (1 - Real.cos t) := by
          rw [norm_sq_E2]
          change (Real.cos t * v₀.1.ofLp 0 - Real.sin t * v₀.1.ofLp 1 - v₀.1.ofLp 0) ^ 2 +
            (Real.sin t * v₀.1.ofLp 0 + Real.cos t * v₀.1.ofLp 1 - v₀.1.ofLp 1) ^ 2 =
            2 * (1 - Real.cos t)
          have hstep :
              (Real.cos t * v₀.1.ofLp 0 - Real.sin t * v₀.1.ofLp 1 - v₀.1.ofLp 0) ^ 2 +
              (Real.sin t * v₀.1.ofLp 0 + Real.cos t * v₀.1.ofLp 1 - v₀.1.ofLp 1) ^ 2 =
              (Real.sin t ^ 2 + Real.cos t ^ 2 + 1 - 2 * Real.cos t) *
                (v₀.1.ofLp 0 ^ 2 + v₀.1.ofLp 1 ^ 2) := by ring
          rw [hstep, hsc, hv0_eq]; ring
        have hle_t : ‖vp_raw - v₀.1‖ ≤ t := by nlinarith [norm_nonneg (vp_raw - v₀.1), ht_pos]
        exact lt_of_le_of_lt hle_t ht_lt_δ
      have hvm_dist : dist vm v₀ < δ := by
        rw [Subtype.dist_eq, dist_eq_norm]
        have hsq : ‖vm_raw - v₀.1‖ ^ 2 = 2 * (1 - Real.cos t) := by
          rw [norm_sq_E2]
          change (Real.cos t * v₀.1.ofLp 0 + Real.sin t * v₀.1.ofLp 1 - v₀.1.ofLp 0) ^ 2 +
            (-Real.sin t * v₀.1.ofLp 0 + Real.cos t * v₀.1.ofLp 1 - v₀.1.ofLp 1) ^ 2 =
            2 * (1 - Real.cos t)
          have hstep :
              (Real.cos t * v₀.1.ofLp 0 + Real.sin t * v₀.1.ofLp 1 - v₀.1.ofLp 0) ^ 2 +
              (-Real.sin t * v₀.1.ofLp 0 + Real.cos t * v₀.1.ofLp 1 - v₀.1.ofLp 1) ^ 2 =
              (Real.sin t ^ 2 + Real.cos t ^ 2 + 1 - 2 * Real.cos t) *
                (v₀.1.ofLp 0 ^ 2 + v₀.1.ofLp 1 ^ 2) := by ring
          rw [hstep, hsc, hv0_eq]; ring
        have hle_t : ‖vm_raw - v₀.1‖ ≤ t := by nlinarith [norm_nonneg (vm_raw - v₀.1), ht_pos]
        exact lt_of_le_of_lt hle_t ht_lt_δ
      have hpsip : psiS vp.1 = Real.sqrt 3 / 2 := by
        have hsq := psiS_sq vp
        have hval : psiS vp.1 ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
          have hs3sq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
            rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
          rw [hsq, hs3sq]
          have halg : 1 - (vp_raw.ofLp 0 / 2) ^ 2 - (vp_raw.ofLp 1 / 2) ^ 2 =
              1 - (vp_raw.ofLp 0 ^ 2 + vp_raw.ofLp 1 ^ 2) / 4 := by ring
          change 1 - (vp_raw.ofLp 0 / 2) ^ 2 - (vp_raw.ofLp 1 / 2) ^ 2 = 3 / 4
          rw [halg, hvp_sq]; norm_num
        have hs3 : 0 < Real.sqrt 3 / 2 := by positivity
        nlinarith [psiS_pos vp, hs3]
      have hpsim : psiS vm.1 = Real.sqrt 3 / 2 := by
        have hsq := psiS_sq vm
        have hval : psiS vm.1 ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
          have hs3sq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
            rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
          rw [hsq, hs3sq]
          have halg : 1 - (vm_raw.ofLp 0 / 2) ^ 2 - (vm_raw.ofLp 1 / 2) ^ 2 =
              1 - (vm_raw.ofLp 0 ^ 2 + vm_raw.ofLp 1 ^ 2) / 4 := by ring
          change 1 - (vm_raw.ofLp 0 / 2) ^ 2 - (vm_raw.ofLp 1 / 2) ^ 2 = 3 / 4
          rw [halg, hvm_sq]; norm_num
        have hs3 : 0 < Real.sqrt 3 / 2 := by positivity
        nlinarith [psiS_pos vm, hs3]
      have hcos_lt : Real.cos t < 1 := by
        have hpi : t < Real.pi := lt_of_le_of_lt ht_le_one (by linarith [Real.pi_gt_three])
        have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht_pos hpi
        nlinarith [Real.sin_sq_add_cos_sq t, sq_pos_of_pos hsin_pos]
      have hFsum : dot3 w₀.1 (psi vp.1) + dot3 w₀.1 (psi vm.1) < 2 * dot3 w₀.1 (psi v₀.1) := by
        have hlhs : dot3 w₀.1 (psi vp.1) + dot3 w₀.1 (psi vm.1) =
            Real.cos t * (w₀.1.ofLp 0 * v₀.1.ofLp 0 + w₀.1.ofLp 1 * v₀.1.ofLp 1) +
              w₀.1.ofLp 2 * Real.sqrt 3 := by
          simp only [dot3, psi, mkE3_0, mkE3_1, mkE3_2, hpsip, hpsim]
          simp only [vp, vm, vp_raw, vm_raw, mkE2_0, mkE2_1]
          ring
        have hrhs : 2 * dot3 w₀.1 (psi v₀.1) =
            (w₀.1.ofLp 0 * v₀.1.ofLp 0 + w₀.1.ofLp 1 * v₀.1.ofLp 1) +
              w₀.1.ofLp 2 * Real.sqrt 3 := by
          simp only [dot3, psi, mkE3_0, mkE3_1, mkE3_2, hpsi0]; ring
        rw [hlhs, hrhs]
        nlinarith [hcos_lt, hL_pos]
      by_cases hltp : dot3 w₀.1 (psi vp.1) < capBound
      · exact ⟨vp, hvp_dist, hltp⟩
      · exact ⟨vm, hvm_dist, by linarith⟩

lemma isOpenMap_fst_Phi : IsOpenMap (Prod.fst ∘ Phi) := by
  intro U hU
  rw [Metric.isOpen_iff]
  rintro w₀ ⟨⟨u₀, v₀⟩, huvU, hw₀⟩
  have hw₀_val : w₀.1 = rotApplyRaw v₀.1 u₀.1.1 := by
    exact congr_arg Subtype.val hw₀.symm
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU (u₀, v₀) huvU
  have hcont_at : ContinuousAt (fun p : E3 × Disk2 => rotInvRaw p.2.1 p.1) (w₀.1, v₀) :=
    continuous_rotInvRaw.continuousAt
  obtain ⟨δ₁, hδ₁_pos, hδ₁_cont⟩ := Metric.continuousAt_iff.mp hcont_at δ hδ
  set δ₂ : ℝ := min δ δ₁
  have hδ₂_pos : 0 < δ₂ := lt_min hδ hδ₁_pos
  have hle0 : dot3 w₀.1 (psi v₀.1) ≤ capBound := by
    have hinv0 : rotInvRaw v₀.1 w₀.1 = u₀.1.1 := by
      rw [hw₀_val, rotInv_rotApply v₀]
    rw [← rotInvRaw_coord2, hinv0]
    exact u₀.2
  obtain ⟨v₁, hv₁_dist, hv₁_lt⟩ := exists_strict_decrease w₀ v₀ hle0 hδ₂_pos
  set η : ℝ := min δ₂ (capBound - dot3 w₀.1 (psi v₁.1))
  have hη_pos : 0 < η := lt_min hδ₂_pos (sub_pos.mpr hv₁_lt)
  refine ⟨η, hη_pos, fun w hw => ?_⟩
  rw [Metric.mem_ball] at hw
  have hw_lt_δ₂ : dist w.1 w₀.1 < δ₂ := by
    simpa [Subtype.dist_eq] using lt_of_lt_of_le hw (min_le_left _ _)
  have hw_lt_gap : dist w.1 w₀.1 < capBound - dot3 w₀.1 (psi v₁.1) := by
    simpa [Subtype.dist_eq] using lt_of_lt_of_le hw (min_le_right _ _)
  have hdot_le : dot3 w.1 (psi v₁.1) ≤ capBound := by
    have hlip := dot3_sub_le_dist w.1 w₀.1 v₁
    linarith
  let u_raw : E3 := rotInvRaw v₁.1 w.1
  have hu_sph : u_raw ∈ Metric.sphere (0 : E3) 1 := by
    rw [norm_E3_eq_one_iff]
    change (rotInvRaw v₁.1 w.1).ofLp 0 ^ 2 + (rotInvRaw v₁.1 w.1).ofLp 1 ^ 2 +
      (rotInvRaw v₁.1 w.1).ofLp 2 ^ 2 = 1
    rw [rotInvRaw_norm_sq v₁]
    exact (norm_E3_eq_one_iff w.1).mp w.2
  have hu_cap : u_raw.ofLp 2 ≤ capBound := by
    change (rotInvRaw v₁.1 w.1).ofLp 2 ≤ capBound
    rw [rotInvRaw_coord2]
    exact hdot_le
  let u : Cap := ⟨⟨u_raw, hu_sph⟩, hu_cap⟩
  have hu_dist : dist u u₀ < δ := by
    have hpair_dist : dist (w.1, v₁) (w₀.1, v₀) < δ₁ := by
      rw [Prod.dist_eq]
      exact max_lt (lt_of_lt_of_le hw_lt_δ₂ (min_le_right _ _))
        (lt_of_lt_of_le hv₁_dist (min_le_right _ _))
    have hres := hδ₁_cont hpair_dist
    have hinv0 : rotInvRaw v₀.1 w₀.1 = u₀.1.1 := by
      rw [hw₀_val, rotInv_rotApply v₀]
    rw [hinv0] at hres
    simpa [Subtype.dist_eq, u, u_raw] using hres
  have hv₁_lt_δ : dist v₁ v₀ < δ := lt_of_lt_of_le hv₁_dist (min_le_left _ _)
  have huv_mem : (u, v₁) ∈ U := hball (by rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hu_dist hv₁_lt_δ)
  refine ⟨(u, v₁), huv_mem, ?_⟩
  apply Subtype.ext
  change rotApplyRaw v₁.1 (rotInvRaw v₁.1 w.1) = w.1
  exact rotApply_rotInv v₁ w.1

/-! ### Step 5: Assemble the embedding `f : Disk4 → Sphere2 × E2` -/

noncomputable def hTotal : Disk4 ≃ₜ Cap × Disk2 :=
  hProd.trans (hCap.prodCongr (Homeomorph.refl Disk2))

noncomputable def witnessMap : Disk4 → Sphere2 × E2 :=
  Phi ∘ hTotal

theorem main_proof :
    ∃ f : Disk4 → Sphere2 × EuclideanSpace ℝ (Fin 2),
      Topology.IsEmbedding f ∧ IsOpenMap (Prod.fst ∘ f) := by
  refine ⟨witnessMap, ?_, ?_⟩
  · have hcomp : CompactSpace Disk4 :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E4) 1)
    have hcont : Continuous witnessMap := continuous_Phi.comp hTotal.continuous
    have hinj : Function.Injective witnessMap := injective_Phi.comp hTotal.injective
    exact (hcont.isClosedEmbedding hinj).isEmbedding
  · change IsOpenMap ((Prod.fst ∘ Phi) ∘ hTotal)
    exact isOpenMap_fst_Phi.comp hTotal.isOpenMap

end MO54568Proof

theorem OMA.solution : type_of% @OMA.S_mo_54568.main :=
  MO54568Proof.main_proof
