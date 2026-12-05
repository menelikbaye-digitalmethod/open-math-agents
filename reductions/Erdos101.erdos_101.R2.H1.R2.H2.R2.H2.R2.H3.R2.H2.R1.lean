import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R2
import Mathlib

/-!
# Simultaneous Two-Axis Strip Separation and Unified Cross-Role Slope Sign
(`Erdos101.erdos_101.R2.H1.R2.H2.R2.H2.R2.H3.R2.H2.R1`)

Starting from the Melchior-augmented four-role configuration with incidence identities and
role-zero ordered line-pair count (credit: @weed1231 for parent reduction #61947; one-axis
ordered-cut argument adapted from `OrderedCuts`), we thin the four role sets and four-point line
family so that:
1. Four fixed axis-parallel boxes `[ax r, bx r] × [ay r, by_ r]` contain the respective thinned
   role sets `W' 0, W' 1, W' 2, W' 3` (and hence the four marked points of every retained line),
   with strictly disjoint `x`-projections along a role permutation `σ` and strictly disjoint
   `y`-projections in either the same (`H1`) or the reversed (`H2`) order of `σ`.
2. Every cross-role secant between distinct roles (even if not in the retained line family) is
   strictly non-vertical, strictly non-horizontal, and has a single uniform strict slope sign:
   strictly positive in `H1` and strictly negative in `H2`.
3. Linear minimum degree in all four roles, linear role sizes, quadratic line density, both
   incidence identities on role `0` and role `1`, and the cubic lower bound on ordered pairs of
   distinct lines meeting at a role-`0` point are all reconstructed on the thinned system.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R2_H2_R1

open EuclideanGeometry
open scoped Classical

lemma r2_ext {x y : ℝ²} (h0 : x.ofLp 0 = y.ofLp 0) (h1 : x.ofLp 1 = y.ofLp 1) : x = y := by
  rcases x with ⟨fx⟩
  rcases y with ⟨fy⟩
  have h : fx = fy := by
    funext i
    match i with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1
    | ⟨n + 2, hi⟩ => omega
  rw [h]

lemma card_le_of_inj {α β : Type*} {s : Finset α} {t : Finset β}
    (f : α → β) (hmap : ∀ x ∈ s, f x ∈ t)
    (hinj : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y) : s.card ≤ t.card := by
  have hinj' : Set.InjOn f s := fun x hx y hy hxy =>
    hinj x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hxy
  rw [← Finset.card_image_of_injOn hinj']
  exact Finset.card_le_card (Finset.image_subset_iff.mpr hmap)

lemma card_filter_add_not {α : Type*} (s : Finset α) (P : α → Prop)
    {d1 : DecidablePred P} {d2 : DecidablePred (fun x => ¬ P x)} :
    (@Finset.filter α P d1 s).card + (@Finset.filter α (fun x => ¬ P x) d2 s).card = s.card := by
  have hdisj : Disjoint (@Finset.filter α P d1 s) (@Finset.filter α (fun x => ¬ P x) d2 s) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx1 hx2
    exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
  have hunion : @Finset.filter α P d1 s ∪ @Finset.filter α (fun x => ¬ P x) d2 s = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hPx : P x <;> simp [hPx]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

lemma y_lt_of_x_lt_of_prod_pos {x1 x2 y1 y2 : ℝ} (hx : x1 < x2)
    (hprod : 0 < (x2 - x1) * (y2 - y1)) : y1 < y2 := by
  by_contra hy
  have hdx : 0 ≤ x2 - x1 := by linarith
  have hdy : y2 - y1 ≤ 0 := by linarith
  have hnp : (x2 - x1) * (y2 - y1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hdx hdy
  linarith

lemma y_gt_of_x_lt_of_prod_neg {x1 x2 y1 y2 : ℝ} (hx : x1 < x2)
    (hprod : (x2 - x1) * (y2 - y1) < 0) : y2 < y1 := by
  by_contra hy
  have hdx : 0 ≤ x2 - x1 := by linarith
  have hdy : 0 ≤ y2 - y1 := by linarith
  have hnn : 0 ≤ (x2 - x1) * (y2 - y1) := mul_nonneg hdx hdy
  linarith

lemma affine_comb_mem {L : AffineSubspace ℝ ℝ²} {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L) (t : ℝ) :
    (1 - t) • p + t • q ∈ L := by
  have hdir : t • (q -ᵥ p) ∈ L.direction :=
    L.direction.smul_mem t (AffineSubspace.vsub_mem_direction hq hp)
  have hmem : t • (q -ᵥ p) +ᵥ p ∈ L := AffineSubspace.vadd_mem_of_mem_direction hdir hp
  have heq : t • (q -ᵥ p) +ᵥ p = (1 - t) • p + t • q := by
    change t • (q - p) + p = (1 - t) • p + t • q
    rw [smul_sub, sub_smul, one_smul]
    abel
  rwa [heq] at hmem

lemma mem_line_param_of_not_mem {L : AffineSubspace ℝ ℝ²} {r0 p q z : ℝ²}
    (hr0 : r0 ∉ L) (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) (hz : z ∈ L) :
    ∃ t : ℝ, z = (1 - t) • p + t • q := by
  have hv : q -ᵥ p ∈ L.direction := AffineSubspace.vsub_mem_direction hq hp
  have hw : z -ᵥ p ∈ L.direction := AffineSubspace.vsub_mem_direction hz hp
  let v : ℝ² := q - p
  let w : ℝ² := z - p
  have hv' : v ∈ L.direction := hv
  have hw' : w ∈ L.direction := hw
  let Δ : ℝ := v.ofLp 0 * w.ofLp 1 - v.ofLp 1 * w.ofLp 0
  by_cases hΔ : Δ = 0
  · have hv_ne : v.ofLp 0 ≠ 0 ∨ v.ofLp 1 ≠ 0 := by
      by_cases h0 : v.ofLp 0 = 0
      · right
        intro h1
        apply hpq
        apply r2_ext
        · have hsub0 : q.ofLp 0 - p.ofLp 0 = 0 := h0
          linarith
        · have hsub1 : q.ofLp 1 - p.ofLp 1 = 0 := h1
          linarith
      · exact Or.inl h0
    rcases hv_ne with hv0 | hv1
    · let t : ℝ := w.ofLp 0 / v.ofLp 0
      have ht : t * v.ofLp 0 = w.ofLp 0 := div_mul_cancel₀ (w.ofLp 0) hv0
      refine ⟨t, ?_⟩
      apply r2_ext
      · change z.ofLp 0 = (1 - t) * p.ofLp 0 + t * q.ofLp 0
        apply mul_right_cancel₀ hv0
        have hv0_def : v.ofLp 0 = q.ofLp 0 - p.ofLp 0 := rfl
        have hw0_def : w.ofLp 0 = z.ofLp 0 - p.ofLp 0 := rfl
        calc z.ofLp 0 * v.ofLp 0
            = p.ofLp 0 * v.ofLp 0 + w.ofLp 0 * (q.ofLp 0 - p.ofLp 0) := by
              rw [hv0_def, hw0_def]; ring
          _ = p.ofLp 0 * v.ofLp 0 + (t * v.ofLp 0) * (q.ofLp 0 - p.ofLp 0) := by rw [ht]
          _ = ((1 - t) * p.ofLp 0 + t * q.ofLp 0) * v.ofLp 0 := by ring
      · change z.ofLp 1 = (1 - t) * p.ofLp 1 + t * q.ofLp 1
        apply mul_right_cancel₀ hv0
        have hv0_def : v.ofLp 0 = q.ofLp 0 - p.ofLp 0 := rfl
        have hv1_def : v.ofLp 1 = q.ofLp 1 - p.ofLp 1 := rfl
        have hw1_def : w.ofLp 1 = z.ofLp 1 - p.ofLp 1 := rfl
        have hΔ' : v.ofLp 0 * w.ofLp 1 = v.ofLp 1 * w.ofLp 0 := sub_eq_zero.mp hΔ
        calc z.ofLp 1 * v.ofLp 0
            = p.ofLp 1 * v.ofLp 0 + v.ofLp 0 * w.ofLp 1 := by rw [hw1_def]; ring
          _ = p.ofLp 1 * v.ofLp 0 + v.ofLp 1 * w.ofLp 0 := by rw [hΔ']
          _ = p.ofLp 1 * v.ofLp 0 + (q.ofLp 1 - p.ofLp 1) * (t * v.ofLp 0) := by
              rw [hv1_def, ht]
          _ = ((1 - t) * p.ofLp 1 + t * q.ofLp 1) * v.ofLp 0 := by ring
    · let t : ℝ := w.ofLp 1 / v.ofLp 1
      have ht : t * v.ofLp 1 = w.ofLp 1 := div_mul_cancel₀ (w.ofLp 1) hv1
      refine ⟨t, ?_⟩
      apply r2_ext
      · change z.ofLp 0 = (1 - t) * p.ofLp 0 + t * q.ofLp 0
        apply mul_right_cancel₀ hv1
        have hv0_def : v.ofLp 0 = q.ofLp 0 - p.ofLp 0 := rfl
        have hw0_def : w.ofLp 0 = z.ofLp 0 - p.ofLp 0 := rfl
        have hΔ' : v.ofLp 1 * w.ofLp 0 = v.ofLp 0 * w.ofLp 1 := (sub_eq_zero.mp hΔ).symm
        calc z.ofLp 0 * v.ofLp 1
            = p.ofLp 0 * v.ofLp 1 + v.ofLp 1 * w.ofLp 0 := by rw [hw0_def]; ring
          _ = p.ofLp 0 * v.ofLp 1 + v.ofLp 0 * w.ofLp 1 := by rw [hΔ']
          _ = p.ofLp 0 * v.ofLp 1 + (q.ofLp 0 - p.ofLp 0) * (t * v.ofLp 1) := by
              rw [hv0_def, ht]
          _ = ((1 - t) * p.ofLp 0 + t * q.ofLp 0) * v.ofLp 1 := by ring
      · change z.ofLp 1 = (1 - t) * p.ofLp 1 + t * q.ofLp 1
        apply mul_right_cancel₀ hv1
        have hv1_def : v.ofLp 1 = q.ofLp 1 - p.ofLp 1 := rfl
        have hw1_def : w.ofLp 1 = z.ofLp 1 - p.ofLp 1 := rfl
        calc z.ofLp 1 * v.ofLp 1
            = p.ofLp 1 * v.ofLp 1 + w.ofLp 1 * (q.ofLp 1 - p.ofLp 1) := by
              rw [hv1_def, hw1_def]; ring
          _ = p.ofLp 1 * v.ofLp 1 + (t * v.ofLp 1) * (q.ofLp 1 - p.ofLp 1) := by rw [ht]
          _ = ((1 - t) * p.ofLp 1 + t * q.ofLp 1) * v.ofLp 1 := by ring
  · exfalso
    let u : ℝ² := r0 - p
    let a : ℝ := (u.ofLp 0 * w.ofLp 1 - u.ofLp 1 * w.ofLp 0) / Δ
    let b : ℝ := (v.ofLp 0 * u.ofLp 1 - v.ofLp 1 * u.ofLp 0) / Δ
    have ha : a * Δ = u.ofLp 0 * w.ofLp 1 - u.ofLp 1 * w.ofLp 0 := div_mul_cancel₀ _ hΔ
    have hb : b * Δ = v.ofLp 0 * u.ofLp 1 - v.ofLp 1 * u.ofLp 0 := div_mul_cancel₀ _ hΔ
    have hu_eq : u = a • v + b • w := by
      apply r2_ext
      · change u.ofLp 0 = a * v.ofLp 0 + b * w.ofLp 0
        apply mul_right_cancel₀ hΔ
        calc u.ofLp 0 * Δ
            = (u.ofLp 0 * w.ofLp 1 - u.ofLp 1 * w.ofLp 0) * v.ofLp 0 +
                (v.ofLp 0 * u.ofLp 1 - v.ofLp 1 * u.ofLp 0) * w.ofLp 0 := by
              dsimp only [Δ]; ring
          _ = (a * Δ) * v.ofLp 0 + (b * Δ) * w.ofLp 0 := by rw [ha, hb]
          _ = (a * v.ofLp 0 + b * w.ofLp 0) * Δ := by ring
      · change u.ofLp 1 = a * v.ofLp 1 + b * w.ofLp 1
        apply mul_right_cancel₀ hΔ
        calc u.ofLp 1 * Δ
            = (u.ofLp 0 * w.ofLp 1 - u.ofLp 1 * w.ofLp 0) * v.ofLp 1 +
                (v.ofLp 0 * u.ofLp 1 - v.ofLp 1 * u.ofLp 0) * w.ofLp 1 := by
              dsimp only [Δ]; ring
          _ = (a * Δ) * v.ofLp 1 + (b * Δ) * w.ofLp 1 := by rw [ha, hb]
          _ = (a * v.ofLp 1 + b * w.ofLp 1) * Δ := by ring
    have hu_dir : u ∈ L.direction := by
      rw [hu_eq]
      exact L.direction.add_mem (L.direction.smul_mem a hv') (L.direction.smul_mem b hw')
    have hr0_eq : u +ᵥ p = r0 := by
      change (r0 - p) + p = r0
      abel
    have hr0_mem : r0 ∈ L := by
      rw [← hr0_eq]
      exact AffineSubspace.vadd_mem_of_mem_direction hu_dir hp
    exact hr0 hr0_mem

lemma line_eq_of_two_mem {L1 L2 : AffineSubspace ℝ ℝ²} {r1 r2 p q : ℝ²}
    (hr1 : r1 ∉ L1) (hr2 : r2 ∉ L2) (hpq : p ≠ q)
    (hp1 : p ∈ L1) (hq1 : q ∈ L1) (hp2 : p ∈ L2) (hq2 : q ∈ L2) :
    L1 = L2 := by
  refine SetLike.ext fun z => ⟨fun hz1 => ?_, fun hz2 => ?_⟩
  · obtain ⟨t, rfl⟩ := mem_line_param_of_not_mem hr1 hp1 hq1 hpq hz1
    exact affine_comb_mem hp2 hq2 t
  · obtain ⟨t, rfl⟩ := mem_line_param_of_not_mem hr2 hp2 hq2 hpq hz2
    exact affine_comb_mem hp1 hq1 t

lemma oblique_line_secant {L : AffineSubspace ℝ ℝ²} {r0 p q z w : ℝ²}
    (hr0 : r0 ∉ L) (hp : p ∈ L) (hq : q ∈ L)
    (hx_ne : p.ofLp 0 ≠ q.ofLp 0) (hy_ne : p.ofLp 1 ≠ q.ofLp 1)
    (hz : z ∈ L) (hw : w ∈ L) (hzw : z ≠ w) :
    z.ofLp 0 ≠ w.ofLp 0 ∧ z.ofLp 1 ≠ w.ofLp 1 ∧
      ∃ c : ℝ, 0 < c ∧
        (w.ofLp 0 - z.ofLp 0) * (w.ofLp 1 - z.ofLp 1) =
          c * ((q.ofLp 0 - p.ofLp 0) * (q.ofLp 1 - p.ofLp 1)) := by
  have hpq : p ≠ q := fun heq => hx_ne (congr_arg (fun u : ℝ² => u.ofLp 0) heq)
  obtain ⟨tz, hz_eq⟩ := mem_line_param_of_not_mem hr0 hp hq hpq hz
  obtain ⟨tw, hw_eq⟩ := mem_line_param_of_not_mem hr0 hp hq hpq hw
  have htwz : tw ≠ tz := by
    intro heq
    apply hzw
    rw [hz_eq, hw_eq, heq]
  have hz0 : z.ofLp 0 = (1 - tz) * p.ofLp 0 + tz * q.ofLp 0 :=
    congr_arg (fun u : ℝ² => u.ofLp 0) hz_eq
  have hz1 : z.ofLp 1 = (1 - tz) * p.ofLp 1 + tz * q.ofLp 1 :=
    congr_arg (fun u : ℝ² => u.ofLp 1) hz_eq
  have hw0 : w.ofLp 0 = (1 - tw) * p.ofLp 0 + tw * q.ofLp 0 :=
    congr_arg (fun u : ℝ² => u.ofLp 0) hw_eq
  have hw1 : w.ofLp 1 = (1 - tw) * p.ofLp 1 + tw * q.ofLp 1 :=
    congr_arg (fun u : ℝ² => u.ofLp 1) hw_eq
  have hdx : w.ofLp 0 - z.ofLp 0 = (tw - tz) * (q.ofLp 0 - p.ofLp 0) := by
    rw [hw0, hz0]
    ring
  have hdy : w.ofLp 1 - z.ofLp 1 = (tw - tz) * (q.ofLp 1 - p.ofLp 1) := by
    rw [hw1, hz1]
    ring
  have hdt_ne : tw - tz ≠ 0 := sub_ne_zero.mpr htwz
  have hdx_ne : w.ofLp 0 - z.ofLp 0 ≠ 0 := by
    rw [hdx]
    exact mul_ne_zero hdt_ne (sub_ne_zero.mpr hx_ne.symm)
  have hdy_ne : w.ofLp 1 - z.ofLp 1 ≠ 0 := by
    rw [hdy]
    exact mul_ne_zero hdt_ne (sub_ne_zero.mpr hy_ne.symm)
  refine ⟨fun h => hdx_ne (sub_eq_zero.mpr h.symm),
    fun h => hdy_ne (sub_eq_zero.mpr h.symm), (tw - tz) * (tw - tz), ?_, ?_⟩
  · rcases lt_trichotomy (tw - tz) 0 with hlt | heq | hgt
    · exact mul_pos_of_neg_of_neg hlt hlt
    · exact False.elim (hdt_ne heq)
    · exact mul_pos hgt hgt
  · rw [hdx, hdy]
    ring

lemma exists_perm_fin4_lt (f : Fin 4 → ℝ) (hdistinct : ∀ i j : Fin 4, i ≠ j → f i ≠ f j) :
    ∃ σ : Equiv.Perm (Fin 4), f (σ 0) < f (σ 1) ∧ f (σ 1) < f (σ 2) ∧ f (σ 2) < f (σ 3) := by
  let s0 : Finset (Fin 4) := Finset.univ
  have hs0_card : s0.card = 4 := by
    rw [Finset.card_univ, Fintype.card_fin]
  obtain ⟨i0, hi0_mem, hi0_min⟩ :=
    Finset.exists_min_image s0 f (Finset.card_pos.mp (by omega))
  let s1 : Finset (Fin 4) := s0.erase i0
  have hs1_card : s1.card = 3 := by
    rw [Finset.card_erase_of_mem hi0_mem, hs0_card]
  obtain ⟨i1, hi1_mem, hi1_min⟩ :=
    Finset.exists_min_image s1 f (Finset.card_pos.mp (by omega))
  let s2 : Finset (Fin 4) := s1.erase i1
  have hs2_card : s2.card = 2 := by
    rw [Finset.card_erase_of_mem hi1_mem, hs1_card]
  obtain ⟨i2, hi2_mem, hi2_min⟩ :=
    Finset.exists_min_image s2 f (Finset.card_pos.mp (by omega))
  let s3 : Finset (Fin 4) := s2.erase i2
  have hs3_card : s3.card = 1 := by
    rw [Finset.card_erase_of_mem hi2_mem, hs2_card]
  obtain ⟨i3, hi3_mem⟩ := Finset.card_pos.mp (by omega : 0 < s3.card)
  have hi1_0 : i1 ≠ i0 := (Finset.mem_erase.mp hi1_mem).1
  have hi1_s0 : i1 ∈ s0 := (Finset.mem_erase.mp hi1_mem).2
  have hi2_1 : i2 ≠ i1 := (Finset.mem_erase.mp hi2_mem).1
  have hi2_s1 : i2 ∈ s1 := (Finset.mem_erase.mp hi2_mem).2
  have hi2_0 : i2 ≠ i0 := (Finset.mem_erase.mp hi2_s1).1
  have hi2_s0 : i2 ∈ s0 := (Finset.mem_erase.mp hi2_s1).2
  have hi3_2 : i3 ≠ i2 := (Finset.mem_erase.mp hi3_mem).1
  have hi3_s2 : i3 ∈ s2 := (Finset.mem_erase.mp hi3_mem).2
  have hi3_1 : i3 ≠ i1 := (Finset.mem_erase.mp hi3_s2).1
  have hi3_s1 : i3 ∈ s1 := (Finset.mem_erase.mp hi3_s2).2
  have hi3_0 : i3 ≠ i0 := (Finset.mem_erase.mp hi3_s1).1
  have hf01 : f i0 < f i1 :=
    lt_of_le_of_ne (hi0_min i1 hi1_s0) (hdistinct i0 i1 hi1_0.symm)
  have hf12 : f i1 < f i2 :=
    lt_of_le_of_ne (hi1_min i2 hi2_s1) (hdistinct i1 i2 hi2_1.symm)
  have hf23 : f i2 < f i3 :=
    lt_of_le_of_ne (hi2_min i3 hi3_s2) (hdistinct i2 i3 hi3_2.symm)
  let g : Fin 4 → Fin 4 := fun k =>
    match k.1 with
    | 0 => i0
    | 1 => i1
    | 2 => i2
    | _ => i3
  have hg_inj : Function.Injective g := by
    intro a b hab
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => exact False.elim (hi1_0.symm hab)
    | ⟨0, _⟩, ⟨2, _⟩ => exact False.elim (hi2_0.symm hab)
    | ⟨0, _⟩, ⟨3, _⟩ => exact False.elim (hi3_0.symm hab)
    | ⟨1, _⟩, ⟨0, _⟩ => exact False.elim (hi1_0 hab)
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨1, _⟩, ⟨2, _⟩ => exact False.elim (hi2_1.symm hab)
    | ⟨1, _⟩, ⟨3, _⟩ => exact False.elim (hi3_1.symm hab)
    | ⟨2, _⟩, ⟨0, _⟩ => exact False.elim (hi2_0 hab)
    | ⟨2, _⟩, ⟨1, _⟩ => exact False.elim (hi2_1 hab)
    | ⟨2, _⟩, ⟨2, _⟩ => rfl
    | ⟨2, _⟩, ⟨3, _⟩ => exact False.elim (hi3_2.symm hab)
    | ⟨3, _⟩, ⟨0, _⟩ => exact False.elim (hi3_0 hab)
    | ⟨3, _⟩, ⟨1, _⟩ => exact False.elim (hi3_1 hab)
    | ⟨3, _⟩, ⟨2, _⟩ => exact False.elim (hi3_2 hab)
    | ⟨3, _⟩, ⟨3, _⟩ => rfl
    | ⟨n + 4, ha⟩, _ => omega
    | _, ⟨n + 4, hb⟩ => omega
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  exact ⟨σ, hf01, hf12, hf23⟩

lemma perm_fin4_univ_card_le : (Finset.univ : Finset (Equiv.Perm (Fin 4))).card ≤ 256 := by
  let target : Finset ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) := Finset.univ
  have hcard : target.card = 256 := by
    calc target.card
        = Fintype.card ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) := Finset.card_univ
      _ = (Fintype.card (Fin 4) * Fintype.card (Fin 4)) *
            (Fintype.card (Fin 4) * Fintype.card (Fin 4)) := by
          rw [Fintype.card_prod, Fintype.card_prod]
      _ = 256 := by rw [Fintype.card_fin]
  rw [← hcard]
  refine card_le_of_inj (fun σ => ((σ 0, σ 1), (σ 2, σ 3))) (fun _ _ => Finset.mem_univ _) ?_
  intro σ1 _ σ2 _ heq
  have h0 : σ1 0 = σ2 0 := congr_arg (fun x => x.1.1) heq
  have h1 : σ1 1 = σ2 1 := congr_arg (fun x => x.1.2) heq
  have h2 : σ1 2 = σ2 2 := congr_arg (fun x => x.2.1) heq
  have h3 : σ1 3 = σ2 3 := congr_arg (fun x => x.2.2) heq
  apply Equiv.ext
  intro k
  match k with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3
  | ⟨n + 4, hk⟩ => omega

lemma bad_gap_card_lt {α : Type*} (S : Finset ℝ²) (hn1 : 1 ≤ S.card)
    (f : ℝ² → ℝ) (ε : ℝ) (hε : 0 < ε) (A : Finset α) (qa qb : α → ℝ²)
    (hqa : ∀ L ∈ A, qa L ∈ S) (hqb : ∀ L ∈ A, qb L ∈ S)
    (hlt : ∀ L ∈ A, f (qa L) < f (qb L))
    (hinj : ∀ L1 ∈ A, ∀ L2 ∈ A, qa L1 = qa L2 → qb L1 = qb L2 → L1 = L2) :
    ((A.filter (fun L =>
      ((S.filter (fun u => f (qa L) < f u ∧ f u ≤ f (qb L))).card : ℝ) <
        ε * (S.card : ℝ))).card : ℝ) < ε * (S.card : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < (S.card : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
  let gap : ℝ² → ℝ² → Finset ℝ² := fun a b => S.filter (fun u => f a < f u ∧ f u ≤ f b)
  let R : ℝ² → Finset ℝ² := fun p0 =>
    S.filter (fun p1 => f p0 < f p1 ∧ ((gap p0 p1).card : ℝ) < ε * (S.card : ℝ))
  have hR_lt : ∀ p0 ∈ S, ((R p0).card : ℝ) < ε * (S.card : ℝ) := by
    intro p0 _
    by_cases hne : (R p0).Nonempty
    · obtain ⟨p_star, hp_star_mem, hp_star_max⟩ := Finset.exists_max_image (R p0) f hne
      have hsub : R p0 ⊆ gap p0 p_star := by
        intro p1 hp1
        have hp1' := Finset.mem_filter.mp hp1
        exact Finset.mem_filter.mpr ⟨hp1'.1, hp1'.2.1, hp_star_max p1 hp1⟩
      have hle_real : ((R p0).card : ℝ) ≤ ((gap p0 p_star).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      have hlt_star : ((gap p0 p_star).card : ℝ) < ε * (S.card : ℝ) :=
        (Finset.mem_filter.mp hp_star_mem).2.2
      linarith
    · have hemp : R p0 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      exact mul_pos hε hn_pos
  let bad : Finset α := A.filter (fun L => ((gap (qa L) (qb L)).card : ℝ) < ε * (S.card : ℝ))
  let U : Finset (ℝ² × ℝ²) := S.biUnion (fun p0 => ({p0} : Finset ℝ²) ×ˢ R p0)
  have hbad_U : bad.card ≤ U.card := by
    refine card_le_of_inj (fun L => (qa L, qb L)) ?_ ?_
    · intro L hL
      have hL' := Finset.mem_filter.mp hL
      have hqb_R : qb L ∈ R (qa L) :=
        Finset.mem_filter.mpr ⟨hqb L hL'.1, hlt L hL'.1, hL'.2⟩
      exact Finset.mem_biUnion.mpr ⟨qa L, hqa L hL'.1,
        Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, hqb_R⟩⟩
    · intro L1 hL1 L2 hL2 heq
      exact hinj L1 (Finset.mem_filter.mp hL1).1 L2 (Finset.mem_filter.mp hL2).1
        (congr_arg Prod.fst heq) (congr_arg Prod.snd heq)
  have hU_le : U.card ≤ ∑ p0 ∈ S, (R p0).card := by
    calc U.card
        ≤ ∑ p0 ∈ S, (({p0} : Finset ℝ²) ×ˢ R p0).card := Finset.card_biUnion_le
      _ = ∑ p0 ∈ S, (R p0).card := by
          refine Finset.sum_congr rfl fun p0 _ => ?_
          rw [Finset.card_product, Finset.card_singleton, one_mul]
  have hbad_le : (bad.card : ℝ) ≤ ∑ p0 ∈ S, ((R p0).card : ℝ) := by
    have h1 : (bad.card : ℝ) ≤ ((∑ p0 ∈ S, (R p0).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr (le_trans hbad_U hU_le)
    rwa [Nat.cast_sum] at h1
  have hS_ne : S.Nonempty := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hsum_lt : (∑ p0 ∈ S, ((R p0).card : ℝ)) < ∑ _ ∈ S, (ε * (S.card : ℝ)) :=
    Finset.sum_lt_sum_of_nonempty hS_ne hR_lt
  have hsum_const : (∑ _ ∈ S, (ε * (S.card : ℝ))) = ε * (S.card : ℝ) ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

lemma ordered_cut_1d {α : Type*} (S : Finset ℝ²) (hn1 : 1 ≤ S.card)
    (A : Finset α) (α_dens : ℝ) (hα : 0 < α_dens)
    (hA_card : α_dens * (S.card : ℝ) ^ 2 ≤ (A.card : ℝ))
    (f : ℝ² → ℝ) (q0 q1 q2 q3 : α → ℝ²)
    (hq0 : ∀ L ∈ A, q0 L ∈ S) (hq1 : ∀ L ∈ A, q1 L ∈ S)
    (hq2 : ∀ L ∈ A, q2 L ∈ S) (hq3 : ∀ L ∈ A, q3 L ∈ S)
    (hlt01 : ∀ L ∈ A, f (q0 L) < f (q1 L))
    (hlt12 : ∀ L ∈ A, f (q1 L) < f (q2 L))
    (hlt23 : ∀ L ∈ A, f (q2 L) < f (q3 L))
    (hinj01 : ∀ L1 ∈ A, ∀ L2 ∈ A, q0 L1 = q0 L2 → q1 L1 = q1 L2 → L1 = L2)
    (hinj12 : ∀ L1 ∈ A, ∀ L2 ∈ A, q1 L1 = q1 L2 → q2 L1 = q2 L2 → L1 = L2)
    (hinj23 : ∀ L1 ∈ A, ∀ L2 ∈ A, q2 L1 = q2 L2 → q3 L1 = q3 L2 → L1 = L2) :
    ∃ c1 c2 c3 : ℝ, ∃ A_out : Finset α,
      A_out ⊆ A ∧
      (α_dens ^ 4 / 432) * (S.card : ℝ) ^ 2 ≤ (A_out.card : ℝ) ∧
      c1 < c2 ∧ c2 < c3 ∧
      ∀ L ∈ A_out,
        f (q0 L) < c1 ∧ c1 ≤ f (q1 L) ∧
        f (q1 L) < c2 ∧ c2 ≤ f (q2 L) ∧
        f (q2 L) < c3 ∧ c3 ≤ f (q3 L) := by
  let ε : ℝ := α_dens / 6
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hn_pos : (0 : ℝ) < (S.card : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
  let gap : ℝ² → ℝ² → Finset ℝ² := fun a b => S.filter (fun u => f a < f u ∧ f u ≤ f b)
  let U1 : α → Finset ℝ² := fun L => gap (q0 L) (q1 L)
  let U2 : α → Finset ℝ² := fun L => gap (q1 L) (q2 L)
  let U3 : α → Finset ℝ² := fun L => gap (q2 L) (q3 L)
  let bad1 : Finset α := A.filter (fun L => ((U1 L).card : ℝ) < ε * (S.card : ℝ))
  let bad2 : Finset α := A.filter (fun L => ((U2 L).card : ℝ) < ε * (S.card : ℝ))
  let bad3 : Finset α := A.filter (fun L => ((U3 L).card : ℝ) < ε * (S.card : ℝ))
  have hbad1 : (bad1.card : ℝ) < ε * (S.card : ℝ) ^ 2 :=
    bad_gap_card_lt S hn1 f ε hε A q0 q1 hq0 hq1 hlt01 hinj01
  have hbad2 : (bad2.card : ℝ) < ε * (S.card : ℝ) ^ 2 :=
    bad_gap_card_lt S hn1 f ε hε A q1 q2 hq1 hq2 hlt12 hinj12
  have hbad3 : (bad3.card : ℝ) < ε * (S.card : ℝ) ^ 2 :=
    bad_gap_card_lt S hn1 f ε hε A q2 q3 hq2 hq3 hlt23 hinj23
  let A_good : Finset α := A.filter (fun L =>
    ε * (S.card : ℝ) ≤ ((U1 L).card : ℝ) ∧
    ε * (S.card : ℝ) ≤ ((U2 L).card : ℝ) ∧
    ε * (S.card : ℝ) ≤ ((U3 L).card : ℝ))
  have hA_cov : A ⊆ ((A_good ∪ bad1) ∪ bad2) ∪ bad3 := by
    intro L hL
    simp only [A_good, bad1, bad2, bad3, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : ((U1 L).card : ℝ) < ε * (S.card : ℝ)
    · exact Or.inl (Or.inl (Or.inr ⟨hL, h1⟩))
    · by_cases h2 : ((U2 L).card : ℝ) < ε * (S.card : ℝ)
      · exact Or.inl (Or.inr ⟨hL, h2⟩)
      · by_cases h3 : ((U3 L).card : ℝ) < ε * (S.card : ℝ)
        · exact Or.inr ⟨hL, h3⟩
        · exact Or.inl (Or.inl (Or.inl ⟨hL, le_of_not_gt h1, le_of_not_gt h2, le_of_not_gt h3⟩))
  have hcard_cov_nat : A.card ≤ A_good.card + bad1.card + bad2.card + bad3.card := by
    have h0 := Finset.card_le_card hA_cov
    have h1 := Finset.card_union_le ((A_good ∪ bad1) ∪ bad2) bad3
    have h2 := Finset.card_union_le (A_good ∪ bad1) bad2
    have h3 := Finset.card_union_le A_good bad1
    omega
  have hcard_cov_real :
      (A.card : ℝ) ≤ (A_good.card : ℝ) + (bad1.card : ℝ) + (bad2.card : ℝ) + (bad3.card : ℝ) := by
    have h := Nat.cast_le (α := ℝ).mpr hcard_cov_nat
    push_cast at h
    linarith
  have hAgood_card : (α_dens / 2) * (S.card : ℝ) ^ 2 ≤ (A_good.card : ℝ) := by
    have h3ε : 3 * (ε * (S.card : ℝ) ^ 2) = (α_dens / 2) * (S.card : ℝ) ^ 2 := by
      dsimp only [ε]; ring
    have hsum_α : (α_dens / 2) * (S.card : ℝ) ^ 2 + (α_dens / 2) * (S.card : ℝ) ^ 2 =
        α_dens * (S.card : ℝ) ^ 2 := by ring
    linarith
  let T : Finset ((ℝ² × ℝ²) × ℝ²) := (S ×ˢ S) ×ˢ S
  obtain ⟨s0, hs0⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hT_ne : T.Nonempty :=
    ⟨((s0, s0), s0), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hs0, hs0⟩, hs0⟩⟩
  have hT_card : (T.card : ℝ) = (S.card : ℝ) ^ 3 := by
    have hnat : T.card = (S.card * S.card) * S.card := by
      simp only [T, Finset.card_product]
    have hreal := congr_arg (fun m : ℕ => (m : ℝ)) hnat
    push_cast at hreal
    linarith [show ((S.card : ℝ) * (S.card : ℝ)) * (S.card : ℝ) = (S.card : ℝ) ^ 3 by ring]
  let P : α → ((ℝ² × ℝ²) × ℝ²) → Prop := fun L t =>
    t.1.1 ∈ U1 L ∧ t.1.2 ∈ U2 L ∧ t.2 ∈ U3 L
  have hswap_nat :
      (∑ t ∈ T, (A_good.filter (fun L => P L t)).card) =
        ∑ L ∈ A_good, (T.filter (fun t => P L t)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have hswap_real :
      (∑ t ∈ T, ((A_good.filter (fun L => P L t)).card : ℝ)) =
        ∑ L ∈ A_good, ((T.filter (fun t => P L t)).card : ℝ) := by
    have h := congr_arg (fun m : ℕ => (m : ℝ)) hswap_nat
    simpa only [Nat.cast_sum] using h
  have hL_bound : ∀ L ∈ A_good,
      (ε * (S.card : ℝ)) ^ 3 ≤ ((T.filter (fun t => P L t)).card : ℝ) := by
    intro L hL
    have hL' := (Finset.mem_filter.mp hL).2
    have hfilt_eq : T.filter (fun t => P L t) = (U1 L ×ˢ U2 L) ×ˢ U3 L := by
      ext ⟨⟨u1, u2⟩, u3⟩
      simp only [T, P, U1, U2, U3, gap, Finset.mem_filter, Finset.mem_product]
      tauto
    have hcard_prod : ((T.filter (fun t => P L t)).card : ℝ) =
        (((U1 L).card : ℝ) * ((U2 L).card : ℝ)) * ((U3 L).card : ℝ) := by
      rw [hfilt_eq, Finset.card_product, Finset.card_product]
      push_cast
      rfl
    have hεn_nn : 0 ≤ ε * (S.card : ℝ) := le_of_lt (mul_pos hε hn_pos)
    have h12 : (ε * (S.card : ℝ)) * (ε * (S.card : ℝ)) ≤
        ((U1 L).card : ℝ) * ((U2 L).card : ℝ) :=
      mul_le_mul hL'.1 hL'.2.1 hεn_nn (Nat.cast_nonneg _)
    have h123 : ((ε * (S.card : ℝ)) * (ε * (S.card : ℝ))) * (ε * (S.card : ℝ)) ≤
        (((U1 L).card : ℝ) * ((U2 L).card : ℝ)) * ((U3 L).card : ℝ) :=
      mul_le_mul h12 hL'.2.2 hεn_nn (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    rw [hcard_prod]
    linarith [show (ε * (S.card : ℝ)) ^ 3 =
      ((ε * (S.card : ℝ)) * (ε * (S.card : ℝ))) * (ε * (S.card : ℝ)) by ring]
  have hsum_lower :
      (A_good.card : ℝ) * (ε * (S.card : ℝ)) ^ 3 ≤
        ∑ t ∈ T, ((A_good.filter (fun L => P L t)).card : ℝ) := by
    rw [hswap_real]
    calc (A_good.card : ℝ) * (ε * (S.card : ℝ)) ^ 3
        = ∑ _ ∈ A_good, (ε * (S.card : ℝ)) ^ 3 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ L ∈ A_good, ((T.filter (fun t => P L t)).card : ℝ) :=
          Finset.sum_le_sum hL_bound
  have hex_t : ∃ t ∈ T,
      (A_good.card : ℝ) * ε ^ 3 ≤ ((A_good.filter (fun L => P L t)).card : ℝ) := by
    by_contra hno
    have hall : ∀ t ∈ T,
        ((A_good.filter (fun L => P L t)).card : ℝ) < (A_good.card : ℝ) * ε ^ 3 := by
      intro t ht
      by_contra hge
      exact hno ⟨t, ht, le_of_not_gt hge⟩
    have hlt_sum := Finset.sum_lt_sum_of_nonempty hT_ne hall
    have hrhs : (∑ _ ∈ T, ((A_good.card : ℝ) * ε ^ 3)) =
        (A_good.card : ℝ) * (ε * (S.card : ℝ)) ^ 3 := by
      rw [Finset.sum_const, nsmul_eq_mul, hT_card]
      ring
    linarith
  obtain ⟨⟨⟨u1, u2⟩, u3⟩, _, ht_card⟩ := hex_t
  let A_out : Finset α := A_good.filter (fun L => P L ((u1, u2), u3))
  have hAout_sub : A_out ⊆ A :=
    (Finset.filter_subset _ A_good).trans (Finset.filter_subset _ A)
  have hAout_card : (α_dens ^ 4 / 432) * (S.card : ℝ) ^ 2 ≤ (A_out.card : ℝ) := by
    have hε3_nn : 0 ≤ ε ^ 3 := le_of_lt (pow_pos hε 3)
    have hmul := mul_le_mul_of_nonneg_right hAgood_card hε3_nn
    have hid : ((α_dens / 2) * (S.card : ℝ) ^ 2) * ε ^ 3 =
        (α_dens ^ 4 / 432) * (S.card : ℝ) ^ 2 := by
      dsimp only [ε]; ring
    exact le_trans (hid ▸ hmul) ht_card
  have hAout_pos : (0 : ℝ) < (A_out.card : ℝ) := by
    have hpos_lhs : 0 < (α_dens ^ 4 / 432) * (S.card : ℝ) ^ 2 :=
      mul_pos (div_pos (pow_pos hα 4) (by norm_num)) (pow_pos hn_pos 2)
    exact lt_of_lt_of_le hpos_lhs hAout_card
  obtain ⟨L0, hL0⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hAout_pos)
  have hP0 := (Finset.mem_filter.mp hL0).2
  have hu1_0 := (Finset.mem_filter.mp hP0.1).2
  have hu2_0 := (Finset.mem_filter.mp hP0.2.1).2
  have hu3_0 := (Finset.mem_filter.mp hP0.2.2).2
  refine ⟨f u1, f u2, f u3, A_out, hAout_sub, hAout_card,
    lt_of_le_of_lt hu1_0.2 hu2_0.1, lt_of_le_of_lt hu2_0.2 hu3_0.1, ?_⟩
  intro L hL
  have hPL := (Finset.mem_filter.mp hL).2
  have hu1_L := (Finset.mem_filter.mp hPL.1).2
  have hu2_L := (Finset.mem_filter.mp hPL.2.1).2
  have hu3_L := (Finset.mem_filter.mp hPL.2.2).2
  exact ⟨hu1_L.1, hu1_L.2, hu2_L.1, hu2_L.2, hu3_L.1, hu3_L.2⟩

lemma oblique_subset_of_dense_lines (S : Finset ℝ²) (hS1 : 1 ≤ S.card)
    (A' : Finset (AffineSubspace ℝ ℝ²)) (ρ0 : ℝ) (h4_lt_ρ0n : 4 < ρ0 * (S.card : ℝ))
    (hρ0_A' : ρ0 * (S.card : ℝ) ^ 2 ≤ (A'.card : ℝ))
    (hnot_top : ∀ L ∈ A', ∃ r0 : ℝ², r0 ∉ L)
    (v0 v1 : AffineSubspace ℝ ℝ² → ℝ²)
    (hv0_S : ∀ L ∈ A', v0 L ∈ S)
    (hv0_L : ∀ L ∈ A', v0 L ∈ L)
    (hv1_L : ∀ L ∈ A', v1 L ∈ L)
    (hv01_ne : ∀ L ∈ A', v0 L ≠ v1 L) :
    ∃ A_ob : Finset (AffineSubspace ℝ ℝ²),
      A_ob ⊆ A' ∧
      (ρ0 / 2) * (S.card : ℝ) ^ 2 ≤ (A_ob.card : ℝ) ∧
      ∀ L ∈ A_ob, (v0 L).ofLp 0 ≠ (v1 L).ofLp 0 ∧ (v0 L).ofLp 1 ≠ (v1 L).ofLp 1 := by
  have hn_pos : (0 : ℝ) < (S.card : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hS1)
  let A_vert : Finset (AffineSubspace ℝ ℝ²) :=
    A'.filter (fun L => (v0 L).ofLp 0 = (v1 L).ofLp 0)
  let A_horiz : Finset (AffineSubspace ℝ ℝ²) :=
    A'.filter (fun L => (v0 L).ofLp 1 = (v1 L).ofLp 1)
  let A_ob : Finset (AffineSubspace ℝ ℝ²) :=
    A'.filter (fun L => (v0 L).ofLp 0 ≠ (v1 L).ofLp 0 ∧ (v0 L).ofLp 1 ≠ (v1 L).ofLp 1)
  have hAvert_card : A_vert.card ≤ S.card := by
    refine card_le_of_inj v0
      (fun L hL => hv0_S L (Finset.mem_filter.mp hL).1) ?_
    intro L1 hL1 L2 hL2 hp_eq
    have h1 := Finset.mem_filter.mp hL1
    have h2 := Finset.mem_filter.mp hL2
    have hpq1 : v0 L1 ≠ v1 L1 := hv01_ne L1 h1.1
    have hpq2 : v0 L1 ≠ v1 L2 := by
      rw [hp_eq]
      exact hv01_ne L2 h2.1
    have hy1_ne : (v1 L1).ofLp 1 - (v0 L1).ofLp 1 ≠ 0 := by
      intro hsub
      apply hpq1
      apply r2_ext h1.2
      linarith
    let t : ℝ := ((v1 L2).ofLp 1 - (v0 L1).ofLp 1) / ((v1 L1).ofLp 1 - (v0 L1).ofLp 1)
    have ht : t * ((v1 L1).ofLp 1 - (v0 L1).ofLp 1) = (v1 L2).ofLp 1 - (v0 L1).ofLp 1 :=
      div_mul_cancel₀ _ hy1_ne
    have hq2_eq : v1 L2 = (1 - t) • v0 L1 + t • v1 L1 := by
      apply r2_ext
      · change (v1 L2).ofLp 0 = (1 - t) * (v0 L1).ofLp 0 + t * (v1 L1).ofLp 0
        have hx1 : (v0 L1).ofLp 0 = (v1 L1).ofLp 0 := h1.2
        have hx2 : (v0 L1).ofLp 0 = (v1 L2).ofLp 0 := by
          rw [hp_eq]
          exact h2.2
        rw [← hx1, ← hx2]
        ring
      · change (v1 L2).ofLp 1 = (1 - t) * (v0 L1).ofLp 1 + t * (v1 L1).ofLp 1
        have hcalc : (1 - t) * (v0 L1).ofLp 1 + t * (v1 L1).ofLp 1 =
            (v0 L1).ofLp 1 + t * ((v1 L1).ofLp 1 - (v0 L1).ofLp 1) := by ring
        rw [hcalc, ht]
        ring
    have hq2_L1 : v1 L2 ∈ L1 := by
      rw [hq2_eq]
      exact affine_comb_mem (hv0_L L1 h1.1) (hv1_L L1 h1.1) t
    have hp_L2 : v0 L1 ∈ L2 := by
      rw [hp_eq]
      exact hv0_L L2 h2.1
    obtain ⟨r1, hr1⟩ := hnot_top L1 h1.1
    obtain ⟨r2, hr2⟩ := hnot_top L2 h2.1
    exact line_eq_of_two_mem hr1 hr2 hpq2 (hv0_L L1 h1.1) hq2_L1 hp_L2 (hv1_L L2 h2.1)
  have hAhoriz_card : A_horiz.card ≤ S.card := by
    refine card_le_of_inj v0
      (fun L hL => hv0_S L (Finset.mem_filter.mp hL).1) ?_
    intro L1 hL1 L2 hL2 hp_eq
    have h1 := Finset.mem_filter.mp hL1
    have h2 := Finset.mem_filter.mp hL2
    have hpq1 : v0 L1 ≠ v1 L1 := hv01_ne L1 h1.1
    have hpq2 : v0 L1 ≠ v1 L2 := by
      rw [hp_eq]
      exact hv01_ne L2 h2.1
    have hx1_ne : (v1 L1).ofLp 0 - (v0 L1).ofLp 0 ≠ 0 := by
      intro hsub
      apply hpq1
      apply r2_ext _ h1.2
      linarith
    let t : ℝ := ((v1 L2).ofLp 0 - (v0 L1).ofLp 0) / ((v1 L1).ofLp 0 - (v0 L1).ofLp 0)
    have ht : t * ((v1 L1).ofLp 0 - (v0 L1).ofLp 0) = (v1 L2).ofLp 0 - (v0 L1).ofLp 0 :=
      div_mul_cancel₀ _ hx1_ne
    have hq2_eq : v1 L2 = (1 - t) • v0 L1 + t • v1 L1 := by
      apply r2_ext
      · change (v1 L2).ofLp 0 = (1 - t) * (v0 L1).ofLp 0 + t * (v1 L1).ofLp 0
        have hcalc : (1 - t) * (v0 L1).ofLp 0 + t * (v1 L1).ofLp 0 =
            (v0 L1).ofLp 0 + t * ((v1 L1).ofLp 0 - (v0 L1).ofLp 0) := by ring
        rw [hcalc, ht]
        ring
      · change (v1 L2).ofLp 1 = (1 - t) * (v0 L1).ofLp 1 + t * (v1 L1).ofLp 1
        have hy1 : (v0 L1).ofLp 1 = (v1 L1).ofLp 1 := h1.2
        have hy2 : (v0 L1).ofLp 1 = (v1 L2).ofLp 1 := by
          rw [hp_eq]
          exact h2.2
        rw [← hy1, ← hy2]
        ring
    have hq2_L1 : v1 L2 ∈ L1 := by
      rw [hq2_eq]
      exact affine_comb_mem (hv0_L L1 h1.1) (hv1_L L1 h1.1) t
    have hp_L2 : v0 L1 ∈ L2 := by
      rw [hp_eq]
      exact hv0_L L2 h2.1
    obtain ⟨r1, hr1⟩ := hnot_top L1 h1.1
    obtain ⟨r2, hr2⟩ := hnot_top L2 h2.1
    exact line_eq_of_two_mem hr1 hr2 hpq2 (hv0_L L1 h1.1) hq2_L1 hp_L2 (hv1_L L2 h2.1)
  have hAob_card : (ρ0 / 2) * (S.card : ℝ) ^ 2 ≤ (A_ob.card : ℝ) := by
    have hcov : A' ⊆ (A_ob ∪ A_vert) ∪ A_horiz := by
      intro L hL
      simp only [A_ob, A_vert, A_horiz, Finset.mem_union, Finset.mem_filter]
      by_cases hx : (v0 L).ofLp 0 = (v1 L).ofLp 0
      · exact Or.inl (Or.inr ⟨hL, hx⟩)
      · by_cases hy : (v0 L).ofLp 1 = (v1 L).ofLp 1
        · exact Or.inr ⟨hL, hy⟩
        · exact Or.inl (Or.inl ⟨hL, hx, hy⟩)
    have hnat : A'.card ≤ A_ob.card + S.card + S.card := by
      have h0 := Finset.card_le_card hcov
      have h1 := Finset.card_union_le (A_ob ∪ A_vert) A_horiz
      have h2 := Finset.card_union_le A_ob A_vert
      omega
    have hreal : (A'.card : ℝ) ≤ (A_ob.card : ℝ) + 2 * (S.card : ℝ) := by
      have h := Nat.cast_le (α := ℝ).mpr hnat
      push_cast at h
      linarith
    have h2n : 2 * (S.card : ℝ) ≤ (ρ0 / 2) * (S.card : ℝ) ^ 2 := by
      have hmul := mul_lt_mul_of_pos_right h4_lt_ρ0n hn_pos
      linarith [show ρ0 * (S.card : ℝ) * (S.card : ℝ) = ρ0 * (S.card : ℝ) ^ 2 by ring]
    linarith [show (ρ0 / 2) * (S.card : ℝ) ^ 2 + (ρ0 / 2) * (S.card : ℝ) ^ 2 =
      ρ0 * (S.card : ℝ) ^ 2 by ring]
  exact ⟨A_ob, Finset.filter_subset _ A', hAob_card, fun L hL => (Finset.mem_filter.mp hL).2⟩

lemma pigeonhole_perm_x (S : Finset ℝ²) (A_s : Finset (AffineSubspace ℝ ℝ²))
    (α_sign : ℝ) (hα_sign : 0 < α_sign)
    (hAs_card : α_sign * (S.card : ℝ) ^ 2 ≤ (A_s.card : ℝ))
    (v : Fin 4 → AffineSubspace ℝ ℝ² → ℝ²)
    (hdist_x : ∀ L ∈ A_s, ∀ i j : Fin 4, i ≠ j → (v i L).ofLp 0 ≠ (v j L).ofLp 0) :
    ∃ σ : Equiv.Perm (Fin 4), ∃ A_p : Finset (AffineSubspace ℝ ℝ²),
      A_p ⊆ A_s ∧
      (α_sign / 256) * (S.card : ℝ) ^ 2 ≤ (A_p.card : ℝ) ∧
      ∀ L ∈ A_p,
        (v (σ 0) L).ofLp 0 < (v (σ 1) L).ofLp 0 ∧
        (v (σ 1) L).ofLp 0 < (v (σ 2) L).ofLp 0 ∧
        (v (σ 2) L).ofLp 0 < (v (σ 3) L).ofLp 0 := by
  let fib : Equiv.Perm (Fin 4) → Finset (AffineSubspace ℝ ℝ²) := fun σ =>
    A_s.filter (fun L =>
      (v (σ 0) L).ofLp 0 < (v (σ 1) L).ofLp 0 ∧
      (v (σ 1) L).ofLp 0 < (v (σ 2) L).ofLp 0 ∧
      (v (σ 2) L).ofLp 0 < (v (σ 3) L).ofLp 0)
  have hcov : A_s ⊆ (Finset.univ : Finset (Equiv.Perm (Fin 4))).biUnion fib := by
    intro L hL
    obtain ⟨σ, hσ⟩ := exists_perm_fin4_lt (fun i => (v i L).ofLp 0) (hdist_x L hL)
    exact Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ σ, Finset.mem_filter.mpr ⟨hL, hσ⟩⟩
  have hsum_nat : A_s.card ≤ ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4))), (fib σ).card :=
    le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
  have hsum_real :
      (A_s.card : ℝ) ≤ ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4))), ((fib σ).card : ℝ) := by
    have h := Nat.cast_le (α := ℝ).mpr hsum_nat
    rwa [Nat.cast_sum] at h
  have huniv_ne : (Finset.univ : Finset (Equiv.Perm (Fin 4))).Nonempty :=
    ⟨1, Finset.mem_univ 1⟩
  have hex_σ : ∃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4))),
      (α_sign / 256) * (S.card : ℝ) ^ 2 ≤ ((fib σ).card : ℝ) := by
    by_contra hno
    have hall : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4))),
        ((fib σ).card : ℝ) < (α_sign / 256) * (S.card : ℝ) ^ 2 := by
      intro σ hσ
      by_contra hge
      exact hno ⟨σ, hσ, le_of_not_gt hge⟩
    have hlt_sum := Finset.sum_lt_sum_of_nonempty huniv_ne hall
    have hperm_le : ((Finset.univ : Finset (Equiv.Perm (Fin 4))).card : ℝ) ≤ 256 := by
      have h := Nat.cast_le (α := ℝ).mpr perm_fin4_univ_card_le
      push_cast at h
      exact h
    have hnn : 0 ≤ (α_sign / 256) * (S.card : ℝ) ^ 2 :=
      mul_nonneg (div_nonneg (le_of_lt hα_sign) (by norm_num)) (pow_nonneg (Nat.cast_nonneg _) 2)
    have hconst_le :
        (∑ _ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4))), ((α_sign / 256) * (S.card : ℝ) ^ 2)) ≤
          α_sign * (S.card : ℝ) ^ 2 := by
      calc (∑ _ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4))), ((α_sign / 256) * (S.card : ℝ) ^ 2))
          = ((Finset.univ : Finset (Equiv.Perm (Fin 4))).card : ℝ) *
              ((α_sign / 256) * (S.card : ℝ) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 256 * ((α_sign / 256) * (S.card : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hperm_le hnn
        _ = α_sign * (S.card : ℝ) ^ 2 := by ring
    exact lt_irrefl _ (lt_of_le_of_lt (le_trans hAs_card hsum_real) (lt_of_lt_of_le hlt_sum hconst_le))
  obtain ⟨σ, _, hσ_card⟩ := hex_σ
  exact ⟨σ, fib σ, Finset.filter_subset _ A_s, hσ_card, fun L hL => (Finset.mem_filter.mp hL).2⟩

lemma two_cuts_of_pos_delta (S : Finset ℝ²) (hS1 : 1 ≤ S.card)
    (A' A_pos : Finset (AffineSubspace ℝ ℝ²)) (hApos_A' : A_pos ⊆ A')
    (α_sign α_y : ℝ) (hα_sign : 0 < α_sign)
    (hα_y_eq : α_y = ((α_sign / 256) ^ 4 / 432) ^ 4 / 432)
    (hpos_card : α_sign * (S.card : ℝ) ^ 2 ≤ (A_pos.card : ℝ))
    (hnot_top : ∀ L ∈ A', ∃ r0 : ℝ², r0 ∉ L)
    (v : Fin 4 → AffineSubspace ℝ ℝ² → ℝ²)
    (hv_S : ∀ r : Fin 4, ∀ L ∈ A', v r L ∈ S)
    (hv_L : ∀ r : Fin 4, ∀ L ∈ A', v r L ∈ L)
    (hv_ne : ∀ i j : Fin 4, i ≠ j → ∀ L ∈ A', v i L ≠ v j L)
    (hv_pair_inj : ∀ i j : Fin 4, i ≠ j →
      ∀ L1 ∈ A', ∀ L2 ∈ A', v i L1 = v i L2 → v j L1 = v j L2 → L1 = L2)
    (hob : ∀ L ∈ A_pos, (v 0 L).ofLp 0 ≠ (v 1 L).ofLp 0 ∧ (v 0 L).ofLp 1 ≠ (v 1 L).ofLp 1)
    (hδ_pos : ∀ L ∈ A_pos,
      0 < ((v 1 L).ofLp 0 - (v 0 L).ofLp 0) * ((v 1 L).ofLp 1 - (v 0 L).ofLp 1)) :
    ∃ σ : Equiv.Perm (Fin 4), ∃ cx1 cx2 cx3 cy1 cy2 cy3 : ℝ,
    ∃ A4 : Finset (AffineSubspace ℝ ℝ²),
      A4 ⊆ A_pos ∧ α_y * (S.card : ℝ) ^ 2 ≤ (A4.card : ℝ) ∧
      cx1 < cx2 ∧ cx2 < cx3 ∧ cy1 < cy2 ∧ cy2 < cy3 ∧
      (∀ L ∈ A4,
        (v (σ 0) L).ofLp 0 < cx1 ∧ cx1 ≤ (v (σ 1) L).ofLp 0 ∧
        (v (σ 1) L).ofLp 0 < cx2 ∧ cx2 ≤ (v (σ 2) L).ofLp 0 ∧
        (v (σ 2) L).ofLp 0 < cx3 ∧ cx3 ≤ (v (σ 3) L).ofLp 0) ∧
      (∀ L ∈ A4,
        (v (σ 0) L).ofLp 1 < cy1 ∧ cy1 ≤ (v (σ 1) L).ofLp 1 ∧
        (v (σ 1) L).ofLp 1 < cy2 ∧ cy2 ≤ (v (σ 2) L).ofLp 1 ∧
        (v (σ 2) L).ofLp 1 < cy3 ∧ cy3 ≤ (v (σ 3) L).ofLp 1) := by
  have hdist_x : ∀ L ∈ A_pos, ∀ i j : Fin 4, i ≠ j → (v i L).ofLp 0 ≠ (v j L).ofLp 0 := by
    intro L hL i j hij
    obtain ⟨r0, hr0⟩ := hnot_top L (hApos_A' hL)
    exact (oblique_line_secant hr0 (hv_L 0 L (hApos_A' hL)) (hv_L 1 L (hApos_A' hL))
      (hob L hL).1 (hob L hL).2 (hv_L i L (hApos_A' hL)) (hv_L j L (hApos_A' hL))
      (hv_ne i j hij L (hApos_A' hL))).1
  obtain ⟨σ, A2, hA2_sub, hA2_card, hA2_x⟩ :=
    pigeonhole_perm_x S A_pos α_sign hα_sign hpos_card v hdist_x
  have hA2_A' : A2 ⊆ A' := hA2_sub.trans hApos_A'
  have hσ_ne01 : σ 0 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
  have hσ_ne12 : σ 1 ≠ σ 2 := fun h => absurd (σ.injective h) (by decide)
  have hσ_ne23 : σ 2 ≠ σ 3 := fun h => absurd (σ.injective h) (by decide)
  have hα_perm : 0 < α_sign / 256 := div_pos hα_sign (by norm_num)
  obtain ⟨cx1, cx2, cx3, A3, hA3_sub, hA3_card, hcx12, hcx23, hA3_x⟩ :=
    ordered_cut_1d S hS1 A2 (α_sign / 256) hα_perm hA2_card (fun p => p.ofLp 0)
      (v (σ 0)) (v (σ 1)) (v (σ 2)) (v (σ 3))
      (fun L hL => hv_S (σ 0) L (hA2_A' hL))
      (fun L hL => hv_S (σ 1) L (hA2_A' hL))
      (fun L hL => hv_S (σ 2) L (hA2_A' hL))
      (fun L hL => hv_S (σ 3) L (hA2_A' hL))
      (fun L hL => (hA2_x L hL).1)
      (fun L hL => (hA2_x L hL).2.1)
      (fun L hL => (hA2_x L hL).2.2)
      (fun L1 h1 L2 h2 => hv_pair_inj (σ 0) (σ 1) hσ_ne01 L1 (hA2_A' h1) L2 (hA2_A' h2))
      (fun L1 h1 L2 h2 => hv_pair_inj (σ 1) (σ 2) hσ_ne12 L1 (hA2_A' h1) L2 (hA2_A' h2))
      (fun L1 h1 L2 h2 => hv_pair_inj (σ 2) (σ 3) hσ_ne23 L1 (hA2_A' h1) L2 (hA2_A' h2))
  have hA3_A' : A3 ⊆ A' := hA3_sub.trans hA2_A'
  have hy_ord_pos : ∀ i j : Fin 4, i ≠ j → ∀ L ∈ A3,
      (v i L).ofLp 0 < (v j L).ofLp 0 → (v i L).ofLp 1 < (v j L).ofLp 1 := by
    intro i j hij L hL hx_ij
    have hLpos : L ∈ A_pos := hA2_sub (hA3_sub hL)
    have hLA' : L ∈ A' := hApos_A' hLpos
    obtain ⟨r0, hr0⟩ := hnot_top L hLA'
    obtain ⟨_, _, c, hc_pos, hprod⟩ :=
      oblique_line_secant hr0 (hv_L 0 L hLA') (hv_L 1 L hLA')
        (hob L hLpos).1 (hob L hLpos).2 (hv_L i L hLA') (hv_L j L hLA') (hv_ne i j hij L hLA')
    have hpos_prod : 0 < ((v j L).ofLp 0 - (v i L).ofLp 0) *
        ((v j L).ofLp 1 - (v i L).ofLp 1) := by
      rw [hprod]
      exact mul_pos hc_pos (hδ_pos L hLpos)
    exact y_lt_of_x_lt_of_prod_pos hx_ij hpos_prod
  have hα_x : 0 < (α_sign / 256) ^ 4 / 432 := div_pos (pow_pos hα_perm 4) (by norm_num)
  obtain ⟨cy1, cy2, cy3, A4, hA4_sub, hA4_card, hcy12, hcy23, hA4_y⟩ :=
    ordered_cut_1d S hS1 A3 ((α_sign / 256) ^ 4 / 432) hα_x hA3_card (fun p => p.ofLp 1)
      (v (σ 0)) (v (σ 1)) (v (σ 2)) (v (σ 3))
      (fun L hL => hv_S (σ 0) L (hA3_A' hL))
      (fun L hL => hv_S (σ 1) L (hA3_A' hL))
      (fun L hL => hv_S (σ 2) L (hA3_A' hL))
      (fun L hL => hv_S (σ 3) L (hA3_A' hL))
      (fun L hL => hy_ord_pos (σ 0) (σ 1) hσ_ne01 L hL (hA2_x L (hA3_sub hL)).1)
      (fun L hL => hy_ord_pos (σ 1) (σ 2) hσ_ne12 L hL (hA2_x L (hA3_sub hL)).2.1)
      (fun L hL => hy_ord_pos (σ 2) (σ 3) hσ_ne23 L hL (hA2_x L (hA3_sub hL)).2.2)
      (fun L1 h1 L2 h2 => hv_pair_inj (σ 0) (σ 1) hσ_ne01 L1 (hA3_A' h1) L2 (hA3_A' h2))
      (fun L1 h1 L2 h2 => hv_pair_inj (σ 1) (σ 2) hσ_ne12 L1 (hA3_A' h1) L2 (hA3_A' h2))
      (fun L1 h1 L2 h2 => hv_pair_inj (σ 2) (σ 3) hσ_ne23 L1 (hA3_A' h1) L2 (hA3_A' h2))
  rw [← hα_y_eq] at hA4_card
  exact ⟨σ, cx1, cx2, cx3, cy1, cy2, cy3, A4,
    hA4_sub.trans (hA3_sub.trans hA2_sub), hA4_card,
    hcx12, hcx23, hcy12, hcy23, fun L hL => hA3_x L (hA4_sub hL), hA4_y⟩

lemma two_cuts_of_neg_delta (S : Finset ℝ²) (hS1 : 1 ≤ S.card)
    (A' A_neg : Finset (AffineSubspace ℝ ℝ²)) (hAneg_A' : A_neg ⊆ A')
    (α_sign α_y : ℝ) (hα_sign : 0 < α_sign)
    (hα_y_eq : α_y = ((α_sign / 256) ^ 4 / 432) ^ 4 / 432)
    (hneg_card : α_sign * (S.card : ℝ) ^ 2 ≤ (A_neg.card : ℝ))
    (hnot_top : ∀ L ∈ A', ∃ r0 : ℝ², r0 ∉ L)
    (v : Fin 4 → AffineSubspace ℝ ℝ² → ℝ²)
    (hv_S : ∀ r : Fin 4, ∀ L ∈ A', v r L ∈ S)
    (hv_L : ∀ r : Fin 4, ∀ L ∈ A', v r L ∈ L)
    (hv_ne : ∀ i j : Fin 4, i ≠ j → ∀ L ∈ A', v i L ≠ v j L)
    (hv_pair_inj : ∀ i j : Fin 4, i ≠ j →
      ∀ L1 ∈ A', ∀ L2 ∈ A', v i L1 = v i L2 → v j L1 = v j L2 → L1 = L2)
    (hob : ∀ L ∈ A_neg, (v 0 L).ofLp 0 ≠ (v 1 L).ofLp 0 ∧ (v 0 L).ofLp 1 ≠ (v 1 L).ofLp 1)
    (hδ_neg : ∀ L ∈ A_neg,
      ((v 1 L).ofLp 0 - (v 0 L).ofLp 0) * ((v 1 L).ofLp 1 - (v 0 L).ofLp 1) < 0) :
    ∃ σ : Equiv.Perm (Fin 4), ∃ cx1 cx2 cx3 cy1 cy2 cy3 : ℝ,
    ∃ A4 : Finset (AffineSubspace ℝ ℝ²),
      A4 ⊆ A_neg ∧ α_y * (S.card : ℝ) ^ 2 ≤ (A4.card : ℝ) ∧
      cx1 < cx2 ∧ cx2 < cx3 ∧ cy1 < cy2 ∧ cy2 < cy3 ∧
      (∀ L ∈ A4,
        (v (σ 0) L).ofLp 0 < cx1 ∧ cx1 ≤ (v (σ 1) L).ofLp 0 ∧
        (v (σ 1) L).ofLp 0 < cx2 ∧ cx2 ≤ (v (σ 2) L).ofLp 0 ∧
        (v (σ 2) L).ofLp 0 < cx3 ∧ cx3 ≤ (v (σ 3) L).ofLp 0) ∧
      (∀ L ∈ A4,
        (v (σ 3) L).ofLp 1 < cy1 ∧ cy1 ≤ (v (σ 2) L).ofLp 1 ∧
        (v (σ 2) L).ofLp 1 < cy2 ∧ cy2 ≤ (v (σ 1) L).ofLp 1 ∧
        (v (σ 1) L).ofLp 1 < cy3 ∧ cy3 ≤ (v (σ 0) L).ofLp 1) := by
  have hdist_x : ∀ L ∈ A_neg, ∀ i j : Fin 4, i ≠ j → (v i L).ofLp 0 ≠ (v j L).ofLp 0 := by
    intro L hL i j hij
    obtain ⟨r0, hr0⟩ := hnot_top L (hAneg_A' hL)
    exact (oblique_line_secant hr0 (hv_L 0 L (hAneg_A' hL)) (hv_L 1 L (hAneg_A' hL))
      (hob L hL).1 (hob L hL).2 (hv_L i L (hAneg_A' hL)) (hv_L j L (hAneg_A' hL))
      (hv_ne i j hij L (hAneg_A' hL))).1
  obtain ⟨σ, A2, hA2_sub, hA2_card, hA2_x⟩ :=
    pigeonhole_perm_x S A_neg α_sign hα_sign hneg_card v hdist_x
  have hA2_A' : A2 ⊆ A' := hA2_sub.trans hAneg_A'
  have hσ_ne01 : σ 0 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
  have hσ_ne12 : σ 1 ≠ σ 2 := fun h => absurd (σ.injective h) (by decide)
  have hσ_ne23 : σ 2 ≠ σ 3 := fun h => absurd (σ.injective h) (by decide)
  have hα_perm : 0 < α_sign / 256 := div_pos hα_sign (by norm_num)
  obtain ⟨cx1, cx2, cx3, A3, hA3_sub, hA3_card, hcx12, hcx23, hA3_x⟩ :=
    ordered_cut_1d S hS1 A2 (α_sign / 256) hα_perm hA2_card (fun p => p.ofLp 0)
      (v (σ 0)) (v (σ 1)) (v (σ 2)) (v (σ 3))
      (fun L hL => hv_S (σ 0) L (hA2_A' hL))
      (fun L hL => hv_S (σ 1) L (hA2_A' hL))
      (fun L hL => hv_S (σ 2) L (hA2_A' hL))
      (fun L hL => hv_S (σ 3) L (hA2_A' hL))
      (fun L hL => (hA2_x L hL).1)
      (fun L hL => (hA2_x L hL).2.1)
      (fun L hL => (hA2_x L hL).2.2)
      (fun L1 h1 L2 h2 => hv_pair_inj (σ 0) (σ 1) hσ_ne01 L1 (hA2_A' h1) L2 (hA2_A' h2))
      (fun L1 h1 L2 h2 => hv_pair_inj (σ 1) (σ 2) hσ_ne12 L1 (hA2_A' h1) L2 (hA2_A' h2))
      (fun L1 h1 L2 h2 => hv_pair_inj (σ 2) (σ 3) hσ_ne23 L1 (hA2_A' h1) L2 (hA2_A' h2))
  have hA3_A' : A3 ⊆ A' := hA3_sub.trans hA2_A'
  have hy_ord_neg : ∀ i j : Fin 4, i ≠ j → ∀ L ∈ A3,
      (v i L).ofLp 0 < (v j L).ofLp 0 → (v j L).ofLp 1 < (v i L).ofLp 1 := by
    intro i j hij L hL hx_ij
    have hLneg : L ∈ A_neg := hA2_sub (hA3_sub hL)
    have hLA' : L ∈ A' := hAneg_A' hLneg
    obtain ⟨r0, hr0⟩ := hnot_top L hLA'
    obtain ⟨_, _, c, hc_pos, hprod⟩ :=
      oblique_line_secant hr0 (hv_L 0 L hLA') (hv_L 1 L hLA')
        (hob L hLneg).1 (hob L hLneg).2 (hv_L i L hLA') (hv_L j L hLA') (hv_ne i j hij L hLA')
    have hneg_prod : ((v j L).ofLp 0 - (v i L).ofLp 0) *
        ((v j L).ofLp 1 - (v i L).ofLp 1) < 0 := by
      rw [hprod]
      exact mul_neg_of_pos_of_neg hc_pos (hδ_neg L hLneg)
    exact y_gt_of_x_lt_of_prod_neg hx_ij hneg_prod
  have hα_x : 0 < (α_sign / 256) ^ 4 / 432 := div_pos (pow_pos hα_perm 4) (by norm_num)
  obtain ⟨cy1, cy2, cy3, A4, hA4_sub, hA4_card, hcy12, hcy23, hA4_y⟩ :=
    ordered_cut_1d S hS1 A3 ((α_sign / 256) ^ 4 / 432) hα_x hA3_card (fun p => p.ofLp 1)
      (v (σ 3)) (v (σ 2)) (v (σ 1)) (v (σ 0))
      (fun L hL => hv_S (σ 3) L (hA3_A' hL))
      (fun L hL => hv_S (σ 2) L (hA3_A' hL))
      (fun L hL => hv_S (σ 1) L (hA3_A' hL))
      (fun L hL => hv_S (σ 0) L (hA3_A' hL))
      (fun L hL => hy_ord_neg (σ 2) (σ 3) hσ_ne23 L hL (hA2_x L (hA3_sub hL)).2.2)
      (fun L hL => hy_ord_neg (σ 1) (σ 2) hσ_ne12 L hL (hA2_x L (hA3_sub hL)).2.1)
      (fun L hL => hy_ord_neg (σ 0) (σ 1) hσ_ne01 L hL (hA2_x L (hA3_sub hL)).1)
      (fun L1 h1 L2 h2 =>
        hv_pair_inj (σ 3) (σ 2) hσ_ne23.symm L1 (hA3_A' h1) L2 (hA3_A' h2))
      (fun L1 h1 L2 h2 =>
        hv_pair_inj (σ 2) (σ 1) hσ_ne12.symm L1 (hA3_A' h1) L2 (hA3_A' h2))
      (fun L1 h1 L2 h2 =>
        hv_pair_inj (σ 1) (σ 0) hσ_ne01.symm L1 (hA3_A' h1) L2 (hA3_A' h2))
  rw [← hα_y_eq] at hA4_card
  exact ⟨σ, cx1, cx2, cx3, cy1, cy2, cy3, A4,
    hA4_sub.trans (hA3_sub.trans hA2_sub), hA4_card,
    hcx12, hcx23, hcy12, hcy23, fun L hL => hA3_x L (hA4_sub hL), hA4_y⟩

lemma erase_filter_eq_of_not_mem {U : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} {p : ℝ²}
    (hpL : p ∉ L) :
    (U.erase p).filter (fun q => q ∈ L) = U.filter (fun q => q ∈ L) := by
  ext q
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hqU⟩, hqL⟩
    exact ⟨hqU, hqL⟩
  · rintro ⟨hqU, hqL⟩
    refine ⟨⟨?_, hqU⟩, hqL⟩
    rintro rfl
    exact hpL hqL

lemma peel_four_roles (c : ℝ) (hc : 0 ≤ c) (n : ℕ) :
    ∀ (m : ℕ) (U0 U1 U2 U3 : Finset ℝ²) (E : Finset (AffineSubspace ℝ ℝ²)),
      U0.card + U1.card + U2.card + U3.card = m →
      (∀ L ∈ E, (U0.filter (fun p => p ∈ L)).card = 1 ∧
        (U1.filter (fun p => p ∈ L)).card = 1 ∧
        (U2.filter (fun p => p ∈ L)).card = 1 ∧
        (U3.filter (fun p => p ∈ L)).card = 1) →
      ∃ U0' U1' U2' U3' : Finset ℝ², ∃ E' : Finset (AffineSubspace ℝ ℝ²),
        U0' ⊆ U0 ∧ U1' ⊆ U1 ∧ U2' ⊆ U2 ∧ U3' ⊆ U3 ∧ E' ⊆ E ∧
        (E.card : ℝ) - (m : ℝ) * (c * (n : ℝ)) ≤ (E'.card : ℝ) ∧
        (∀ L ∈ E', (U0'.filter (fun p => p ∈ L)).card = 1 ∧
          (U1'.filter (fun p => p ∈ L)).card = 1 ∧
          (U2'.filter (fun p => p ∈ L)).card = 1 ∧
          (U3'.filter (fun p => p ∈ L)).card = 1) ∧
        (∀ p ∈ U0' ∪ U1' ∪ U2' ∪ U3',
          c * (n : ℝ) ≤ ((E'.filter (fun L => p ∈ L)).card : ℝ)) := by
  intro m
  induction m with
  | zero =>
    intro U0 U1 U2 U3 E hm hfilt
    have h0 : U0 = ∅ := Finset.card_eq_zero.mp (by omega)
    have h1 : U1 = ∅ := Finset.card_eq_zero.mp (by omega)
    have h2 : U2 = ∅ := Finset.card_eq_zero.mp (by omega)
    have h3 : U3 = ∅ := Finset.card_eq_zero.mp (by omega)
    refine ⟨U0, U1, U2, U3, E, Finset.Subset.refl _, Finset.Subset.refl _,
      Finset.Subset.refl _, Finset.Subset.refl _, Finset.Subset.refl _, ?_, hfilt, ?_⟩
    · simp only [Nat.cast_zero, zero_mul, sub_zero, le_refl]
    · intro p hp
      simp [h0, h1, h2, h3] at hp
  | succ m ih =>
    intro U0 U1 U2 U3 E hm hfilt
    by_cases hdeg : ∀ p ∈ U0 ∪ U1 ∪ U2 ∪ U3,
        c * (n : ℝ) ≤ ((E.filter (fun L => p ∈ L)).card : ℝ)
    · have hnn : 0 ≤ ((m + 1 : ℕ) : ℝ) * (c * (n : ℝ)) :=
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hc (Nat.cast_nonneg _))
      exact ⟨U0, U1, U2, U3, E, Finset.Subset.refl _, Finset.Subset.refl _,
        Finset.Subset.refl _, Finset.Subset.refl _, Finset.Subset.refl _,
        by linarith, hfilt, hdeg⟩
    · have hex : ∃ p, p ∈ U0 ∪ U1 ∪ U2 ∪ U3 ∧
          ((E.filter (fun L => p ∈ L)).card : ℝ) < c * (n : ℝ) := by
        by_contra hno
        apply hdeg
        intro p hp
        by_contra hge
        exact hno ⟨p, hp, lt_of_not_ge hge⟩
      obtain ⟨p, hp_mem, hp_lt⟩ := hex
      let E_next : Finset (AffineSubspace ℝ ℝ²) := E.filter (fun L => ¬ p ∈ L)
      have hE_split : (E.filter (fun L => p ∈ L)).card + E_next.card = E.card :=
        card_filter_add_not E (fun L => p ∈ L)
      have hE_real :
          ((E.filter (fun L => p ∈ L)).card : ℝ) + (E_next.card : ℝ) = (E.card : ℝ) := by
        have h := congr_arg (fun k : ℕ => (k : ℝ)) hE_split
        push_cast at h
        exact h
      have hm_cast : ((m + 1 : ℕ) : ℝ) * (c * (n : ℝ)) =
          (m : ℝ) * (c * (n : ℝ)) + c * (n : ℝ) := by
        push_cast; ring
      simp only [Finset.mem_union] at hp_mem
      rcases hp_mem with ((hp0 | hp1) | hp2) | hp3
      · have hpos : 1 ≤ U0.card := Finset.card_pos.mpr ⟨p, hp0⟩
        have hcard_m : (U0.erase p).card + U1.card + U2.card + U3.card = m := by
          rw [Finset.card_erase_of_mem hp0]; omega
        have hfilt_next : ∀ L ∈ E_next, ((U0.erase p).filter (fun q => q ∈ L)).card = 1 ∧
            (U1.filter (fun q => q ∈ L)).card = 1 ∧
            (U2.filter (fun q => q ∈ L)).card = 1 ∧
            (U3.filter (fun q => q ∈ L)).card = 1 := by
          intro L hL
          have hL' := Finset.mem_filter.mp hL
          rw [erase_filter_eq_of_not_mem hL'.2]
          exact hfilt L hL'.1
        obtain ⟨U0', U1', U2', U3', E', hs0, hs1, hs2, hs3, hsE, hcardE, hfE, hdE⟩ :=
          ih (U0.erase p) U1 U2 U3 E_next hcard_m hfilt_next
        exact ⟨U0', U1', U2', U3', E', hs0.trans (Finset.erase_subset p U0), hs1, hs2, hs3,
          hsE.trans (Finset.filter_subset _ E), by linarith, hfE, hdE⟩
      · have hpos : 1 ≤ U1.card := Finset.card_pos.mpr ⟨p, hp1⟩
        have hcard_m : U0.card + (U1.erase p).card + U2.card + U3.card = m := by
          rw [Finset.card_erase_of_mem hp1]; omega
        have hfilt_next : ∀ L ∈ E_next, (U0.filter (fun q => q ∈ L)).card = 1 ∧
            ((U1.erase p).filter (fun q => q ∈ L)).card = 1 ∧
            (U2.filter (fun q => q ∈ L)).card = 1 ∧
            (U3.filter (fun q => q ∈ L)).card = 1 := by
          intro L hL
          have hL' := Finset.mem_filter.mp hL
          rw [erase_filter_eq_of_not_mem hL'.2]
          exact hfilt L hL'.1
        obtain ⟨U0', U1', U2', U3', E', hs0, hs1, hs2, hs3, hsE, hcardE, hfE, hdE⟩ :=
          ih U0 (U1.erase p) U2 U3 E_next hcard_m hfilt_next
        exact ⟨U0', U1', U2', U3', E', hs0, hs1.trans (Finset.erase_subset p U1), hs2, hs3,
          hsE.trans (Finset.filter_subset _ E), by linarith, hfE, hdE⟩
      · have hpos : 1 ≤ U2.card := Finset.card_pos.mpr ⟨p, hp2⟩
        have hcard_m : U0.card + U1.card + (U2.erase p).card + U3.card = m := by
          rw [Finset.card_erase_of_mem hp2]; omega
        have hfilt_next : ∀ L ∈ E_next, (U0.filter (fun q => q ∈ L)).card = 1 ∧
            (U1.filter (fun q => q ∈ L)).card = 1 ∧
            ((U2.erase p).filter (fun q => q ∈ L)).card = 1 ∧
            (U3.filter (fun q => q ∈ L)).card = 1 := by
          intro L hL
          have hL' := Finset.mem_filter.mp hL
          rw [erase_filter_eq_of_not_mem hL'.2]
          exact hfilt L hL'.1
        obtain ⟨U0', U1', U2', U3', E', hs0, hs1, hs2, hs3, hsE, hcardE, hfE, hdE⟩ :=
          ih U0 U1 (U2.erase p) U3 E_next hcard_m hfilt_next
        exact ⟨U0', U1', U2', U3', E', hs0, hs1, hs2.trans (Finset.erase_subset p U2), hs3,
          hsE.trans (Finset.filter_subset _ E), by linarith, hfE, hdE⟩
      · have hpos : 1 ≤ U3.card := Finset.card_pos.mpr ⟨p, hp3⟩
        have hcard_m : U0.card + U1.card + U2.card + (U3.erase p).card = m := by
          rw [Finset.card_erase_of_mem hp3]; omega
        have hfilt_next : ∀ L ∈ E_next, (U0.filter (fun q => q ∈ L)).card = 1 ∧
            (U1.filter (fun q => q ∈ L)).card = 1 ∧
            (U2.filter (fun q => q ∈ L)).card = 1 ∧
            ((U3.erase p).filter (fun q => q ∈ L)).card = 1 := by
          intro L hL
          have hL' := Finset.mem_filter.mp hL
          rw [erase_filter_eq_of_not_mem hL'.2]
          exact hfilt L hL'.1
        obtain ⟨U0', U1', U2', U3', E', hs0, hs1, hs2, hs3, hsE, hcardE, hfE, hdE⟩ :=
          ih U0 U1 U2 (U3.erase p) E_next hcard_m hfilt_next
        exact ⟨U0', U1', U2', U3', E', hs0, hs1, hs2, hs3.trans (Finset.erase_subset p U3),
          hsE.trans (Finset.filter_subset _ E), by linarith, hfE, hdE⟩

lemma exists_role_selectors (W0 W1 W2 W3 : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hunique : ∀ L ∈ A,
      (W0.filter (fun p => p ∈ L)).card = 1 ∧
      (W1.filter (fun p => p ∈ L)).card = 1 ∧
      (W2.filter (fun p => p ∈ L)).card = 1 ∧
      (W3.filter (fun p => p ∈ L)).card = 1) :
    let W : Fin 4 → Finset ℝ² := fun r =>
      match r.1 with | 0 => W0 | 1 => W1 | 2 => W2 | _ => W3
    ∃ v : Fin 4 → AffineSubspace ℝ ℝ² → ℝ²,
      ∀ r : Fin 4, ∀ L ∈ A,
        v r L ∈ W r ∧ v r L ∈ L ∧ ∀ p ∈ W r, p ∈ L → p = v r L := by
  intro W
  have hW_card : ∀ r : Fin 4, ∀ L ∈ A, ((W r).filter (fun p => p ∈ L)).card = 1 := by
    intro r L hL
    have h := hunique L hL
    match r with
    | ⟨0, _⟩ => exact h.1
    | ⟨1, _⟩ => exact h.2.1
    | ⟨2, _⟩ => exact h.2.2.1
    | ⟨3, _⟩ => exact h.2.2.2
    | ⟨n + 4, hr⟩ => omega
  let v : Fin 4 → AffineSubspace ℝ ℝ² → ℝ² := fun r L =>
    if h : ∃ a : ℝ², (W r).filter (fun p => p ∈ L) = {a} then Classical.choose h else 0
  refine ⟨v, ?_⟩
  intro r L hL
  have hex : ∃ a : ℝ², (W r).filter (fun p => p ∈ L) = {a} :=
    Finset.card_eq_one.mp (hW_card r L hL)
  have hv_eq : v r L = Classical.choose hex := dif_pos hex
  have hspec : (W r).filter (fun p => p ∈ L) = {v r L} := by
    rw [hv_eq]
    exact Classical.choose_spec hex
  have hv_mem : v r L ∈ (W r).filter (fun p => p ∈ L) := by
    rw [hspec]
    exact Finset.mem_singleton_self _
  refine ⟨(Finset.mem_filter.mp hv_mem).1, (Finset.mem_filter.mp hv_mem).2, ?_⟩
  intro p hpW hpL
  have hp_mem : p ∈ (W r).filter (fun q => q ∈ L) := Finset.mem_filter.mpr ⟨hpW, hpL⟩
  rw [hspec] at hp_mem
  exact Finset.mem_singleton.mp hp_mem

lemma role_card_lower_bound (S U V : Finset ℝ²) (hn1 : 1 ≤ S.card)
    (hVS : V ⊆ S) (hdisj : Disjoint U V)
    (E : Finset (AffineSubspace ℝ ℝ²)) (α : ℝ)
    (hE_card : α * (S.card : ℝ) ^ 2 ≤ (E.card : ℝ))
    (hnot_top : ∀ L ∈ E, ∃ r0 : ℝ², r0 ∉ L)
    (hU1 : ∀ L ∈ E, (U.filter (fun p => p ∈ L)).card = 1)
    (hV1 : ∀ L ∈ E, (V.filter (fun p => p ∈ L)).card = 1) :
    α * (S.card : ℝ) ≤ (U.card : ℝ) := by
  let u : AffineSubspace ℝ ℝ² → ℝ² := fun L =>
    if h : ∃ a : ℝ², U.filter (fun p => p ∈ L) = {a} then Classical.choose h else 0
  let w : AffineSubspace ℝ ℝ² → ℝ² := fun L =>
    if h : ∃ b : ℝ², V.filter (fun p => p ∈ L) = {b} then Classical.choose h else 0
  have hu : ∀ L ∈ E, u L ∈ U ∧ u L ∈ L := by
    intro L hL
    have hex := Finset.card_eq_one.mp (hU1 L hL)
    have hmem : u L ∈ U.filter (fun p => p ∈ L) := by
      have hspec : U.filter (fun p => p ∈ L) = {u L} := by
        dsimp only [u]; rw [dif_pos hex]; exact Classical.choose_spec hex
      rw [hspec]; exact Finset.mem_singleton_self _
    exact Finset.mem_filter.mp hmem
  have hw : ∀ L ∈ E, w L ∈ V ∧ w L ∈ L := by
    intro L hL
    have hex := Finset.card_eq_one.mp (hV1 L hL)
    have hmem : w L ∈ V.filter (fun p => p ∈ L) := by
      have hspec : V.filter (fun p => p ∈ L) = {w L} := by
        dsimp only [w]; rw [dif_pos hex]; exact Classical.choose_spec hex
      rw [hspec]; exact Finset.mem_singleton_self _
    exact Finset.mem_filter.mp hmem
  have hcard_le : E.card ≤ (U ×ˢ S).card := by
    refine card_le_of_inj (fun L => (u L, w L)) ?_ ?_
    · intro L hL
      exact Finset.mem_product.mpr ⟨(hu L hL).1, hVS (hw L hL).1⟩
    · intro L1 hL1 L2 hL2 heq
      have hp : u L1 = u L2 := congr_arg Prod.fst heq
      have hq : w L1 = w L2 := congr_arg Prod.snd heq
      obtain ⟨r1, hr1⟩ := hnot_top L1 hL1
      obtain ⟨r2, hr2⟩ := hnot_top L2 hL2
      have hne : u L1 ≠ w L1 := fun h =>
        Finset.disjoint_left.mp hdisj (hu L1 hL1).1 (h ▸ (hw L1 hL1).1)
      exact line_eq_of_two_mem hr1 hr2 hne (hu L1 hL1).2 (hw L1 hL1).2
        (hp ▸ (hu L2 hL2).2) (hq ▸ (hw L2 hL2).2)
  rw [Finset.card_product] at hcard_le
  have hreal : (E.card : ℝ) ≤ (U.card : ℝ) * (S.card : ℝ) := by
    have h := Nat.cast_le (α := ℝ).mpr hcard_le
    push_cast at h
    exact h
  have hn_pos : (0 : ℝ) < (S.card : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
  by_contra hlt
  have hmul := mul_lt_mul_of_pos_right (lt_of_not_ge hlt) hn_pos
  linarith [show α * (S.card : ℝ) * (S.card : ℝ) = α * (S.card : ℝ) ^ 2 by ring]

lemma sum_role_degree_eq_card (U : Finset ℝ²) (E : Finset (AffineSubspace ℝ ℝ²))
    (hunique : ∀ L ∈ E, (U.filter (fun p => p ∈ L)).card = 1) :
    (∑ p ∈ U, (E.filter (fun L => p ∈ L)).card) = E.card := by
  calc (∑ p ∈ U, (E.filter (fun L => p ∈ L)).card)
      = ∑ p ∈ U, ∑ L ∈ E, if p ∈ L then 1 else 0 := by
        simp only [Finset.card_filter]
    _ = ∑ L ∈ E, ∑ p ∈ U, if p ∈ L then 1 else 0 := by
        rw [Finset.sum_comm]
    _ = ∑ L ∈ E, (U.filter (fun p => p ∈ L)).card := by
        simp only [Finset.card_filter]
    _ = ∑ _ ∈ E, 1 := Finset.sum_congr rfl hunique
    _ = E.card := by simp

lemma card_filter_ne_product {α : Type*} (D : Finset α) :
    (((D ×ˢ D).filter (fun P => P.1 ≠ P.2)).card : ℝ) =
      (D.card : ℝ) * ((D.card : ℝ) - 1) := by
  have hsum :
      ((D ×ˢ D).filter (fun P => P.1 ≠ P.2)).card +
        ((D ×ˢ D).filter (fun P => ¬ P.1 ≠ P.2)).card = (D ×ˢ D).card :=
    card_filter_add_not (D ×ˢ D) (fun P => P.1 ≠ P.2)
  have hdiag_eq : (D ×ˢ D).filter (fun P => ¬ P.1 ≠ P.2) = D.image (fun x => (x, x)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, not_not]
    constructor
    · rintro ⟨⟨ha, _⟩, rfl⟩
      exact ⟨a, ha, rfl⟩
    · rintro ⟨x, hx, hpair⟩
      have ha : x = a := congr_arg Prod.fst hpair
      have hb : x = b := congr_arg Prod.snd hpair
      subst ha hb
      exact ⟨⟨hx, hx⟩, rfl⟩
  have hdiag_card : (D.image (fun x => (x, x))).card = D.card := by
    refine Finset.card_image_of_injOn ?_
    intro x _ y _ hxy
    exact congr_arg Prod.fst hxy
  rw [hdiag_eq, hdiag_card, Finset.card_product] at hsum
  have hsum_real :
      (((D ×ˢ D).filter (fun P => P.1 ≠ P.2)).card : ℝ) + (D.card : ℝ) =
        (D.card : ℝ) * (D.card : ℝ) := by
    have h := congr_arg (fun m : ℕ => (m : ℝ)) hsum
    push_cast at h
    exact h
  linarith [show (D.card : ℝ) * ((D.card : ℝ) - 1) =
    (D.card : ℝ) * (D.card : ℝ) - (D.card : ℝ) by ring]

lemma role_zero_pair_count_lower_bound (S W0' : Finset ℝ²)
    (A'' : Finset (AffineSubspace ℝ ℝ²)) (ρ' : ℝ)
    (hρ' : 0 < ρ') (hρ'_le_1 : ρ' ≤ 1) (h2_lt_ρ'n : 2 < ρ' * (S.card : ℝ))
    (hA''_card : ρ' * (S.card : ℝ) ^ 2 ≤ (A''.card : ℝ))
    (hW0'_unique : ∀ L ∈ A'', (W0'.filter (fun p => p ∈ L)).card = 1)
    (hW0'_deg : ∀ p ∈ W0', ρ' * (S.card : ℝ) ≤ ((A''.filter (fun L => p ∈ L)).card : ℝ))
    (hsum0' : (∑ p ∈ W0', (A''.filter (fun L => p ∈ L)).card) = A''.card) :
    (ρ' ^ 3 / 2) * (S.card : ℝ) ^ 3 ≤
      (((A'' ×ˢ A'').filter (fun P => P.1 ≠ P.2 ∧ ∃ p ∈ W0', p ∈ P.1 ∧ p ∈ P.2)).card : ℝ) := by
  let D : ℝ² → Finset (AffineSubspace ℝ ℝ²) := fun p => A''.filter (fun L => p ∈ L)
  let F : ℝ² → Finset (AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ²) := fun p =>
    (D p ×ˢ D p).filter (fun P => P.1 ≠ P.2)
  have hdisj_F : (W0' : Set ℝ²).PairwiseDisjoint F := by
    intro p1 hp1 p2 hp2 hp12
    refine Finset.disjoint_left.mpr ?_
    intro P hP1 hP2
    have h1 := Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hP1).1).1
    have h2 := Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hP2).1).1
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hW0'_unique P.1 h1.1)
    have hp1_in : p1 ∈ W0'.filter (fun p => p ∈ P.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hp1, h1.2⟩
    have hp2_in : p2 ∈ W0'.filter (fun p => p ∈ P.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hp2, h2.2⟩
    rw [ha] at hp1_in hp2_in
    exact hp12 ((Finset.mem_singleton.mp hp1_in).trans (Finset.mem_singleton.mp hp2_in).symm)
  have hsub_F : W0'.biUnion F ⊆
      (A'' ×ˢ A'').filter (fun P => P.1 ≠ P.2 ∧ ∃ p ∈ W0', p ∈ P.1 ∧ p ∈ P.2) := by
    intro P hP
    obtain ⟨p, hpW0', hPF⟩ := Finset.mem_biUnion.mp hP
    have hPF' := Finset.mem_filter.mp hPF
    have hprod := Finset.mem_product.mp hPF'.1
    have h1 := Finset.mem_filter.mp hprod.1
    have h2 := Finset.mem_filter.mp hprod.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1.1, h2.1⟩,
      hPF'.2, p, hpW0', h1.2, h2.2⟩
  have hcard_biUnion : ((W0'.biUnion F).card : ℝ) = ∑ p ∈ W0', ((F p).card : ℝ) := by
    have h := congr_arg (fun m : ℕ => (m : ℝ)) (Finset.card_biUnion hdisj_F)
    simpa only [Nat.cast_sum] using h
  have hF_lower : (∑ p ∈ W0', (ρ' * (S.card : ℝ) / 2) * ((D p).card : ℝ)) ≤
      ∑ p ∈ W0', ((F p).card : ℝ) := by
    refine Finset.sum_le_sum fun p hp => ?_
    rw [card_filter_ne_product (D p)]
    have hp_deg : ρ' * (S.card : ℝ) ≤ ((D p).card : ℝ) := hW0'_deg p hp
    have hsub1 : ρ' * (S.card : ℝ) / 2 ≤ ((D p).card : ℝ) - 1 := by linarith
    calc (ρ' * (S.card : ℝ) / 2) * ((D p).card : ℝ)
        = ((D p).card : ℝ) * (ρ' * (S.card : ℝ) / 2) := mul_comm _ _
      _ ≤ ((D p).card : ℝ) * (((D p).card : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left hsub1 (Nat.cast_nonneg (D p).card)
  have hsum_D_real : (∑ p ∈ W0', ((D p).card : ℝ)) = (A''.card : ℝ) := by
    have h := congr_arg (fun m : ℕ => (m : ℝ)) hsum0'
    simpa only [Nat.cast_sum] using h
  have hstep1 : (ρ' * (S.card : ℝ) / 2) * (A''.card : ℝ) ≤ ((W0'.biUnion F).card : ℝ) := by
    rw [hcard_biUnion, ← hsum_D_real, Finset.mul_sum]
    exact hF_lower
  have hstep2 : (ρ' ^ 2 / 2) * (S.card : ℝ) ^ 3 ≤ (ρ' * (S.card : ℝ) / 2) * (A''.card : ℝ) := by
    calc (ρ' ^ 2 / 2) * (S.card : ℝ) ^ 3
        = (ρ' * (S.card : ℝ) / 2) * (ρ' * (S.card : ℝ) ^ 2) := by ring
      _ ≤ (ρ' * (S.card : ℝ) / 2) * (A''.card : ℝ) :=
          mul_le_mul_of_nonneg_left hA''_card (by linarith)
  have hstep3 : (ρ' ^ 3 / 2) * (S.card : ℝ) ^ 3 ≤ (ρ' ^ 2 / 2) * (S.card : ℝ) ^ 3 := by
    calc (ρ' ^ 3 / 2) * (S.card : ℝ) ^ 3
        = ρ' * ((ρ' ^ 2 / 2) * (S.card : ℝ) ^ 3) := by ring
      _ ≤ 1 * ((ρ' ^ 2 / 2) * (S.card : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_right hρ'_le_1
            (mul_nonneg (div_nonneg (pow_nonneg (le_of_lt hρ') 2) (by norm_num))
              (pow_nonneg (Nat.cast_nonneg _) 3))
      _ = (ρ' ^ 2 / 2) * (S.card : ℝ) ^ 3 := one_mul _
  exact le_trans hstep3 (le_trans hstep2
    (le_trans hstep1 (Nat.cast_le.mpr (Finset.card_le_card hsub_F))))

lemma exists_interval_bounds (W' : Fin 4 → Finset ℝ²) (f : ℝ² → ℝ)
    (hne : ∀ r : Fin 4, (W' r).Nonempty) :
    ∃ a b : Fin 4 → ℝ,
      ∀ r : Fin 4, (∃ p ∈ W' r, f p = a r) ∧ (∃ q ∈ W' r, f q = b r) ∧
        a r ≤ b r ∧ ∀ x ∈ W' r, a r ≤ f x ∧ f x ≤ b r := by
  let pmin : Fin 4 → ℝ² := fun r => Classical.choose (Finset.exists_min_image (W' r) f (hne r))
  let pmax : Fin 4 → ℝ² := fun r => Classical.choose (Finset.exists_max_image (W' r) f (hne r))
  refine ⟨fun r => f (pmin r), fun r => f (pmax r), ?_⟩
  intro r
  have hmin := Classical.choose_spec (Finset.exists_min_image (W' r) f (hne r))
  have hmax := Classical.choose_spec (Finset.exists_max_image (W' r) f (hne r))
  refine ⟨⟨pmin r, hmin.1, rfl⟩, ⟨pmax r, hmax.1, rfl⟩, hmin.2 (pmax r) hmax.1, ?_⟩
  intro x hx
  exact ⟨hmin.2 x hx, hmax.2 x hx⟩

lemma chain_fin4_lt (a b : Fin 4 → ℝ) (hle : ∀ k : Fin 4, a k ≤ b k)
    (h01 : b 0 < a 1) (h12 : b 1 < a 2) (h23 : b 2 < a 3) :
    ∀ i j : Fin 4, i < j → b i < a j := by
  intro i j hij
  have h02 : b 0 < a 2 := lt_trans h01 (lt_of_le_of_lt (hle 1) h12)
  have h13 : b 1 < a 3 := lt_trans h12 (lt_of_le_of_lt (hle 2) h23)
  have h03 : b 0 < a 3 := lt_trans h02 (lt_of_le_of_lt (hle 2) h23)
  match i, j with
  | ⟨0, _⟩, ⟨1, _⟩ => exact h01
  | ⟨0, _⟩, ⟨2, _⟩ => exact h02
  | ⟨0, _⟩, ⟨3, _⟩ => exact h03
  | ⟨1, _⟩, ⟨2, _⟩ => exact h12
  | ⟨1, _⟩, ⟨3, _⟩ => exact h13
  | ⟨2, _⟩, ⟨3, _⟩ => exact h23
  | ⟨0, _⟩, ⟨0, _⟩ => change 0 < 0 at hij; omega
  | ⟨1, _⟩, ⟨0, _⟩ => change 1 < 0 at hij; omega
  | ⟨1, _⟩, ⟨1, _⟩ => change 1 < 1 at hij; omega
  | ⟨2, _⟩, ⟨0, _⟩ => change 2 < 0 at hij; omega
  | ⟨2, _⟩, ⟨1, _⟩ => change 2 < 1 at hij; omega
  | ⟨2, _⟩, ⟨2, _⟩ => change 2 < 2 at hij; omega
  | ⟨3, _⟩, ⟨0, _⟩ => change 3 < 0 at hij; omega
  | ⟨3, _⟩, ⟨1, _⟩ => change 3 < 1 at hij; omega
  | ⟨3, _⟩, ⟨2, _⟩ => change 3 < 2 at hij; omega
  | ⟨3, _⟩, ⟨3, _⟩ => change 3 < 3 at hij; omega
  | ⟨n + 4, hi⟩, _ => omega
  | _, ⟨n + 4, hj⟩ => omega

lemma chain_fin4_rev_lt (a b : Fin 4 → ℝ) (hle : ∀ k : Fin 4, a k ≤ b k)
    (h32 : b 3 < a 2) (h21 : b 2 < a 1) (h10 : b 1 < a 0) :
    ∀ i j : Fin 4, i < j → b j < a i := by
  intro i j hij
  have h20 : b 2 < a 0 := lt_trans h21 (lt_of_le_of_lt (hle 1) h10)
  have h31 : b 3 < a 1 := lt_trans h32 (lt_of_le_of_lt (hle 2) h21)
  have h30 : b 3 < a 0 := lt_trans h32 (lt_of_le_of_lt (hle 2) h20)
  match i, j with
  | ⟨0, _⟩, ⟨1, _⟩ => exact h10
  | ⟨0, _⟩, ⟨2, _⟩ => exact h20
  | ⟨0, _⟩, ⟨3, _⟩ => exact h30
  | ⟨1, _⟩, ⟨2, _⟩ => exact h21
  | ⟨1, _⟩, ⟨3, _⟩ => exact h31
  | ⟨2, _⟩, ⟨3, _⟩ => exact h32
  | ⟨0, _⟩, ⟨0, _⟩ => change 0 < 0 at hij; omega
  | ⟨1, _⟩, ⟨0, _⟩ => change 1 < 0 at hij; omega
  | ⟨1, _⟩, ⟨1, _⟩ => change 1 < 1 at hij; omega
  | ⟨2, _⟩, ⟨0, _⟩ => change 2 < 0 at hij; omega
  | ⟨2, _⟩, ⟨1, _⟩ => change 2 < 1 at hij; omega
  | ⟨2, _⟩, ⟨2, _⟩ => change 2 < 2 at hij; omega
  | ⟨3, _⟩, ⟨0, _⟩ => change 3 < 0 at hij; omega
  | ⟨3, _⟩, ⟨1, _⟩ => change 3 < 1 at hij; omega
  | ⟨3, _⟩, ⟨2, _⟩ => change 3 < 2 at hij; omega
  | ⟨3, _⟩, ⟨3, _⟩ => change 3 < 3 at hij; omega
  | ⟨n + 4, hi⟩, _ => omega
  | _, ⟨n + 4, hj⟩ => omega

lemma cross_role_slope_pos_of_boxes (W' : Fin 4 → Finset ℝ²)
    (ax bx ay by_ : Fin 4 → ℝ) (σ : Equiv.Perm (Fin 4))
    (hbox_mem : ∀ r : Fin 4, ax r ≤ bx r ∧ ay r ≤ by_ r ∧
      ∀ p ∈ W' r, ax r ≤ p.ofLp 0 ∧ p.ofLp 0 ≤ bx r ∧ ay r ≤ p.ofLp 1 ∧ p.ofLp 1 ≤ by_ r)
    (hx_sep : ∀ i j : Fin 4, i < j → bx (σ i) < ax (σ j))
    (hy_ord : ∀ i j : Fin 4, i < j → by_ (σ i) < ay (σ j)) :
    ∀ i j : Fin 4, i ≠ j → ∀ p ∈ W' i, ∀ q ∈ W' j,
      p.ofLp 0 ≠ q.ofLp 0 ∧ p.ofLp 1 ≠ q.ofLp 1 ∧
      0 < (q.ofLp 1 - p.ofLp 1) / (q.ofLp 0 - p.ofLp 0) := by
  intro i j hij p hp q hq
  let k1 : Fin 4 := σ.symm i
  let k2 : Fin 4 := σ.symm j
  have hk1 : σ k1 = i := σ.apply_symm_apply i
  have hk2 : σ k2 = j := σ.apply_symm_apply j
  have hk_ne : k1 ≠ k2 := fun h => hij (by rw [← hk1, ← hk2, h])
  have hp_box := (hbox_mem i).2.2 p hp
  have hq_box := (hbox_mem j).2.2 q hq
  rcases lt_trichotomy k1 k2 with hklt | hkeq | hkgt
  · have hbx_lt : bx i < ax j := by rw [← hk1, ← hk2]; exact hx_sep k1 k2 hklt
    have hby_lt : by_ i < ay j := by rw [← hk1, ← hk2]; exact hy_ord k1 k2 hklt
    have hdx : 0 < q.ofLp 0 - p.ofLp 0 := by linarith
    have hdy : 0 < q.ofLp 1 - p.ofLp 1 := by linarith
    exact ⟨by linarith, by linarith, div_pos hdy hdx⟩
  · exact False.elim (hk_ne hkeq)
  · have hbx_lt : bx j < ax i := by rw [← hk1, ← hk2]; exact hx_sep k2 k1 hkgt
    have hby_lt : by_ j < ay i := by rw [← hk1, ← hk2]; exact hy_ord k2 k1 hkgt
    have hdx : q.ofLp 0 - p.ofLp 0 < 0 := by linarith
    have hdy : q.ofLp 1 - p.ofLp 1 < 0 := by linarith
    exact ⟨by linarith, by linarith, div_pos_of_neg_of_neg hdy hdx⟩

lemma cross_role_slope_neg_of_boxes (W' : Fin 4 → Finset ℝ²)
    (ax bx ay by_ : Fin 4 → ℝ) (σ : Equiv.Perm (Fin 4))
    (hbox_mem : ∀ r : Fin 4, ax r ≤ bx r ∧ ay r ≤ by_ r ∧
      ∀ p ∈ W' r, ax r ≤ p.ofLp 0 ∧ p.ofLp 0 ≤ bx r ∧ ay r ≤ p.ofLp 1 ∧ p.ofLp 1 ≤ by_ r)
    (hx_sep : ∀ i j : Fin 4, i < j → bx (σ i) < ax (σ j))
    (hy_ord_rev : ∀ i j : Fin 4, i < j → by_ (σ j) < ay (σ i)) :
    ∀ i j : Fin 4, i ≠ j → ∀ p ∈ W' i, ∀ q ∈ W' j,
      p.ofLp 0 ≠ q.ofLp 0 ∧ p.ofLp 1 ≠ q.ofLp 1 ∧
      (q.ofLp 1 - p.ofLp 1) / (q.ofLp 0 - p.ofLp 0) < 0 := by
  intro i j hij p hp q hq
  let k1 : Fin 4 := σ.symm i
  let k2 : Fin 4 := σ.symm j
  have hk1 : σ k1 = i := σ.apply_symm_apply i
  have hk2 : σ k2 = j := σ.apply_symm_apply j
  have hk_ne : k1 ≠ k2 := fun h => hij (by rw [← hk1, ← hk2, h])
  have hp_box := (hbox_mem i).2.2 p hp
  have hq_box := (hbox_mem j).2.2 q hq
  rcases lt_trichotomy k1 k2 with hklt | hkeq | hkgt
  · have hbx_lt : bx i < ax j := by rw [← hk1, ← hk2]; exact hx_sep k1 k2 hklt
    have hby_lt : by_ j < ay i := by rw [← hk1, ← hk2]; exact hy_ord_rev k1 k2 hklt
    have hdx : 0 < q.ofLp 0 - p.ofLp 0 := by linarith
    have hdy : q.ofLp 1 - p.ofLp 1 < 0 := by linarith
    exact ⟨by linarith, by linarith, div_neg_of_neg_of_pos hdy hdx⟩
  · exact False.elim (hk_ne hkeq)
  · have hbx_lt : bx j < ax i := by rw [← hk1, ← hk2]; exact hx_sep k2 k1 hkgt
    have hby_lt : by_ i < ay j := by rw [← hk1, ← hk2]; exact hy_ord_rev k2 k1 hkgt
    have hdx : q.ofLp 0 - p.ofLp 0 < 0 := by linarith
    have hdy : 0 < q.ofLp 1 - p.ofLp 1 := by linarith
    exact ⟨by linarith, by linarith, div_neg_of_pos_of_neg hdy hdx⟩

lemma separated_boxes_of_cuts (W' : Fin 4 → Finset ℝ²)
    (A4 : Finset (AffineSubspace ℝ ℝ²))
    (v : Fin 4 → AffineSubspace ℝ ℝ² → ℝ²)
    (σ : Equiv.Perm (Fin 4))
    (cx1 cx2 cx3 cy1 cy2 cy3 : ℝ)
    (hW'_ne : ∀ r : Fin 4, (W' r).Nonempty)
    (hW'_line : ∀ r : Fin 4, ∀ p ∈ W' r, ∃ L ∈ A4, p = v r L)
    (hA4_x : ∀ L ∈ A4,
      (v (σ 0) L).ofLp 0 < cx1 ∧ cx1 ≤ (v (σ 1) L).ofLp 0 ∧
      (v (σ 1) L).ofLp 0 < cx2 ∧ cx2 ≤ (v (σ 2) L).ofLp 0 ∧
      (v (σ 2) L).ofLp 0 < cx3 ∧ cx3 ≤ (v (σ 3) L).ofLp 0)
    (hA4_y :
      (∀ L ∈ A4,
        (v (σ 0) L).ofLp 1 < cy1 ∧ cy1 ≤ (v (σ 1) L).ofLp 1 ∧
        (v (σ 1) L).ofLp 1 < cy2 ∧ cy2 ≤ (v (σ 2) L).ofLp 1 ∧
        (v (σ 2) L).ofLp 1 < cy3 ∧ cy3 ≤ (v (σ 3) L).ofLp 1) ∨
      (∀ L ∈ A4,
        (v (σ 3) L).ofLp 1 < cy1 ∧ cy1 ≤ (v (σ 2) L).ofLp 1 ∧
        (v (σ 2) L).ofLp 1 < cy2 ∧ cy2 ≤ (v (σ 1) L).ofLp 1 ∧
        (v (σ 1) L).ofLp 1 < cy3 ∧ cy3 ≤ (v (σ 0) L).ofLp 1)) :
    ∃ ax bx ay by_ : Fin 4 → ℝ,
      (∀ r : Fin 4, ax r ≤ bx r ∧ ay r ≤ by_ r ∧
        ∀ p ∈ W' r, ax r ≤ p.ofLp 0 ∧ p.ofLp 0 ≤ bx r ∧ ay r ≤ p.ofLp 1 ∧ p.ofLp 1 ≤ by_ r) ∧
      (∀ i j : Fin 4, i < j → bx (σ i) < ax (σ j)) ∧
      (((∀ i j : Fin 4, i < j → by_ (σ i) < ay (σ j)) ∧
          ∀ i j : Fin 4, i ≠ j → ∀ p ∈ W' i, ∀ q ∈ W' j,
            p.ofLp 0 ≠ q.ofLp 0 ∧ p.ofLp 1 ≠ q.ofLp 1 ∧
            0 < (q.ofLp 1 - p.ofLp 1) / (q.ofLp 0 - p.ofLp 0)) ∨
        ((∀ i j : Fin 4, i < j → by_ (σ j) < ay (σ i)) ∧
          ∀ i j : Fin 4, i ≠ j → ∀ p ∈ W' i, ∀ q ∈ W' j,
            p.ofLp 0 ≠ q.ofLp 0 ∧ p.ofLp 1 ≠ q.ofLp 1 ∧
            (q.ofLp 1 - p.ofLp 1) / (q.ofLp 0 - p.ofLp 0) < 0)) := by
  obtain ⟨ax, bx, hbox_x⟩ := exists_interval_bounds W' (fun p => p.ofLp 0) hW'_ne
  obtain ⟨ay, by_, hbox_y⟩ := exists_interval_bounds W' (fun p => p.ofLp 1) hW'_ne
  have hbox_mem : ∀ r : Fin 4, ax r ≤ bx r ∧ ay r ≤ by_ r ∧
      ∀ p ∈ W' r, ax r ≤ p.ofLp 0 ∧ p.ofLp 0 ≤ bx r ∧
        ay r ≤ p.ofLp 1 ∧ p.ofLp 1 ≤ by_ r := by
    intro r
    exact ⟨(hbox_x r).2.2.1, (hbox_y r).2.2.1, fun p hp =>
      ⟨((hbox_x r).2.2.2 p hp).1, ((hbox_x r).2.2.2 p hp).2,
       ((hbox_y r).2.2.2 p hp).1, ((hbox_y r).2.2.2 p hp).2⟩⟩
  have hbx0_lt_ax1 : bx (σ 0) < ax (σ 1) := by
    obtain ⟨q0, hq0_mem, hq0_eq⟩ := (hbox_x (σ 0)).2.1
    obtain ⟨p1, hp1_mem, hp1_eq⟩ := (hbox_x (σ 1)).1
    obtain ⟨L0, hL0, rfl⟩ := hW'_line (σ 0) q0 hq0_mem
    obtain ⟨L1, hL1, rfl⟩ := hW'_line (σ 1) p1 hp1_mem
    calc bx (σ 0)
        = (v (σ 0) L0).ofLp 0 := hq0_eq.symm
      _ < cx1 := (hA4_x L0 hL0).1
      _ ≤ (v (σ 1) L1).ofLp 0 := (hA4_x L1 hL1).2.1
      _ = ax (σ 1) := hp1_eq
  have hbx1_lt_ax2 : bx (σ 1) < ax (σ 2) := by
    obtain ⟨q1, hq1_mem, hq1_eq⟩ := (hbox_x (σ 1)).2.1
    obtain ⟨p2, hp2_mem, hp2_eq⟩ := (hbox_x (σ 2)).1
    obtain ⟨L1, hL1, rfl⟩ := hW'_line (σ 1) q1 hq1_mem
    obtain ⟨L2, hL2, rfl⟩ := hW'_line (σ 2) p2 hp2_mem
    calc bx (σ 1)
        = (v (σ 1) L1).ofLp 0 := hq1_eq.symm
      _ < cx2 := (hA4_x L1 hL1).2.2.1
      _ ≤ (v (σ 2) L2).ofLp 0 := (hA4_x L2 hL2).2.2.2.1
      _ = ax (σ 2) := hp2_eq
  have hbx2_lt_ax3 : bx (σ 2) < ax (σ 3) := by
    obtain ⟨q2, hq2_mem, hq2_eq⟩ := (hbox_x (σ 2)).2.1
    obtain ⟨p3, hp3_mem, hp3_eq⟩ := (hbox_x (σ 3)).1
    obtain ⟨L2, hL2, rfl⟩ := hW'_line (σ 2) q2 hq2_mem
    obtain ⟨L3, hL3, rfl⟩ := hW'_line (σ 3) p3 hp3_mem
    calc bx (σ 2)
        = (v (σ 2) L2).ofLp 0 := hq2_eq.symm
      _ < cx3 := (hA4_x L2 hL2).2.2.2.2.1
      _ ≤ (v (σ 3) L3).ofLp 0 := (hA4_x L3 hL3).2.2.2.2.2
      _ = ax (σ 3) := hp3_eq
  have hx_sep : ∀ i j : Fin 4, i < j → bx (σ i) < ax (σ j) :=
    chain_fin4_lt (fun k => ax (σ k)) (fun k => bx (σ k))
      (fun k => (hbox_x (σ k)).2.2.1) hbx0_lt_ax1 hbx1_lt_ax2 hbx2_lt_ax3
  refine ⟨ax, bx, ay, by_, hbox_mem, hx_sep, ?_⟩
  rcases hA4_y with hy_same | hy_rev
  · have hby0_ay1 : by_ (σ 0) < ay (σ 1) := by
      obtain ⟨q0, hq0_mem, hq0_eq⟩ := (hbox_y (σ 0)).2.1
      obtain ⟨p1, hp1_mem, hp1_eq⟩ := (hbox_y (σ 1)).1
      obtain ⟨L0, hL0, rfl⟩ := hW'_line (σ 0) q0 hq0_mem
      obtain ⟨L1, hL1, rfl⟩ := hW'_line (σ 1) p1 hp1_mem
      calc by_ (σ 0)
          = (v (σ 0) L0).ofLp 1 := hq0_eq.symm
        _ < cy1 := (hy_same L0 hL0).1
        _ ≤ (v (σ 1) L1).ofLp 1 := (hy_same L1 hL1).2.1
        _ = ay (σ 1) := hp1_eq
    have hby1_ay2 : by_ (σ 1) < ay (σ 2) := by
      obtain ⟨q1, hq1_mem, hq1_eq⟩ := (hbox_y (σ 1)).2.1
      obtain ⟨p2, hp2_mem, hp2_eq⟩ := (hbox_y (σ 2)).1
      obtain ⟨L1, hL1, rfl⟩ := hW'_line (σ 1) q1 hq1_mem
      obtain ⟨L2, hL2, rfl⟩ := hW'_line (σ 2) p2 hp2_mem
      calc by_ (σ 1)
          = (v (σ 1) L1).ofLp 1 := hq1_eq.symm
        _ < cy2 := (hy_same L1 hL1).2.2.1
        _ ≤ (v (σ 2) L2).ofLp 1 := (hy_same L2 hL2).2.2.2.1
        _ = ay (σ 2) := hp2_eq
    have hby2_ay3 : by_ (σ 2) < ay (σ 3) := by
      obtain ⟨q2, hq2_mem, hq2_eq⟩ := (hbox_y (σ 2)).2.1
      obtain ⟨p3, hp3_mem, hp3_eq⟩ := (hbox_y (σ 3)).1
      obtain ⟨L2, hL2, rfl⟩ := hW'_line (σ 2) q2 hq2_mem
      obtain ⟨L3, hL3, rfl⟩ := hW'_line (σ 3) p3 hp3_mem
      calc by_ (σ 2)
          = (v (σ 2) L2).ofLp 1 := hq2_eq.symm
        _ < cy3 := (hy_same L2 hL2).2.2.2.2.1
        _ ≤ (v (σ 3) L3).ofLp 1 := (hy_same L3 hL3).2.2.2.2.2
        _ = ay (σ 3) := hp3_eq
    have hy_ord : ∀ i j : Fin 4, i < j → by_ (σ i) < ay (σ j) :=
      chain_fin4_lt (fun k => ay (σ k)) (fun k => by_ (σ k))
        (fun k => (hbox_y (σ k)).2.2.1) hby0_ay1 hby1_ay2 hby2_ay3
    exact Or.inl ⟨hy_ord,
      cross_role_slope_pos_of_boxes W' ax bx ay by_ σ hbox_mem hx_sep hy_ord⟩
  · have hby3_ay2 : by_ (σ 3) < ay (σ 2) := by
      obtain ⟨q3, hq3_mem, hq3_eq⟩ := (hbox_y (σ 3)).2.1
      obtain ⟨p2, hp2_mem, hp2_eq⟩ := (hbox_y (σ 2)).1
      obtain ⟨L3, hL3, rfl⟩ := hW'_line (σ 3) q3 hq3_mem
      obtain ⟨L2, hL2, rfl⟩ := hW'_line (σ 2) p2 hp2_mem
      calc by_ (σ 3)
          = (v (σ 3) L3).ofLp 1 := hq3_eq.symm
        _ < cy1 := (hy_rev L3 hL3).1
        _ ≤ (v (σ 2) L2).ofLp 1 := (hy_rev L2 hL2).2.1
        _ = ay (σ 2) := hp2_eq
    have hby2_ay1 : by_ (σ 2) < ay (σ 1) := by
      obtain ⟨q2, hq2_mem, hq2_eq⟩ := (hbox_y (σ 2)).2.1
      obtain ⟨p1, hp1_mem, hp1_eq⟩ := (hbox_y (σ 1)).1
      obtain ⟨L2, hL2, rfl⟩ := hW'_line (σ 2) q2 hq2_mem
      obtain ⟨L1, hL1, rfl⟩ := hW'_line (σ 1) p1 hp1_mem
      calc by_ (σ 2)
          = (v (σ 2) L2).ofLp 1 := hq2_eq.symm
        _ < cy2 := (hy_rev L2 hL2).2.2.1
        _ ≤ (v (σ 1) L1).ofLp 1 := (hy_rev L1 hL1).2.2.2.1
        _ = ay (σ 1) := hp1_eq
    have hby1_ay0 : by_ (σ 1) < ay (σ 0) := by
      obtain ⟨q1, hq1_mem, hq1_eq⟩ := (hbox_y (σ 1)).2.1
      obtain ⟨p0, hp0_mem, hp0_eq⟩ := (hbox_y (σ 0)).1
      obtain ⟨L1, hL1, rfl⟩ := hW'_line (σ 1) q1 hq1_mem
      obtain ⟨L0, hL0, rfl⟩ := hW'_line (σ 0) p0 hp0_mem
      calc by_ (σ 1)
          = (v (σ 1) L1).ofLp 1 := hq1_eq.symm
        _ < cy3 := (hy_rev L1 hL1).2.2.2.2.1
        _ ≤ (v (σ 0) L0).ofLp 1 := (hy_rev L0 hL0).2.2.2.2.2
        _ = ay (σ 0) := hp0_eq
    have hy_ord_rev : ∀ i j : Fin 4, i < j → by_ (σ j) < ay (σ i) :=
      chain_fin4_rev_lt (fun k => ay (σ k)) (fun k => by_ (σ k))
        (fun k => (hbox_y (σ k)).2.2.1) hby3_ay2 hby2_ay1 hby1_ay0
    exact Or.inr ⟨hy_ord_rev,
      cross_role_slope_neg_of_boxes W' ax bx ay by_ σ hbox_mem hx_sep hy_ord_rev⟩

lemma mem_sub_of_unique_role {W W' : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} {p : ℝ²}
    (hsub : W' ⊆ W)
    (hW : (W.filter (fun q => q ∈ L)).card = 1)
    (hW' : (W'.filter (fun q => q ∈ L)).card = 1)
    (hpW : p ∈ W) (hpL : p ∈ L) : p ∈ W' := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hW
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hW'
  have hb_mem : b ∈ W'.filter (fun q => q ∈ L) := hb ▸ Finset.mem_singleton_self b
  have hbW' : b ∈ W' := (Finset.mem_filter.mp hb_mem).1
  have hbL : b ∈ L := (Finset.mem_filter.mp hb_mem).2
  have hb_in_W : b ∈ W.filter (fun q => q ∈ L) := Finset.mem_filter.mpr ⟨hsub hbW', hbL⟩
  have hp_in_W : p ∈ W.filter (fun q => q ∈ L) := Finset.mem_filter.mpr ⟨hpW, hpL⟩
  have hba : b = a := Finset.mem_singleton.mp (ha ▸ hb_in_W)
  have hpa : p = a := Finset.mem_singleton.mp (ha ▸ hp_in_W)
  exact hpa.trans hba.symm ▸ hbW'

/-- Doubly axis-separated four-role ratio concentration with co-monotone box orders and strictly
positive cross-role secant slopes, preserving all incidence identities and line-pair counts. -/
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
  ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
      (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
  ∀ W : Fin 4 → Finset ℝ², (∀ r : Fin 4, W r ⊆ S ∧ ρ * S.card ≤ (W r).card) →
    (∀ i j : Fin 4, i ≠ j → Disjoint (W i) (W j)) →
  ∀ A' : Finset (AffineSubspace ℝ ℝ²), ρ * (S.card : ℝ) ^ 2 ≤ A'.card →
    (∀ L ∈ A', L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      ∀ r : Fin 4, ((W r).filter (fun p => p ∈ L)).card = 1) →
    (∀ r : Fin 4, ∀ p ∈ W r, ρ * S.card ≤ (A'.filter (fun L => p ∈ L)).card) →
    (∑ p ∈ W 0, (A'.filter (fun L => p ∈ L)).card) = A'.card →
    (∑ p ∈ W 1, (A'.filter (fun L => p ∈ L)).card) = A'.card →
    (ρ ^ 3 / 2) * (S.card : ℝ) ^ 3 ≤
      (((A' ×ˢ A').filter (fun P => P.1 ≠ P.2 ∧ ∃ p ∈ W 0, p ∈ P.1 ∧ p ∈ P.2)).card : ℝ) →
  ∀ ax bx ay by_ : Fin 4 → ℝ, ∀ σ : Equiv.Perm (Fin 4),
    (∀ r : Fin 4, ax r ≤ bx r ∧ ay r ≤ by_ r ∧ ∀ p ∈ W r,
      ax r ≤ p.ofLp 0 ∧ p.ofLp 0 ≤ bx r ∧ ay r ≤ p.ofLp 1 ∧ p.ofLp 1 ≤ by_ r) →
    (∀ i j : Fin 4, i < j → bx (σ i) < ax (σ j) ∧ by_ (σ i) < ay (σ j)) →
    (∀ i j : Fin 4, i ≠ j → ∀ p ∈ W i, ∀ q ∈ W j, p.ofLp 0 ≠ q.ofLp 0 ∧ p.ofLp 1 ≠ q.ofLp 1 ∧
      0 < (q.ofLp 1 - p.ofLp 1) / (q.ofLp 0 - p.ofLp 0)) →
  ∃ B ⊆ A', η * (S.card : ℝ) ^ 2 ≤ B.card ∧ ∃ K : Finset ℝˣ, K.card ≤ k ∧
    ∀ L1 ∈ B, ∀ L2 ∈ B, ∀ L3 ∈ B,
    ∀ x ∈ W 0, ∀ y ∈ W 1, ∀ z ∈ W 2, ∀ w1 ∈ W 2, ∀ w2 ∈ W 1, ∀ w3 ∈ W 0,
      x ∈ L1 → y ∈ L1 → w1 ∈ L1 → x ∈ L2 → w2 ∈ L2 → z ∈ L2 → w3 ∈ L3 → y ∈ L3 → z ∈ L3 →
    ∀ t1 t2 t3 : ℝ,
      w1 = (1 - t1) • x + t1 • y → z = (1 - t2) • x + t2 • w2 → z = (1 - t3) • w3 + t3 • y →
      ∃ u ∈ K, (u : ℝ) = (1 - t2) * (t1 / (1 - t1)) / t3

/-- Doubly axis-separated four-role ratio concentration with anti-monotone box orders and strictly
negative cross-role secant slopes, preserving all incidence identities and line-pair counts. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
  ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
      (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
  ∀ W : Fin 4 → Finset ℝ², (∀ r : Fin 4, W r ⊆ S ∧ ρ * S.card ≤ (W r).card) →
    (∀ i j : Fin 4, i ≠ j → Disjoint (W i) (W j)) →
  ∀ A' : Finset (AffineSubspace ℝ ℝ²), ρ * (S.card : ℝ) ^ 2 ≤ A'.card →
    (∀ L ∈ A', L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      ∀ r : Fin 4, ((W r).filter (fun p => p ∈ L)).card = 1) →
    (∀ r : Fin 4, ∀ p ∈ W r, ρ * S.card ≤ (A'.filter (fun L => p ∈ L)).card) →
    (∑ p ∈ W 0, (A'.filter (fun L => p ∈ L)).card) = A'.card →
    (∑ p ∈ W 1, (A'.filter (fun L => p ∈ L)).card) = A'.card →
    (ρ ^ 3 / 2) * (S.card : ℝ) ^ 3 ≤
      (((A' ×ˢ A').filter (fun P => P.1 ≠ P.2 ∧ ∃ p ∈ W 0, p ∈ P.1 ∧ p ∈ P.2)).card : ℝ) →
  ∀ ax bx ay by_ : Fin 4 → ℝ, ∀ σ : Equiv.Perm (Fin 4),
    (∀ r : Fin 4, ax r ≤ bx r ∧ ay r ≤ by_ r ∧ ∀ p ∈ W r,
      ax r ≤ p.ofLp 0 ∧ p.ofLp 0 ≤ bx r ∧ ay r ≤ p.ofLp 1 ∧ p.ofLp 1 ≤ by_ r) →
    (∀ i j : Fin 4, i < j → bx (σ i) < ax (σ j) ∧ by_ (σ j) < ay (σ i)) →
    (∀ i j : Fin 4, i ≠ j → ∀ p ∈ W i, ∀ q ∈ W j, p.ofLp 0 ≠ q.ofLp 0 ∧ p.ofLp 1 ≠ q.ofLp 1 ∧
      (q.ofLp 1 - p.ofLp 1) / (q.ofLp 0 - p.ofLp 0) < 0) →
  ∃ B ⊆ A', η * (S.card : ℝ) ^ 2 ≤ B.card ∧ ∃ K : Finset ℝˣ, K.card ≤ k ∧
    ∀ L1 ∈ B, ∀ L2 ∈ B, ∀ L3 ∈ B,
    ∀ x ∈ W 0, ∀ y ∈ W 1, ∀ z ∈ W 2, ∀ w1 ∈ W 2, ∀ w2 ∈ W 1, ∀ w3 ∈ W 0,
      x ∈ L1 → y ∈ L1 → w1 ∈ L1 → x ∈ L2 → w2 ∈ L2 → z ∈ L2 → w3 ∈ L3 → y ∈ L3 → z ∈ L3 →
    ∀ t1 t2 t3 : ℝ,
      w1 = (1 - t1) • x + t1 • y → z = (1 - t2) • x + t2 • w2 → z = (1 - t3) • w3 + t3 • y →
      ∃ u ∈ K, (u : ℝ) = (1 - t2) * (t1 / (1 - t1)) / t3

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R2.H2 := by
  intro hH1 hH2 ρ hρ
  let ρ0 : ℝ := min ρ 1
  have hρ0 : 0 < ρ0 := lt_min hρ zero_lt_one
  have hρ0_le_ρ : ρ0 ≤ ρ := min_le_left ρ 1
  have hρ0_le_1 : ρ0 ≤ 1 := min_le_right ρ 1
  let α_ob : ℝ := ρ0 / 2
  have hα_ob : 0 < α_ob := div_pos hρ0 (by norm_num)
  let α_sign : ℝ := α_ob / 2
  have hα_sign : 0 < α_sign := div_pos hα_ob (by norm_num)
  let α_perm : ℝ := α_sign / 256
  have hα_perm : 0 < α_perm := div_pos hα_sign (by norm_num)
  have hα_perm_le_1 : α_perm ≤ 1 := by dsimp only [α_perm, α_sign, α_ob]; linarith
  let α_x : ℝ := α_perm ^ 4 / 432
  have hα_x : 0 < α_x := div_pos (pow_pos hα_perm 4) (by norm_num)
  have hα_x_le_1 : α_x ≤ 1 := by
    have hpow : α_perm ^ 4 ≤ 1 := pow_le_one₀ (le_of_lt hα_perm) hα_perm_le_1
    dsimp only [α_x]
    linarith
  let α_y : ℝ := α_x ^ 4 / 432
  have hα_y : 0 < α_y := div_pos (pow_pos hα_x 4) (by norm_num)
  have hα_y_le_1 : α_y ≤ 1 := by
    have hpow : α_x ^ 4 ≤ 1 := pow_le_one₀ (le_of_lt hα_x) hα_x_le_1
    dsimp only [α_y]
    linarith
  let ρ' : ℝ := α_y / 8
  have hρ' : 0 < ρ' := div_pos hα_y (by norm_num)
  have hρ'_le_1 : ρ' ≤ 1 := by dsimp only [ρ']; linarith
  obtain ⟨k1, η1, hη1, N1, hN1_spec⟩ := hH1 ρ' hρ'
  obtain ⟨k2, η2, hη2, N2, hN2_spec⟩ := hH2 ρ' hρ'
  obtain ⟨N0, hN0⟩ := exists_nat_gt (max (4 / ρ0) (2 / ρ'))
  let k : ℕ := max k1 k2
  let η : ℝ := min η1 η2
  have hη : 0 < η := lt_min hη1 hη2
  let N : ℕ := max (max (max N1 N2) 5) N0
  refine ⟨k, η, hη, N, ?_⟩
  intro S hSN hnc hmel W0 W1 W2 W3 hW0S hW1S hW2S hW3S
    hdisj01 hdisj02 hdisj03 hdisj12 hdisj13 hdisj23
    hW0_card hW1_card hW2_card hW3_card
    A' hA'_card hA'_lines _ _ _ _
  have hSN12 : max N1 N2 ≤ S.card :=
    le_trans (le_trans (le_max_left (max N1 N2) 5) (le_max_left _ N0)) hSN
  have hSN1 : N1 ≤ S.card := le_trans (le_max_left N1 N2) hSN12
  have hSN2 : N2 ≤ S.card := le_trans (le_max_right N1 N2) hSN12
  have hS5 : 5 ≤ S.card :=
    le_trans (le_trans (le_max_right (max N1 N2) 5) (le_max_left _ N0)) hSN
  have hS1 : 1 ≤ S.card := by omega
  have hn_pos : (0 : ℝ) < (S.card : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hS1)
  have hSN0_real : (N0 : ℝ) ≤ (S.card : ℝ) :=
    Nat.cast_le.mpr (le_trans (le_max_right _ N0) hSN)
  have h4_lt_ρ0n : 4 < ρ0 * (S.card : ℝ) := by
    have hlt : 4 / ρ0 < (S.card : ℝ) :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hN0) hSN0_real
    have hmul := mul_lt_mul_of_pos_right hlt hρ0
    rw [div_mul_cancel₀ 4 (ne_of_gt hρ0)] at hmul
    linarith [show (S.card : ℝ) * ρ0 = ρ0 * (S.card : ℝ) by ring]
  have h2_lt_ρ'n : 2 < ρ' * (S.card : ℝ) := by
    have hlt : 2 / ρ' < (S.card : ℝ) :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hN0) hSN0_real
    have hmul := mul_lt_mul_of_pos_right hlt hρ'
    rw [div_mul_cancel₀ 2 (ne_of_gt hρ')] at hmul
    linarith [show (S.card : ℝ) * ρ' = ρ' * (S.card : ℝ) by ring]
  have hW0_ge2 : 2 ≤ W0.card := by
    have hρ0_W0 : ρ0 * (S.card : ℝ) ≤ (W0.card : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right hρ0_le_ρ (Nat.cast_nonneg _)) hW0_card
    by_contra hlt
    have hle1 : W0.card ≤ 1 := by omega
    have hle1_real : (W0.card : ℝ) ≤ ((1 : ℕ) : ℝ) := Nat.cast_le.mpr hle1
    push_cast at hle1_real
    linarith
  have hnot_top : ∀ L ∈ A', ∃ r0 : ℝ², r0 ∉ L := by
    intro L hL
    by_contra hall
    have hfilt_eq : W0.filter (fun p => p ∈ L) = W0 := by
      ext p
      simp only [Finset.mem_filter]
      refine ⟨fun h => h.1, fun hp => ⟨hp, ?_⟩⟩
      by_contra hpnot
      exact hall ⟨p, hpnot⟩
    have h1 := (hA'_lines L hL).2.1
    rw [hfilt_eq] at h1
    omega
  let W : Fin 4 → Finset ℝ² := fun r =>
    match r.1 with | 0 => W0 | 1 => W1 | 2 => W2 | _ => W3
  have hW_sub : ∀ r : Fin 4, W r ⊆ S := by
    intro r
    match r with
    | ⟨0, _⟩ => exact hW0S
    | ⟨1, _⟩ => exact hW1S
    | ⟨2, _⟩ => exact hW2S
    | ⟨3, _⟩ => exact hW3S
    | ⟨n + 4, hr⟩ => omega
  have hW_disj : ∀ i j : Fin 4, i ≠ j → Disjoint (W i) (W j) := by
    intro i j hij
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact False.elim (hij rfl)
    | ⟨0, _⟩, ⟨1, _⟩ => exact hdisj01
    | ⟨0, _⟩, ⟨2, _⟩ => exact hdisj02
    | ⟨0, _⟩, ⟨3, _⟩ => exact hdisj03
    | ⟨1, _⟩, ⟨0, _⟩ => exact hdisj01.symm
    | ⟨1, _⟩, ⟨1, _⟩ => exact False.elim (hij rfl)
    | ⟨1, _⟩, ⟨2, _⟩ => exact hdisj12
    | ⟨1, _⟩, ⟨3, _⟩ => exact hdisj13
    | ⟨2, _⟩, ⟨0, _⟩ => exact hdisj02.symm
    | ⟨2, _⟩, ⟨1, _⟩ => exact hdisj12.symm
    | ⟨2, _⟩, ⟨2, _⟩ => exact False.elim (hij rfl)
    | ⟨2, _⟩, ⟨3, _⟩ => exact hdisj23
    | ⟨3, _⟩, ⟨0, _⟩ => exact hdisj03.symm
    | ⟨3, _⟩, ⟨1, _⟩ => exact hdisj13.symm
    | ⟨3, _⟩, ⟨2, _⟩ => exact hdisj23.symm
    | ⟨3, _⟩, ⟨3, _⟩ => exact False.elim (hij rfl)
    | ⟨n + 4, hi⟩, _ => omega
    | _, ⟨n + 4, hj⟩ => omega
  obtain ⟨v, hv⟩ := exists_role_selectors W0 W1 W2 W3 A' (fun L hL => (hA'_lines L hL).2)
  have hv_S : ∀ r : Fin 4, ∀ L ∈ A', v r L ∈ S := fun r L hL =>
    hW_sub r (hv r L hL).1
  have hv_L : ∀ r : Fin 4, ∀ L ∈ A', v r L ∈ L := fun r L hL =>
    (hv r L hL).2.1
  have hv_ne : ∀ i j : Fin 4, i ≠ j → ∀ L ∈ A', v i L ≠ v j L := by
    intro i j hij L hL heq
    exact Finset.disjoint_left.mp (hW_disj i j hij) (hv i L hL).1 (heq ▸ (hv j L hL).1)
  have hv_pair_inj : ∀ i j : Fin 4, i ≠ j →
      ∀ L1 ∈ A', ∀ L2 ∈ A', v i L1 = v i L2 → v j L1 = v j L2 → L1 = L2 := by
    intro i j hij L1 hL1 L2 hL2 hi_eq hj_eq
    obtain ⟨r1, hr1⟩ := hnot_top L1 hL1
    obtain ⟨r2, hr2⟩ := hnot_top L2 hL2
    exact line_eq_of_two_mem hr1 hr2 (hv_ne i j hij L1 hL1)
      (hv_L i L1 hL1) (hv_L j L1 hL1) (hi_eq ▸ hv_L i L2 hL2) (hj_eq ▸ hv_L j L2 hL2)
  have hρ0_A' : ρ0 * (S.card : ℝ) ^ 2 ≤ (A'.card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right hρ0_le_ρ (pow_nonneg (Nat.cast_nonneg _) 2)) hA'_card
  obtain ⟨A_ob, hAob_sub, hAob_card, hAob_ne⟩ :=
    oblique_subset_of_dense_lines S hS1 A' ρ0 h4_lt_ρ0n hρ0_A' hnot_top
      (v 0) (v 1) (hv_S 0) (hv_L 0) (hv_L 1) (hv_ne 0 1 (by decide))
  let δ : AffineSubspace ℝ ℝ² → ℝ := fun L =>
    ((v 1 L).ofLp 0 - (v 0 L).ofLp 0) * ((v 1 L).ofLp 1 - (v 0 L).ofLp 1)
  let A_pos : Finset (AffineSubspace ℝ ℝ²) := A_ob.filter (fun L => 0 < δ L)
  let A_neg : Finset (AffineSubspace ℝ ℝ²) := A_ob.filter (fun L => δ L < 0)
  have hsign_split : α_sign * (S.card : ℝ) ^ 2 ≤ (A_pos.card : ℝ) ∨
      α_sign * (S.card : ℝ) ^ 2 ≤ (A_neg.card : ℝ) := by
    have hcov : A_ob ⊆ A_pos ∪ A_neg := by
      intro L hL
      have hne01 := hAob_ne L hL
      have hδ_ne : δ L ≠ 0 := mul_ne_zero
        (sub_ne_zero.mpr hne01.1.symm) (sub_ne_zero.mpr hne01.2.symm)
      simp only [A_pos, A_neg, Finset.mem_union, Finset.mem_filter]
      rcases lt_trichotomy (δ L) 0 with hlt | heq | hgt
      · exact Or.inr ⟨hL, hlt⟩
      · exact False.elim (hδ_ne heq)
      · exact Or.inl ⟨hL, hgt⟩
    have hnat : A_ob.card ≤ A_pos.card + A_neg.card :=
      le_trans (Finset.card_le_card hcov) (Finset.card_union_le A_pos A_neg)
    have hreal : (A_ob.card : ℝ) ≤ (A_pos.card : ℝ) + (A_neg.card : ℝ) := by
      have h := Nat.cast_le (α := ℝ).mpr hnat
      push_cast at h
      exact h
    by_cases hpos : α_sign * (S.card : ℝ) ^ 2 ≤ (A_pos.card : ℝ)
    · exact Or.inl hpos
    · right
      have hpos_lt : (A_pos.card : ℝ) < α_sign * (S.card : ℝ) ^ 2 := lt_of_not_ge hpos
      dsimp only [α_sign, α_ob] at hpos_lt ⊢
      linarith [show (ρ0 / 2 / 2) * (S.card : ℝ) ^ 2 + (ρ0 / 2 / 2) * (S.card : ℝ) ^ 2 =
        (ρ0 / 2) * (S.card : ℝ) ^ 2 by ring]
  have htwo_cuts :
      ∃ σ : Equiv.Perm (Fin 4), ∃ cx1 cx2 cx3 cy1 cy2 cy3 : ℝ,
      ∃ A4 : Finset (AffineSubspace ℝ ℝ²),
        A4 ⊆ A' ∧ α_y * (S.card : ℝ) ^ 2 ≤ (A4.card : ℝ) ∧
        (∀ L ∈ A4,
          (v (σ 0) L).ofLp 0 < cx1 ∧ cx1 ≤ (v (σ 1) L).ofLp 0 ∧
          (v (σ 1) L).ofLp 0 < cx2 ∧ cx2 ≤ (v (σ 2) L).ofLp 0 ∧
          (v (σ 2) L).ofLp 0 < cx3 ∧ cx3 ≤ (v (σ 3) L).ofLp 0) ∧
        ((∀ L ∈ A4,
            (v (σ 0) L).ofLp 1 < cy1 ∧ cy1 ≤ (v (σ 1) L).ofLp 1 ∧
            (v (σ 1) L).ofLp 1 < cy2 ∧ cy2 ≤ (v (σ 2) L).ofLp 1 ∧
            (v (σ 2) L).ofLp 1 < cy3 ∧ cy3 ≤ (v (σ 3) L).ofLp 1) ∨
          (∀ L ∈ A4,
            (v (σ 3) L).ofLp 1 < cy1 ∧ cy1 ≤ (v (σ 2) L).ofLp 1 ∧
            (v (σ 2) L).ofLp 1 < cy2 ∧ cy2 ≤ (v (σ 1) L).ofLp 1 ∧
            (v (σ 1) L).ofLp 1 < cy3 ∧ cy3 ≤ (v (σ 0) L).ofLp 1)) := by
    rcases hsign_split with hpos_card | hneg_card
    · have hApos_A' : A_pos ⊆ A' := (Finset.filter_subset _ A_ob).trans hAob_sub
      obtain ⟨σ, cx1, cx2, cx3, cy1, cy2, cy3, A4, hA4_pos, hA4_card, _, _, _, _, hA4_x, hA4_y⟩ :=
        two_cuts_of_pos_delta S hS1 A' A_pos hApos_A' α_sign α_y hα_sign rfl hpos_card
          hnot_top v hv_S hv_L hv_ne hv_pair_inj
          (fun L hL => hAob_ne L (Finset.mem_filter.mp hL).1)
          (fun L hL => (Finset.mem_filter.mp hL).2)
      exact ⟨σ, cx1, cx2, cx3, cy1, cy2, cy3, A4, hA4_pos.trans hApos_A', hA4_card,
        hA4_x, Or.inl hA4_y⟩
    · have hAneg_A' : A_neg ⊆ A' := (Finset.filter_subset _ A_ob).trans hAob_sub
      obtain ⟨σ, cx1, cx2, cx3, cy1, cy2, cy3, A4, hA4_neg, hA4_card, _, _, _, _, hA4_x, hA4_y⟩ :=
        two_cuts_of_neg_delta S hS1 A' A_neg hAneg_A' α_sign α_y hα_sign rfl hneg_card
          hnot_top v hv_S hv_L hv_ne hv_pair_inj
          (fun L hL => hAob_ne L (Finset.mem_filter.mp hL).1)
          (fun L hL => (Finset.mem_filter.mp hL).2)
      exact ⟨σ, cx1, cx2, cx3, cy1, cy2, cy3, A4, hA4_neg.trans hAneg_A', hA4_card,
        hA4_x, Or.inr hA4_y⟩
  obtain ⟨σ, cx1, cx2, cx3, cy1, cy2, cy3, A4, hA4_A', hA4_card, hA4_x, hA4_y⟩ := htwo_cuts
  obtain ⟨W0', W1', W2', W3', A'', hW0'_sub, hW1'_sub, hW2'_sub, hW3'_sub,
      hA''_A4, hA''_peel_card, hA''_unique, hA''_deg⟩ :=
    peel_four_roles ρ' (le_of_lt hρ') S.card
      (W0.card + W1.card + W2.card + W3.card) W0 W1 W2 W3 A4 rfl
      (fun L hL => (hA'_lines L (hA4_A' hL)).2)
  have hA''_A' : A'' ⊆ A' := hA''_A4.trans hA4_A'
  have hA''_half : (α_y / 2) * (S.card : ℝ) ^ 2 ≤ (A''.card : ℝ) := by
    have hm_nat : W0.card + W1.card + W2.card + W3.card ≤ 4 * S.card := by
      have h0 := Finset.card_le_card hW0S
      have h1 := Finset.card_le_card hW1S
      have h2 := Finset.card_le_card hW2S
      have h3 := Finset.card_le_card hW3S
      omega
    have hm_real : ((W0.card + W1.card + W2.card + W3.card : ℕ) : ℝ) ≤ 4 * (S.card : ℝ) := by
      calc ((W0.card + W1.card + W2.card + W3.card : ℕ) : ℝ)
          ≤ ((4 * S.card : ℕ) : ℝ) := Nat.cast_le.mpr hm_nat
        _ = 4 * (S.card : ℝ) := by push_cast; ring
    have hloss : ((W0.card + W1.card + W2.card + W3.card : ℕ) : ℝ) * (ρ' * (S.card : ℝ)) ≤
        (α_y / 2) * (S.card : ℝ) ^ 2 := by
      calc ((W0.card + W1.card + W2.card + W3.card : ℕ) : ℝ) * (ρ' * (S.card : ℝ))
          ≤ (4 * (S.card : ℝ)) * (ρ' * (S.card : ℝ)) :=
            mul_le_mul_of_nonneg_right hm_real
              (mul_nonneg (le_of_lt hρ') (Nat.cast_nonneg _))
        _ = (α_y / 2) * (S.card : ℝ) ^ 2 := by
            dsimp only [ρ']; ring
    calc (α_y / 2) * (S.card : ℝ) ^ 2
        = α_y * (S.card : ℝ) ^ 2 - (α_y / 2) * (S.card : ℝ) ^ 2 := by ring
      _ ≤ (A4.card : ℝ) -
            ((W0.card + W1.card + W2.card + W3.card : ℕ) : ℝ) * (ρ' * (S.card : ℝ)) :=
          sub_le_sub hA4_card hloss
      _ ≤ (A''.card : ℝ) := hA''_peel_card
  have hA''_card : ρ' * (S.card : ℝ) ^ 2 ≤ (A''.card : ℝ) := by
    have hle : ρ' * (S.card : ℝ) ^ 2 ≤ (α_y / 2) * (S.card : ℝ) ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Nat.cast_nonneg _) 2)
      dsimp only [ρ']; linarith
    exact le_trans hle hA''_half
  have hW0'_S : W0' ⊆ S := hW0'_sub.trans hW0S
  have hW1'_S : W1' ⊆ S := hW1'_sub.trans hW1S
  have hW2'_S : W2' ⊆ S := hW2'_sub.trans hW2S
  have hW3'_S : W3' ⊆ S := hW3'_sub.trans hW3S
  have hd01' : Disjoint W0' W1' := Finset.disjoint_left.mpr fun p h0 h1 =>
    Finset.disjoint_left.mp hdisj01 (hW0'_sub h0) (hW1'_sub h1)
  have hd02' : Disjoint W0' W2' := Finset.disjoint_left.mpr fun p h0 h2 =>
    Finset.disjoint_left.mp hdisj02 (hW0'_sub h0) (hW2'_sub h2)
  have hd03' : Disjoint W0' W3' := Finset.disjoint_left.mpr fun p h0 h3 =>
    Finset.disjoint_left.mp hdisj03 (hW0'_sub h0) (hW3'_sub h3)
  have hA''_not_top : ∀ L ∈ A'', ∃ r0 : ℝ², r0 ∉ L := fun L hL => hnot_top L (hA''_A' hL)
  have hW0'_card : ρ' * (S.card : ℝ) ≤ (W0'.card : ℝ) :=
    role_card_lower_bound S W0' W1' hS1 hW1'_S hd01' A'' ρ' hA''_card hA''_not_top
      (fun L hL => (hA''_unique L hL).1) (fun L hL => (hA''_unique L hL).2.1)
  have hW1'_card : ρ' * (S.card : ℝ) ≤ (W1'.card : ℝ) :=
    role_card_lower_bound S W1' W0' hS1 hW0'_S hd01'.symm A'' ρ' hA''_card hA''_not_top
      (fun L hL => (hA''_unique L hL).2.1) (fun L hL => (hA''_unique L hL).1)
  have hW2'_card : ρ' * (S.card : ℝ) ≤ (W2'.card : ℝ) :=
    role_card_lower_bound S W2' W0' hS1 hW0'_S hd02'.symm A'' ρ' hA''_card hA''_not_top
      (fun L hL => (hA''_unique L hL).2.2.1) (fun L hL => (hA''_unique L hL).1)
  have hW3'_card : ρ' * (S.card : ℝ) ≤ (W3'.card : ℝ) :=
    role_card_lower_bound S W3' W0' hS1 hW0'_S hd03'.symm A'' ρ' hA''_card hA''_not_top
      (fun L hL => (hA''_unique L hL).2.2.2) (fun L hL => (hA''_unique L hL).1)
  let W' : Fin 4 → Finset ℝ² := fun r =>
    match r.1 with | 0 => W0' | 1 => W1' | 2 => W2' | _ => W3'
  have hW'0 : W' 0 = W0' := rfl
  have hW'1 : W' 1 = W1' := rfl
  have hW'2 : W' 2 = W2' := rfl
  have hW'_sub_W : ∀ r : Fin 4, W' r ⊆ W r := by
    intro r
    match r with
    | ⟨0, _⟩ => exact hW0'_sub
    | ⟨1, _⟩ => exact hW1'_sub
    | ⟨2, _⟩ => exact hW2'_sub
    | ⟨3, _⟩ => exact hW3'_sub
    | ⟨n + 4, hr⟩ => omega
  have hW'_S_card : ∀ r : Fin 4, W' r ⊆ S ∧ ρ' * S.card ≤ (W' r).card := by
    intro r
    match r with
    | ⟨0, _⟩ => exact ⟨hW0'_S, hW0'_card⟩
    | ⟨1, _⟩ => exact ⟨hW1'_S, hW1'_card⟩
    | ⟨2, _⟩ => exact ⟨hW2'_S, hW2'_card⟩
    | ⟨3, _⟩ => exact ⟨hW3'_S, hW3'_card⟩
    | ⟨n + 4, hr⟩ => omega
  have hW'_disj : ∀ i j : Fin 4, i ≠ j → Disjoint (W' i) (W' j) := fun i j hij =>
    Finset.disjoint_left.mpr fun p hpi hpj =>
      Finset.disjoint_left.mp (hW_disj i j hij) (hW'_sub_W i hpi) (hW'_sub_W j hpj)
  have hA''_lines' : ∀ L ∈ A'', L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      ∀ r : Fin 4, ((W' r).filter (fun p => p ∈ L)).card = 1 := by
    intro L hL
    refine ⟨(hA'_lines L (hA''_A' hL)).1, fun r => ?_⟩
    have hu := hA''_unique L hL
    match r with
    | ⟨0, _⟩ => exact hu.1
    | ⟨1, _⟩ => exact hu.2.1
    | ⟨2, _⟩ => exact hu.2.2.1
    | ⟨3, _⟩ => exact hu.2.2.2
    | ⟨n + 4, hr⟩ => omega
  have hA''_deg' : ∀ r : Fin 4, ∀ p ∈ W' r,
      ρ' * S.card ≤ (A''.filter (fun L => p ∈ L)).card := by
    intro r
    match r with
    | ⟨0, _⟩ =>
      intro p hp
      exact hA''_deg p (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inl (Finset.mem_union.mpr (Or.inl hp))))))
    | ⟨1, _⟩ =>
      intro p hp
      exact hA''_deg p (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inl (Finset.mem_union.mpr (Or.inr hp))))))
    | ⟨2, _⟩ =>
      intro p hp
      exact hA''_deg p (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hp))))
    | ⟨3, _⟩ =>
      intro p hp
      exact hA''_deg p (Finset.mem_union.mpr (Or.inr hp))
    | ⟨n + 4, hr⟩ => omega
  have hsum0_raw : (∑ p ∈ W0', (A''.filter (fun L => p ∈ L)).card) = A''.card :=
    sum_role_degree_eq_card W0' A'' (fun L hL => (hA''_unique L hL).1)
  have hsum0' : (∑ p ∈ W' 0, (A''.filter (fun L => p ∈ L)).card) = A''.card := by
    rw [hW'0]
    exact hsum0_raw
  have hsum1' : (∑ p ∈ W' 1, (A''.filter (fun L => p ∈ L)).card) = A''.card := by
    rw [hW'1]
    exact sum_role_degree_eq_card W1' A'' (fun L hL => (hA''_unique L hL).2.1)
  have hpair_count' :
      (ρ' ^ 3 / 2) * (S.card : ℝ) ^ 3 ≤
        (((A'' ×ˢ A'').filter (fun P => P.1 ≠ P.2 ∧ ∃ p ∈ W' 0, p ∈ P.1 ∧ p ∈ P.2)).card : ℝ) := by
    rw [hW'0]
    exact role_zero_pair_count_lower_bound S W0' A'' ρ' hρ' hρ'_le_1 h2_lt_ρ'n hA''_card
      (fun L hL => (hA''_unique L hL).1)
      (fun p hp => by rw [← hW'0] at hp; exact hA''_deg' 0 p hp)
      hsum0_raw
  have hρ'n_pos : 0 < ρ' * (S.card : ℝ) := mul_pos hρ' hn_pos
  have hW'_ne : ∀ r : Fin 4, (W' r).Nonempty := by
    intro r
    have hpos_r : (0 : ℝ) < ((W' r).card : ℝ) :=
      lt_of_lt_of_le hρ'n_pos (hW'_S_card r).2
    exact Finset.card_pos.mp (Nat.cast_pos.mp hpos_r)
  have hW'_line : ∀ r : Fin 4, ∀ p ∈ W' r, ∃ L ∈ A4, p = v r L := by
    intro r p hp
    have hdeg_pos : (0 : ℝ) < ((A''.filter (fun L => p ∈ L)).card : ℝ) :=
      lt_of_lt_of_le hρ'n_pos (hA''_deg' r p hp)
    obtain ⟨L, hL_filt⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hdeg_pos)
    have hL' := Finset.mem_filter.mp hL_filt
    exact ⟨L, hA''_A4 hL'.1, (hv r L (hA''_A' hL'.1)).2.2 p (hW'_sub_W r hp) hL'.2⟩
  obtain ⟨ax, bx, ay, by_, hbox_mem, hx_sep, hy_sep_and_slope⟩ :=
    separated_boxes_of_cuts W' A4 v σ cx1 cx2 cx3 cy1 cy2 cy3 hW'_ne hW'_line hA4_x hA4_y
  have hsubgoal : ∃ B ⊆ A'', η * (S.card : ℝ) ^ 2 ≤ B.card ∧ ∃ K : Finset ℝˣ, K.card ≤ k ∧
      ∀ L1 ∈ B, ∀ L2 ∈ B, ∀ L3 ∈ B,
      ∀ x ∈ W' 0, ∀ y ∈ W' 1, ∀ z ∈ W' 2, ∀ w1 ∈ W' 2, ∀ w2 ∈ W' 1, ∀ w3 ∈ W' 0,
        x ∈ L1 → y ∈ L1 → w1 ∈ L1 → x ∈ L2 → w2 ∈ L2 → z ∈ L2 → w3 ∈ L3 → y ∈ L3 → z ∈ L3 →
      ∀ t1 t2 t3 : ℝ,
        w1 = (1 - t1) • x + t1 • y → z = (1 - t2) • x + t2 • w2 → z = (1 - t3) • w3 + t3 • y →
        ∃ u ∈ K, (u : ℝ) = (1 - t2) * (t1 / (1 - t1)) / t3 := by
    rcases hy_sep_and_slope with ⟨hy_ord, hslope_pos⟩ | ⟨hy_ord_rev, hslope_neg⟩
    · obtain ⟨B, hB_sub, hB_card1, K, hK_card1, hB_prop⟩ :=
        hN1_spec S hSN1 hnc hmel W' hW'_S_card hW'_disj
          A'' hA''_card hA''_lines' hA''_deg' hsum0' hsum1' hpair_count'
          ax bx ay by_ σ hbox_mem (fun i j hij => ⟨hx_sep i j hij, hy_ord i j hij⟩) hslope_pos
      exact ⟨B, hB_sub, le_trans (mul_le_mul_of_nonneg_right (min_le_left η1 η2)
        (pow_nonneg (Nat.cast_nonneg _) 2)) hB_card1,
        K, le_trans hK_card1 (le_max_left k1 k2), hB_prop⟩
    · obtain ⟨B, hB_sub, hB_card2, K, hK_card2, hB_prop⟩ :=
        hN2_spec S hSN2 hnc hmel W' hW'_S_card hW'_disj
          A'' hA''_card hA''_lines' hA''_deg' hsum0' hsum1' hpair_count'
          ax bx ay by_ σ hbox_mem (fun i j hij => ⟨hx_sep i j hij, hy_ord_rev i j hij⟩) hslope_neg
      exact ⟨B, hB_sub, le_trans (mul_le_mul_of_nonneg_right (min_le_right η1 η2)
        (pow_nonneg (Nat.cast_nonneg _) 2)) hB_card2,
        K, le_trans hK_card2 (le_max_right k1 k2), hB_prop⟩
  obtain ⟨B, hB_sub, hB_card, K, hK_card, hB_prop⟩ := hsubgoal
  refine ⟨B, hB_sub.trans hA''_A', hB_card, K, hK_card, ?_⟩
  intro L1 hL1 L2 hL2 L3 hL3 x hxW0 y hyW1 z hzW2 w1 hw1W2 w2 hw2W1 w3 hw3W0
    hxL1 hyL1 hw1L1 hxL2 hw2L2 hzL2 hw3L3 hyL3 hzL3 t1 t2 t3 ht1 ht2 ht3
  have hL1_A'' : L1 ∈ A'' := hB_sub hL1
  have hL2_A'' : L2 ∈ A'' := hB_sub hL2
  have hL3_A'' : L3 ∈ A'' := hB_sub hL3
  have hx' : x ∈ W' 0 := by
    rw [hW'0]
    exact mem_sub_of_unique_role hW0'_sub
      (hA'_lines L1 (hA''_A' hL1_A'')).2.1 (hA''_unique L1 hL1_A'').1 hxW0 hxL1
  have hy' : y ∈ W' 1 := by
    rw [hW'1]
    exact mem_sub_of_unique_role hW1'_sub
      (hA'_lines L1 (hA''_A' hL1_A'')).2.2.1 (hA''_unique L1 hL1_A'').2.1 hyW1 hyL1
  have hw1' : w1 ∈ W' 2 := by
    rw [hW'2]
    exact mem_sub_of_unique_role hW2'_sub
      (hA'_lines L1 (hA''_A' hL1_A'')).2.2.2.1 (hA''_unique L1 hL1_A'').2.2.1 hw1W2 hw1L1
  have hw2' : w2 ∈ W' 1 := by
    rw [hW'1]
    exact mem_sub_of_unique_role hW1'_sub
      (hA'_lines L2 (hA''_A' hL2_A'')).2.2.1 (hA''_unique L2 hL2_A'').2.1 hw2W1 hw2L2
  have hz' : z ∈ W' 2 := by
    rw [hW'2]
    exact mem_sub_of_unique_role hW2'_sub
      (hA'_lines L2 (hA''_A' hL2_A'')).2.2.2.1 (hA''_unique L2 hL2_A'').2.2.1 hzW2 hzL2
  have hw3' : w3 ∈ W' 0 := by
    rw [hW'0]
    exact mem_sub_of_unique_role hW0'_sub
      (hA'_lines L3 (hA''_A' hL3_A'')).2.1 (hA''_unique L3 hL3_A'').1 hw3W0 hw3L3
  exact hB_prop L1 hL1 L2 hL2 L3 hL3 x hx' y hy' z hz' w1 hw1' w2 hw2' w3 hw3'
    hxL1 hyL1 hw1L1 hxL2 hw2L2 hzL2 hw3L3 hyL3 hzL3 t1 t2 t3 ht1 ht2 ht3

end OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R2_H2_R1
