import OMAStatements.S_mo_117436
import Mathlib.Geometry.Euclidean.Inversion.ImageHyperplane
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-
Crux (Gibbons and Luo, arXiv:1307.5351, Theorem 3.1).
For every finite-dimensional real inner product space E, every affine subspace
A of E of direction dimension at most 3, every type K, and every function c
from the unit sphere of E to K, suppose that for every affine subspace B of E
of direction dimension at most 2, every finite set of colors attained by c on
the unit sphere in B has cardinality at most 3. Then every finite set of colors
attained by c on the unit sphere in A has cardinality at most 4.
-/

open Set Module
open scoped BigOperators Affine

namespace SphereColoring117436

private abbrev Sphere (E : Type*) [NormedAddCommGroup E] :=
  ↥(Metric.sphere (0 : E) 1)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Type*}

private theorem unit_norm (x : Sphere E) : ‖(x : E)‖ = 1 := by
  simpa using x.property

private def palette (c : Sphere E → K) (A : AffineSubspace ℝ E) : Set K :=
  {k | ∃ x : Sphere E, (x : E) ∈ A ∧ c x = k}

private def ColorBound (c : Sphere E → K) (A : AffineSubspace ℝ E) (k : ℕ) : Prop :=
  ∀ t : Finset K, (↑t : Set K) ⊆ palette c A → t.card ≤ k

private theorem palette_mono {c : Sphere E → K} {A B : AffineSubspace ℝ E}
    (h : A ≤ B) : palette c A ⊆ palette c B := by
  rintro k ⟨x, hx, rfl⟩
  exact ⟨x, h hx, rfl⟩

private theorem palette_eq_of_bound [DecidableEq K] {c : Sphere E → K}
    {A : AffineSubspace ℝ E} {t : Finset K} (ht : (↑t : Set K) ⊆ palette c A)
    (h : ColorBound c A t.card) : palette c A = ↑t := by
  refine Subset.antisymm (fun k hk ↦ ?_) ht
  by_contra hn
  have hle := h (insert k t) (by simpa using Set.insert_subset hk ht)
  rw [Finset.card_insert_of_notMem hn] at hle
  omega

private theorem affine_relation {ι : Type*} [Fintype ι] {x : ι → Sphere E}
    (hx : Function.Injective x) (h : ¬ AffineIndependent ℝ (fun i ↦ (x i : E))) :
    ∃ (w : ι → ℝ) (i j : ι), i ≠ j ∧ 0 < w i ∧ 0 < w j ∧
      (∑ k, w k) = 0 ∧ (∑ k, w k • (x k : E)) = 0 := by
  classical
  rw [affineIndependent_iff_of_fintype] at h
  push Not at h
  obtain ⟨w, hw, hsum, k, hk⟩ := h
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at hsum
  obtain ⟨i, _, hi⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero w hw
    ⟨k, Finset.mem_univ _, hk⟩
  have hsecond : ∃ j, i ≠ j ∧ 0 < w j := by
    by_contra! hn
    let d : ι → ℝ := fun j ↦ 1 - inner ℝ (x i : E) (x j : E)
    have hdi : d i = 0 := by simp [d, real_inner_self_eq_norm_sq, unit_norm]
    have hdp (j : ι) (hj : i ≠ j) : 0 < d j :=
      sub_pos.mpr ((inner_lt_one_iff_real_of_norm_eq_one (unit_norm _) (unit_norm _)).mpr
        (fun he ↦ hj (hx (Subtype.ext he))))
    have hzero : (∑ j, w j * d j) = 0 := by
      simp only [d, mul_sub, mul_one, Finset.sum_sub_distrib, hw, zero_sub, neg_eq_zero]
      simpa only [inner_sum, inner_smul_right, RCLike.conj_to_real, inner_zero_right]
        using congrArg (fun v : E ↦ inner ℝ (x i : E) v) hsum
    have hwneg : ∃ j, w j < 0 := by
      have hneg : ∑ j, -w j = 0 := by rw [Finset.sum_neg_distrib, hw, neg_zero]
      obtain ⟨j, _, hj⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero _ hneg
        ⟨i, Finset.mem_univ _, neg_ne_zero.mpr hi.ne'⟩
      exact ⟨j, by linarith⟩
    obtain ⟨j, hj⟩ := hwneg
    have hij : i ≠ j := by rintro rfl; linarith
    have hneg : (∑ j, w j * d j) < 0 := by
      apply Finset.sum_neg'
      · intro k _
        by_cases hik : i = k
        · subst k
          simp [hdi]
        · exact mul_nonpos_of_nonpos_of_nonneg (hn k hik) (hdp k hik).le
      · exact ⟨j, Finset.mem_univ _, mul_neg_of_neg_of_pos hj (hdp j hij)⟩
    linarith
  obtain ⟨j, hij, hj⟩ := hsecond
  exact ⟨w, i, j, hij, hi, hj, hw, hsum⟩

private theorem interior_chord {a b : Sphere E} (hab : a ≠ b)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ‖(1 - t) • (a : E) + t • (b : E)‖ < 1 := by
  have hball : StrictConvex ℝ (Metric.closedBall (0 : E) 1) :=
    strictConvex_closedBall ℝ 0 1
  have h := hball (x := (a : E)) (y := (b : E))
    (by simp [Metric.mem_closedBall, unit_norm])
    (by simp [Metric.mem_closedBall, unit_norm])
    (fun he ↦ hab (Subtype.ext he)) (sub_pos.mpr ht') ht (by ring)
  letI : Nontrivial E := ⟨⟨(a : E), (b : E), fun he ↦ hab (Subtype.ext he)⟩⟩
  rw [interior_closedBall' (0 : E) 1] at h
  simpa [Metric.mem_ball] using h

private theorem sphere_in_direction {m v : E} (hm : ‖m‖ < 1) (hv : v ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ ‖m + t • v‖ = 1 := by
  let b : ℝ := (2 + ‖m‖) / ‖v‖
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hb : 0 < b := div_pos (by positivity) hnv
  have hend : 1 ≤ ‖m + b • v‖ := by
    have htri : ‖b • v‖ ≤ ‖m + b • v‖ + ‖m‖ := by
      simpa using norm_sub_le (m + b • v) m
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb] at htri
    have : b * ‖v‖ = 2 + ‖m‖ := div_mul_cancel₀ _ hnv.ne'
    linarith
  have hcont : Continuous (fun t : ℝ ↦ ‖m + t • v‖) := by fun_prop
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hb.le hcont.continuousOn
    (show 1 ∈ Set.Icc ‖m + (0 : ℝ) • v‖ ‖m + b • v‖ by simpa using ⟨hm.le, hend⟩)
  refine ⟨t, lt_of_le_of_ne ht.1 ?_, he⟩
  intro heq
  subst t
  simp at he
  linarith

private theorem weighted_chord {ι : Type*} [Fintype ι] {x : ι → Sphere E}
    {i j : ι} (hij : i ≠ j) (hijx : x i ≠ x j) {w : ι → ℝ}
    (hi : 0 < w i) (hj : 0 < w j) (hw : (∑ k, w k) = 0)
    (hsum : (∑ k, w k • (x k : E)) = 0) {B : AffineSubspace ℝ E}
    (hB : (B : Set E).Nonempty)
    (hmem : ∀ k, k ≠ i → k ≠ j → (x k : E) ∈ B) :
    ∃ m ∈ B, m ∈ line[ℝ, (x i : E), (x j : E)] ∧ ‖m‖ < 1 := by
  classical
  obtain ⟨o, ho⟩ := hB
  let v : ι → E := fun k ↦ w k • ((x k : E) - o)
  have hv : (∑ k, v k) = 0 := by
    simp only [v, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, hsum,
      zero_smul, sub_zero]
  let s := (Finset.univ.erase i).erase j
  have hsumv : (∑ k ∈ s, v k) + v j + v i = 0 := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩),
      Finset.sum_erase_add _ _ (Finset.mem_univ _), hv]
  have hd : v i + v j ∈ B.direction := by
    have hz : (∑ k ∈ s, v k) ∈ B.direction := by
      apply Submodule.sum_mem
      intro k hk
      have hkj := Finset.ne_of_mem_erase hk
      have hki := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
      exact B.direction.smul_mem _ (B.vsub_mem_direction (hmem k hki hkj) ho)
    have he : v i + v j = -(∑ k ∈ s, v k) := by
      rw [eq_neg_iff_add_eq_zero]
      simpa [add_comm, add_left_comm, add_assoc] using hsumv
    rw [he]
    exact B.direction.neg_mem hz
  let u := w i + w j
  let t := w j / u
  have hu : 0 < u := add_pos hi hj
  have ht : 0 < t := div_pos hj hu
  have ht' : t < 1 := (div_lt_one hu).mpr (by dsimp [u]; linarith)
  let m := (1 - t) • (x i : E) + t • (x j : E)
  have hm : m - o = u⁻¹ • (v i + v j) := by
    have hit : u⁻¹ * w i = 1 - t := by dsimp [t]; field_simp; dsimp [u]; ring
    have hjt : u⁻¹ * w j = t := by dsimp [t]; rw [div_eq_mul_inv, mul_comm]
    simp only [v, smul_add, smul_smul, hit, hjt, smul_sub]
    dsimp [m]
    module
  refine ⟨m, ?_, ?_, interior_chord hijx ht ht'⟩
  · have hmo : m - o ∈ B.direction := hm ▸ B.direction.smul_mem u⁻¹ hd
    simpa using B.vadd_mem_of_mem_direction hmo ho
  · have he : m = t • ((x j : E) - (x i : E)) + (x i : E) := by
      dsimp [m]
      module
    rw [he]
    exact smul_vsub_vadd_mem_affineSpan_pair t (x i : E) (x j : E)

variable [FiniteDimensional ℝ E]

private theorem extend_direction (V : Submodule ℝ E) (k : ℕ)
    (hV : finrank ℝ V ≤ k) (hk : k ≤ finrank ℝ E) :
    ∃ W : Submodule ℝ E, V ≤ W ∧ finrank ℝ W = k := by
  induction k, hV using Nat.le_induction with
  | base => exact ⟨V, le_rfl, rfl⟩
  | succ k hle ih =>
    obtain ⟨W, hVW, hW⟩ := ih (by omega)
    obtain ⟨v, hv⟩ := W.exists_of_finrank_lt (by omega)
    have hnot : v ∉ W := by simpa using hv 1 one_ne_zero
    exact ⟨W ⊔ Submodule.span ℝ {v}, hVW.trans le_sup_left,
      (Submodule.finrank_sup_span_singleton hnot).trans (by omega)⟩

private theorem extend_section {A : AffineSubspace ℝ E} {a : E} (ha : a ∈ A) {k : ℕ}
    (hA : finrank ℝ A.direction ≤ k) (hk : k ≤ finrank ℝ E) :
    ∃ B : AffineSubspace ℝ E, A ≤ B ∧ finrank ℝ B.direction = k := by
  obtain ⟨W, hAW, hW⟩ := extend_direction A.direction k hA hk
  refine ⟨AffineSubspace.mk' a W, ?_, by rw [AffineSubspace.direction_mk', hW]⟩
  intro b hb
  exact hAW (A.vsub_mem_direction hb ha)

private theorem dimension_of_colors {c : Sphere E → K} {A : AffineSubspace ℝ E}
    (t : Finset K) (ht : (↑t : Set K) ⊆ palette c A)
    (hc : ∀ (x : t → Sphere E),
      Function.Injective (c ∘ x) → AffineIndependent ℝ (fun i ↦ (x i : E))) :
    t.card ≤ finrank ℝ A.direction + 1 := by
  classical
  choose x hx hcx using fun i : t ↦ ht i.property
  have hi := hc x (fun i j h ↦ Subtype.ext ((hcx i).symm.trans (h.trans (hcx j))))
  have hs : affineSpan ℝ (range fun i ↦ (x i : E)) ≤ A :=
    affineSpan_le.mpr (range_subset_iff.mpr hx)
  have hb := Submodule.finrank_mono (AffineSubspace.direction_le hs)
  rw [direction_affineSpan] at hb
  have hn := hi.card_le_finrank_succ
  rw [Fintype.card_coe] at hn
  omega

private noncomputable def coordSupport {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : AffineBasis ι ℝ E) (x : E) : Finset ι :=
  open Classical in Finset.univ.filter fun i ↦ b.coord i x ≠ 0

private theorem coordSupport_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : AffineBasis ι ℝ E) (x : E) : (coordSupport b x).Nonempty := by
  classical
  by_contra! h
  have hz (i : ι) : b.coord i x = 0 := by
    by_contra hi
    have hm : i ∈ coordSupport b x := by simp [coordSupport, hi]
    simp [h] at hm
  simpa [hz] using b.sum_coord_apply_eq_one x

private noncomputable def flagColor {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : AffineBasis ι ℝ E) (x : E) : ι :=
  (coordSupport b x).max' (coordSupport_nonempty b x)

private theorem flagColor_basis {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : AffineBasis ι ℝ E) (i : ι) : flagColor b (b i) = i := by
  classical
  have h := Finset.max'_mem _ (coordSupport_nonempty b (b i))
  change flagColor b (b i) ∈ coordSupport b (b i) at h
  simpa [coordSupport, b.coord_apply] using h

private theorem flagColor_independent {ι σ : Type*} [Fintype ι] [LinearOrder ι]
    (b : AffineBasis ι ℝ E) (x : σ → E) (hx : Function.Injective (flagColor b ∘ x)) :
    AffineIndependent ℝ x := by
  classical
  rw [affineIndependent_iff]
  intro s w hw hsum i hi
  by_contra hwi
  let t := s.filter fun j ↦ w j ≠ 0
  let z := t.image fun j ↦ flagColor b (x j)
  have hz : z.Nonempty := ⟨flagColor b (x i), Finset.mem_image.mpr
    ⟨i, Finset.mem_filter.mpr ⟨hi, hwi⟩, rfl⟩⟩
  let c := z.max' hz
  obtain ⟨j, hj, hjc⟩ := Finset.mem_image.mp (Finset.max'_mem z hz)
  obtain ⟨hjs, hjw⟩ := Finset.mem_filter.mp hj
  have hjcoord : b.coord c (x j) ≠ 0 := by
    have hm := Finset.max'_mem _ (coordSupport_nonempty b (x j))
    change flagColor b (x j) ∈ coordSupport b (x j) at hm
    rw [hjc] at hm
    simpa [coordSupport] using hm
  have hzsum : ∑ k ∈ s, w k * b.coord c (x k) = 0 := by
    have h := congrArg (b.coord c).linear hsum
    simp only [map_sum, map_smul, map_zero, smul_eq_mul] at h
    have he (k : σ) : (b.coord c).linear (x k) = b.coord c (x k) - b.coord c 0 := by
      simpa using (b.coord c).linearMap_vsub (x k) 0
    simpa only [he, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw,
      zero_mul, sub_zero] using h
  rw [Finset.sum_eq_single j] at hzsum
  · exact (mul_ne_zero hjw hjcoord) hzsum
  · intro k hks hkj
    by_cases hkw : w k = 0
    · simp [hkw]
    · have hkm : flagColor b (x k) ∈ z := Finset.mem_image.mpr
        ⟨k, Finset.mem_filter.mpr ⟨hks, hkw⟩, rfl⟩
      have hkle : flagColor b (x k) ≤ c := Finset.le_max' z _ hkm
      have hkc : flagColor b (x k) < c := lt_of_le_of_ne hkle
        (fun h ↦ hkj (hx (h.trans hjc.symm)))
      have hcoord : b.coord c (x k) = 0 := by
        by_contra hn
        have hm : c ∈ coordSupport b (x k) := by simp [coordSupport, hn]
        exact (not_le.mpr hkc) (Finset.le_max' _ _ hm)
      simp [hcoord]
  · exact fun hn ↦ (hn hjs).elim

private theorem chord_endpoints {B : AffineSubspace ℝ E} {m v : E}
    (hm : m ∈ B) (hn : ‖m‖ < 1) (hv : v ∈ B.direction) (hv₀ : v ≠ 0) :
    ∃ (p q : Sphere E), p ≠ q ∧ (p : E) ∈ B ∧ (q : E) ∈ B ∧
      (p : E) - m ∈ Submodule.span ℝ {v} ∧ (q : E) - m ∈ Submodule.span ℝ {v} ∧
      m ∈ line[ℝ, (p : E), (q : E)] := by
  obtain ⟨t, ht, htn⟩ := sphere_in_direction hn hv₀
  obtain ⟨s, hs, hsn⟩ := sphere_in_direction hn (neg_ne_zero.mpr hv₀)
  let p : Sphere E := ⟨m + t • v, by simpa using htn⟩
  let q : Sphere E := ⟨m + s • (-v), by simpa using hsn⟩
  have hp : (p : E) - m = t • v := by simp [p]
  have hq : (q : E) - m = (-s) • v := by simp [q, neg_smul]
  have hv' := Submodule.mem_span_singleton_self (R := ℝ) v
  refine ⟨p, q, ?_, ?_, ?_, hp ▸ (Submodule.span ℝ {v}).smul_mem t hv',
    hq ▸ (Submodule.span ℝ {v}).smul_mem (-s) hv', ?_⟩
  · intro h
    rw [h, hq] at hp
    have he : (t + s) • v = 0 := by rw [add_smul, ← hp, neg_smul, neg_add_cancel]
    exact (smul_ne_zero (add_pos ht hs).ne' hv₀) he
  · simpa [p, add_comm] using B.vadd_mem_of_mem_direction (B.direction.smul_mem t hv) hm
  · simpa [q, add_comm] using B.vadd_mem_of_mem_direction
      (B.direction.smul_mem s (B.direction.neg_mem hv)) hm
  · have h := smul_vsub_vadd_mem_affineSpan_pair (t / (t + s)) (p : E) (q : E)
    have hdiff : (q : E) - (p : E) = (-(t + s)) • v := by
      rw [← sub_sub_sub_cancel_right (q : E) (p : E) m, hp, hq]
      module
    change (t / (t + s)) • ((q : E) - (p : E)) + (p : E) ∈ _ at h
    rw [hdiff, smul_smul, mul_neg, div_mul_cancel₀ _ (add_pos ht hs).ne', neg_smul] at h
    simpa [p, add_comm m] using h

private theorem three_sphere_rank {p q z : Sphere E}
    (hpq : p ≠ q) (hpz : p ≠ z) (hqz : q ≠ z) :
    2 ≤ finrank ℝ (affineSpan ℝ ({(p : E), (q : E), (z : E)} : Set E)).direction := by
  rw [direction_affineSpan]
  by_contra! h
  have hcol := collinear_iff_finrank_le_one.mpr (show
    finrank ℝ (vectorSpan ℝ ({(p : E), (q : E), (z : E)} : Set E)) ≤ 1 by omega)
  have hzl : (z : E) ∈ line[ℝ, (p : E), (q : E)] :=
    hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp)
      (fun he ↦ hpq (Subtype.ext he))
  let s : EuclideanGeometry.Sphere E := ⟨0, 1⟩
  have hps : (p : E) ∈ s := p.property
  have hqs : (q : E) ∈ s := q.property
  have hzs : (z : E) ∈ s := z.property
  obtain he | hqe := (s.eq_or_eq_secondInter_iff_mem_of_mem_affineSpan_pair hps
    (right_mem_affineSpan_pair ℝ (p : E) (q : E))).mpr hqs
  · exact hpq (Subtype.ext he.symm)
  obtain he | hze := (s.eq_or_eq_secondInter_iff_mem_of_mem_affineSpan_pair hps hzl).mpr hzs
  · exact hpz (Subtype.ext he.symm)
  exact hqz (Subtype.ext (hqe.trans hze.symm))

private theorem intersect_sections {A B C : AffineSubspace ℝ E} {m : E}
    (hBA : B ≤ A) (hCA : C ≤ A) (hmB : m ∈ B) (hmC : m ∈ C) (hm : ‖m‖ < 1)
    (h : finrank ℝ A.direction < finrank ℝ B.direction + finrank ℝ C.direction) :
    ∃ p : Sphere E, (p : E) ∈ B ∧ (p : E) ∈ C := by
  have hle := Submodule.finrank_mono
    (sup_le (AffineSubspace.direction_le hBA) (AffineSubspace.direction_le hCA))
  have hd := Submodule.finrank_sup_add_finrank_inf_eq B.direction C.direction
  have hpos : 0 < finrank ℝ (B ⊓ C).direction := by
    rw [AffineSubspace.direction_inf_of_mem hmB hmC]
    omega
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  obtain ⟨t, _, ht⟩ := sphere_in_direction hm (fun he ↦ hv (Subtype.ext he))
  let p : Sphere E := ⟨m + t • (v : E), by simpa using ht⟩
  have hmem : (p : E) ∈ B ⊓ C := by
    simpa [p, add_comm m] using
      (B ⊓ C).vadd_mem_of_mem_direction ((B ⊓ C).direction.smul_mem t v.property)
        (show m ∈ B ⊓ C from ⟨hmB, hmC⟩)
  exact ⟨p, hmem⟩

private def colorHull {ι : Type*} (x : ι → Sphere E) (t : Finset ι) :
    AffineSubspace ℝ E := affineSpan ℝ ((fun i ↦ (x i : E)) '' (t : Set ι))

private theorem mem_colorHull {ι : Type*} {x : ι → Sphere E} {t : Finset ι}
    {i : ι} (hi : i ∈ t) : (x i : E) ∈ colorHull x t :=
  mem_affineSpan ℝ ⟨i, hi, rfl⟩

private theorem colorHull_le {ι : Type*} {x : ι → Sphere E} {t : Finset ι}
    {A : AffineSubspace ℝ E} (hx : ∀ i, (x i : E) ∈ A) : colorHull x t ≤ A :=
  affineSpan_le.mpr (by rintro _ ⟨i, _, rfl⟩; exact hx i)

private theorem colorHull_rank {ι : Type*} (x : ι → Sphere E) (t : Finset ι)
    {k : ℕ} (ht : t.card = k + 1) : finrank ℝ (colorHull x t).direction ≤ k := by
  classical
  rw [colorHull, direction_affineSpan, ← Finset.coe_image]
  exact finrank_vectorSpan_image_finset_le ℝ (fun i ↦ (x i : E)) t ht

private theorem colorHull_palette {ι : Type*} [DecidableEq K] (c : Sphere E → K)
    (x : ι → Sphere E) (t : Finset ι) :
    ↑(t.image (c ∘ x)) ⊆ palette c (colorHull x t) := by
  intro k hk
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
  exact ⟨x i, mem_colorHull hi, rfl⟩

private theorem affine_adjoin_rank (B : AffineSubspace ℝ E) (z : E) :
    finrank ℝ (affineSpan ℝ (insert z (B : Set E))).direction ≤ finrank ℝ B.direction + 1 := by
  rw [direction_affineSpan]
  exact finrank_vectorSpan_insert_le B z

private theorem rank_of_saturated_section [DecidableEq K] {c : Sphere E → K}
    {B : AffineSubspace ℝ E} {k : ℕ}
    (hb : ∀ C : AffineSubspace ℝ E, finrank ℝ C.direction ≤ k → ColorBound c C (k + 1))
    (hB : finrank ℝ B.direction ≤ k)
    {t : Finset K} (ht : (↑t : Set K) ⊆ palette c B) (htk : t.card = k + 1)
    (z : Sphere E) (hz : c z ∉ t) : finrank ℝ B.direction = k := by
  by_contra! h
  let C := affineSpan ℝ (insert (z : E) (B : Set E))
  have hC : finrank ℝ C.direction ≤ k := (affine_adjoin_rank B z).trans (by omega)
  have hBC : B ≤ C := fun p hp ↦ mem_affineSpan ℝ (Set.mem_insert_of_mem _ hp)
  have hzC : c z ∈ palette c C := ⟨z, mem_affineSpan ℝ (Set.mem_insert _ _), rfl⟩
  have hpal : (↑(insert (c z) t) : Set K) ⊆ palette c C := by
    simpa using Set.insert_subset hzC (ht.trans (palette_mono hBC))
  have hle := hb C hC _ hpal
  rw [Finset.card_insert_of_notMem hz] at hle
  omega

private theorem card_four [DecidableEq K] {a b c d : K}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset K).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd]),
    Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]

private theorem crossing_plane {c : Sphere E → K} {A B : AffineSubspace ℝ E}
    (hc : ∀ C : AffineSubspace ℝ E, finrank ℝ C.direction ≤ 2 → ColorBound c C 3)
    (hBA : B ≤ A) {x y : Sphere E} (hx : (x : E) ∈ A) (hy : (y : E) ∈ A)
    (hxy : c x ≠ c y) (hxb : c x ∉ palette c B) (hyb : c y ∉ palette c B)
    {m : E} (hmB : m ∈ B) (hmL : m ∈ line[ℝ, (x : E), (y : E)]) (hm : ‖m‖ < 1)
    (hB : 0 < finrank ℝ B.direction) :
    ∃ (P : AffineSubspace ℝ E) (p q : Sphere E), P ≤ A ∧ finrank ℝ P.direction ≤ 2 ∧
      (x : E) ∈ P ∧ (y : E) ∈ P ∧ (p : E) ∈ P ∧ (q : E) ∈ P ∧ p ≠ q ∧
      (p : E) ∈ B ∧ (q : E) ∈ B ∧ c p = c q ∧ m ∈ line[ℝ, (p : E), (q : E)] := by
  classical
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hB
  obtain ⟨p, q, hpq, hpB, hqB, hpv, hqv, hmPQ⟩ :=
    chord_endpoints hmB hm v.property (fun he ↦ hv (Subtype.ext he))
  let L := line[ℝ, (x : E), (y : E)]
  let U := Submodule.span ℝ {(v : E)}
  let P := AffineSubspace.mk' m (L.direction ⊔ U)
  have hPd : finrank ℝ P.direction ≤ 2 := by
    rw [AffineSubspace.direction_mk']
    have hL : finrank ℝ L.direction ≤ 1 := by
      rw [direction_affineSpan]
      exact (collinear_pair ℝ _ _).finrank_le_one
    have hU : finrank ℝ U = 1 :=
      finrank_span_singleton (fun he ↦ hv (Subtype.ext he))
    have hd := Submodule.finrank_sup_add_finrank_inf_eq L.direction U
    omega
  have hLA : L ≤ A := affineSpan_pair_le_of_mem_of_mem hx hy
  have hPA : P ≤ A := by
    intro z hz
    have hdir : L.direction ⊔ U ≤ A.direction :=
      sup_le (AffineSubspace.direction_le hLA)
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          (AffineSubspace.direction_le hBA v.property)))
    have hvz : z -ᵥ m ∈ A.direction := hdir (AffineSubspace.mem_mk'.mp hz)
    simpa only [vsub_vadd] using A.vadd_mem_of_mem_direction hvz (hBA hmB)
  have hLU : L.direction ≤ L.direction ⊔ U := le_sup_left
  have hUU : U ≤ L.direction ⊔ U := le_sup_right
  have hLP : L ≤ P := fun z hz ↦ AffineSubspace.mem_mk'.mpr
    (hLU (L.vsub_mem_direction hz hmL))
  have hxP := hLP (left_mem_affineSpan_pair ℝ (x : E) (y : E))
  have hyP := hLP (right_mem_affineSpan_pair ℝ (x : E) (y : E))
  have hpP : (p : E) ∈ P := AffineSubspace.mem_mk'.mpr (hUU hpv)
  have hqP : (q : E) ∈ P := AffineSubspace.mem_mk'.mpr (hUU hqv)
  have hxp : c x ≠ c p := fun h ↦ hxb ⟨p, hpB, h.symm⟩
  have hxq : c x ≠ c q := fun h ↦ hxb ⟨q, hqB, h.symm⟩
  have hyp : c y ≠ c p := fun h ↦ hyb ⟨p, hpB, h.symm⟩
  have hyq : c y ≠ c q := fun h ↦ hyb ⟨q, hqB, h.symm⟩
  have hsame : c p = c q := by
    by_contra! h
    have hle := hc P hPd {c x, c y, c p, c q} (by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
        Set.singleton_subset_iff]
      exact ⟨⟨x, hxP, rfl⟩, ⟨y, hyP, rfl⟩, ⟨p, hpP, rfl⟩, ⟨q, hqP, rfl⟩⟩)
    rw [card_four hxy hxp hxq hyp hyq h] at hle
    omega
  exact ⟨P, p, q, hPA, hPd, hxP, hyP, hpP, hqP, hpq, hpB, hqB, hsame, hmPQ⟩

private structure Crossing (c : Sphere E → K) (A : AffineSubspace ℝ E)
    (t : Finset K) (x : t → Sphere E) where
  i : t
  j : t
  indices_ne : i ≠ j
  lower : AffineSubspace ℝ E
  plane : AffineSubspace ℝ E
  lower_le : lower ≤ A
  plane_le : plane ≤ A
  lower_rank : finrank ℝ lower.direction ≤ t.card - 3
  plane_rank : finrank ℝ plane.direction ≤ 2
  lower_palette : ∀ k, k ∈ palette c lower ↔ k ∈ t ∧ k ≠ i.val ∧ k ≠ j.val
  x_mem : (x i : E) ∈ plane
  y_mem : (x j : E) ∈ plane
  p : Sphere E
  q : Sphere E
  endpoints_ne : p ≠ q
  p_mem : (p : E) ∈ plane
  q_mem : (q : E) ∈ plane
  p_lower : (p : E) ∈ lower
  q_lower : (q : E) ∈ lower
  same_color : c p = c q
  m : E
  m_inside : ‖m‖ < 1
  m_xy : m ∈ line[ℝ, (x i : E), (x j : E)]
  m_pq : m ∈ line[ℝ, (p : E), (q : E)]

private theorem find_crossing {c : Sphere E → K} {A : AffineSubspace ℝ E}
    (hc : ∀ C : AffineSubspace ℝ E, finrank ℝ C.direction ≤ 2 → ColorBound c C 3)
    {k : ℕ} (hk : 2 ≤ k)
    (hb : ∀ C : AffineSubspace ℝ E, finrank ℝ C.direction ≤ k → ColorBound c C (k + 1))
    (hA : finrank ℝ A.direction ≤ k + 1) {t : Finset K} (ht : t.card = k + 3)
    (x : t → Sphere E) (hx : ∀ i, (x i : E) ∈ A) (hcx : ∀ i, c (x i) = i.val) :
    Nonempty (Crossing c A t x) := by
  classical
  have hxi : Function.Injective x := fun i j h ↦
    Subtype.ext ((hcx i).symm.trans ((congrArg c h).trans (hcx j)))
  have hdep : ¬ AffineIndependent ℝ (fun i ↦ (x i : E)) := by
    intro hi
    have hle := hi.card_le_finrank_succ
    rw [Fintype.card_coe, ht] at hle
    have hs : affineSpan ℝ (range fun i ↦ (x i : E)) ≤ A :=
      affineSpan_le.mpr (range_subset_iff.mpr hx)
    have hd := Submodule.finrank_mono (AffineSubspace.direction_le hs)
    rw [direction_affineSpan] at hd
    omega
  obtain ⟨w, i, j, hij, hi, hj, hw, hsum⟩ := affine_relation hxi hdep
  let u := ((Finset.univ : Finset t).erase i).erase j
  have hju : j ∈ (Finset.univ : Finset t).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  have huc : u.card = k + 1 := by
    change (((Finset.univ : Finset t).erase i).erase j).card = k + 1
    rw [Finset.card_erase_of_mem hju, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_coe, ht]
    omega
  let B := colorHull x u
  have hBA : B ≤ A := colorHull_le hx
  have hB : finrank ℝ B.direction ≤ k := colorHull_rank x u huc
  let r := u.image (c ∘ x)
  have hrc : r.card = k + 1 := by
    rw [Finset.card_image_of_injective]
    · exact huc
    · exact fun a b h ↦ Subtype.ext ((hcx a).symm.trans (h.trans (hcx b)))
  have hr : (↑r : Set K) ⊆ palette c B := colorHull_palette c x u
  have hpal : palette c B = (↑r : Set K) :=
    palette_eq_of_bound hr (by rw [hrc]; exact hb B hB)
  have hpal' (a : K) : a ∈ palette c B ↔ a ∈ t ∧ a ≠ i.val ∧ a ≠ j.val := by
    rw [hpal]
    change a ∈ r ↔ _
    simp only [r, u, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
      Function.comp_apply, hcx]
    constructor
    · rintro ⟨b, ⟨hbj, hbi⟩, rfl⟩
      exact ⟨b.property, fun h ↦ hbi (Subtype.ext h), fun h ↦ hbj (Subtype.ext h)⟩
    · rintro ⟨ha, hai, haj⟩
      exact ⟨⟨a, ha⟩, ⟨fun h ↦ haj (congrArg Subtype.val h),
        fun h ↦ hai (congrArg Subtype.val h)⟩, rfl⟩
  have hxiB : c (x i) ∉ palette c B := fun h ↦ ((hpal' _).mp h).2.1 (hcx i)
  have hxjB : c (x j) ∉ palette c B := fun h ↦ ((hpal' _).mp h).2.2 (hcx j)
  have hBdim := rank_of_saturated_section hb hB hr hrc (x i)
    (fun h ↦ hxiB (hr h))
  obtain ⟨l, hl⟩ := Finset.card_pos.mp (by omega : 0 < u.card)
  obtain ⟨m, hmB, hmL, hm⟩ := weighted_chord hij (fun h ↦ hij (hxi h)) hi hj hw hsum
    ⟨(x l : E), mem_colorHull hl⟩ (fun a hai haj ↦ mem_colorHull
      (Finset.mem_erase.mpr ⟨haj, Finset.mem_erase.mpr ⟨hai, Finset.mem_univ _⟩⟩))
  have hcolors : c (x i) ≠ c (x j) := fun h ↦
    hij (Subtype.ext ((hcx i).symm.trans (h.trans (hcx j))))
  obtain ⟨P, p, q, hPA, hPd, hxP, hyP, hpP, hqP, hpq, hpB, hqB, he, hmPQ⟩ :=
    crossing_plane hc hBA (hx i) (hx j) hcolors hxiB hxjB hmB hmL hm (by omega)
  exact ⟨⟨i, j, hij, B, P, hBA, hPA, (by omega), hPd, hpal', hxP, hyP, p, q, hpq,
    hpP, hqP, hpB, hqB, he, m, hm, hmL, hmPQ⟩⟩

private noncomputable def stereographicSection (q : Sphere E) (A : AffineSubspace ℝ E) :
    AffineSubspace ℝ E :=
  A ⊓ AffineSubspace.perpBisector (q : E) (EuclideanGeometry.inversion (q : E) 1 0)

private theorem inversion_mem_stereographicSection (q : Sphere E) {A : AffineSubspace ℝ E}
    (hq : (q : E) ∈ A) (x : E) :
    EuclideanGeometry.inversion (q : E) 1 x ∈ stereographicSection q A ↔
      x ∈ A ∧ ‖x‖ = 1 ∧ x ≠ (q : E) := by
  have hq0 : (0 : E) ≠ q := by
    intro h
    have hn := unit_norm q
    rw [← h, norm_zero] at hn
    exact zero_ne_one hn
  have hmem : EuclideanGeometry.inversion (q : E) 1 x ∈ A ↔ x ∈ A := by
    have hmap := EuclideanGeometry.mapsTo_inversion_affineSubspace_of_mem (R := (1 : ℝ)) hq
    change EuclideanGeometry.inversion (q : E) 1 x ∈ (A : Set E) ↔ x ∈ (A : Set E)
    refine ⟨fun h ↦ ?_, fun h ↦ hmap h⟩
    simpa only [EuclideanGeometry.inversion_inversion (q : E) one_ne_zero] using hmap h
  change (EuclideanGeometry.inversion (q : E) 1 x ∈ A ∧
    EuclideanGeometry.inversion (q : E) 1 x ∈
      AffineSubspace.perpBisector (q : E) (EuclideanGeometry.inversion (q : E) 1 0)) ↔ _
  rw [hmem, EuclideanGeometry.inversion_mem_perpBisector_inversion_iff' one_ne_zero hq0,
    dist_zero_right, dist_zero_left, unit_norm]

private theorem stereographicSection_rank (q p : Sphere E) {A : AffineSubspace ℝ E}
    (hq : (q : E) ∈ A) (hp : (p : E) ∈ A) (hne : p ≠ q) :
    finrank ℝ (stereographicSection q A).direction < finrank ℝ A.direction := by
  have hp' := (inversion_mem_stereographicSection q hq p).mpr
    ⟨hp, unit_norm p, fun h ↦ hne (Subtype.ext h)⟩
  have hq' : (q : E) ∉ stereographicSection q A := by
    simpa only [EuclideanGeometry.inversion_self] using
      (show EuclideanGeometry.inversion (q : E) 1 (q : E) ∉ stereographicSection q A from
        fun h ↦ ((inversion_mem_stereographicSection q hq q).mp h).2.2 rfl)
  apply Submodule.finrank_lt_finrank_of_lt
  apply AffineSubspace.direction_lt_of_nonempty _ ⟨_, hp'⟩
  exact lt_of_le_not_ge inf_le_left (fun h ↦ hq' (h hq))

private theorem inversion_circle_equation (q x : Sphere E) (h : x ≠ q)
    (o : E) (R : ℝ) :
    ‖EuclideanGeometry.inversion (q : E) 1 (x : E) - o‖ ^ 2 = R ↔
      2 * inner ℝ ((o - (q : E)) - (R - ‖o - (q : E)‖ ^ 2) • (q : E))
        ((x : E) - (q : E)) = 1 := by
  let z : E := (x : E) - (q : E)
  let b : E := o - (q : E)
  have hz : z ≠ 0 := sub_ne_zero.mpr (fun he ↦ h (Subtype.ext he))
  have hd : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hunit : ‖z‖ ^ 2 = -2 * inner ℝ (q : E) z := by
    dsimp [z]
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq,
      unit_norm x, unit_norm q, real_inner_comm (x : E) (q : E)]
    ring
  have hi : EuclideanGeometry.inversion (q : E) 1 (x : E) - o =
      (1 / ‖z‖) ^ 2 • z - b := by
    have he := EuclideanGeometry.inversion_vsub_center (q : E) 1 (x : E)
    change EuclideanGeometry.inversion (q : E) 1 (x : E) - (q : E) =
      (1 / dist (x : E) (q : E)) ^ 2 • z at he
    rw [dist_eq_norm] at he
    rw [← sub_sub_sub_cancel_right (EuclideanGeometry.inversion (q : E) 1 (x : E)) o
      (q : E), he]
  rw [hi, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg (1 / ‖z‖)), real_inner_smul_left, real_inner_comm b z]
  change
    ((1 / ‖z‖) ^ 2 * ‖z‖) ^ 2 - 2 * ((1 / ‖z‖) ^ 2 * inner ℝ b z) + ‖b‖ ^ 2 = R ↔
      2 * inner ℝ (b - (R - ‖b‖ ^ 2) • (q : E)) z = 1
  have hinner : inner ℝ (b - (R - ‖b‖ ^ 2) • (q : E)) z =
      inner ℝ b z - (R - ‖b‖ ^ 2) * inner ℝ (q : E) z := by
    simp only [inner_sub_left, real_inner_smul_left]
  rw [hinner]
  have heq :
      ((1 / ‖z‖) ^ 2 * ‖z‖) ^ 2 - 2 * ((1 / ‖z‖) ^ 2 * inner ℝ b z) + ‖b‖ ^ 2 - R =
        (1 - (2 * inner ℝ b z + (R - ‖b‖ ^ 2) * ‖z‖ ^ 2)) / ‖z‖ ^ 2 := by
    field_simp [hd]
    <;> ring
  rw [← sub_eq_zero, heq, div_eq_zero_iff]
  simp only [pow_ne_zero _ hd, or_false]
  rw [hunit]
  constructor <;> intro hh <;> linarith

private theorem inversion_circle_section (q : Sphere E) {A : AffineSubspace ℝ E}
    (hq : (q : E) ∈ A) (o : E) (R : ℝ)
    (hn : ∃ x : Sphere E, (x : E) ∈ A ∧ x ≠ q ∧
      ‖EuclideanGeometry.inversion (q : E) 1 (x : E) - o‖ ^ 2 = R) :
    ∃ B : AffineSubspace ℝ E, B ≤ A ∧ finrank ℝ B.direction < finrank ℝ A.direction ∧
      ∀ x : Sphere E, (x : E) ∈ B ↔ (x : E) ∈ A ∧ x ≠ q ∧
        ‖EuclideanGeometry.inversion (q : E) 1 (x : E) - o‖ ^ 2 = R := by
  let v := (o - (q : E)) - (R - ‖o - (q : E)‖ ^ 2) • (q : E)
  let L : E →ₗ[ℝ] ℝ := (2 : ℝ) • (innerSL ℝ v).toLinearMap
  let F : E →ᵃ[ℝ] ℝ :=
    L.toAffineMap.comp (AffineEquiv.constVAdd ℝ E (-(q : E))).toAffineMap
  let B := A ⊓ (affineSpan ℝ ({1} : Set ℝ)).comap F
  have he (y : E) : y ∈ B ↔ y ∈ A ∧ 2 * inner ℝ v (y - (q : E)) = 1 := by
    change (y ∈ A ∧ F y ∈ affineSpan ℝ ({1} : Set ℝ)) ↔ _
    rw [AffineSubspace.mem_affineSpan_singleton]
    change (_ ∧ (2 : ℝ) * inner ℝ v (-(q : E) + y) = 1) ↔ _
    rw [← sub_eq_neg_add]
  have hq' : (q : E) ∉ B := by simp [he]
  have hx (x : Sphere E) : (x : E) ∈ B ↔ (x : E) ∈ A ∧ x ≠ q ∧
      ‖EuclideanGeometry.inversion (q : E) 1 (x : E) - o‖ ^ 2 = R := by
    by_cases h : x = q
    · subst x
      simp [hq']
    · rw [he, inversion_circle_equation q x h]
      simp [h, v]
  obtain ⟨x, hxA⟩ := hn
  have hBA : B ≤ A := inf_le_left
  refine ⟨B, hBA, Submodule.finrank_lt_finrank_of_lt
    (AffineSubspace.direction_lt_of_nonempty ?_ ⟨x, (hx x).mpr hxA⟩), hx⟩
  exact lt_of_le_not_ge hBA (fun h ↦ hq' (h hq))

private structure SphereChart (A : AffineSubspace ℝ E) where
  q : Sphere E
  p : Sphere E
  hq : (q : E) ∈ A
  hp : (p : E) ∈ A
  hpq : p ≠ q

namespace SphereChart

variable {A : AffineSubspace ℝ E} (s : SphereChart A)

private noncomputable abbrev sectionDir := (stereographicSection s.q A).direction

private noncomputable def inv : E → E := EuclideanGeometry.inversion (s.q : E) 1

private theorem inv_inv (z : E) : s.inv (s.inv z) = z :=
  EuclideanGeometry.inversion_inversion _ one_ne_zero _

private theorem inv_injective : Function.Injective s.inv :=
  fun x y h ↦ by rw [← s.inv_inv x, h, s.inv_inv]

private noncomputable def origin : E := s.inv s.p

private theorem origin_mem : s.origin ∈ stereographicSection s.q A :=
  (inversion_mem_stereographicSection s.q s.hq _).mpr
    ⟨s.hp, unit_norm _, fun h ↦ s.hpq (Subtype.ext h)⟩

private theorem ofPlane_mem (v : s.sectionDir) :
    s.inv ((v : E) + s.origin) ∈ A ∧ ‖s.inv ((v : E) + s.origin)‖ = 1 ∧
      s.inv ((v : E) + s.origin) ≠ (s.q : E) := by
  apply (inversion_mem_stereographicSection s.q s.hq _).mp
  change s.inv (s.inv ((v : E) + s.origin)) ∈ _
  rw [s.inv_inv]
  exact (stereographicSection s.q A).vadd_mem_of_mem_direction v.property s.origin_mem

private noncomputable def ofPlane (v : s.sectionDir) : Sphere E :=
  ⟨s.inv ((v : E) + s.origin), by simpa using (s.ofPlane_mem v).2.1⟩

private theorem ofPlane_invert (v : s.sectionDir) :
    s.inv (s.ofPlane v : E) = (v : E) + s.origin := s.inv_inv _

private theorem ofPlane_ne_pole (v : s.sectionDir) : s.ofPlane v ≠ s.q :=
  fun h ↦ (s.ofPlane_mem v).2.2 (congrArg Subtype.val h)

private theorem ofPlane_zero : s.ofPlane 0 = s.p := by
  apply Subtype.ext
  change s.inv (0 + s.origin) = (s.p : E)
  rw [zero_add, origin, s.inv_inv]

private theorem ofPlane_injective : Function.Injective s.ofPlane := by
  intro v w h
  have he := congrArg (fun p : Sphere E ↦ s.inv p) h
  rw [s.ofPlane_invert, s.ofPlane_invert] at he
  exact Subtype.ext (add_right_cancel he)

private noncomputable def toPlane (p : Sphere E) (hp : (p : E) ∈ A) (hpq : p ≠ s.q) :
    s.sectionDir :=
  ⟨s.inv p - s.origin, (stereographicSection s.q A).vsub_mem_direction
    ((inversion_mem_stereographicSection s.q s.hq _).mpr
      ⟨hp, unit_norm _, fun h ↦ hpq (Subtype.ext h)⟩) s.origin_mem⟩

private theorem ofPlane_toPlane (p : Sphere E) (hp : (p : E) ∈ A) (hpq : p ≠ s.q) :
    s.ofPlane (s.toPlane p hp hpq) = p := by
  apply Subtype.ext
  change s.inv (s.inv p - s.origin + s.origin) = (p : E)
  rw [sub_add_cancel, s.inv_inv]

private theorem sectionDir_rank (hA : finrank ℝ A.direction ≤ 3) :
    finrank ℝ s.sectionDir ≤ 2 := by
  have h := stereographicSection_rank s.q s.p s.hq s.hp s.hpq
  change finrank ℝ s.sectionDir < finrank ℝ A.direction at h
  omega

private theorem line_section (u : s.sectionDir) (hu : u ≠ 0) :
    ∃ B : AffineSubspace ℝ E, B ≤ A ∧ finrank ℝ B.direction ≤ 2 ∧ (s.q : E) ∈ B ∧
      ∀ z : s.sectionDir, (s.ofPlane z : E) ∈ B ↔ ∃ r : ℝ, r • u = z := by
  let L := AffineSubspace.mk' s.origin (Submodule.span ℝ {(u : E)})
  let B := affineSpan ℝ (insert (s.q : E) (L : Set E))
  have hL : L ≤ stereographicSection s.q A := by
    intro z hz
    have hdir : Submodule.span ℝ {(u : E)} ≤ s.sectionDir :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr u.property)
    exact (stereographicSection s.q A).vadd_mem_of_mem_direction
      (hdir (AffineSubspace.mem_mk'.mp hz)) s.origin_mem
      |> fun h ↦ by simpa only [vsub_vadd] using h
  have hLB : L ≤ B := fun z hz ↦ mem_affineSpan ℝ (Set.mem_insert_of_mem _ hz)
  have hB : B ≤ A := affineSpan_le.mpr (Set.insert_subset s.hq (hL.trans inf_le_left))
  have hqB : (s.q : E) ∈ B := mem_affineSpan ℝ (Set.mem_insert _ _)
  have horL : s.origin ∈ L := AffineSubspace.self_mem_mk' _ _
  have hrL : finrank ℝ L.direction = 1 := by
    rw [AffineSubspace.direction_mk', finrank_span_singleton]
    exact fun h ↦ hu (Subtype.ext h)
  have hrB : finrank ℝ B.direction ≤ 2 := (affine_adjoin_rank L (s.q : E)).trans (by rw [hrL])
  have hpB : (s.p : E) ∈ B := by
    have hmap := EuclideanGeometry.mapsTo_inversion_affineSubspace_of_mem
      (R := (1 : ℝ)) hqB
    have hh : s.inv s.origin ∈ (B : Set E) := hmap (hLB horL)
    change (s.p : E) ∈ (B : Set E)
    simpa only [origin, inv_inv] using hh
  have hinf : L ≤ stereographicSection s.q B := fun z hz ↦ ⟨hLB hz, (hL hz).2⟩
  have hrinf := stereographicSection_rank s.q s.p hqB hpB s.hpq
  have he : L = stereographicSection s.q B := by
    apply le_antisymm hinf
    by_contra hn
    have hh := Submodule.finrank_lt_finrank_of_lt
      (AffineSubspace.direction_lt_of_nonempty (lt_of_le_not_ge hinf hn) ⟨_, horL⟩)
    omega
  refine ⟨B, hB, hrB, hqB, fun z ↦ ?_⟩
  have hmem := inversion_mem_stereographicSection s.q hqB (s.ofPlane z)
  change s.inv (s.ofPlane z : E) ∈ _ ↔
    (s.ofPlane z : E) ∈ B ∧ ‖(s.ofPlane z : E)‖ = 1 ∧ (s.ofPlane z : E) ≠ (s.q : E) at hmem
  rw [s.ofPlane_invert, ← he] at hmem
  have heq : ((z : E) + s.origin ∈ L) ↔ (s.ofPlane z : E) ∈ B :=
    ⟨fun h ↦ (hmem.mp h).1, fun h ↦ hmem.mpr ⟨h, unit_norm _, (s.ofPlane_mem z).2.2⟩⟩
  rw [← heq]
  change ((z : E) + s.origin ∈ L) ↔ _
  rw [AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_right, Submodule.mem_span_singleton]
  refine exists_congr (fun r ↦ ⟨?_, ?_⟩)
  · intro h
    apply Subtype.ext
    exact h
  · intro h
    exact congrArg Subtype.val h

end SphereChart

private def AtMostThree {X : Type*} (c : X → K) (S : Set X) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ d ∈ S, ∀ e ∈ S,
    c a ≠ c b → c a ≠ c d → c b ≠ c d → c e = c a ∨ c e = c b ∨ c e = c d

private theorem section_atMostThree {c : Sphere E → K} {B : AffineSubspace ℝ E}
    (h : ColorBound c B 3) : AtMostThree c {p | (p : E) ∈ B} := by
  classical
  intro a ha b hb d hd e he hab had hbd
  by_contra! hn
  have hle := h {c a, c b, c d, c e} (by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
      Set.singleton_subset_iff]
    exact ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, ⟨d, hd, rfl⟩, ⟨e, he, rfl⟩⟩)
  rw [card_four hab had hn.1.symm hbd hn.2.1.symm hn.2.2.symm] at hle
  omega

private theorem SphereChart.line_colors {c : Sphere E → K} {A : AffineSubspace ℝ E}
    (s : SphereChart A)
    (hc : ∀ B : AffineSubspace ℝ E, finrank ℝ B.direction ≤ 2 → ColorBound c B 3)
    (u : s.sectionDir) (hu : u ≠ 0) :
    AtMostThree (c ∘ s.ofPlane) (Set.range fun r : ℝ ↦ r • u) := by
  obtain ⟨B, _, hB, _, hmem⟩ := s.line_section u hu
  intro a ha b hb d hd e he
  exact section_atMostThree (hc B hB) _ ((hmem _).mpr ha)
    _ ((hmem _).mpr hb) _ ((hmem _).mpr hd) _ ((hmem _).mpr he)

private theorem SphereChart.circle_colors {c : Sphere E → K} {A : AffineSubspace ℝ E}
    (s : SphereChart A) (hA : finrank ℝ A.direction ≤ 3)
    (hc : ∀ B : AffineSubspace ℝ E, finrank ℝ B.direction ≤ 2 → ColorBound c B 3)
    (o : s.sectionDir) (R : ℝ) :
    AtMostThree (c ∘ s.ofPlane) {z | ‖z - o‖ ^ 2 = R} := by
  intro a ha b hb d hd e he
  have hnorm (z : s.sectionDir) :
      ‖s.inv (s.ofPlane z : E) - ((o : E) + s.origin)‖ ^ 2 = ‖z - o‖ ^ 2 := by
    rw [s.ofPlane_invert, add_sub_add_right_eq_sub]
    rfl
  obtain ⟨B, _, hB, hmem⟩ := inversion_circle_section s.q s.hq ((o : E) + s.origin) R
    ⟨s.ofPlane a, (s.ofPlane_mem a).1, s.ofPlane_ne_pole a, (hnorm a).trans ha⟩
  have hpass (v : s.sectionDir) (hv : ‖v - o‖ ^ 2 = R) : (s.ofPlane v : E) ∈ B :=
    (hmem _).mpr ⟨(s.ofPlane_mem v).1, s.ofPlane_ne_pole v, (hnorm v).trans hv⟩
  exact section_atMostThree (hc B (by omega)) _ (hpass a ha) _ (hpass b hb)
    _ (hpass d hd) _ (hpass e he)

private theorem unit_direction {u : E} (hu : u ≠ 0) : ‖‖u‖⁻¹ • u‖ = 1 := by
  have h := norm_pos_iff.mpr hu
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne']

private theorem unit_direction_smul (u : E) (hu : u ≠ 0) : ‖u‖ • (‖u‖⁻¹ • u) = u := by
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu), one_smul]

private theorem center_for_two_directions {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hne : u ≠ v) (hneg : -u ≠ v) (a b : ℝ) :
    ∃ o : E, 2 * inner ℝ o u = a ∧ 2 * inner ℝ o v = b := by
  let k := inner ℝ u v
  have htop : k < 1 := (inner_lt_one_iff_real_of_norm_eq_one hu hv).mpr hne
  have hbot : -1 < k := by
    have h := (inner_lt_one_iff_real_of_norm_eq_one (by simpa using hu : ‖-u‖ = 1) hv).mpr hneg
    rw [inner_neg_left] at h
    change -k < 1 at h
    linarith
  have hk : 1 - k ^ 2 ≠ 0 := by
    have h := mul_pos (sub_pos.mpr htop) (show 0 < 1 + k by linarith)
    nlinarith
  refine ⟨((a - k * b) / (2 * (1 - k ^ 2))) • u +
    ((b - k * a) / (2 * (1 - k ^ 2))) • v, ?_, ?_⟩
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu, real_inner_comm u v]
    change 2 * (((a - k * b) / (2 * (1 - k ^ 2))) * 1 ^ 2 +
      ((b - k * a) / (2 * (1 - k ^ 2))) * k) = a
    field_simp
    <;> ring
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hv]
    change 2 * (((a - k * b) / (2 * (1 - k ^ 2))) * k +
      ((b - k * a) / (2 * (1 - k ^ 2))) * 1 ^ 2) = b
    field_simp
    <;> ring

private theorem norm_sq_on_unit_line {u : E} (hu : ‖u‖ = 1) (o : E) (a : ℝ) :
    ‖a • u - o‖ ^ 2 = a ^ 2 - (2 * inner ℝ o u) * a + ‖o‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu, real_inner_smul_left,
    real_inner_comm u o, mul_one, sq_abs]
  ring

private theorem circle_of_equal_products {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hne : u ≠ v) (hneg : -u ≠ v)
    (a a' b b' : ℝ) (h : a * a' = b * b') :
    ∃ (o : E) (R : ℝ), (∀ r : ℝ, ‖r • u - o‖ ^ 2 = R ↔ r = a ∨ r = a') ∧
      (∀ r : ℝ, ‖r • v - o‖ ^ 2 = R ↔ r = b ∨ r = b') ∧ ‖o‖ ^ 2 - R = a * a' := by
  obtain ⟨o, ho, ho'⟩ := center_for_two_directions hu hv hne hneg (a + a') (b + b')
  let R := ‖o‖ ^ 2 - a * a'
  have he (r s t : ℝ) :
      r ^ 2 - (s + t) * r + ‖o‖ ^ 2 = ‖o‖ ^ 2 - s * t ↔ (r - s) * (r - t) = 0 := by
    constructor <;> intro h <;> nlinarith
  refine ⟨o, R, ?_, ?_, by dsimp [R]; ring⟩
  · intro r
    rw [norm_sq_on_unit_line hu, ho]
    exact (he r a a').trans (by simp only [mul_eq_zero, sub_eq_zero])
  · intro r
    rw [norm_sq_on_unit_line hv, ho', show R = ‖o‖ ^ 2 - b * b' by rw [← h]]
    exact (he r b b').trans (by simp only [mul_eq_zero, sub_eq_zero])

private theorem circle_crosses_unit_line {u : E} (hu : ‖u‖ = 1) {o : E} {R : ℝ}
    (hR : ‖o‖ ^ 2 < R) :
    ∃ a b : ℝ, a < 0 ∧ 0 < b ∧
      (∀ r : ℝ, ‖r • u - o‖ ^ 2 = R ↔ r = a ∨ r = b) := by
  let m := inner ℝ o u
  let d := Real.sqrt (m ^ 2 + (R - ‖o‖ ^ 2))
  have hd : d ^ 2 = m ^ 2 + (R - ‖o‖ ^ 2) :=
    Real.sq_sqrt (by positivity)
  have hdm : |m| < d := by
    have hdn : 0 ≤ d := Real.sqrt_nonneg _
    by_contra! h
    have he := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ |m| + d by positivity)
    nlinarith [sq_abs m]
  have hlo : m - d < 0 := by linarith [le_abs_self m]
  have hhi : 0 < m + d := by linarith [neg_abs_le m]
  refine ⟨m - d, m + d, hlo, hhi, fun r ↦ ?_⟩
  rw [norm_sq_on_unit_line hu]
  change r ^ 2 - (2 * m) * r + ‖o‖ ^ 2 = R ↔ _
  have he :
      r ^ 2 - (2 * m) * r + ‖o‖ ^ 2 = R ↔ (r - (m - d)) * (r - (m + d)) = 0 := by
    constructor <;> intro h <;> nlinarith
  rw [he, mul_eq_zero, sub_eq_zero, sub_eq_zero]

private theorem circle_equal_products_of_mem {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {o : E} {R a a' b b' : ℝ} (ha : ‖a • u - o‖ ^ 2 = R) (ha' : ‖a' • u - o‖ ^ 2 = R)
    (hb : ‖b • v - o‖ ^ 2 = R) (hb' : ‖b' • v - o‖ ^ 2 = R)
    (hne : a ≠ a') (hne' : b ≠ b') : a * a' = b * b' := by
  rw [norm_sq_on_unit_line hu] at ha ha'
  rw [norm_sq_on_unit_line hv] at hb hb'
  have hsum : a + a' = 2 * inner ℝ o u := by
    have h : (a - a') * (a + a' - 2 * inner ℝ o u) = 0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne))
  have hsum' : b + b' = 2 * inner ℝ o v := by
    have h : (b - b') * (b + b' - 2 * inner ℝ o v) = 0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne'))
  rw [← hsum] at ha
  rw [← hsum'] at hb
  nlinarith

private theorem chord_parameter {x y : Sphere E} (hxy : x ≠ y) {m : E}
    (hm : m ∈ line[ℝ, (x : E), (y : E)]) (hmi : ‖m‖ < 1) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ m = (1 - t) • (x : E) + t • (y : E) := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hm
  rw [AffineMap.lineMap_apply_module] at ht
  have hnorm : ‖m‖ ^ 2 = 1 - t * (1 - t) * ‖(x : E) - (y : E)‖ ^ 2 := by
    rw [← ht, norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, unit_norm, unit_norm, mul_one, mul_one, sq_abs, sq_abs,
      real_inner_smul_left, real_inner_smul_right]
    ring
  have hpos : 0 < t * (1 - t) := by
    by_contra! h
    have he := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg ‖(x : E) - (y : E)‖)
    nlinarith [norm_nonneg m]
  obtain ⟨hp, hp'⟩ | ⟨hn, hn'⟩ := mul_pos_iff.mp hpos
  · exact ⟨t, hp, by linarith, ht.symm⟩
  · linarith

private theorem sphere_dist_sq_inner (q x : Sphere E) :
    dist (x : E) (q : E) ^ 2 = -2 * inner ℝ (q : E) ((x : E) - (q : E)) := by
  rw [dist_eq_norm, norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq,
    unit_norm x, unit_norm q, real_inner_comm (x : E) (q : E)]
  ring

private theorem inversion_sub_pole (q : Sphere E) (x : E) :
    EuclideanGeometry.inversion (q : E) 1 x - (q : E) =
      (dist x (q : E) ^ 2)⁻¹ • (x - (q : E)) := by
  have h := EuclideanGeometry.inversion_vsub_center (q : E) 1 x
  change EuclideanGeometry.inversion (q : E) 1 x - (q : E) =
    (1 / dist x (q : E)) ^ 2 • (x - (q : E)) at h
  simpa only [one_div, inv_pow] using h

private theorem inversion_crossing_rays {q p x y : Sphere E}
    (hp : p ≠ q) (hx : x ≠ q) (hy : y ≠ q) (hxy : x ≠ y)
    {m : E} (hm : ‖m‖ < 1)
    (hmxy : m ∈ line[ℝ, (x : E), (y : E)])
    (hmqp : m ∈ line[ℝ, (q : E), (p : E)]) :
    ∃ t : ℝ, t < 0 ∧
      EuclideanGeometry.inversion (q : E) 1 (y : E) -
          EuclideanGeometry.inversion (q : E) 1 (p : E) =
        t • (EuclideanGeometry.inversion (q : E) 1 (x : E) -
          EuclideanGeometry.inversion (q : E) 1 (p : E)) := by
  obtain ⟨a, ha, ha', he⟩ := chord_parameter hxy hmxy hm
  obtain ⟨b, hb, _, hf⟩ := chord_parameter hp.symm hmqp hm
  let F := EuclideanGeometry.inversion (q : E) 1
  let d (w : Sphere E) := dist (w : E) (q : E) ^ 2
  have hd (w : Sphere E) (hw : w ≠ q) : 0 < d w :=
    pow_pos (dist_pos.mpr (fun h ↦ hw (Subtype.ext h))) _
  have hvec : (1 - a) • ((x : E) - (q : E)) + a • ((y : E) - (q : E)) =
      b • ((p : E) - (q : E)) := by
    calc
      _ = ((1 - a) • (x : E) + a • (y : E)) - (q : E) := by module
      _ = ((1 - b) • (q : E) + b • (p : E)) - (q : E) :=
        congrArg (fun v : E ↦ v - (q : E)) (he.symm.trans hf)
      _ = _ := by module
  have hdist : (1 - a) * d x + a * d y = b * d p := by
    have h := congrArg (fun v : E ↦ -2 * inner ℝ (q : E) v) hvec
    simp only [inner_add_right, real_inner_smul_right] at h
    simp only [d, sphere_dist_sq_inner]
    linarith
  have habs (w : Sphere E) (hw : w ≠ q) : d w • (F w - (q : E)) = (w : E) - (q : E) := by
    dsimp only [F]
    rw [inversion_sub_pole]
    change d w • ((d w)⁻¹ • ((w : E) - (q : E))) = _
    rw [smul_smul, mul_inv_cancel₀ (hd w hw).ne', one_smul]
  rw [← habs x hx, ← habs y hy, ← habs p hp, smul_smul, smul_smul, smul_smul, ← hdist] at hvec
  let r := (1 - a) * d x
  let s := a * d y
  have hs : 0 < s := mul_pos ha (hd y hy)
  have hr : 0 < r := mul_pos (sub_pos.mpr ha') (hd x hx)
  have hg : r • (F x - F p) + s • (F y - F p) = 0 := by
    change r • (F x - (q : E)) + s • (F y - (q : E)) =
      (r + s) • (F p - (q : E)) at hvec
    calc
      _ = (r • (F x - (q : E)) + s • (F y - (q : E))) -
        (r + s) • (F p - (q : E)) := by module
      _ = 0 := sub_eq_zero.mpr hvec
  have hh : s • (F y - F p) = (-r) • (F x - F p) := by
    calc
      _ = (r • (F x - F p) + s • (F y - F p)) - r • (F x - F p) := by abel
      _ = _ := by rw [hg, zero_sub, neg_smul]
  refine ⟨-r / s, div_neg_of_neg_of_pos (neg_neg_of_pos hr) hs, ?_⟩
  change F y - F p = _
  have heq := congrArg (fun v : E ↦ s⁻¹ • v) hh
  rw [smul_smul, smul_smul, inv_mul_cancel₀ hs.ne', one_smul,
    mul_comm s⁻¹ (-r), ← div_eq_mul_inv] at heq
  exact heq

private theorem sections_eq_of_three {B C : AffineSubspace ℝ E} {x y z : Sphere E}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxB : (x : E) ∈ B) (hyB : (y : E) ∈ B) (hzB : (z : E) ∈ B)
    (hxC : (x : E) ∈ C) (hyC : (y : E) ∈ C) (hzC : (z : E) ∈ C)
    (hB : finrank ℝ B.direction ≤ 2) (hC : finrank ℝ C.direction ≤ 2) : B = C := by
  let D := affineSpan ℝ ({(x : E), (y : E), (z : E)} : Set E)
  have hxD : (x : E) ∈ D := mem_affineSpan ℝ (by simp)
  have hD : 2 ≤ finrank ℝ D.direction := three_sphere_rank hxy hxz hyz
  have he (L : AffineSubspace ℝ E) (hd : D ≤ L) (hr : finrank ℝ L.direction ≤ 2) :
      D = L := by
    apply le_antisymm hd
    by_contra hh
    have hlt := Submodule.finrank_lt_finrank_of_lt
      (AffineSubspace.direction_lt_of_nonempty (lt_of_le_not_ge hd hh) ⟨_, hxD⟩)
    omega
  have hDB : D ≤ B := affineSpan_le.mpr (by simp [Set.insert_subset_iff, hxB, hyB, hzB])
  have hDC : D ≤ C := affineSpan_le.mpr (by simp [Set.insert_subset_iff, hxC, hyC, hzC])
  exact (he B hDB hB).symm.trans (he C hDC hC)

private def ProductFlip (X Y Z : Set ℝˣ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, y * z / x ∈ X

private def RatioStable (X Y : Set ℝˣ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, ∀ y' ∈ Y, y' / y * x ∈ X

private theorem ProductFlip.swap {X Y Z : Set ℝˣ}
    (h : ProductFlip X Y Z) : ProductFlip X Z Y := by
  intro x hx z hz y hy
  simpa only [mul_comm z y] using h x hx y hy z hz

private theorem ProductFlip.ratios {X Y Z : Set ℝˣ}
    (h : ProductFlip X Y Z) (hz : Z.Nonempty) : RatioStable X Y := by
  obtain ⟨z, hz⟩ := hz
  intro x hx y hy y' hy'
  have hf := h _ (h x hx y hy z hz) y' hy' z hz
  convert hf using 1
  apply Units.ext
  simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
    Units.val_inv_eq_inv_val]
  field_simp [Units.ne_zero]
  <;> ring

private theorem mutual_ratios_cosets {X Y : Set ℝˣ}
    (hXY : RatioStable X Y) (hYX : RatioStable Y X)
    {x y : ℝˣ} (hx : x ∈ X) (hy : y ∈ Y) :
    ∃ H : Subgroup ℝˣ, (∀ r, r ∈ X ↔ r / x ∈ H) ∧ (∀ r, r ∈ Y ↔ r / y ∈ H) := by
  let S : Set ℝˣ := {r | r * x ∈ X}
  have hyS (r : ℝˣ) : r ∈ S ↔ r * y ∈ Y := by
    constructor
    · intro hr
      have h := hYX y hy x hx (r * x) hr
      simpa only [mul_div_cancel_right] using h
    · intro hr
      have h := hXY x hx y hy (r * y) hr
      change r * x ∈ X
      simpa only [mul_div_cancel_right] using h
  have hs : (1 : ℝˣ) ∈ S := by change 1 * x ∈ X; rwa [one_mul]
  let H : Subgroup ℝˣ := Subgroup.ofDiv S ⟨1, hs⟩ (by
    intro r hr t ht
    have h := hXY x hx (t * y) ((hyS _).mp ht) (r * y) ((hyS _).mp hr)
    change (r * t⁻¹) * x ∈ X
    rw [← div_eq_mul_inv]
    simpa only [mul_div_mul_right_eq_div] using h)
  refine ⟨H, fun r ↦ ?_, fun r ↦ ?_⟩
  · change r ∈ X ↔ (r / x) * x ∈ X
    rw [div_mul_cancel]
  · change r ∈ Y ↔ r / y ∈ S
    rw [hyS, div_mul_cancel]

private theorem coset_from_ratios {X Y : Set ℝˣ} {H : Subgroup ℝˣ}
    (hXY : RatioStable X Y) (hYX : RatioStable Y X)
    {x y : ℝˣ} (hx : x ∈ X) (hy : y ∈ Y)
    (hY : ∀ r, r ∈ Y ↔ r / y ∈ H) : ∀ r, r ∈ X ↔ r / x ∈ H := by
  intro r
  constructor
  · intro hr
    have h := (hY _).mp (hYX y hy x hx r hr)
    simpa only [mul_div_cancel_right] using h
  · intro hr
    have h : (r / x) * y ∈ Y := (hY _).mpr (by simpa only [mul_div_cancel_right] using hr)
    have he := hXY x hx y hy _ h
    simpa only [mul_div_cancel_right, div_mul_cancel] using he

private structure FourCosets (X Y Z W : Set ℝˣ) (x y z w : ℝˣ)
    (H : Subgroup ℝˣ) : Prop where
  x_mem : ∀ r, r ∈ X ↔ r / x ∈ H
  y_mem : ∀ r, r ∈ Y ↔ r / y ∈ H
  z_mem : ∀ r, r ∈ Z ↔ r / z ∈ H
  w_mem : ∀ r, r ∈ W ↔ r / w ∈ H
  y_sq : (y / x) ^ 2 ∈ H
  zw : z * w / x ^ 2 ∈ H
  z_sq : z ^ 2 / (x * y) ∈ H
  w_sq : w ^ 2 / (x * y) ∈ H

private theorem four_cosets {X Y Z W : Set ℝˣ}
    (hX : ProductFlip X Z W) (hY : ProductFlip Y Z W)
    (hZ : ProductFlip Z X Y) (hW : ProductFlip W X Y)
    {x y z w : ℝˣ} (hx : x ∈ X) (hy : y ∈ Y) (hz : z ∈ Z) (hw : w ∈ W) :
    ∃ H : Subgroup ℝˣ, FourCosets X Y Z W x y z w H := by
  have hXZ := hX.ratios ⟨w, hw⟩
  have hZX := hZ.ratios ⟨y, hy⟩
  obtain ⟨H, hX', hZ'⟩ := mutual_ratios_cosets hXZ hZX hx hz
  have hY' := coset_from_ratios (hY.ratios ⟨w, hw⟩) (hZ.swap.ratios ⟨x, hx⟩) hy hz hZ'
  have hW' := coset_from_ratios (hW.ratios ⟨y, hy⟩) (hX.swap.ratios ⟨z, hz⟩) hw hx hX'
  have hzw : z * w / x ^ 2 ∈ H := by
    have h := (hX' _).mp (hX _ hx _ hz _ hw)
    convert h using 1
    apply Units.ext
    simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
      Units.val_inv_eq_inv_val]
    field_simp [Units.ne_zero]
    <;> ring
  have hyr : z * w / y ^ 2 ∈ H := by
    have h := (hY' _).mp (hY _ hy _ hz _ hw)
    convert h using 1
    apply Units.ext
    simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
      Units.val_inv_eq_inv_val]
    field_simp [Units.ne_zero]
    <;> ring
  refine ⟨H, hX', hY', hZ', hW', ?_, hzw, ?_, ?_⟩
  · have h := H.div_mem hzw hyr
    convert h using 1
    apply Units.ext
    simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
      Units.val_inv_eq_inv_val]
    field_simp [Units.ne_zero]
    <;> ring
  · have h := H.inv_mem ((hZ' _).mp (hZ _ hz _ hx _ hy))
    convert h using 1
    apply Units.ext
    simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
      Units.val_inv_eq_inv_val]
    field_simp [Units.ne_zero]
    <;> ring
  · have h := H.inv_mem ((hW' _).mp (hW _ hw _ hx _ hy))
    convert h using 1
    apply Units.ext
    simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
      Units.val_inv_eq_inv_val]
    field_simp [Units.ne_zero]
    <;> ring

private theorem FourCosets.same_product {X Y Z W : Set ℝˣ}
    {x y z w : ℝˣ} {H : Subgroup ℝˣ} (h : FourCosets X Y Z W x y z w H)
    {a b d e : ℝˣ} (ha : a ∈ X ∧ b ∈ X ∨ a ∈ Y ∧ b ∈ Y)
    (hd : d ∈ Z) (he : a * b = d * e) : e ∈ W := by
  have hp : a * b / x ^ 2 ∈ H := by
    rcases ha with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hM := H.mul_mem ((h.x_mem _).mp ha) ((h.x_mem _).mp hb)
      convert hM using 1
      apply Units.ext
      simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
        Units.val_inv_eq_inv_val]
      field_simp [Units.ne_zero]
      <;> ring
    · have hM := H.mul_mem (H.mul_mem ((h.y_mem _).mp ha) ((h.y_mem _).mp hb)) h.y_sq
      convert hM using 1
      apply Units.ext
      simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
        Units.val_inv_eq_inv_val]
      field_simp [Units.ne_zero]
      <;> ring
  apply (h.w_mem _).mpr
  have hM := H.div_mem (H.div_mem hp h.zw) ((h.z_mem _).mp hd)
  rw [he] at hM
  convert hM using 1
  apply Units.ext
  simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
    Units.val_inv_eq_inv_val]
  field_simp [Units.ne_zero]
  <;> ring

private theorem FourCosets.fourth_powers {X Y Z W : Set ℝˣ}
    {x y z w : ℝˣ} {H : Subgroup ℝˣ} (h : FourCosets X Y Z W x y z w H)
    {r : ℝˣ} (hr : r ∈ X ∨ r ∈ Y ∨ r ∈ Z ∨ r ∈ W) : (r / x) ^ 4 ∈ H := by
  have hp (a : ℝˣ) (ha : a ^ 2 / (x * y) ∈ H) : (a / x) ^ 4 ∈ H := by
    have hM := H.mul_mem (H.pow_mem ha 2) h.y_sq
    convert hM using 1
    apply Units.ext
    simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
      Units.val_inv_eq_inv_val]
    field_simp [Units.ne_zero]
    <;> ring
  have he (a : ℝˣ) (hr : r / a ∈ H) (ha : (a / x) ^ 4 ∈ H) : (r / x) ^ 4 ∈ H := by
    have hM := H.mul_mem (H.pow_mem hr 4) ha
    convert hM using 1
    apply Units.ext
    simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
      Units.val_inv_eq_inv_val]
    field_simp [Units.ne_zero]
    <;> ring
  rcases hr with hr | hr | hr | hr
  · exact H.pow_mem ((h.x_mem _).mp hr) 4
  · apply he y ((h.y_mem _).mp hr)
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    exact H.pow_mem h.y_sq 2
  · exact he z ((h.z_mem _).mp hr) (hp z h.z_sq)
  · exact he w ((h.w_mem _).mp hr) (hp w h.w_sq)

private abbrev axisClass (C : E → K) (u : E) (k : K) : Set ℝˣ :=
  {r | C ((r : ℝ) • u) = k}

private theorem unit_to_real (r : ℝ) (h : r ≠ 0) : ((Units.mk0 r h : ℝˣ) : ℝ) = r := rfl

private theorem axis_flip {C : E → K} {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : u ≠ v) (hneg : -u ≠ v)
    (hc : ∀ o : E, ∀ R : ℝ, AtMostThree C {z | ‖z - o‖ ^ 2 = R})
    {a b d : K} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (havoid : ∀ r : ℝ, C (r • u) ≠ b ∧ C (r • u) ≠ d) :
    ProductFlip (axisClass C u a) (axisClass C v b) (axisClass C v d) := by
  intro x hx y hy z hz
  change C ((x : ℝ) • u) = a at hx
  change C ((y : ℝ) • v) = b at hy
  change C ((z : ℝ) • v) = d at hz
  let w := y * z / x
  have hp : (x : ℝ) * (w : ℝ) = (y : ℝ) * (z : ℝ) := by
    have he : x * w = y * z := by simp [w, div_eq_mul_inv, mul_left_comm, mul_comm]
    exact congrArg (fun r : ℝˣ ↦ (r : ℝ)) he
  obtain ⟨o, R, hl, hr, _⟩ := circle_of_equal_products hu hv huv hneg
    (x : ℝ) (w : ℝ) (y : ℝ) (z : ℝ) hp
  have h := hc o R _ ((hl _).mpr (Or.inl rfl))
    _ ((hr _).mpr (Or.inl rfl)) _ ((hr _).mpr (Or.inr rfl))
    _ ((hl _).mpr (Or.inr rfl)) (hx.trans_ne (hab.trans_eq hy.symm))
    (hx.trans_ne (had.trans_eq hz.symm)) (hy.trans_ne (hbd.trans_eq hz.symm))
  change C ((w : ℝ) • u) = _
  rw [hx, hy, hz] at h
  exact h.resolve_right (fun hn ↦ hn.elim (havoid _).1 (havoid _).2)

private theorem unit_directions_swap {u v : E} (h : -u ≠ v) : -v ≠ u := by
  intro he
  exact h (by rw [← he, neg_neg])

private theorem opposite_axis_class {C : E → K} {u v : E}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v) (hneg : -u ≠ v)
    (hc : ∀ o : E, ∀ R : ℝ, AtMostThree C {z | ‖z - o‖ ^ 2 = R})
    {a b d : K} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (havoid : ∀ r : ℝ, C (r • v) ≠ a ∧ C (r • v) ≠ b)
    {x y z : ℝˣ} (hx : x ∈ axisClass C u a) (hy : y ∈ axisClass C u b)
    (hz : z ∈ axisClass C v d) (hxy : (x : ℝ) * (y : ℝ) < 0) :
    ∃ r s : ℝˣ, r ∈ axisClass C v d ∧ s ∈ axisClass C v d ∧
      (r : ℝ) < 0 ∧ 0 < (s : ℝ) := by
  have hw := axis_flip hv hu huv.symm (unit_directions_swap hneg) hc had.symm hbd.symm hab
    havoid z hz x hx y hy
  have hval : ((x * y / z : ℝˣ) : ℝ) = (x : ℝ) * (y : ℝ) / (z : ℝ) :=
    Units.val_div_eq_div_val _ _
  rcases lt_or_gt_of_ne z.ne_zero with h | h
  · exact ⟨z, x * y / z, hz, hw, h, hval ▸ div_pos_of_neg_of_neg hxy h⟩
  · exact ⟨x * y / z, z, hw, hz, hval ▸ div_neg_of_neg_of_pos hxy h, h⟩

private theorem circle_through_opposite_pair {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : u ≠ v) (hneg : -u ≠ v) {a b : ℝ} (hab : a * b < 0) {d : ℝ} (hd : d ≠ 0) :
    ∃ (o : E) (R : ℝ), ‖o‖ ^ 2 < R ∧ ‖a • u - o‖ ^ 2 = R ∧
      ‖b • u - o‖ ^ 2 = R ∧ ‖d • v - o‖ ^ 2 = R := by
  obtain ⟨o, R, h₁, h₂, hR⟩ := circle_of_equal_products hu hv huv hneg a b d (a * b / d)
    (by rw [mul_comm d, div_mul_cancel₀ _ hd])
  exact ⟨o, R, by linarith, (h₁ _).mpr (Or.inl rfl), (h₁ _).mpr (Or.inr rfl),
    (h₂ _).mpr (Or.inl rfl)⟩

private theorem opposite_circle_colors {C : E → K} {u v w : E}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv : u ≠ v) (hneg : -u ≠ v)
    (hc : ∀ o : E, ∀ R : ℝ, AtMostThree C {z | ‖z - o‖ ^ 2 = R})
    {a b d : K} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    {x y z : ℝˣ} (hx : x ∈ axisClass C u a) (hy : y ∈ axisClass C u b)
    (hz : z ∈ axisClass C v d) (hxy : (x : ℝ) * (y : ℝ) < 0) :
    ∃ l r : ℝˣ, (l : ℝ) < 0 ∧ 0 < (r : ℝ) ∧
      (∀ t : ℝˣ, t = l ∨ t = r →
        C ((t : ℝ) • w) = a ∨ C ((t : ℝ) • w) = b ∨ C ((t : ℝ) • w) = d) := by
  change C ((x : ℝ) • u) = a at hx
  change C ((y : ℝ) • u) = b at hy
  change C ((z : ℝ) • v) = d at hz
  obtain ⟨o, R, hR, h₁, h₂, h₃⟩ := circle_through_opposite_pair hu hv huv hneg hxy z.ne_zero
  obtain ⟨l, r, hl, hr, hlr⟩ := circle_crosses_unit_line hw hR
  refine ⟨Units.mk0 l hl.ne, Units.mk0 r hr.ne', hl, hr, ?_⟩
  intro t ht
  have ht' : (t : ℝ) = l ∨ (t : ℝ) = r := ht.imp
    (congrArg (fun q : ℝˣ ↦ (q : ℝ))) (congrArg (fun q : ℝˣ ↦ (q : ℝ)))
  have h := hc o R _ h₁ _ h₂ _ h₃ _ ((hlr _).mpr ht')
    (hx.trans_ne (hab.trans_eq hy.symm)) (hx.trans_ne (had.trans_eq hz.symm))
    (hy.trans_ne (hbd.trans_eq hz.symm))
  simpa only [hx, hy, hz] using h

private theorem SphereChart.section_axis {A B : AffineSubspace ℝ E}
    (s : SphereChart A) (hBA : B ≤ A) (hB : finrank ℝ B.direction ≤ 2)
    (hq : (s.q : E) ∈ B) (hp : (s.p : E) ∈ B)
    {w : Sphere E} (hw : (w : E) ∈ B) (hwp : w ≠ s.p) (hwq : w ≠ s.q) :
    ∃ u : s.sectionDir, ‖u‖ = 1 ∧
      (∃ r : ℝˣ, 0 < (r : ℝ) ∧ s.ofPlane ((r : ℝ) • u) = w) ∧
      ∀ z : s.sectionDir, (s.ofPlane z : E) ∈ B ↔ ∃ r : ℝ, r • u = z := by
  let v := s.toPlane w (hBA hw) hwq
  have hv : v ≠ 0 := by
    intro h
    apply hwp
    rw [← s.ofPlane_toPlane w (hBA hw) hwq, ← s.ofPlane_zero]
    exact congrArg s.ofPlane h
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := unit_direction hv
  have hu' : u ≠ 0 := by intro h; simp [h] at hu
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hwu : s.ofPlane (‖v‖ • u) = w := by
    rw [unit_direction_smul v hv, s.ofPlane_toPlane]
  obtain ⟨P, _, hP, hqP, hl⟩ := s.line_section u hu'
  have hpP : (s.p : E) ∈ P := by
    rw [← s.ofPlane_zero]
    exact (hl 0).mpr ⟨0, zero_smul _ _⟩
  have hwP : (w : E) ∈ P := by
    rw [← hwu]
    exact (hl _).mpr ⟨‖v‖, rfl⟩
  have he := sections_eq_of_three s.hpq hwp.symm hwq.symm hp hq hw hpP hqP hwP hB hP
  exact ⟨u, hu, ⟨Units.mk0 ‖v‖ hnorm.ne', hnorm, hwu⟩, he ▸ hl⟩

private theorem different_axes {A B D : AffineSubspace ℝ E}
    (s : SphereChart A) {u v : s.sectionDir}
    (hu : ∀ z : s.sectionDir, (s.ofPlane z : E) ∈ B ↔ ∃ r : ℝ, r • u = z)
    (hv : ∀ z : s.sectionDir, (s.ofPlane z : E) ∈ D ↔ ∃ r : ℝ, r • v = z)
    (h : ∃ z : s.sectionDir, (s.ofPlane z : E) ∈ B ∧ (s.ofPlane z : E) ∉ D) :
    u ≠ v ∧ -u ≠ v := by
  obtain ⟨z, hz, hn⟩ := h
  obtain ⟨r, hr⟩ := (hu z).mp hz
  constructor
  · rintro rfl
    exact hn ((hv z).mpr ⟨r, hr⟩)
  · intro h
    exact hn ((hv z).mpr ⟨-r, by simpa only [← h, smul_neg, neg_smul, neg_neg] using hr⟩)

private theorem axis_realization {A B : AffineSubspace ℝ E} (s : SphereChart A) {u : s.sectionDir}
    (hl : ∀ z : s.sectionDir, (s.ofPlane z : E) ∈ B ↔ ∃ r : ℝ, r • u = z)
    (hBA : B ≤ A) {w : Sphere E} (hw : (w : E) ∈ B) (hp : w ≠ s.p) (hq : w ≠ s.q) :
    ∃ r : ℝˣ, s.ofPlane ((r : ℝ) • u) = w := by
  let z := s.toPlane w (hBA hw) hq
  have hz : s.ofPlane z = w := s.ofPlane_toPlane w (hBA hw) hq
  obtain ⟨a, ha⟩ := (hl z).mp (by rwa [hz])
  have ha' : a ≠ 0 := by
    intro h
    apply hp
    rw [← hz, ← s.ofPlane_zero, ← ha, h, zero_smul]
  exact ⟨Units.mk0 a ha', ha ▸ hz⟩

private structure CrossAxes (C : E → K) (k a b d e : K) where
  u : E
  v : E
  hu : ‖u‖ = 1
  hv : ‖v‖ = 1
  huv : u ≠ v
  huv' : -u ≠ v
  distinct : [k, a, b, d, e].Nodup
  zero_color : C 0 = k
  left_colors : ∀ r : ℝ, C (r • u) = k ∨ C (r • u) = a ∨ C (r • u) = b
  right_colors : ∀ r : ℝ, C (r • v) = k ∨ C (r • v) = d ∨ C (r • v) = e
  left_a : (axisClass C u a).Nonempty
  left_b : (axisClass C u b).Nonempty
  right_d : (axisClass C v d).Nonempty
  right_e : (axisClass C v e).Nonempty

private theorem CrossAxes.cosets {C : E → K} {k a b d e : K} (g : CrossAxes C k a b d e)
    (hc : ∀ o : E, ∀ R : ℝ, AtMostThree C {z | ‖z - o‖ ^ 2 = R})
    {x y z w : ℝˣ} (hx : x ∈ axisClass C g.u a) (hy : y ∈ axisClass C g.u b)
    (hz : z ∈ axisClass C g.v d) (hw : w ∈ axisClass C g.v e) :
    ∃ G : Subgroup ℝˣ, FourCosets (axisClass C g.u a) (axisClass C g.u b)
      (axisClass C g.v d) (axisClass C g.v e) x y z w G := by
  have hh := g.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hh
  have hl (r : ℝ) : C (r • g.u) ≠ d ∧ C (r • g.u) ≠ e := by
    have h := g.left_colors r
    grind
  have hr (r : ℝ) : C (r • g.v) ≠ a ∧ C (r • g.v) ≠ b := by
    have h := g.right_colors r
    grind
  have hX := axis_flip g.hu g.hv g.huv g.huv' hc (a := a) (by grind) (by grind) (by grind) hl
  have hY := axis_flip g.hu g.hv g.huv g.huv' hc (a := b) (by grind) (by grind) (by grind) hl
  have hZ := axis_flip g.hv g.hu g.huv.symm (unit_directions_swap g.huv') hc
    (a := d) (by grind) (by grind) (by grind) hr
  have hW := axis_flip g.hv g.hu g.huv.symm (unit_directions_swap g.huv') hc
    (a := e) (by grind) (by grind) (by grind) hr
  exact four_cosets hX hY hZ hW hx hy hz hw

private theorem CrossAxes.same_color_forces_partner {C : E → K} {k a b d e : K}
    (g : CrossAxes C k a b d e)
    (hc : ∀ o : E, ∀ R : ℝ, AtMostThree C {z | ‖z - o‖ ^ 2 = R})
    {x x' z w : ℝˣ} (hx : x ∈ axisClass C g.u a) (hx' : x' ∈ axisClass C g.u a)
    (hz : z ∈ axisClass C g.v d) (hprod : x * x' = z * w) :
    w ∈ axisClass C g.v e := by
  obtain ⟨y, hy⟩ := g.left_b
  obtain ⟨w₀, hw₀⟩ := g.right_e
  obtain ⟨G, hG⟩ := g.cosets hc hx hy hz hw₀
  exact hG.same_product (Or.inl ⟨hx, hx'⟩) hz hprod

private theorem SphereChart.axis_colors {c : Sphere E → K} {A B : AffineSubspace ℝ E}
    (s : SphereChart A) (hc : ColorBound c B 3)
    (hBA : B ≤ A) (hB : finrank ℝ B.direction ≤ 2)
    (hq : (s.q : E) ∈ B) (hp : (s.p : E) ∈ B) (he : c s.q = c s.p)
    {x y : Sphere E} (hx : (x : E) ∈ B) (hy : (y : E) ∈ B)
    (hpx : c s.p ≠ c x) (hpy : c s.p ≠ c y) (hxy : c x ≠ c y) :
    ∃ u : s.sectionDir, ‖u‖ = 1 ∧
      (∀ z : s.sectionDir, (s.ofPlane z : E) ∈ B ↔ ∃ r : ℝ, r • u = z) ∧
      (∀ r : ℝ, c (s.ofPlane (r • u)) = c s.p ∨ c (s.ofPlane (r • u)) = c x ∨
        c (s.ofPlane (r • u)) = c y) ∧
      (∃ r : ℝˣ, 0 < (r : ℝ) ∧ s.ofPlane ((r : ℝ) • u) = x) ∧
      (∃ r : ℝˣ, s.ofPlane ((r : ℝ) • u) = y) := by
  have hxp : x ≠ s.p := fun h ↦ hpx (congrArg c h.symm)
  have hxq : x ≠ s.q := fun h ↦ hpx (he.symm.trans (congrArg c h.symm))
  have hyp : y ≠ s.p := fun h ↦ hpy (congrArg c h.symm)
  have hyq : y ≠ s.q := fun h ↦ hpy (he.symm.trans (congrArg c h.symm))
  obtain ⟨u, hu, hpos, hl⟩ := s.section_axis hBA hB hq hp hx hxp hxq
  refine ⟨u, hu, hl, ?_, hpos, axis_realization s hl hBA hy hyp hyq⟩
  intro r
  exact section_atMostThree hc _ hp _ hx _ hy _ ((hl _).mpr ⟨r, rfl⟩) hpx hpy hxy

private theorem section_maps_to_circle (q : Sphere E) (B : AffineSubspace ℝ E)
    (hq : (q : E) ∉ B) (hB : Nonempty B) :
    ∃ o : E, ∃ R : ℝ, ∀ x : Sphere E, (x : E) ∈ B →
      ‖EuclideanGeometry.inversion (q : E) 1 (x : E) - o‖ ^ 2 = R := by
  letI : Nonempty B := hB
  let p : E := (EuclideanGeometry.orthogonalProjection B (q : E) : B)
  have hp := EuclideanGeometry.orthogonalProjection_mem (s := B) (q : E)
  let w := p - (q : E)
  have hw : w ≠ 0 := sub_ne_zero.mpr (fun h ↦ hq (h ▸ hp))
  have hnorm : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hw)
  let o := (q : E) + (2 * ‖w‖ ^ 2)⁻¹ • w
  refine ⟨o, ‖o - (q : E)‖ ^ 2, fun x hx ↦ ?_⟩
  have hne : x ≠ q := fun he ↦ hq (he ▸ hx)
  apply (inversion_circle_equation q x hne o _).mpr
  have hwdir : w ∈ B.directionᗮ :=
    EuclideanGeometry.orthogonalProjection_vsub_mem_direction_orthogonal B (q : E)
  have hxd : (x : E) - p ∈ B.direction := B.vsub_mem_direction hx hp
  have hinner : inner ℝ w ((x : E) - (q : E)) = ‖w‖ ^ 2 := by
    rw [show (x : E) - (q : E) = ((x : E) - p) + w by dsimp [w]; abel,
      inner_add_right, real_inner_comm ((x : E) - p) w,
      Submodule.inner_right_of_mem_orthogonal hxd hwdir, zero_add, real_inner_self_eq_norm_sq]
  simp only [sub_self, zero_smul, sub_zero]
  have he : o - (q : E) = (2 * ‖w‖ ^ 2)⁻¹ • w := by dsimp [o]; abel
  rw [he, real_inner_smul_left, hinner]
  field_simp

private theorem SphereChart.rechart_product {A B : AffineSubspace ℝ E}
    (s : SphereChart A) (hq : (s.q : E) ∉ B) {u v : s.sectionDir}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {a b d e : ℝˣ}
    (ha : (s.ofPlane ((a : ℝ) • u) : E) ∈ B) (hb : (s.ofPlane ((b : ℝ) • u) : E) ∈ B)
    (hd : (s.ofPlane ((d : ℝ) • v) : E) ∈ B) (he : (s.ofPlane ((e : ℝ) • v) : E) ∈ B)
    (hab : a ≠ b) (hde : d ≠ e) : a * b = d * e := by
  obtain ⟨o, R, h⟩ := section_maps_to_circle s.q B hq ⟨_, ha⟩
  have hh (w : s.sectionDir) (hw : (s.ofPlane w : E) ∈ B) :
      ‖(w : E) - (o - s.origin)‖ ^ 2 = R := by
    have hn := h _ hw
    change ‖s.inv (s.ofPlane w : E) - o‖ ^ 2 = R at hn
    rw [s.ofPlane_invert] at hn
    rwa [sub_sub_eq_add_sub]
  apply Units.ext
  exact circle_equal_products_of_mem (show ‖(u : E)‖ = 1 from hu) (show ‖(v : E)‖ = 1 from hv)
    (hh _ ha) (hh _ hb) (hh _ hd) (hh _ he)
    (fun h ↦ hab (Units.ext h)) (fun h ↦ hde (Units.ext h))

private theorem rechart_obstruction {c : Sphere E → K} {A B D L : AffineSubspace ℝ E}
    (hA : finrank ℝ A.direction ≤ 3)
    (hc : ∀ B : AffineSubspace ℝ E, finrank ℝ B.direction ≤ 2 → ColorBound c B 3)
    (hBA : B ≤ A) (hDA : D ≤ A) (hB : finrank ℝ B.direction ≤ 2)
    (hD : finrank ℝ D.direction ≤ 2)
    (s : SphereChart A) (hqp : c s.q = c s.p)
    (hqB : (s.q : E) ∈ B) (hpB : (s.p : E) ∈ B)
    (hqD : (s.q : E) ∈ D) (hpD : (s.p : E) ∈ D) (hqL : (s.q : E) ∉ L)
    {x x' y z w n : Sphere E} (hxB : (x : E) ∈ B) (hx'B : (x' : E) ∈ B)
    (hyB : (y : E) ∈ B) (hzD : (z : E) ∈ D) (hwD : (w : E) ∈ D) (hnD : (n : E) ∈ D)
    (hxL : (x : E) ∈ L) (hx'L : (x' : E) ∈ L) (hzL : (z : E) ∈ L) (hnL : (n : E) ∈ L)
    (hxx' : x ≠ x') (hxn : c x' = c x) (hnp : n ≠ s.p) (hnc : c n = c s.p)
    (hcolors : [c s.p, c x, c y, c z, c w].Nodup) : False := by
  have hh := hcolors
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hh
  obtain ⟨u, hu, hLu, hCu, ⟨a, _, ha⟩, b, hb⟩ := s.axis_colors (hc B hB) hBA hB hqB hpB
    hqp hxB hyB (by grind) (by grind) (by grind)
  obtain ⟨v, hv, hLv, hCv, ⟨d, _, hd⟩, e, he⟩ := s.axis_colors (hc D hD) hDA hD hqD hpD
    hqp hzD hwD (by grind) (by grind) (by grind)
  have hxc : (x : E) ∉ D := by
    intro hx
    have h := section_atMostThree (hc D hD) _ hpD _ hzD _ hwD _ hx
      (by grind) (by grind) (by grind)
    grind
  obtain ⟨huv, huv'⟩ := different_axes s hLu hLv ⟨(a : ℝ) • u, by rwa [ha], by rwa [ha]⟩
  let C := c ∘ s.ofPlane
  let g : CrossAxes C (c s.p) (c x) (c y) (c z) (c w) :=
    ⟨u, v, hu, hv, huv, huv', hcolors, congrArg c s.ofPlane_zero, hCu, hCv,
      ⟨a, congrArg c ha⟩, ⟨b, congrArg c hb⟩, ⟨d, congrArg c hd⟩, ⟨e, congrArg c he⟩⟩
  obtain ⟨a', ha'⟩ := axis_realization s hLu hBA hx'B
    (fun h ↦ (show c x ≠ c s.p by grind) (hxn.symm.trans (congrArg c h)))
    (fun h ↦ hqL (h ▸ hx'L))
  obtain ⟨r, hr⟩ := axis_realization s hLv hDA hnD hnp (fun h ↦ hqL (h ▸ hnL))
  have hab : a ≠ a' := fun h ↦ hxx' (ha.symm.trans (h ▸ ha'))
  have hdr : d ≠ r := by
    intro h
    have hzr := hd.symm.trans (h ▸ hr)
    have hc' := congrArg c hzr
    grind
  have hprod : a * a' = d * r := s.rechart_product hqL hu hv
    (by rwa [ha]) (by rwa [ha']) (by rwa [hd]) (by rwa [hr]) hab hdr
  have color_r := g.same_color_forces_partner (s.circle_colors hA hc)
    (congrArg c ha) ((congrArg c ha').trans hxn) (congrArg c hd) hprod
  change c (s.ofPlane ((r : ℝ) • v)) = c w at color_r
  rw [hr, hnc] at color_r
  grind

private theorem different_color_axes {C : E → K} {u v : E} {k : K} {a : ℝˣ}
    (ha : a ∈ axisClass C u k) (hv : ∀ r : ℝ, C (r • v) ≠ k) :
    u ≠ v ∧ -u ≠ v := by
  constructor
  · rintro rfl
    exact hv _ ha
  · intro h
    apply hv (-(a : ℝ))
    change C ((-(a : ℝ)) • v) = k
    rw [← h, neg_smul, smul_neg, neg_neg]
    exact ha

private theorem unit_axes_disjoint {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : u ≠ v) (hneg : -u ≠ v) {a b : ℝ} (ha : a ≠ 0) :
    a • u ≠ b • v := by
  intro he
  have h : u = (b / a) • v := by
    have hh := congrArg (fun w : E ↦ a⁻¹ • w) he
    rwa [smul_smul, smul_smul, inv_mul_cancel₀ ha, one_smul, mul_comm a⁻¹ b,
      ← div_eq_mul_inv] at hh
  have hn : |b / a| = 1 := by
    have hh := congrArg norm h
    rwa [norm_smul, Real.norm_eq_abs, hu, hv, mul_one, eq_comm] at hh
  by_cases hb : 0 ≤ b / a
  · rw [abs_of_nonneg hb] at hn
    rw [hn, one_smul] at h
    exact huv h
  · rw [abs_of_neg (lt_of_not_ge hb)] at hn
    have he' : b / a = -1 := by linarith
    rw [he', neg_smul, one_smul] at h
    exact hneg (by rw [h, neg_neg])

private theorem SphereChart.circle_section {A : AffineSubspace ℝ E} (s : SphereChart A)
    (hA : finrank ℝ A.direction ≤ 3) {o : s.sectionDir} {R : ℝ}
    (h : ∃ z : s.sectionDir, ‖z - o‖ ^ 2 = R) :
    ∃ B : AffineSubspace ℝ E, B ≤ A ∧ finrank ℝ B.direction ≤ 2 ∧
      ∀ z : s.sectionDir, ‖z - o‖ ^ 2 = R → (s.ofPlane z : E) ∈ B := by
  have hnorm (z : s.sectionDir) :
      ‖s.inv (s.ofPlane z : E) - ((o : E) + s.origin)‖ ^ 2 = ‖z - o‖ ^ 2 := by
    rw [s.ofPlane_invert, add_sub_add_right_eq_sub]
    rfl
  obtain ⟨a, ha⟩ := h
  obtain ⟨B, hBA, hB, hmem⟩ := inversion_circle_section s.q s.hq ((o : E) + s.origin) R
    ⟨s.ofPlane a, (s.ofPlane_mem a).1, s.ofPlane_ne_pole a, (hnorm a).trans ha⟩
  exact ⟨B, hBA, by omega, fun z hz ↦
    (hmem _).mpr ⟨(s.ofPlane_mem z).1, s.ofPlane_ne_pole z, (hnorm z).trans hz⟩⟩

set_option maxHeartbeats 700000 in
private theorem mixed_axes_impossible {c : Sphere E → K} {A : AffineSubspace ℝ E}
    (s : SphereChart A) (hA : finrank ℝ A.direction ≤ 3)
    (hc : ∀ B : AffineSubspace ℝ E, finrank ℝ B.direction ≤ 2 → ColorBound c B 3)
    (hqp : c s.q = c s.p) {a b d e : K}
    (g : CrossAxes (c ∘ s.ofPlane) (c s.p) a b d e)
    {x y : ℝˣ} (hx : x ∈ axisClass (c ∘ s.ofPlane) g.u a)
    (hy : y ∈ axisClass (c ∘ s.ofPlane) g.u b) (hxy : (x : ℝ) * (y : ℝ) < 0)
    (w : s.sectionDir) (hw : ‖w‖ = 1)
    (hwpal : ∀ r : ℝ, c (s.ofPlane (r • w)) = c s.p ∨
      c (s.ofPlane (r • w)) = a ∨ c (s.ofPlane (r • w)) = d)
    {t : ℝˣ} (ht : t ∈ axisClass (c ∘ s.ofPlane) w d) : False := by
  let C := c ∘ s.ofPlane
  have hh := g.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hh
  have hxC : C ((x : ℝ) • g.u) = a := hx
  have hyC : C ((y : ℝ) • g.u) = b := hy
  have htC : C ((t : ℝ) • w) = d := ht
  obtain ⟨z, hz⟩ := g.right_e
  have hzC : C ((z : ℝ) • g.v) = e := hz
  obtain ⟨l, r, hl, hr, hcol⟩ := opposite_circle_colors g.hu g.hv hw g.huv g.huv'
    (s.circle_colors hA hc) (by grind) (by grind) (by grind) hx hy hz hxy
  have ha (q : ℝˣ) (hq : q = l ∨ q = r) : q ∈ axisClass C w a := by
    change c (s.ofPlane ((q : ℝ) • w)) = a
    have h₁ := hcol q hq
    change c (s.ofPlane ((q : ℝ) • w)) = a ∨
      c (s.ofPlane ((q : ℝ) • w)) = b ∨ c (s.ofPlane ((q : ℝ) • w)) = e at h₁
    have h₂ := hwpal (q : ℝ)
    grind
  obtain ⟨j, hj, hjt⟩ : ∃ j : ℝˣ, j ∈ axisClass C w a ∧ (j : ℝ) * (t : ℝ) < 0 := by
    rcases lt_or_gt_of_ne t.ne_zero with ht' | ht'
    · exact ⟨r, ha r (Or.inr rfl), mul_neg_of_pos_of_neg hr ht'⟩
    · exact ⟨l, ha l (Or.inl rfl), mul_neg_of_neg_of_pos hl ht'⟩
  have hjC : C ((j : ℝ) • w) = a := hj
  have hwv := different_color_axes (C := C) (v := g.v) (a := j) hj (fun q ↦ by
    have h := g.right_colors q
    change C (q • g.v) = c s.p ∨ C (q • g.v) = d ∨ C (q • g.v) = e at h
    grind)
  obtain ⟨o, R, hR, h₁, h₂, h₃⟩ := circle_through_opposite_pair hw g.hv hwv.1 hwv.2 hjt z.ne_zero
  obtain ⟨a₁, a₂, ha₁, ha₂, haeq⟩ := circle_crosses_unit_line g.hu hR
  have hmem₁ := (haeq a₁).mpr (Or.inl rfl)
  have hmem₂ := (haeq a₂).mpr (Or.inr rfl)
  have hAColor (v : ℝ) (hv : ‖v • g.u - o‖ ^ 2 = R) : C (v • g.u) = a := by
    have h := s.circle_colors (c := c) hA hc o R _ h₁ _ h₂ _ h₃ _ hv
      (hjC.trans_ne ((show a ≠ d by grind).trans_eq htC.symm))
      (hjC.trans_ne ((show a ≠ e by grind).trans_eq hzC.symm))
      (htC.trans_ne ((show d ≠ e by grind).trans_eq hzC.symm))
    change C (v • g.u) = C ((j : ℝ) • w) ∨ C (v • g.u) = C ((t : ℝ) • w) ∨
      C (v • g.u) = C ((z : ℝ) • g.v) at h
    rw [hjC, htC, hzC] at h
    have h' := g.left_colors v
    grind
  obtain ⟨B, hBA, hB, hqB, hLB⟩ := s.line_section g.u (by intro h; have hn := g.hu; simp [h] at hn)
  obtain ⟨L, _, _, hqL, hLL⟩ := s.line_section w (by intro h; simp [h] at hw)
  obtain ⟨D, hDA, hD, hLD⟩ := s.circle_section hA ⟨_, h₁⟩
  let p' := s.ofPlane (a₁ • g.u)
  let q' := s.ofPlane (a₂ • g.u)
  have hp' : c p' = a := hAColor a₁ hmem₁
  have hq' : c q' = a := hAColor a₂ hmem₂
  have hneq : p' ≠ q' := by
    intro h
    have he := s.ofPlane_injective h
    have he' : (a₁ - a₂) • g.u = 0 := by rw [sub_smul, he, sub_self]
    have hu' : g.u ≠ 0 := fun h₀ ↦ by have := g.hu; simp [h₀] at this
    exact smul_ne_zero (by linarith) hu' he'
  let s' : SphereChart A := ⟨q', p', (s.ofPlane_mem _).1, (s.ofPlane_mem _).1, hneq⟩
  have hp'B : (p' : E) ∈ B := (hLB _).mpr ⟨_, rfl⟩
  have hq'B : (q' : E) ∈ B := (hLB _).mpr ⟨_, rfl⟩
  have hp'D : (p' : E) ∈ D := hLD _ hmem₁
  have hq'D : (q' : E) ∈ D := hLD _ hmem₂
  have hwu := different_color_axes ht (v := g.u) (fun q ↦ by
    have h := g.left_colors q
    change C (q • g.u) = c s.p ∨ C (q • g.u) = a ∨ C (q • g.u) = b at h
    grind)
  have hq'L : (q' : E) ∉ L := by
    intro h
    obtain ⟨v, hv⟩ := (hLL _).mp h
    have hv' : v ≠ 0 := by
      intro he
      rw [he, zero_smul] at hv
      have hu₀ : g.u ≠ 0 := fun h₀ ↦ by have := g.hu; simp [h₀] at this
      exact smul_ne_zero ha₂.ne' hu₀ hv.symm
    exact unit_axes_disjoint hw g.hu hwu.1 hwu.2 hv' hv
  have hpB : (s.p : E) ∈ B := by rw [← s.ofPlane_zero]; exact (hLB _).mpr ⟨0, zero_smul _ _⟩
  have hpL : (s.p : E) ∈ L := by rw [← s.ofPlane_zero]; exact (hLL _).mpr ⟨0, zero_smul _ _⟩
  let b' := s.ofPlane ((y : ℝ) • g.u)
  let d' := s.ofPlane ((t : ℝ) • w)
  let e' := s.ofPlane ((z : ℝ) • g.v)
  let n' := s.ofPlane ((j : ℝ) • w)
  have hn'p' : n' ≠ p' := fun h ↦
    unit_axes_disjoint hw g.hu hwu.1 hwu.2 j.ne_zero (s.ofPlane_injective h)
  have hsqp : c s'.q = c s'.p := hq'.trans hp'.symm
  have hcolors : [c s'.p, c s.p, c b', c d', c e'].Nodup := by
    change [c p', c s.p, C ((y : ℝ) • g.u), C ((t : ℝ) • w), C ((z : ℝ) • g.v)].Nodup
    rw [hp', hyC, htC, hzC]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true]
    grind
  exact rechart_obstruction (L := L) hA hc hBA hDA hB hD s' hsqp hq'B hp'B hq'D hp'D hq'L
    (y := b') (z := d') (w := e') (n := n') hpB hqB
    ((hLB _).mpr ⟨_, rfl⟩) (hLD _ h₂) (hLD _ h₃) (hLD _ h₁)
    hpL hqL ((hLL _).mpr ⟨_, rfl⟩) ((hLL _).mpr ⟨_, rfl⟩) s.hpq hqp hn'p'
    (hjC.trans hp'.symm) hcolors

private def CrossAxes.swapLeft {C : E → K} {k a b d e : K}
    (g : CrossAxes C k a b d e) : CrossAxes C k b a d e :=
  ⟨g.u, g.v, g.hu, g.hv, g.huv, g.huv', by
    have hh := g.distinct
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true] at hh ⊢
    grind, g.zero_color, fun r ↦ (g.left_colors r).imp_right Or.symm, g.right_colors,
    g.left_b, g.left_a, g.right_d, g.right_e⟩

private def CrossAxes.swapRight {C : E → K} {k a b d e : K}
    (g : CrossAxes C k a b d e) : CrossAxes C k a b e d :=
  ⟨g.u, g.v, g.hu, g.hv, g.huv, g.huv', by
    have hh := g.distinct
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true] at hh ⊢
    grind, g.zero_color, g.left_colors, fun r ↦ (g.right_colors r).imp_right Or.symm,
    g.left_a, g.left_b, g.right_e, g.right_d⟩

private def CrossAxes.swapAxes {C : E → K} {k a b d e : K}
    (g : CrossAxes C k a b d e) : CrossAxes C k d e a b :=
  ⟨g.v, g.u, g.hv, g.hu, g.huv.symm, unit_directions_swap g.huv', by
    have hh := g.distinct
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true] at hh ⊢
    grind, g.zero_color, g.right_colors, g.left_colors, g.right_d, g.right_e, g.left_a, g.left_b⟩

private def TwoSigns (X : Set ℝˣ) : Prop :=
  ∃ r s : ℝˣ, r ∈ X ∧ s ∈ X ∧ (r : ℝ) < 0 ∧ 0 < (s : ℝ)

private theorem CrossAxes.right_signs {C : E → K} {k a b d e : K}
    (g : CrossAxes C k a b d e)
    (hc : ∀ o : E, ∀ R : ℝ, AtMostThree C {z | ‖z - o‖ ^ 2 = R})
    {x y : ℝˣ} (hx : x ∈ axisClass C g.u a) (hy : y ∈ axisClass C g.u b)
    (hxy : (x : ℝ) * (y : ℝ) < 0) :
    TwoSigns (axisClass C g.v d) ∧ TwoSigns (axisClass C g.v e) := by
  have hh := g.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hh
  have havoid (r : ℝ) : C (r • g.v) ≠ a ∧ C (r • g.v) ≠ b := by
    have h := g.right_colors r
    grind
  obtain ⟨z, hz⟩ := g.right_d
  obtain ⟨w, hw⟩ := g.right_e
  exact ⟨opposite_axis_class g.hu g.hv g.huv g.huv' hc (by grind) (by grind) (by grind)
    havoid hx hy hz hxy,
    opposite_axis_class g.hu g.hv g.huv g.huv' hc (by grind) (by grind) (by grind)
    havoid hx hy hw hxy⟩

private theorem radial_palette {C : E → K} {w : E} {k i j : K} (hzero : C 0 = k)
    (hc : AtMostThree C (Set.range fun r : ℝ ↦ r • w))
    (hki : k ≠ i) (hkj : k ≠ j) (hij : i ≠ j)
    {p q : ℝˣ} (hp : p ∈ axisClass C w i) (hq : q ∈ axisClass C w j) (r : ℝ) :
    C (r • w) = k ∨ C (r • w) = i ∨ C (r • w) = j := by
  have hp' : C ((p : ℝ) • w) = i := hp
  have hq' : C ((q : ℝ) • w) = j := hq
  have h := hc 0 ⟨0, zero_smul _ _⟩ _ ⟨(p : ℝ), rfl⟩ _ ⟨(q : ℝ), rfl⟩ _ ⟨r, rfl⟩
  rw [hzero, hp', hq'] at h
  exact h hki hkj hij

private def RadialPair (C : E → K) (w : E) (k a b : K) : Prop :=
  (∀ r : ℝ, C (r • w) = k ∨ C (r • w) = a ∨ C (r • w) = b) ∧
    (axisClass C w a).Nonempty ∧ (axisClass C w b).Nonempty

private theorem RadialPair.swap {C : E → K} {w : E} {k a b : K}
    (h : RadialPair C w k a b) : RadialPair C w k b a :=
  ⟨fun r ↦ (h.1 r).imp_right Or.symm, h.2.2, h.2.1⟩

private theorem CrossAxes.radial_pairs {C : E → K} {k a b d e : K}
    (g : CrossAxes C k a b d e)
    (hc : ∀ o : E, ∀ R : ℝ, AtMostThree C {z | ‖z - o‖ ^ 2 = R})
    {x y : ℝˣ} (hx : x ∈ axisClass C g.u a) (hy : y ∈ axisClass C g.u b)
    (hxy : (x : ℝ) * (y : ℝ) < 0) (w : E) (hw : ‖w‖ = 1)
    (hl : AtMostThree C (Set.range fun r : ℝ ↦ r • w)) :
    RadialPair C w k a b ∨ RadialPair C w k d e ∨ RadialPair C w k a d ∨
      RadialPair C w k a e ∨ RadialPair C w k b d ∨ RadialPair C w k b e := by
  have hh := g.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hh
  obtain ⟨⟨z, _, hz, _, hzneg, _⟩, ⟨_, t, _, ht, _, htpos⟩⟩ := g.right_signs hc hx hy hxy
  have hzt := mul_neg_of_neg_of_pos hzneg htpos
  have h₁ (i : K) {r : ℝˣ} (hr : r ∈ axisClass C g.u i) (hid : i ≠ d) (hie : i ≠ e) :
      ∃ l : ℝˣ, l ∈ axisClass C w d ∨ l ∈ axisClass C w e ∨ l ∈ axisClass C w i := by
    obtain ⟨l, r, _, _, h⟩ := opposite_circle_colors g.hv g.hu hw g.huv.symm
      (unit_directions_swap g.huv') hc (by grind) hid.symm hie.symm hz ht hr hzt
    exact ⟨l, h l (Or.inl rfl)⟩
  have h₂ (i : K) {r : ℝˣ} (hr : r ∈ axisClass C g.v i) (hia : i ≠ a) (hib : i ≠ b) :
      ∃ l : ℝˣ, l ∈ axisClass C w a ∨ l ∈ axisClass C w b ∨ l ∈ axisClass C w i := by
    obtain ⟨l, r, _, _, h⟩ := opposite_circle_colors g.hu g.hv hw g.huv g.huv'
      hc (by grind) hia.symm hib.symm hx hy hr hxy
    exact ⟨l, h l (Or.inl rfl)⟩
  have hp (i j : K) {l r : ℝˣ} (h₁ : l ∈ axisClass C w i) (h₂ : r ∈ axisClass C w j)
      (hki : k ≠ i) (hkj : k ≠ j) (hij : i ≠ j) : RadialPair C w k i j :=
    ⟨radial_palette g.zero_color hl hki hkj hij h₁ h₂, ⟨l, h₁⟩, ⟨r, h₂⟩⟩
  obtain ⟨l, hd | he | ha⟩ := h₁ a hx (by grind) (by grind)
  · obtain ⟨r, ha | hb | he⟩ := h₂ e ht (by grind) (by grind)
    · exact Or.inr (Or.inr (Or.inl (hp a d ha hd (by grind) (by grind) (by grind))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hp b d hb hd (by grind) (by grind) (by grind))))))
    · exact Or.inr (Or.inl (hp d e hd he (by grind) (by grind) (by grind)))
  · obtain ⟨r, ha | hb | hd⟩ := h₂ d hz (by grind) (by grind)
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hp a e ha he (by grind) (by grind) (by grind)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hp b e hb he (by grind) (by grind) (by grind))))))
    · exact Or.inr (Or.inl (hp d e hd he (by grind) (by grind) (by grind)))
  · obtain ⟨r, hd | he | hb⟩ := h₁ b hy (by grind) (by grind)
    · exact Or.inr (Or.inr (Or.inl (hp a d ha hd (by grind) (by grind) (by grind))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hp a e ha he (by grind) (by grind) (by grind)))))
    · exact Or.inl (hp a b ha hb (by grind) (by grind) (by grind))

private theorem SphereChart.radial_dichotomy {c : Sphere E → K} {A : AffineSubspace ℝ E}
    (s : SphereChart A) (hA : finrank ℝ A.direction ≤ 3)
    (hc : ∀ B : AffineSubspace ℝ E, finrank ℝ B.direction ≤ 2 → ColorBound c B 3)
    (hqp : c s.q = c s.p) {a b d e : K}
    (g : CrossAxes (c ∘ s.ofPlane) (c s.p) a b d e)
    {x y : ℝˣ} (hx : x ∈ axisClass (c ∘ s.ofPlane) g.u a)
    (hy : y ∈ axisClass (c ∘ s.ofPlane) g.u b) (hxy : (x : ℝ) * (y : ℝ) < 0)
    (w : s.sectionDir) (hw : ‖w‖ = 1) :
    RadialPair (c ∘ s.ofPlane) w (c s.p) a b ∨ RadialPair (c ∘ s.ofPlane) w (c s.p) d e := by
  have hw' : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hxy' : (y : ℝ) * (x : ℝ) < 0 := by rwa [mul_comm]
  rcases g.radial_pairs (s.circle_colors hA hc) hx hy hxy w hw (s.line_colors hc w hw') with
    hab | hde | had | hae | hbd | hbe
  · exact Or.inl hab
  · exact Or.inr hde
  · obtain ⟨t, ht⟩ := had.2.2
    exact (mixed_axes_impossible s hA hc hqp g hx hy hxy w hw had.1 ht).elim
  · obtain ⟨t, ht⟩ := hae.2.2
    exact (mixed_axes_impossible s hA hc hqp g.swapRight hx hy hxy w hw hae.1 ht).elim
  · obtain ⟨t, ht⟩ := hbd.2.2
    exact (mixed_axes_impossible s hA hc hqp g.swapLeft hy hx hxy' w hw hbd.1 ht).elim
  · obtain ⟨t, ht⟩ := hbe.2.2
    exact (mixed_axes_impossible s hA hc hqp g.swapLeft.swapRight hy hx hxy' w hw hbe.1 ht).elim

private theorem initial_cross_axes {c : Sphere E → K} {A : AffineSubspace ℝ E}
    (hc : ∀ B : AffineSubspace ℝ E, finrank ℝ B.direction ≤ 2 → ColorBound c B 3)
    {t : Finset K} (ht : t.card = 5) {x : t → Sphere E} (hcx : ∀ i, c (x i) = i.val)
    (g : Crossing c A t x) :
    ∃ (s : SphereChart A) (a b d e : K)
      (G : CrossAxes (c ∘ s.ofPlane) (c s.p) a b d e) (u v : ℝˣ),
      c s.q = c s.p ∧ u ∈ axisClass (c ∘ s.ofPlane) G.u a ∧
        v ∈ axisClass (c ∘ s.ofPlane) G.u b ∧ (u : ℝ) * (v : ℝ) < 0 := by
  classical
  let a := g.i.val
  let b := g.j.val
  let k := c g.p
  let s : SphereChart A := ⟨g.q, g.p, g.plane_le g.q_mem, g.plane_le g.p_mem, g.endpoints_ne⟩
  have hab : a ≠ b := fun h ↦ g.indices_ne (Subtype.ext h)
  have hk := (g.lower_palette k).mp ⟨g.p, g.p_lower, rfl⟩
  have hbmem : b ∈ t.erase a := Finset.mem_erase.mpr ⟨hab.symm, g.j.property⟩
  have hkmem : k ∈ (t.erase a).erase b :=
    Finset.mem_erase.mpr ⟨hk.2.2, Finset.mem_erase.mpr ⟨hk.2.1, hk.1⟩⟩
  let T := ((t.erase a).erase b).erase k
  have hT : T.card = 2 := by
    dsimp [T]
    rw [Finset.card_erase_of_mem hkmem, Finset.card_erase_of_mem hbmem,
      Finset.card_erase_of_mem g.i.property, ht]
  obtain ⟨d, e, hde, heq⟩ := Finset.card_eq_two.mp hT
  have dh : d ≠ k ∧ d ≠ b ∧ d ≠ a ∧ d ∈ t := by
    have h : d ∈ T := heq ▸ Finset.mem_insert_self d {e}
    simpa only [T, Finset.mem_erase] using h
  have eh : e ≠ k ∧ e ≠ b ∧ e ≠ a ∧ e ∈ t := by
    have h : e ∈ T := heq ▸ (Finset.mem_insert_of_mem (Finset.mem_singleton_self e) : e ∈ {d, e})
    simpa only [T, Finset.mem_erase] using h
  obtain ⟨z, hz, hzd⟩ := (g.lower_palette d).mpr ⟨dh.2.2.2, dh.2.2.1, dh.2.1⟩
  obtain ⟨w, hw, hwe⟩ := (g.lower_palette e).mpr ⟨eh.2.2.2, eh.2.2.1, eh.2.1⟩
  have hP := g.plane_rank
  have hB : finrank ℝ g.lower.direction ≤ 2 := by have := g.lower_rank; omega
  have hqp : c s.q = c s.p := g.same_color.symm
  have hka : c s.p ≠ c (x g.i) := (hcx g.i) ▸ hk.2.1
  have hkb : c s.p ≠ c (x g.j) := (hcx g.j) ▸ hk.2.2
  have hab' : c (x g.i) ≠ c (x g.j) := by rw [hcx, hcx]; exact hab
  obtain ⟨u, hu, hLu, hCu, ⟨p, hp, hpu⟩, q, hqu⟩ := s.axis_colors
    (hc _ hP) g.plane_le hP g.q_mem g.p_mem hqp g.x_mem g.y_mem hka hkb hab'
  obtain ⟨v, hv, hLv, hCv, ⟨r, _, hrv⟩, t', htv⟩ := s.axis_colors
    (hc _ hB) g.lower_le hB g.q_lower g.p_lower hqp hz hw
    (by show k ≠ c z; rw [hzd]; exact dh.1.symm)
    (by show k ≠ c w; rw [hwe]; exact eh.1.symm) (by rwa [hzd, hwe])
  have hxB : (x g.i : E) ∉ g.lower := fun hh ↦
    ((g.lower_palette _).mp ⟨x g.i, hh, rfl⟩).2.1 (hcx g.i)
  obtain ⟨huv, huv'⟩ := different_axes s hLu hLv
    ⟨(p : ℝ) • u, by rw [hpu]; exact g.x_mem, by rwa [hpu]⟩
  have hnodup : [c s.p, a, b, d, e].Nodup := by
    change [k, a, b, d, e].Nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    exact ⟨⟨hk.2.1, hk.2.2, dh.1.symm, eh.1.symm⟩,
      ⟨hab, dh.2.2.1.symm, eh.2.2.1.symm⟩, ⟨dh.2.1.symm, eh.2.1.symm⟩, hde, id⟩
  let G : CrossAxes (c ∘ s.ofPlane) (c s.p) a b d e :=
    ⟨u, v, hu, hv, huv, huv', hnodup, congrArg c s.ofPlane_zero,
      by simpa only [hcx, Function.comp_apply] using hCu,
      by simpa only [hzd, hwe, Function.comp_apply] using hCv,
      ⟨p, (congrArg c hpu).trans (hcx _)⟩, ⟨q, (congrArg c hqu).trans (hcx _)⟩,
      ⟨r, (congrArg c hrv).trans hzd⟩, ⟨t', (congrArg c htv).trans hwe⟩⟩
  have hxq : x g.i ≠ g.q := fun h ↦ hka (hqp.symm.trans (congrArg c h).symm)
  have hyq : x g.j ≠ g.q := fun h ↦ hkb (hqp.symm.trans (congrArg c h).symm)
  obtain ⟨coeff, hcoeff, he'⟩ := inversion_crossing_rays g.endpoints_ne hxq hyq
    (fun h ↦ hab' (congrArg c h)) g.m_inside g.m_xy (by rw [Set.pair_comm]; exact g.m_pq)
  change s.inv (x g.j : E) - s.origin = coeff • (s.inv (x g.i : E) - s.origin) at he'
  rw [← hqu, ← hpu, s.ofPlane_invert, s.ofPlane_invert, add_sub_cancel_right,
    add_sub_cancel_right] at he'
  have hE : ((q : ℝ) - coeff * (p : ℝ)) • (u : E) = 0 := by
    change (q : ℝ) • (u : E) = coeff • ((p : ℝ) • (u : E)) at he'
    rw [sub_smul, mul_smul, he', sub_self]
  have hu' : (u : E) ≠ 0 := fun h ↦ by change ‖(u : E)‖ = 1 at hu; simp [h] at hu
  have hq : (q : ℝ) = coeff * (p : ℝ) :=
    sub_eq_zero.mp ((smul_eq_zero.mp hE).resolve_right hu')
  exact ⟨s, a, b, d, e, G, p, q, hqp, (congrArg c hpu).trans (hcx _),
    (congrArg c hqu).trans (hcx _), mul_neg_of_pos_of_neg hp (hq ▸ mul_neg_of_neg_of_pos hcoeff hp)⟩

private theorem subgroup_eq_of_coset {H G : Subgroup ℝˣ} {X : Set ℝˣ} {x : ℝˣ}
    (hH : ∀ r, r ∈ X ↔ r / x ∈ H) (hG : ∀ r, r ∈ X ↔ r / x ∈ G) : H = G := by
  ext r
  simpa only [mul_div_cancel_right] using (hH (r * x)).symm.trans (hG (r * x))

private theorem CrossAxes.radial_fourth_power {C : E → K} {k a b d e : K}
    (g : CrossAxes C k a b d e)
    (hc : ∀ o : E, ∀ R : ℝ, AtMostThree C {z | ‖z - o‖ ^ 2 = R})
    {x y z t : ℝˣ} {H : Subgroup ℝˣ}
    (hH : FourCosets (axisClass C g.u a) (axisClass C g.u b)
      (axisClass C g.v d) (axisClass C g.v e) x y z t H)
    (hx : x ∈ axisClass C g.u a) (hy : y ∈ axisClass C g.u b)
    (hz : z ∈ axisClass C g.v d) (ht : t ∈ axisClass C g.v e)
    {w : E} (hw : ‖w‖ = 1)
    (hp : RadialPair C w k a b ∨ RadialPair C w k d e)
    (r : ℝˣ) (hr : C ((r : ℝ) • w) ≠ k) : (r / x) ^ 4 ∈ H := by
  have hh := g.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hh
  have step {i j l m : K} (f : CrossAxes C k i j l m) {p q : ℝˣ}
      (hp : p ∈ axisClass C f.u i) (hq : q ∈ axisClass C f.u j)
      (hH' : ∀ r, r ∈ axisClass C f.u i ↔ r / p ∈ H)
      (hpair : RadialPair C w k l m) : (r / p) ^ 4 ∈ H := by
    obtain ⟨u, hu⟩ := hpair.2.1
    obtain ⟨v, hv⟩ := hpair.2.2
    have hdiff := f.distinct
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true] at hdiff
    obtain ⟨hn, hn'⟩ := different_color_axes hp (v := w) (fun q ↦ by
      have h := hpair.1 q
      grind)
    let f' : CrossAxes C k i j l m := ⟨f.u, w, f.hu, hw, hn, hn', f.distinct, f.zero_color,
      f.left_colors, hpair.1, ⟨p, hp⟩, ⟨q, hq⟩, ⟨u, hu⟩, ⟨v, hv⟩⟩
    obtain ⟨G, hG⟩ := f'.cosets hc hp hq hu hv
    have hEq := subgroup_eq_of_coset hG.x_mem hH'
    rw [← hEq]
    apply hG.fourth_powers
    exact Or.inr (Or.inr ((hpair.1 (r : ℝ)).resolve_left hr))
  rcases hp with hpair | hpair
  · have hp := step g.swapAxes hz ht hH.z_mem hpair
    have hq := hH.fourth_powers (r := z) (Or.inr (Or.inr (Or.inl hz)))
    have h := H.mul_mem hp hq
    rw [← mul_pow, div_mul_div_cancel] at h
    exact h
  · exact step g hx hy hH.x_mem hpair

private theorem CrossAxes.rank_gt_one {C : E → K} {k a b d e : K}
    (g : CrossAxes C k a b d e) : 1 < Module.rank ℝ E := by
  rw [← finrank_eq_rank, ← Nat.cast_one (R := Cardinal), Nat.cast_lt]
  by_contra! h
  obtain ⟨w, hw⟩ := (finrank_le_one_iff.mp h)
  obtain ⟨r, hr⟩ := hw g.u
  obtain ⟨t, ht⟩ := hw g.v
  have hu : g.u ≠ 0 := fun h ↦ by have hx := g.hu; simp [h] at hx
  have hr' : r ≠ 0 := fun h ↦ hu (by rw [← hr, h, zero_smul])
  have hEq : (t / r) • g.u = (1 : ℝ) • g.v := by
    rw [← hr, smul_smul, div_mul_cancel₀ _ hr', ht, one_smul]
  by_cases ht' : t = 0
  · have hv := g.hv
    rw [← ht, ht', zero_smul, norm_zero] at hv
    exact zero_ne_one hv
  · exact unit_axes_disjoint g.hu g.hv g.huv g.huv' (div_ne_zero ht' hr') hEq

private theorem circle_norm_interval {o : E} {R : ℝ}
    (hE : 1 < Module.rank ℝ E) (ho : o ≠ 0) (hR : 0 < R) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧
      ∀ r ∈ Set.Ioo a b, ∃ z : E, ‖z - o‖ ^ 2 = R ∧ ‖z‖ = r := by
  let n := ‖o‖
  let t := Real.sqrt R
  let u := ‖o‖⁻¹ • o
  have hn : 0 < n := norm_pos_iff.mpr ho
  have ht : 0 < t := Real.sqrt_pos.2 hR
  have hu : ‖u‖ = 1 := unit_direction ho
  have huo : n • u = o := unit_direction_smul o ho
  let Q := norm '' Metric.sphere o t
  have hQ : Set.OrdConnected Q :=
    ((isPreconnected_sphere hE o t).image norm continuous_norm.continuousOn).ordConnected
  have hm (r : ℝ) (hr : |r - n| = t) : |r| ∈ Q := by
    refine ⟨r • u, ?_, ?_⟩
    · rw [Metric.mem_sphere, dist_eq_norm, ← huo, ← sub_smul, norm_smul, Real.norm_eq_abs,
        hu, mul_one, hr]
    · rw [norm_smul, Real.norm_eq_abs, hu, mul_one]
  have ha := hm (n - t) (by rw [show n - t - n = -t by ring, abs_neg, abs_of_pos ht])
  have hb := hm (n + t) (by rw [show n + t - n = t by ring, abs_of_pos ht])
  rw [abs_of_pos (add_pos hn ht)] at hb
  refine ⟨|n - t|, n + t, abs_nonneg _, abs_lt.mpr ⟨by linarith, by linarith⟩, ?_⟩
  intro r hr
  obtain ⟨z, hz, hzr⟩ := hQ.out ha hb ⟨hr.1.le, hr.2.le⟩
  rw [Metric.mem_sphere, dist_eq_norm] at hz
  exact ⟨z, by rw [hz, Real.sq_sqrt hR.le], hzr⟩

private noncomputable def expUnit (r : ℝ) : ℝˣ := Units.mk0 (Real.exp r) (Real.exp_pos r).ne'

private theorem subgroup_contains_positive {H : Subgroup ℝˣ} {a b : ℝ} (hab : a < b)
    (h : ∀ r ∈ Set.Ioo a b, expUnit r ∈ H) :
    ∀ u : ℝˣ, 0 < (u : ℝ) → u ∈ H := by
  let m := (a + b) / 2
  let δ := (b - a) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hm : m ∈ Set.Ioo a b := by constructor <;> dsimp [m] <;> linarith
  have hsmall (r : ℝ) (hr : |r| < δ) : expUnit r ∈ H := by
    have hr' := abs_lt.mp hr
    have he : expUnit r = expUnit (m + r) / expUnit m := by
      apply Units.ext
      change Real.exp r = Real.exp (m + r) / Real.exp m
      rw [Real.exp_add, mul_comm, mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
    rw [he]
    exact H.div_mem (h _ ⟨by dsimp [m, δ] at *; linarith, by dsimp [m, δ] at *; linarith⟩) (h _ hm)
  intro u hu
  let r := Real.log (u : ℝ)
  obtain ⟨n, hn⟩ := exists_nat_gt (|r| / δ)
  have hn' : 0 < (n : ℝ) := lt_of_le_of_lt (div_nonneg (abs_nonneg _) hδ.le) hn
  have hdiv : |r / (n : ℝ)| < δ := by
    rw [abs_div, abs_of_pos hn', div_lt_iff₀ hn', mul_comm]
    exact (div_lt_iff₀ hδ).mp hn
  have he := H.pow_mem (hsmall _ hdiv) n
  have hu' : expUnit (r / (n : ℝ)) ^ n = u := by
    apply Units.ext
    change Real.exp (r / (n : ℝ)) ^ n = (u : ℝ)
    rw [← Real.exp_nat_mul, mul_comm, div_mul_cancel₀ _ hn'.ne', Real.exp_log hu]
  exact hu' ▸ he

private theorem subgroup_from_fourth_interval {H : Subgroup ℝˣ} (x : ℝˣ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b)
    (h : ∀ r : ℝˣ, (r : ℝ) ∈ Set.Ioo a b → (r / x) ^ 4 ∈ H) :
    ∀ u : ℝˣ, 0 < (u : ℝ) → u ∈ H := by
  let a' := (2 * a + b) / 3
  let l := Real.log |(x : ℝ)|
  have hx : 0 < |(x : ℝ)| := abs_pos.mpr x.ne_zero
  have ha' : 0 < a' := by dsimp [a']; linarith
  have ha₁ : a < a' := by dsimp [a']; linarith
  have hb₁ : a' < b := by dsimp [a']; linarith
  have hb : 0 < b := ha.trans_lt hab
  apply subgroup_contains_positive (a := 4 * (Real.log a' - l)) (b := 4 * (Real.log b - l))
  · have := Real.log_lt_log ha' hb₁
    linarith
  · intro v hv
    obtain ⟨hv₁, hv₂⟩ := hv
    let r := expUnit (v / 4 + l)
    have hr₁ : a' < (r : ℝ) := (Real.log_lt_iff_lt_exp ha').mp (by linarith)
    have hr₂ : (r : ℝ) < b := (Real.lt_log_iff_exp_lt hb).mp (by linarith)
    have he : (r / x) ^ 4 = expUnit v := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_div_eq_div_val]
      change (Real.exp (v / 4 + l) / (x : ℝ)) ^ 4 = Real.exp v
      have habs (q : ℝ) : q ^ 4 = |q| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
      rw [habs, abs_div, abs_of_pos (Real.exp_pos _), Real.exp_add,
        Real.exp_log hx, mul_div_cancel_right₀ _ hx.ne', ← Real.exp_nat_mul]
      ring
    exact he ▸ h r ⟨ha₁.trans hr₁, hr₂⟩

set_option maxHeartbeats 700000 in
private theorem rainbowTwo (c : Sphere E → K)
    (hc : ∀ B : AffineSubspace ℝ E, finrank ℝ B.direction ≤ 2 → ColorBound c B 3)
    (A : AffineSubspace ℝ E) (hA : finrank ℝ A.direction ≤ 3) : ColorBound c A 4 := by
  classical
  intro t₀ ht₀
  by_contra! hn
  obtain ⟨t, htt, ht⟩ := Finset.exists_subset_card_eq (show 5 ≤ t₀.card by omega)
  choose x hx hcx using fun i : t ↦ ht₀ (htt i.property)
  obtain ⟨g⟩ := find_crossing hc (k := 2) le_rfl hc hA ht x hx hcx
  obtain ⟨s, a, b, d, e, G, p, q, hqp, hp, hq, hpq⟩ := initial_cross_axes hc ht hcx g
  let C := c ∘ s.ofPlane
  have hcircle := s.circle_colors (c := c) hA hc
  have hh := G.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hh
  obtain ⟨⟨z, _, hz, _, hzneg, _⟩, ⟨_, t, _, ht, _, htpos⟩⟩ := G.right_signs hcircle hp hq hpq
  obtain ⟨⟨xneg, xpos, hxneg_mem, hxpos_mem, hxneg, hxpos⟩, ⟨_, ypos, _, hypos_mem, _, hypos⟩⟩ :=
    G.swapAxes.right_signs hcircle hz ht (mul_neg_of_neg_of_pos hzneg htpos)
  obtain ⟨H, hH⟩ := G.cosets hcircle hxpos_mem hypos_mem hz ht
  obtain ⟨o, R, hr₁, hr₂, hr⟩ := circle_of_equal_products G.hu G.hv G.huv G.huv'
    (xpos : ℝ) (ypos : ℝ) (z : ℝ) ((xpos : ℝ) * (ypos : ℝ) / (z : ℝ))
    (by rw [mul_comm (z : ℝ), div_mul_cancel₀ _ z.ne_zero])
  have hc₁ : C ((xpos : ℝ) • G.u) = a := hxpos_mem
  have hc₂ : C ((ypos : ℝ) • G.u) = b := hypos_mem
  have hc₃ : C ((z : ℝ) • G.v) = d := hz
  have hm₁ := (hr₁ (xpos : ℝ)).mpr (Or.inl rfl)
  have hm₂ := (hr₁ (ypos : ℝ)).mpr (Or.inr rfl)
  have hm₃ := (hr₂ (z : ℝ)).mpr (Or.inl rfl)
  have hR : 0 < R := by
    have hnonneg := hm₁ ▸ sq_nonneg ‖(xpos : ℝ) • G.u - o‖
    by_contra! h
    have he : R = 0 := le_antisymm h hnonneg
    rw [he] at hm₁ hm₂
    simp only [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hm₁ hm₂
    have hcol := congrArg C (hm₁.trans hm₂.symm)
    rw [hc₁, hc₂] at hcol
    exact hh.2.1.1 hcol
  have ho : o ≠ 0 := by
    intro h
    rw [h, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hr
    linarith [mul_pos hxpos hypos]
  have hnormColor (w : s.sectionDir) (hw : ‖w - o‖ ^ 2 = R) : C w ≠ c s.p := by
    have h := hcircle o R _ hm₁ _ hm₂ _ hm₃ _ hw
    change (C ((xpos : ℝ) • G.u) ≠ C ((ypos : ℝ) • G.u) →
      C ((xpos : ℝ) • G.u) ≠ C ((z : ℝ) • G.v) →
      C ((ypos : ℝ) • G.u) ≠ C ((z : ℝ) • G.v) →
      C w = C ((xpos : ℝ) • G.u) ∨ C w = C ((ypos : ℝ) • G.u) ∨ C w = C ((z : ℝ) • G.v)) at h
    rw [hc₁, hc₂, hc₃] at h
    have h' := h (by grind) (by grind) (by grind)
    grind
  obtain ⟨l, r, hl, hlr, hI⟩ := circle_norm_interval G.rank_gt_one ho hR
  have hfour (u : ℝˣ) (hu : (u : ℝ) ∈ Set.Ioo l r) : (u / xpos) ^ 4 ∈ H := by
    obtain ⟨w, hw, hwu⟩ := hI _ hu
    have hw' : w ≠ 0 := norm_ne_zero_iff.mp (hwu.trans_ne (hl.trans_lt hu.1).ne')
    let v := ‖w‖⁻¹ • w
    have hv : ‖v‖ = 1 := unit_direction hw'
    have he : (u : ℝ) • v = w := hwu ▸ unit_direction_smul w hw'
    exact G.radial_fourth_power hcircle hH hxpos_mem hypos_mem hz ht hv
      (s.radial_dichotomy hA hc hqp G hp hq hpq v hv) u (he ▸ hnormColor w hw)
  have hpos := subgroup_from_fourth_interval xpos hl hlr hfour
  have hneg := (hH.x_mem _).mp hxneg_mem
  have hn : ((xneg / xpos : ℝˣ) : ℝ) < 0 := by
    rw [Units.val_div_eq_div_val]
    exact div_neg_of_neg_of_pos hxneg hxpos
  have hall (v : ℝˣ) : v ∈ H := by
    rcases lt_or_gt_of_ne v.ne_zero with hv | hv
    · have h := hpos (v / (xneg / xpos)) (by
        rw [Units.val_div_eq_div_val]
        exact div_pos_of_neg_of_neg hv hn)
      simpa only [div_mul_cancel] using H.mul_mem h hneg
    · exact hpos v hv
  have hcol : ypos ∈ axisClass C G.u a := (hH.x_mem _).mpr (hall (ypos / xpos))
  exact hh.2.1.1 ((show C ((ypos : ℝ) • G.u) = a from hcol).symm.trans hc₂)

private theorem higher_step (c : Sphere E → K)
    (hc : ∀ C : AffineSubspace ℝ E, finrank ℝ C.direction ≤ 2 → ColorBound c C 3)
    {k : ℕ} (hk : 3 ≤ k)
    (hb : ∀ C : AffineSubspace ℝ E, finrank ℝ C.direction ≤ k → ColorBound c C (k + 1))
    (A : AffineSubspace ℝ E) (hA : finrank ℝ A.direction ≤ k + 1) :
    ColorBound c A (k + 2) := by
  classical
  intro t₀ ht₀
  by_contra! hn
  obtain ⟨t, htt, ht⟩ := Finset.exists_subset_card_eq (show k + 3 ≤ t₀.card by omega)
  choose x hx hcx using fun i : t ↦ ht₀ (htt i.property)
  obtain ⟨g⟩ := find_crossing hc (by omega) hb hA ht x hx hcx
  let a := g.i.val
  let b := g.j.val
  let γ := c g.p
  have hab : a ≠ b := fun h ↦ g.indices_ne (Subtype.ext h)
  have hγ := (g.lower_palette γ).mp ⟨g.p, g.p_lower, rfl⟩
  have ha : a ∈ t := g.i.property
  have hbmem : b ∈ t.erase a := Finset.mem_erase.mpr ⟨hab.symm, g.j.property⟩
  have hγmem : γ ∈ (t.erase a).erase b :=
    Finset.mem_erase.mpr ⟨hγ.2.2, Finset.mem_erase.mpr ⟨hγ.2.1, hγ.1⟩⟩
  have hrest : 0 < (((t.erase a).erase b).erase γ).card := by
    rw [Finset.card_erase_of_mem hγmem, Finset.card_erase_of_mem hbmem,
      Finset.card_erase_of_mem ha, ht]
    omega
  obtain ⟨δ, hδmem⟩ := Finset.card_pos.mp hrest
  have hδγ := Finset.ne_of_mem_erase hδmem
  have hδb := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδmem)
  have hδa := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hδmem))
  have hδt := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hδmem))
  obtain ⟨z, hzB, hz⟩ := (g.lower_palette δ).mpr ⟨hδt, hδa, hδb⟩
  let C := affineSpan ℝ (insert (z : E) (g.plane : Set E))
  have hCP : g.plane ≤ C := fun _ hp ↦ mem_affineSpan ℝ (Set.mem_insert_of_mem _ hp)
  have hzC : (z : E) ∈ C := mem_affineSpan ℝ (Set.mem_insert _ _)
  have hC : finrank ℝ C.direction ≤ 3 :=
    (affine_adjoin_rank g.plane z).trans (by have := g.plane_rank; omega)
  let v : Finset K := {a, b, γ, δ}
  have hv : v.card = 4 :=
    card_four hab hγ.2.1.symm hδa.symm hγ.2.2.symm hδb.symm hδγ.symm
  have hvC : (↑v : Set K) ⊆ palette c C := by
    simp only [v, Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
      Set.singleton_subset_iff]
    exact ⟨⟨x g.i, hCP g.x_mem, hcx g.i⟩, ⟨x g.j, hCP g.y_mem, hcx g.j⟩,
      ⟨g.p, hCP g.p_mem, rfl⟩, ⟨z, hzC, hz⟩⟩
  have hpalC : palette c C = (↑v : Set K) :=
    palette_eq_of_bound hvC (by rw [hv]; exact rainbowTwo c hc C hC)
  let D := affineSpan ℝ ({(g.p : E), (g.q : E), (z : E)} : Set E)
  have hDB : D ≤ g.lower := affineSpan_le.mpr (by
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨g.p_lower, g.q_lower, hzB⟩)
  have hDC : D ≤ C := affineSpan_le.mpr (by
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hCP g.p_mem, hCP g.q_mem, hzC⟩)
  have hmD : g.m ∈ D :=
    affineSpan_mono ℝ (by
      simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩) g.m_pq
  have hpalD (l : K) (hl : l ∈ palette c D) : l = γ ∨ l = δ := by
    have hout := (g.lower_palette l).mp (palette_mono hDB hl)
    have hin := palette_mono hDC hl
    rw [hpalC] at hin
    change l ∈ ({a, b, γ, δ} : Finset K) at hin
    rwa [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
      or_iff_right hout.2.1,
      or_iff_right hout.2.2] at hin
  have hDr : 2 ≤ finrank ℝ D.direction := three_sphere_rank g.endpoints_ne
    (fun h ↦ hδγ (hz.symm.trans (congrArg c h).symm))
    (fun h ↦ hδγ (hz.symm.trans ((congrArg c h).symm.trans g.same_color.symm)))
  let u : Finset t := Finset.univ.filter (fun i ↦ i.val ≠ γ ∧ i.val ≠ δ)
  let r := (t.erase γ).erase δ
  have hur : u.image (c ∘ x) = r := by
    ext l
    simp only [u, r, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.comp_apply, hcx, Finset.mem_erase]
    constructor
    · rintro ⟨i, ⟨hiγ, hiδ⟩, rfl⟩
      exact ⟨hiδ, hiγ, i.property⟩
    · rintro ⟨hlδ, hlγ, hlt⟩
      exact ⟨⟨l, hlt⟩, ⟨hlγ, hlδ⟩, rfl⟩
  have hrc : r.card = k + 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hδγ, hδt⟩),
      Finset.card_erase_of_mem hγ.1, ht]
    omega
  have huc : u.card = k + 1 := by
    rw [← hrc, ← hur, Finset.card_image_of_injective]
    exact fun i j h ↦ Subtype.ext ((hcx i).symm.trans (h.trans (hcx j)))
  let B' := colorHull x u
  have hB' : finrank ℝ B'.direction ≤ k := colorHull_rank x u huc
  have hB'A : B' ≤ A := colorHull_le hx
  have hrB : (↑r : Set K) ⊆ palette c B' := hur ▸ colorHull_palette c x u
  have hpalB : palette c B' = (↑r : Set K) :=
    palette_eq_of_bound hrB (by rw [hrc]; exact hb B' hB')
  have hBr := rank_of_saturated_section hb hB' hrB hrc z
    (by rw [hz]; simp [r])
  have hix : g.i ∈ u := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hγ.2.1.symm, hδa.symm⟩
  have hjx : g.j ∈ u := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hγ.2.2.symm, hδb.symm⟩
  have hmB : g.m ∈ B' :=
    affineSpan_pair_le_of_mem_of_mem (mem_colorHull hix) (mem_colorHull hjx) g.m_xy
  obtain ⟨p, hpB, hpD⟩ :=
    intersect_sections hB'A (hDB.trans g.lower_le) hmB hmD g.m_inside (by omega)
  have hp := (hpalD (c p) ⟨p, hpD, rfl⟩)
  have hp' : c p ∈ r := by simpa only [hpalB, Finset.mem_coe] using
    (show c p ∈ palette c B' from ⟨p, hpB, rfl⟩)
  rcases hp with he | he <;> simp [he, r] at hp'

private theorem rainbowAll (c : Sphere E → K)
    (hc : ∀ B : AffineSubspace ℝ E, finrank ℝ B.direction ≤ 2 → ColorBound c B 3)
    (k : ℕ) (hk : 2 ≤ k) (A : AffineSubspace ℝ E) (hA : finrank ℝ A.direction ≤ k) :
    ColorBound c A (k + 1) := by
  revert A
  induction k, hk using Nat.le_induction with
  | base => exact hc
  | succ k hk ih =>
    intro A hA
    by_cases h : k = 2
    · subst k
      exact rainbowTwo c hc A hA
    · exact higher_step c hc (by omega) ih A hA

end SphereColoring117436

open SphereColoring117436 OMA.S_mo_117436

theorem OMA.solution : type_of% @OMA.S_mo_117436.main := by
  classical
  intro n hn f hf S hS
  let V := EuclideanSpace ℝ (Fin (n + 1))
  have hV : finrank ℝ V = n + 1 := finrank_euclideanSpace_fin
  obtain ⟨hSnt, A, hAdim, rfl⟩ := hS
  have hAdim' : finrank ℝ A.direction = n := by omega
  let S : Set (Sphere V) := {x | (x : V) ∈ A}
  let s : Set V := (fun x : Sphere V ↦ (x : V)) '' (f '' S)
  let P := affineSpan ℝ s
  have hSnon : S.Nonempty := hSnt.nonempty
  obtain ⟨a, ha⟩ := hSnon
  have hfa : (f a : V) ∈ P := mem_affineSpan ℝ ⟨f a, ⟨a, ha, rfl⟩, rfl⟩
  have hproper : P ≠ ⊤ := by
    intro hP
    obtain ⟨u, hus, hu, hind⟩ := exists_affineIndependent ℝ V s
    letI : Finite u := finite_of_fin_dim_affineIndependent ℝ hind
    letI : Fintype u := Fintype.ofFinite u
    let e : u ≃ Fin (Fintype.card u) := Fintype.equivFin u
    let b₀ : AffineBasis u ℝ V := ⟨Subtype.val, hind, by
      rw [Subtype.range_coe, hu]
      exact hP⟩
    let b := b₀.reindex e
    have hb (i : Fin (Fintype.card u)) : b i ∈ s := hus (e.symm i).property
    let c : Sphere V → Fin (Fintype.card u) := fun x ↦ flagColor b (f x : V)
    have hcircle (B : AffineSubspace ℝ V) (hB : finrank ℝ B.direction ≤ 2) :
        ColorBound c B 3 := by
      intro t ht
      by_contra! hcard
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
      have hother : (t.erase i).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hi]
        omega
      obtain ⟨j, hj⟩ := hother
      obtain ⟨x, hx, hxi⟩ := ht hi
      obtain ⟨y, hy, hyj⟩ := ht (Finset.mem_of_mem_erase hj)
      have hxy : x ≠ y := by
        intro he
        exact (Finset.ne_of_mem_erase hj) (hyj.symm.trans (he ▸ hxi))
      obtain ⟨B', hBB', hB'⟩ := extend_section hx hB (by omega)
      let C : Set (Sphere V) := {x | (x : V) ∈ B'}
      have hC : IsRoundSphere 1 C := ⟨⟨x, hBB' hx, y, hBB' hy, hxy⟩, B', hB', rfl⟩
      obtain ⟨D, ⟨_, Q, hQ, rfl⟩, hCD⟩ := hf C hC
      have htQ : (↑t : Set _) ⊆ palette (fun x : Sphere V ↦ flagColor b (x : V)) Q := by
        intro i hi
        obtain ⟨x, hx, hcx⟩ := ht hi
        exact ⟨f x, hCD ⟨x, hBB' hx, rfl⟩, hcx⟩
      have hle := dimension_of_colors t htQ (fun x hx ↦
        flagColor_independent b (fun i ↦ (x i : V)) hx)
      change finrank ℝ Q.direction = 2 at hQ
      exact (not_le_of_gt hcard) (hle.trans (by rw [hQ]))
    have hall : (↑(Finset.univ : Finset (Fin (Fintype.card u))) : Set _) ⊆ palette c A := by
      intro i _
      obtain ⟨y, ⟨x, hx, rfl⟩, hfx⟩ := hb i
      exact ⟨x, hx, by simpa [c, hfx] using flagColor_basis b i⟩
    have hbound := rainbowAll c hcircle n (by omega) A hAdim'.le Finset.univ hall
    have hcard := b₀.card_eq_finrank_add_one
    simp only [Finset.card_univ, Fintype.card_fin] at hbound
    omega
  have hPdim : finrank ℝ P.direction ≤ n := by
    have hle := P.direction.finrank_le
    have hne : finrank ℝ P.direction ≠ finrank ℝ V := by
      intro he
      exact hproper ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨_, hfa⟩).mp
        (Submodule.eq_top_of_finrank_eq he))
    omega
  have build (B : AffineSubspace ℝ V) (hB : finrank ℝ B.direction ≤ n)
      (hBnt : ({x : Sphere V | (x : V) ∈ B} : Set (Sphere V)).Nontrivial)
      (hBf : ∀ x ∈ S, (f x : V) ∈ B) :
      ∃ T : Set (Sphere V), IsRoundSphere (n - 1) T ∧ f '' S ⊆ T := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hBnt
    obtain ⟨B', hBB', hB'⟩ := extend_section (k := n) hx hB (by omega)
    refine ⟨{z | (z : V) ∈ B'}, ⟨⟨x, hBB' hx, y, hBB' hy, hxy⟩, B', ?_, rfl⟩, ?_⟩
    · exact hB'.trans (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm
    · rintro _ ⟨z, hz, rfl⟩
      exact hBB' (hBf z hz)
  by_cases him : (f '' S).Nontrivial
  · obtain ⟨x, hx, y, hy, hxy⟩ := him
    exact build P hPdim
      ⟨x, mem_affineSpan ℝ ⟨x, hx, rfl⟩, y, mem_affineSpan ℝ ⟨y, hy, rfl⟩, hxy⟩
      (fun z hz ↦ mem_affineSpan ℝ ⟨f z, ⟨z, hz, rfl⟩, rfl⟩)
  · let B := line[ℝ, (f a : V), ((-(f a) : Sphere V) : V)]
    have hB : finrank ℝ B.direction ≤ 1 := by
      rw [direction_affineSpan]
      exact (collinear_pair ℝ _ _).finrank_le_one
    apply build B (hB.trans (by omega : 1 ≤ n)) ⟨f a, left_mem_affineSpan_pair _ _ _,
      -(f a), right_mem_affineSpan_pair _ _ _, ne_neg_of_mem_sphere ℝ one_ne_zero _⟩
    intro z hz
    have he : f z = f a := by
      by_contra h
      exact him ⟨f z, ⟨z, hz, rfl⟩, f a, ⟨a, ha, rfl⟩, h⟩
    rw [he]
    exact left_mem_affineSpan_pair _ _ _
