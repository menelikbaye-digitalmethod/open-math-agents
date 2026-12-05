import OMAStatements.S_mo_381781
import Mathlib

open OMA.S_mo_381781
open scoped Topology Classical
open Filter Set MeasureTheory

namespace OMA_mo_381781_Proof

private def vSlice (K : Set (ℝ × ℝ)) (r : ℝ) : Set ℝ :=
  {y : ℝ | (r, y) ∈ K}

private noncomputable def vLen (K : Set (ℝ × ℝ)) (r : ℝ) : ℝ :=
  if (vSlice K r).Nonempty then sSup (vSlice K r) - sInf (vSlice K r) else 0

private noncomputable def xMin (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) : ℝ :=
  S.inf' hS Prod.fst

private noncomputable def xMax (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) : ℝ :=
  S.sup' hS Prod.fst

private lemma convex_of_eq_convexHull {S : Finset (ℝ × ℝ)} {K : Set (ℝ × ℝ)}
    (hK : K = convexHull ℝ (S : Set (ℝ × ℝ))) : Convex ℝ K := by
  rw [hK]
  exact convex_convexHull ℝ _

private lemma isCompact_of_eq_convexHull {S : Finset (ℝ × ℝ)} {K : Set (ℝ × ℝ)}
    (hK : K = convexHull ℝ (S : Set (ℝ × ℝ))) : IsCompact K := by
  rw [hK]
  exact S.finite_toSet.isCompact_convexHull ℝ

private lemma finset_nonempty_of_interior {S : Finset (ℝ × ℝ)} {K : Set (ℝ × ℝ)}
    (hK : K = convexHull ℝ (S : Set (ℝ × ℝ))) (hint : (interior K).Nonempty) : S.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  subst h
  simp only [Finset.coe_empty, convexHull_empty] at hK
  rw [hK, interior_empty] at hint
  exact Set.not_nonempty_empty hint

private lemma fst_mem_Icc_of_mem {S : Finset (ℝ × ℝ)} (hS : S.Nonempty)
    {K : Set (ℝ × ℝ)} (hK : K = convexHull ℝ (S : Set (ℝ × ℝ)))
    {p : ℝ × ℝ} (hp : p ∈ K) :
    p.1 ∈ Set.Icc (xMin S hS) (xMax S hS) := by
  have hsub : (S : Set (ℝ × ℝ)) ⊆ {q : ℝ × ℝ | q.1 ∈ Set.Icc (xMin S hS) (xMax S hS)} := by
    intro q hq
    exact ⟨Finset.inf'_le Prod.fst hq, Finset.le_sup' Prod.fst hq⟩
  have hconv : Convex ℝ {q : ℝ × ℝ | q.1 ∈ Set.Icc (xMin S hS) (xMax S hS)} := by
    intro u hu v hv a b ha hb hab
    change xMin S hS ≤ u.1 ∧ u.1 ≤ xMax S hS at hu
    change xMin S hS ≤ v.1 ∧ v.1 ≤ xMax S hS at hv
    refine ⟨?_, ?_⟩
    · show xMin S hS ≤ a * u.1 + b * v.1
      calc xMin S hS = a * xMin S hS + b * xMin S hS := by rw [← add_mul, hab, one_mul]
        _ ≤ a * u.1 + b * v.1 :=
          add_le_add (mul_le_mul_of_nonneg_left hu.1 ha) (mul_le_mul_of_nonneg_left hv.1 hb)
    · show a * u.1 + b * v.1 ≤ xMax S hS
      calc a * u.1 + b * v.1 ≤ a * xMax S hS + b * xMax S hS :=
          add_le_add (mul_le_mul_of_nonneg_left hu.2 ha) (mul_le_mul_of_nonneg_left hv.2 hb)
        _ = xMax S hS := by rw [← add_mul, hab, one_mul]
  rw [hK] at hp
  exact convexHull_min hsub hconv hp

private lemma exists_mem_fst_eq_xMin {S : Finset (ℝ × ℝ)} (hS : S.Nonempty)
    {K : Set (ℝ × ℝ)} (hK : K = convexHull ℝ (S : Set (ℝ × ℝ))) :
    ∃ p ∈ K, p.1 = xMin S hS := by
  obtain ⟨p, hpS, hp⟩ := Finset.exists_mem_eq_inf' hS Prod.fst
  exact ⟨p, hK ▸ subset_convexHull ℝ (S : Set (ℝ × ℝ)) hpS, hp.symm⟩

private lemma exists_mem_fst_eq_xMax {S : Finset (ℝ × ℝ)} (hS : S.Nonempty)
    {K : Set (ℝ × ℝ)} (hK : K = convexHull ℝ (S : Set (ℝ × ℝ))) :
    ∃ p ∈ K, p.1 = xMax S hS := by
  obtain ⟨p, hpS, hp⟩ := Finset.exists_mem_eq_sup' hS Prod.fst
  exact ⟨p, hK ▸ subset_convexHull ℝ (S : Set (ℝ × ℝ)) hpS, hp.symm⟩

private lemma xMin_lt_xMax {S : Finset (ℝ × ℝ)} (hS : S.Nonempty)
    {K : Set (ℝ × ℝ)} (hK : K = convexHull ℝ (S : Set (ℝ × ℝ)))
    (hint : (interior K).Nonempty) : xMin S hS < xMax S hS := by
  obtain ⟨p, hp⟩ := hint
  have hmem : p ∈ K := interior_subset hp
  have hle : xMin S hS ≤ xMax S hS :=
    (fst_mem_Icc_of_mem hS hK hmem).1.trans (fst_mem_Icc_of_mem hS hK hmem).2
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp
    obtain ⟨ε, hε, hball⟩ := hp
    have hq : (p.1 + ε / 2, p.2) ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by rw [Real.dist_eq]; simp [abs_of_pos (half_pos hε)]; linarith,
             by simp [hε]⟩
    have hqK : (p.1 + ε / 2, p.2) ∈ K := hball hq
    have h1 := (fst_mem_Icc_of_mem hS hK hmem).1
    have h2 := (fst_mem_Icc_of_mem hS hK hqK).2
    dsimp at h2
    linarith

private lemma vSlice_nonempty_iff {S : Finset (ℝ × ℝ)} (hS : S.Nonempty)
    {K : Set (ℝ × ℝ)} (hK : K = convexHull ℝ (S : Set (ℝ × ℝ)))
    (hint : (interior K).Nonempty) (r : ℝ) :
    (vSlice K r).Nonempty ↔ r ∈ Set.Icc (xMin S hS) (xMax S hS) := by
  constructor
  · rintro ⟨y, hy⟩
    exact fst_mem_Icc_of_mem hS hK hy
  · intro hr
    obtain ⟨pL, hpL, hL⟩ := exists_mem_fst_eq_xMin hS hK
    obtain ⟨pR, hpR, hR⟩ := exists_mem_fst_eq_xMax hS hK
    have hlt : xMin S hS < xMax S hS := xMin_lt_xMax hS hK hint
    have hden : 0 < xMax S hS - xMin S hS := sub_pos.mpr hlt
    let t := (r - xMin S hS) / (xMax S hS - xMin S hS)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hr.1) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hr.2 _)
    have hcomb := convex_of_eq_convexHull hK hpL hpR (sub_nonneg.mpr ht1) ht0 (by ring)
    refine ⟨(1 - t) * pL.2 + t * pR.2, ?_⟩
    show (r, (1 - t) * pL.2 + t * pR.2) ∈ K
    convert hcomb using 1
    ext
    · dsimp [t]
      rw [hL, hR]
      field_simp [hden.ne']
      ring
    · rfl

private lemma vSlice_isCompact {K : Set (ℝ × ℝ)} (hK : IsCompact K) (r : ℝ) :
    IsCompact (vSlice K r) := by
  have heq : vSlice K r = Prod.snd '' (K ∩ {p : ℝ × ℝ | p.1 = r}) := by
    ext y
    constructor
    · intro hy
      exact ⟨(r, y), ⟨hy, rfl⟩, rfl⟩
    · rintro ⟨⟨x, z⟩, ⟨hzK, rfl⟩, rfl⟩
      exact hzK
  rw [heq]
  exact (hK.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd

private lemma vSlice_convex {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (r : ℝ) :
    Convex ℝ (vSlice K r) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  show (r, a • y₁ + b • y₂) ∈ K
  have h := hK hy₁ hy₂ ha hb hab
  convert h using 1
  ext
  · show r = a * r + b * r
    calc r = (a + b) * r := by rw [hab, one_mul]
      _ = a * r + b * r := by ring
  · simp [smul_eq_mul]

private lemma vSlice_eq_Icc {K : Set (ℝ × ℝ)} (hKc : IsCompact K) (hKv : Convex ℝ K)
    {r : ℝ} (hne : (vSlice K r).Nonempty) :
    vSlice K r = Set.Icc (sInf (vSlice K r)) (sSup (vSlice K r)) := by
  have hc := vSlice_isCompact hKc r
  have hv := vSlice_convex hKv r
  have hinf : sInf (vSlice K r) ∈ vSlice K r := hc.sInf_mem hne
  have hsup : sSup (vSlice K r) ∈ vSlice K r := hc.sSup_mem hne
  ext y
  constructor
  · intro hy
    exact ⟨csInf_le hc.bddBelow hy, le_csSup hc.bddAbove hy⟩
  · intro hy
    exact hv.ordConnected.out hinf hsup hy

private lemma vLen_nonneg {K : Set (ℝ × ℝ)} (hKc : IsCompact K) (r : ℝ) :
    0 ≤ vLen K r := by
  unfold vLen
  split_ifs with hne
  · have hc := vSlice_isCompact hKc r
    exact sub_nonneg.mpr
      ((csInf_le hc.bddBelow hne.choose_spec).trans (le_csSup hc.bddAbove hne.choose_spec))
  · exact le_rfl

private lemma vLen_eq_zero_of_not_mem {S : Finset (ℝ × ℝ)} (hS : S.Nonempty)
    {K : Set (ℝ × ℝ)} (hK : K = convexHull ℝ (S : Set (ℝ × ℝ)))
    (hint : (interior K).Nonempty) {r : ℝ} (hr : r ∉ Set.Icc (xMin S hS) (xMax S hS)) :
    vLen K r = 0 := by
  unfold vLen
  rw [vSlice_nonempty_iff hS hK hint]
  simp [hr]

private lemma mem_interior_of_mem_Ioo_vSlice {S : Finset (ℝ × ℝ)} (hS : S.Nonempty)
    {K : Set (ℝ × ℝ)} (hK : K = convexHull ℝ (S : Set (ℝ × ℝ)))
    {r y : ℝ} (hr : r ∈ Set.Ioo (xMin S hS) (xMax S hS))
    (hy : y ∈ Set.Ioo (sInf (vSlice K r)) (sSup (vSlice K r))) :
    (r, y) ∈ interior K := by
  have hKc := isCompact_of_eq_convexHull hK
  have hKv := convex_of_eq_convexHull hK
  obtain ⟨pL, hpL, hL⟩ := exists_mem_fst_eq_xMin hS hK
  obtain ⟨pR, hpR, hR⟩ := exists_mem_fst_eq_xMax hS hK
  have hne : (vSlice K r).Nonempty := by
    have hlt : xMin S hS < xMax S hS := hr.1.trans hr.2
    have hden : 0 < xMax S hS - xMin S hS := sub_pos.mpr hlt
    let t := (r - xMin S hS) / (xMax S hS - xMin S hS)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hr.1.le) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hr.2.le _)
    have hcomb := hKv hpL hpR (sub_nonneg.mpr ht1) ht0 (by ring)
    refine ⟨(1 - t) * pL.2 + t * pR.2, ?_⟩
    show (r, (1 - t) * pL.2 + t * pR.2) ∈ K
    convert hcomb using 1
    ext
    · dsimp [t]
      rw [hL, hR]
      field_simp [hden.ne']
      ring
    · rfl
  have hc := vSlice_isCompact hKc r
  set a := sInf (vSlice K r)
  set b := sSup (vSlice K r)
  have hIcc : vSlice K r = Set.Icc a b := vSlice_eq_Icc hKc hKv hne
  have hm : 0 < min (y - a) (b - y) := lt_min (sub_pos.mpr hy.1) (sub_pos.mpr hy.2)
  set m := min (y - a) (b - y)
  set M := max (|pL.2 - y| + 1) (|pR.2 - y| + 1)
  have hM : 1 ≤ M := le_trans (by linarith [abs_nonneg (pL.2 - y)]) (le_max_left _ _)
  have hMpos : 0 < M := by linarith
  have hDL : 0 < r - pL.1 := by linarith [hr.1, hL]
  have hDR : 0 < pR.1 - r := by linarith [hr.2, hR]
  set D := min (r - pL.1) (pR.1 - r)
  have hD : 0 < D := lt_min hDL hDR
  set δ := min (min (m / 4) (D / 2)) (D * m / (4 * M))
  have hδ : 0 < δ :=
    lt_min (lt_min (by linarith) (by linarith)) (div_pos (mul_pos hD hm) (by linarith))
  have hδ_m : δ ≤ m / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_D : δ ≤ D / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_DM : δ ≤ D * m / (4 * M) := min_le_right _ _
  have hopen : IsOpen (Set.Ioo (r - δ) (r + δ) ×ˢ Set.Ioo (y - δ) (y + δ)) :=
    isOpen_Ioo.prod isOpen_Ioo
  have hmem0 : (r, y) ∈ Set.Ioo (r - δ) (r + δ) ×ˢ Set.Ioo (y - δ) (y + δ) :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  refine mem_interior.mpr ⟨_, ?_, hopen, hmem0⟩
  intro q hq
  rcases hq with ⟨⟨hq1L, hq1R⟩, ⟨hq2L, hq2R⟩⟩
  have hq2_abs : |q.2 - y| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
  by_cases hge : r ≤ q.1
  · let t := (q.1 - r) / (pR.1 - r)
    have hDR_ge : D ≤ pR.1 - r := min_le_right _ _
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hge) hDR.le
    have ht_half : t ≤ 1 / 2 := by
      rw [div_le_iff₀ hDR]
      linarith
    have h1mt : 1 / 2 ≤ 1 - t := by linarith
    have h1mt_pos : 0 < 1 - t := by linarith
    let y' := (q.2 - t * pR.2) / (1 - t)
    have hMR : |pR.2 - y| + 1 ≤ M := le_max_right _ _
    have ht_bound : t * |pR.2 - y| ≤ m / 4 := by
      have h1 : t ≤ δ / D := by
        calc (q.1 - r) / (pR.1 - r) ≤ δ / (pR.1 - r) :=
              div_le_div_of_nonneg_right (by linarith) hDR.le
          _ ≤ δ / D := div_le_div_of_nonneg_left hδ.le hD hDR_ge
      have h2 : δ / D ≤ m / (4 * M) := by
        rw [div_le_iff₀ hD]
        have := hδ_DM
        rw [mul_comm, ← div_mul_eq_mul_div, mul_comm] at this
        linarith [show δ ≤ m / (4 * M) * D by
          have hEq : D * m / (4 * M) = m / (4 * M) * D := by ring
          linarith]
      have h3 : t * |pR.2 - y| ≤ (m / (4 * M)) * M := by
        have hltM : |pR.2 - y| ≤ M := by linarith
        exact mul_le_mul (h1.trans h2) hltM (abs_nonneg _) (div_nonneg hm.le (by linarith))
      have h4 : (m / (4 * M)) * M = m / 4 := by field_simp [hMpos.ne']
      linarith
    have hy'_diff : |y' - y| < m := by
      have hnum : y' - y = ((q.2 - y) - t * (pR.2 - y)) / (1 - t) := by
        dsimp [y']
        field_simp [h1mt_pos.ne']
        ring
      rw [hnum, abs_div, abs_of_pos h1mt_pos, div_lt_iff₀ h1mt_pos]
      have htri := abs_sub (q.2 - y) (t * (pR.2 - y))
      rw [abs_mul, abs_of_nonneg ht0] at htri
      nlinarith
    have hy'_mem : y' ∈ vSlice K r := by
      rw [hIcc]
      have habs := abs_lt.mp hy'_diff
      have hma : m ≤ y - a := min_le_left _ _
      have hmb : m ≤ b - y := min_le_right _ _
      exact ⟨by linarith, by linarith⟩
    have hcomb := hKv hpR hy'_mem ht0 h1mt_pos.le (by ring)
    convert hcomb using 1
    ext
    · dsimp [t]
      field_simp [hDR.ne']
      ring
    · dsimp [y']
      field_simp [h1mt_pos.ne']
      ring
  · push Not at hge
    let t := (r - q.1) / (r - pL.1)
    have hDL_ge : D ≤ r - pL.1 := min_le_left _ _
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hDL.le
    have ht_half : t ≤ 1 / 2 := by
      rw [div_le_iff₀ hDL]
      linarith
    have h1mt : 1 / 2 ≤ 1 - t := by linarith
    have h1mt_pos : 0 < 1 - t := by linarith
    let y' := (q.2 - t * pL.2) / (1 - t)
    have hML : |pL.2 - y| + 1 ≤ M := le_max_left _ _
    have ht_bound : t * |pL.2 - y| ≤ m / 4 := by
      have h1 : t ≤ δ / D := by
        calc (r - q.1) / (r - pL.1) ≤ δ / (r - pL.1) :=
              div_le_div_of_nonneg_right (by linarith) hDL.le
          _ ≤ δ / D := div_le_div_of_nonneg_left hδ.le hD hDL_ge
      have h2 : δ / D ≤ m / (4 * M) := by
        rw [div_le_iff₀ hD]
        have hEq : D * m / (4 * M) = m / (4 * M) * D := by ring
        linarith
      have h3 : t * |pL.2 - y| ≤ (m / (4 * M)) * M := by
        have hltM : |pL.2 - y| ≤ M := by linarith
        exact mul_le_mul (h1.trans h2) hltM (abs_nonneg _) (div_nonneg hm.le (by linarith))
      have h4 : (m / (4 * M)) * M = m / 4 := by field_simp [hMpos.ne']
      linarith
    have hy'_diff : |y' - y| < m := by
      have hnum : y' - y = ((q.2 - y) - t * (pL.2 - y)) / (1 - t) := by
        dsimp [y']
        field_simp [h1mt_pos.ne']
        ring
      rw [hnum, abs_div, abs_of_pos h1mt_pos, div_lt_iff₀ h1mt_pos]
      have htri := abs_sub (q.2 - y) (t * (pL.2 - y))
      rw [abs_mul, abs_of_nonneg ht0] at htri
      nlinarith
    have hy'_mem : y' ∈ vSlice K r := by
      rw [hIcc]
      have habs := abs_lt.mp hy'_diff
      have hma : m ≤ y - a := min_le_left _ _
      have hmb : m ≤ b - y := min_le_right _ _
      exact ⟨by linarith, by linarith⟩
    have hcomb := hKv hpL hy'_mem ht0 h1mt_pos.le (by ring)
    convert hcomb using 1
    ext
    · dsimp [t]
      field_simp [hDL.ne']
      ring
    · dsimp [y']
      field_simp [h1mt_pos.ne']
      ring

private lemma concaveOn_vLen {S : Finset (ℝ × ℝ)} (hS : S.Nonempty)
    {K : Set (ℝ × ℝ)} (hK : K = convexHull ℝ (S : Set (ℝ × ℝ)))
    (hint : (interior K).Nonempty) :
    ConcaveOn ℝ (Set.Icc (xMin S hS) (xMax S hS)) (vLen K) := by
  have hKc := isCompact_of_eq_convexHull hK
  have hKv := convex_of_eq_convexHull hK
  refine ⟨convex_Icc _ _, ?_⟩
  intro r₁ hr₁ r₂ hr₂ a b ha hb hab
  have hne₁ : (vSlice K r₁).Nonempty := (vSlice_nonempty_iff hS hK hint r₁).mpr hr₁
  have hne₂ : (vSlice K r₂).Nonempty := (vSlice_nonempty_iff hS hK hint r₂).mpr hr₂
  have hr : a • r₁ + b • r₂ ∈ Set.Icc (xMin S hS) (xMax S hS) :=
    (convex_Icc _ _) hr₁ hr₂ ha hb hab
  have hne : (vSlice K (a • r₁ + b • r₂)).Nonempty :=
    (vSlice_nonempty_iff hS hK hint _).mpr hr
  have hc₁ := vSlice_isCompact hKc r₁
  have hc₂ := vSlice_isCompact hKc r₂
  have hc := vSlice_isCompact hKc (a • r₁ + b • r₂)
  have hinf₁ : (r₁, sInf (vSlice K r₁)) ∈ K := hc₁.sInf_mem hne₁
  have hsup₁ : (r₁, sSup (vSlice K r₁)) ∈ K := hc₁.sSup_mem hne₁
  have hinf₂ : (r₂, sInf (vSlice K r₂)) ∈ K := hc₂.sInf_mem hne₂
  have hsup₂ : (r₂, sSup (vSlice K r₂)) ∈ K := hc₂.sSup_mem hne₂
  have hinf_mem : a • sInf (vSlice K r₁) + b • sInf (vSlice K r₂) ∈ vSlice K (a • r₁ + b • r₂) :=
    hKv hinf₁ hinf₂ ha hb hab
  have hsup_mem : a • sSup (vSlice K r₁) + b • sSup (vSlice K r₂) ∈ vSlice K (a • r₁ + b • r₂) :=
    hKv hsup₁ hsup₂ ha hb hab
  have h1 : sInf (vSlice K (a • r₁ + b • r₂)) ≤ a • sInf (vSlice K r₁) + b • sInf (vSlice K r₂) :=
    csInf_le hc.bddBelow hinf_mem
  have h2 : a • sSup (vSlice K r₁) + b • sSup (vSlice K r₂) ≤ sSup (vSlice K (a • r₁ + b • r₂)) :=
    le_csSup hc.bddAbove hsup_mem
  simp only [smul_eq_mul] at hne h1 h2 ⊢
  simp only [vLen, hne₁, hne₂, hne, ↓reduceIte]
  linarith

private lemma continuousAt_vLen_of_not_endpoint {S : Finset (ℝ × ℝ)} (hS : S.Nonempty)
    {K : Set (ℝ × ℝ)} (hK : K = convexHull ℝ (S : Set (ℝ × ℝ)))
    (hint : (interior K).Nonempty) {r : ℝ}
    (hr1 : r ≠ xMin S hS) (hr2 : r ≠ xMax S hS) :
    ContinuousAt (vLen K) r := by
  by_cases hlt : r < xMin S hS
  · have hev : vLen K =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with x hx
      exact vLen_eq_zero_of_not_mem hS hK hint (fun h => not_lt_of_ge h.1 hx)
    exact continuousAt_const.congr hev.symm
  · by_cases hgt : xMax S hS < r
    · have hev : vLen K =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hgt] with x hx
        exact vLen_eq_zero_of_not_mem hS hK hint (fun h => not_lt_of_ge h.2 hx)
      exact continuousAt_const.congr hev.symm
    · have hrIoo : r ∈ Set.Ioo (xMin S hS) (xMax S hS) :=
        ⟨lt_of_le_of_ne (not_lt.mp hlt) hr1.symm, lt_of_le_of_ne (not_lt.mp hgt) hr2⟩
      have hcont := (concaveOn_vLen hS hK hint).continuousOn_interior
      rw [interior_Icc] at hcont
      exact hcont.continuousAt (Ioo_mem_nhds hrIoo.1 hrIoo.2)

private lemma tendsto_vLen_right_xMin {S : Finset (ℝ × ℝ)} (hS : S.Nonempty)
    {K : Set (ℝ × ℝ)} (hK : K = convexHull ℝ (S : Set (ℝ × ℝ)))
    (hint : (interior K).Nonempty) :
    Tendsto (vLen K) (𝓝[>] (xMin S hS)) (𝓝 (vLen K (xMin S hS))) := by
  have hKc := isCompact_of_eq_convexHull hK
  have hKv := convex_of_eq_convexHull hK
  have hlt : xMin S hS < xMax S hS := xMin_lt_xMax hS hK hint
  have hconc := concaveOn_vLen hS hK hint
  set r0 := xMin S hS
  set r1 := xMax S hS
  have hne0 : (vSlice K r0).Nonempty := (vSlice_nonempty_iff hS hK hint r0).mpr ⟨le_rfl, hlt.le⟩
  set a0 := sInf (vSlice K r0)
  set b0 := sSup (vSlice K r0)
  have hIcc0 : vSlice K r0 = Set.Icc a0 b0 := vSlice_eq_Icc hKc hKv hne0
  have hL0 : vLen K r0 = b0 - a0 := by simp [vLen, hne0, a0, b0]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  -- Upper bound via compactness of C = K ∩ {p | p.2 ≤ a0 - ε/3 ∨ p.2 ≥ b0 + ε/3}
  let C : Set (ℝ × ℝ) := K ∩ ({p : ℝ × ℝ | p.2 ≤ a0 - ε / 3} ∪ {p : ℝ × ℝ | b0 + ε / 3 ≤ p.2})
  have hC_closed : IsClosed ({p : ℝ × ℝ | p.2 ≤ a0 - ε / 3} ∪ {p : ℝ × ℝ | b0 + ε / 3 ≤ p.2}) :=
    (isClosed_le continuous_snd continuous_const).union (isClosed_le continuous_const continuous_snd)
  have hC_compact : IsCompact C := hKc.inter_right hC_closed
  have hC_gt : ∀ p ∈ C, r0 < p.1 := by
    intro p hp
    have hge : r0 ≤ p.1 := (fst_mem_Icc_of_mem hS hK hp.1).1
    refine lt_of_le_of_ne hge (fun heq => ?_)
    have hy : p.2 ∈ vSlice K r0 := by
      show (r0, p.2) ∈ K
      rw [heq]
      exact hp.1
    rw [hIcc0] at hy
    rcases hp.2 with h1 | h2
    · change p.2 ≤ a0 - ε / 3 at h1; linarith [hy.1]
    · change b0 + ε / 3 ≤ p.2 at h2; linarith [hy.2]
  have hδ2 : ∃ δ2 > 0, ∀ p ∈ K, p.1 < r0 + δ2 → a0 - ε / 3 < p.2 ∧ p.2 < b0 + ε / 3 := by
    by_cases hCne : C.Nonempty
    · obtain ⟨pC, hpC, hmin⟩ := hC_compact.exists_isMinOn hCne continuous_fst.continuousOn
      have hgt : r0 < pC.1 := hC_gt pC hpC
      refine ⟨pC.1 - r0, sub_pos.mpr hgt, fun p hpK hp1 => ?_⟩
      by_contra hnot
      have hpC' : p ∈ C := by
        refine ⟨hpK, ?_⟩
        by_cases h1 : p.2 ≤ a0 - ε / 3
        · exact Or.inl h1
        · exact Or.inr (by push Not at h1; by_contra h2; exact hnot ⟨h1, not_le.mp h2⟩)
      have hle' : pC.1 ≤ p.1 := hmin hpC'
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hCne
      refine ⟨1, zero_lt_one, fun p hpK _ => ?_⟩
      by_contra hnot
      have hpC' : p ∈ C := by
        refine ⟨hpK, ?_⟩
        by_cases h1 : p.2 ≤ a0 - ε / 3
        · exact Or.inl h1
        · exact Or.inr (by push Not at h1; by_contra h2; exact hnot ⟨h1, not_le.mp h2⟩)
      rw [hCne] at hpC'
      exact hpC'
  obtain ⟨δ2, hδ2_pos, hδ2_prop⟩ := hδ2
  have hL0_nn : 0 ≤ vLen K r0 := vLen_nonneg hKc r0
  set δ1 := (r1 - r0) * (ε / (2 * (vLen K r0 + 1)))
  have hδ1_pos : 0 < δ1 := mul_pos (sub_pos.mpr hlt) (div_pos hε (by linarith))
  refine ⟨min (min δ1 δ2) (r1 - r0), lt_min (lt_min hδ1_pos hδ2_pos) (sub_pos.mpr hlt), ?_⟩
  intro r hr_gt hr_dist
  rw [Real.dist_eq] at hr_dist ⊢
  have hr_lt_r1 : r < r1 := by
    have := lt_of_lt_of_le hr_dist (min_le_right _ _)
    rw [abs_of_pos (sub_pos.mpr hr_gt)] at this
    linarith
  have hr_lt_δ1 : r - r0 < δ1 := by
    have := lt_of_lt_of_le hr_dist ((min_le_left _ _).trans (min_le_left _ _))
    rwa [abs_of_pos (sub_pos.mpr hr_gt)] at this
  have hr_lt_δ2 : r < r0 + δ2 := by
    have := lt_of_lt_of_le hr_dist ((min_le_left _ _).trans (min_le_right _ _))
    rw [abs_of_pos (sub_pos.mpr hr_gt)] at this
    linarith
  have hne_r : (vSlice K r).Nonempty :=
    (vSlice_nonempty_iff hS hK hint r).mpr ⟨hr_gt.le, hr_lt_r1.le⟩
  have hcr := vSlice_isCompact hKc r
  -- Upper bound
  have hsup_lt : sSup (vSlice K r) < b0 + ε / 3 :=
    (hδ2_prop (r, sSup (vSlice K r)) (hcr.sSup_mem hne_r) hr_lt_δ2).2
  have hinf_gt : a0 - ε / 3 < sInf (vSlice K r) :=
    (hδ2_prop (r, sInf (vSlice K r)) (hcr.sInf_mem hne_r) hr_lt_δ2).1
  have hupper : vLen K r < vLen K r0 + ε := by
    have : vLen K r = sSup (vSlice K r) - sInf (vSlice K r) := by simp [vLen, hne_r]
    linarith
  -- Lower bound via concavity
  let t := (r - r0) / (r1 - r0)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hr_gt.le) (sub_pos.mpr hlt).le
  have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hr_lt_r1.le _)
  have hr_eq : (1 - t) • r0 + t • r1 = r := by
    simp only [smul_eq_mul, t]
    have hne : r1 - r0 ≠ 0 := (sub_pos.mpr hlt).ne'
    field_simp [hne]
    ring
  have hconc_r := hconc.2 ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ (sub_nonneg.mpr ht1) ht0 (by ring)
  rw [hr_eq] at hconc_r
  have hL1_nn : 0 ≤ vLen K r1 := vLen_nonneg hKc r1
  have ht_small : t * vLen K r0 < ε := by
    have ht_lt : t < ε / (2 * (vLen K r0 + 1)) := by
      rw [div_lt_iff₀ (sub_pos.mpr hlt)]
      linarith [show δ1 = ε / (2 * (vLen K r0 + 1)) * (r1 - r0) by dsimp [δ1]; ring]
    have h1 : t * vLen K r0 ≤ t * (vLen K r0 + 1) := by nlinarith
    have h2 : t * (vLen K r0 + 1) < (ε / (2 * (vLen K r0 + 1))) * (vLen K r0 + 1) :=
      mul_lt_mul_of_pos_right ht_lt (by linarith)
    have h3 : (ε / (2 * (vLen K r0 + 1))) * (vLen K r0 + 1) = ε / 2 := by
      field_simp [show vLen K r0 + 1 ≠ 0 by linarith]
    linarith
  have hlower : vLen K r0 - ε < vLen K r := by
    simp only [smul_eq_mul] at hconc_r
    nlinarith
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma tendsto_vLen_left_xMax {S : Finset (ℝ × ℝ)} (hS : S.Nonempty)
    {K : Set (ℝ × ℝ)} (hK : K = convexHull ℝ (S : Set (ℝ × ℝ)))
    (hint : (interior K).Nonempty) :
    Tendsto (vLen K) (𝓝[<] (xMax S hS)) (𝓝 (vLen K (xMax S hS))) := by
  have hKc := isCompact_of_eq_convexHull hK
  have hKv := convex_of_eq_convexHull hK
  have hlt : xMin S hS < xMax S hS := xMin_lt_xMax hS hK hint
  have hconc := concaveOn_vLen hS hK hint
  set r0 := xMin S hS
  set r1 := xMax S hS
  have hne1 : (vSlice K r1).Nonempty := (vSlice_nonempty_iff hS hK hint r1).mpr ⟨hlt.le, le_rfl⟩
  set a1 := sInf (vSlice K r1)
  set b1 := sSup (vSlice K r1)
  have hIcc1 : vSlice K r1 = Set.Icc a1 b1 := vSlice_eq_Icc hKc hKv hne1
  have hL1 : vLen K r1 = b1 - a1 := by simp [vLen, hne1, a1, b1]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let C : Set (ℝ × ℝ) := K ∩ ({p : ℝ × ℝ | p.2 ≤ a1 - ε / 3} ∪ {p : ℝ × ℝ | b1 + ε / 3 ≤ p.2})
  have hC_closed : IsClosed ({p : ℝ × ℝ | p.2 ≤ a1 - ε / 3} ∪ {p : ℝ × ℝ | b1 + ε / 3 ≤ p.2}) :=
    (isClosed_le continuous_snd continuous_const).union (isClosed_le continuous_const continuous_snd)
  have hC_compact : IsCompact C := hKc.inter_right hC_closed
  have hC_lt : ∀ p ∈ C, p.1 < r1 := by
    intro p hp
    have hle : p.1 ≤ r1 := (fst_mem_Icc_of_mem hS hK hp.1).2
    refine lt_of_le_of_ne hle (fun heq => ?_)
    have hy : p.2 ∈ vSlice K r1 := by
      show (r1, p.2) ∈ K
      rw [← heq]
      exact hp.1
    rw [hIcc1] at hy
    rcases hp.2 with h1 | h2
    · change p.2 ≤ a1 - ε / 3 at h1; linarith [hy.1]
    · change b1 + ε / 3 ≤ p.2 at h2; linarith [hy.2]
  have hδ2 : ∃ δ2 > 0, ∀ p ∈ K, r1 - δ2 < p.1 → a1 - ε / 3 < p.2 ∧ p.2 < b1 + ε / 3 := by
    by_cases hCne : C.Nonempty
    · obtain ⟨pC, hpC, hmax⟩ := hC_compact.exists_isMaxOn hCne continuous_fst.continuousOn
      have hltC : pC.1 < r1 := hC_lt pC hpC
      refine ⟨r1 - pC.1, sub_pos.mpr hltC, fun p hpK hp1 => ?_⟩
      by_contra hnot
      have hpC' : p ∈ C := by
        refine ⟨hpK, ?_⟩
        by_cases h1 : p.2 ≤ a1 - ε / 3
        · exact Or.inl h1
        · exact Or.inr (by push Not at h1; by_contra h2; exact hnot ⟨h1, not_le.mp h2⟩)
      have hle' : p.1 ≤ pC.1 := hmax hpC'
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hCne
      refine ⟨1, zero_lt_one, fun p hpK _ => ?_⟩
      by_contra hnot
      have hpC' : p ∈ C := by
        refine ⟨hpK, ?_⟩
        by_cases h1 : p.2 ≤ a1 - ε / 3
        · exact Or.inl h1
        · exact Or.inr (by push Not at h1; by_contra h2; exact hnot ⟨h1, not_le.mp h2⟩)
      rw [hCne] at hpC'
      exact hpC'
  obtain ⟨δ2, hδ2_pos, hδ2_prop⟩ := hδ2
  have hL1_nn : 0 ≤ vLen K r1 := vLen_nonneg hKc r1
  set δ1 := (r1 - r0) * (ε / (2 * (vLen K r1 + 1)))
  have hδ1_pos : 0 < δ1 := mul_pos (sub_pos.mpr hlt) (div_pos hε (by linarith))
  refine ⟨min (min δ1 δ2) (r1 - r0), lt_min (lt_min hδ1_pos hδ2_pos) (sub_pos.mpr hlt), ?_⟩
  intro r hr_lt hr_dist
  rw [Real.dist_eq] at hr_dist ⊢
  have hr_gt_r0 : r0 < r := by
    have := lt_of_lt_of_le hr_dist (min_le_right _ _)
    rw [abs_of_neg (sub_neg.mpr hr_lt)] at this
    linarith
  have hr_lt_δ1 : r1 - r < δ1 := by
    have := lt_of_lt_of_le hr_dist ((min_le_left _ _).trans (min_le_left _ _))
    rw [abs_of_neg (sub_neg.mpr hr_lt)] at this
    linarith
  have hr_gt_δ2 : r1 - δ2 < r := by
    have := lt_of_lt_of_le hr_dist ((min_le_left _ _).trans (min_le_right _ _))
    rw [abs_of_neg (sub_neg.mpr hr_lt)] at this
    linarith
  have hne_r : (vSlice K r).Nonempty :=
    (vSlice_nonempty_iff hS hK hint r).mpr ⟨hr_gt_r0.le, hr_lt.le⟩
  have hcr := vSlice_isCompact hKc r
  have hsup_lt : sSup (vSlice K r) < b1 + ε / 3 :=
    (hδ2_prop (r, sSup (vSlice K r)) (hcr.sSup_mem hne_r) hr_gt_δ2).2
  have hinf_gt : a1 - ε / 3 < sInf (vSlice K r) :=
    (hδ2_prop (r, sInf (vSlice K r)) (hcr.sInf_mem hne_r) hr_gt_δ2).1
  have hupper : vLen K r < vLen K r1 + ε := by
    have : vLen K r = sSup (vSlice K r) - sInf (vSlice K r) := by simp [vLen, hne_r]
    linarith
  let t := (r1 - r) / (r1 - r0)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hr_lt.le) (sub_pos.mpr hlt).le
  have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_left hr_gt_r0.le _)
  have hr_eq : t • r0 + (1 - t) • r1 = r := by
    simp only [smul_eq_mul, t]
    have hne : r1 - r0 ≠ 0 := (sub_pos.mpr hlt).ne'
    field_simp [hne]
    ring
  have hconc_r := hconc.2 ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ ht0 (sub_nonneg.mpr ht1) (by ring)
  rw [hr_eq] at hconc_r
  have hL0_nn : 0 ≤ vLen K r0 := vLen_nonneg hKc r0
  have ht_small : t * vLen K r1 < ε := by
    have ht_lt : t < ε / (2 * (vLen K r1 + 1)) := by
      rw [div_lt_iff₀ (sub_pos.mpr hlt)]
      linarith [show δ1 = ε / (2 * (vLen K r1 + 1)) * (r1 - r0) by dsimp [δ1]; ring]
    have h1 : t * vLen K r1 ≤ t * (vLen K r1 + 1) := by nlinarith
    have h2 : t * (vLen K r1 + 1) < (ε / (2 * (vLen K r1 + 1))) * (vLen K r1 + 1) :=
      mul_lt_mul_of_pos_right ht_lt (by linarith)
    have h3 : (ε / (2 * (vLen K r1 + 1))) * (vLen K r1 + 1) = ε / 2 := by
      field_simp [show vLen K r1 + 1 ≠ 0 by linarith]
    linarith
  have hlower : vLen K r1 - ε < vLen K r := by
    simp only [smul_eq_mul] at hconc_r
    nlinarith
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private noncomputable def limR (K : Set (ℝ × ℝ)) (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) (r : ℝ) : ℝ :=
  if r = xMax S hS then 0 else vLen K r

private noncomputable def limL (K : Set (ℝ × ℝ)) (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) (r : ℝ) : ℝ :=
  if r = xMin S hS then 0 else vLen K r

private lemma tendsto_vLen_nhdsGT {S : Finset (ℝ × ℝ)} (hS : S.Nonempty)
    {K : Set (ℝ × ℝ)} (hK : K = convexHull ℝ (S : Set (ℝ × ℝ)))
    (hint : (interior K).Nonempty) (r : ℝ) :
    Tendsto (vLen K) (𝓝[>] r) (𝓝 (limR K S hS r)) := by
  unfold limR
  by_cases hrMax : r = xMax S hS
  · rw [if_pos hrMax, hrMax]
    have hev : vLen K =ᶠ[𝓝[>] (xMax S hS)] fun _ => (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact vLen_eq_zero_of_not_mem hS hK hint (fun h => not_lt_of_ge h.2 hx)
    exact tendsto_const_nhds.congr' hev.symm
  · rw [if_neg hrMax]
    by_cases hrMin : r = xMin S hS
    · rw [hrMin]
      exact tendsto_vLen_right_xMin hS hK hint
    · exact (continuousAt_vLen_of_not_endpoint hS hK hint hrMin hrMax).tendsto.mono_left
        nhdsWithin_le_nhds

private lemma tendsto_vLen_nhdsLT {S : Finset (ℝ × ℝ)} (hS : S.Nonempty)
    {K : Set (ℝ × ℝ)} (hK : K = convexHull ℝ (S : Set (ℝ × ℝ)))
    (hint : (interior K).Nonempty) (r : ℝ) :
    Tendsto (vLen K) (𝓝[<] r) (𝓝 (limL K S hS r)) := by
  unfold limL
  by_cases hrMin : r = xMin S hS
  · rw [if_pos hrMin, hrMin]
    have hev : vLen K =ᶠ[𝓝[<] (xMin S hS)] fun _ => (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact vLen_eq_zero_of_not_mem hS hK hint (fun h => not_lt_of_ge h.1 hx)
    exact tendsto_const_nhds.congr' hev.symm
  · rw [if_neg hrMin]
    by_cases hrMax : r = xMax S hS
    · rw [hrMax]
      exact tendsto_vLen_left_xMax hS hK hint
    · exact (continuousAt_vLen_of_not_endpoint hS hK hint hrMin hrMax).tendsto.mono_left
        nhdsWithin_le_nhds

private lemma sum_jump_eq {S : Finset (ℝ × ℝ)} (hS : S.Nonempty)
    {K : Set (ℝ × ℝ)} (hK : K = convexHull ℝ (S : Set (ℝ × ℝ)))
    (hint : (interior K).Nonempty) {T : Finset ℝ}
    (hmin : xMin S hS ∈ T) (hmax : xMax S hS ∈ T) :
    ∑ r ∈ T, (limR K S hS r - limL K S hS r) = vLen K (xMin S hS) - vLen K (xMax S hS) := by
  have hne : xMin S hS ≠ xMax S hS := (xMin_lt_xMax hS hK hint).ne
  have hterm : ∀ r, limR K S hS r - limL K S hS r =
      (if r = xMin S hS then vLen K (xMin S hS) else 0) -
      (if r = xMax S hS then vLen K (xMax S hS) else 0) := by
    intro r
    unfold limR limL
    by_cases h1 : r = xMin S hS
    · subst h1
      simp [hne]
    · by_cases h2 : r = xMax S hS
      · subst h2
        simp [hne.symm]
      · simp [h1, h2]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', hmin, hmax]
  simp

private lemma vLen_xMin_eq_xMax_of_symm {S : Finset (ℝ × ℝ)} (hS : S.Nonempty)
    {K : Set (ℝ × ℝ)} (hK : K = convexHull ℝ (S : Set (ℝ × ℝ)))
    (hint : (interior K).Nonempty) (hsym : IsCentrallySymmetric K) :
    vLen K (xMin S hS) = vLen K (xMax S hS) := by
  obtain ⟨c, hc⟩ := hsym
  have hKc := isCompact_of_eq_convexHull hK
  have hlt := xMin_lt_xMax hS hK hint
  have hsum : xMin S hS + xMax S hS = 2 * c.1 := by
    obtain ⟨pL, hpL, hL⟩ := exists_mem_fst_eq_xMin hS hK
    obtain ⟨pR, hpR, hR⟩ := exists_mem_fst_eq_xMax hS hK
    have h1 := (fst_mem_Icc_of_mem hS hK (hc pL hpL)).2
    have h2 := (fst_mem_Icc_of_mem hS hK (hc pR hpR)).1
    change 2 * c.1 - pL.1 ≤ xMax S hS at h1
    change xMin S hS ≤ 2 * c.1 - pR.1 at h2
    linarith
  have hneMin : (vSlice K (xMin S hS)).Nonempty :=
    (vSlice_nonempty_iff hS hK hint _).mpr ⟨le_rfl, hlt.le⟩
  have hneMax : (vSlice K (xMax S hS)).Nonempty :=
    (vSlice_nonempty_iff hS hK hint _).mpr ⟨hlt.le, le_rfl⟩
  have hrefl : ∀ y, y ∈ vSlice K (xMin S hS) ↔ 2 * c.2 - y ∈ vSlice K (xMax S hS) := by
    intro y
    constructor
    · intro hy
      have h := hc (xMin S hS, y) hy
      show (xMax S hS, 2 * c.2 - y) ∈ K
      convert h using 1
      ext
      · simp [smul_eq_mul]; linarith
      · simp [smul_eq_mul]
    · intro hy
      have h := hc (xMax S hS, 2 * c.2 - y) hy
      show (xMin S hS, y) ∈ K
      convert h using 1
      ext
      · simp [smul_eq_mul]; linarith
      · simp [smul_eq_mul]
  have hcMin := vSlice_isCompact hKc (xMin S hS)
  have hcMax := vSlice_isCompact hKc (xMax S hS)
  have hsup_eq : sSup (vSlice K (xMax S hS)) = 2 * c.2 - sInf (vSlice K (xMin S hS)) := by
    apply le_antisymm
    · refine csSup_le hneMax (fun z hz => ?_)
      have hz' : 2 * c.2 - z ∈ vSlice K (xMin S hS) := by
        rw [hrefl]; convert hz using 1; ring
      linarith [csInf_le hcMin.bddBelow hz']
    · have hmem : 2 * c.2 - sInf (vSlice K (xMin S hS)) ∈ vSlice K (xMax S hS) :=
        (hrefl _).mp (hcMin.sInf_mem hneMin)
      exact le_csSup hcMax.bddAbove hmem
  have hinf_eq : sInf (vSlice K (xMax S hS)) = 2 * c.2 - sSup (vSlice K (xMin S hS)) := by
    apply le_antisymm
    · have hmem : 2 * c.2 - sSup (vSlice K (xMin S hS)) ∈ vSlice K (xMax S hS) :=
        (hrefl _).mp (hcMin.sSup_mem hneMin)
      exact csInf_le hcMax.bddBelow hmem
    · refine le_csInf hneMax (fun z hz => ?_)
      have hz' : 2 * c.2 - z ∈ vSlice K (xMin S hS) := by
        rw [hrefl]; convert hz using 1; ring
      linarith [le_csSup hcMin.bddAbove hz']
  simp only [vLen, hneMin, hneMax, ↓reduceIte, hsup_eq, hinf_eq]
  ring

private lemma vLen_eq_sum_of_not_mem_bad {n : ℕ}
    {P : Set (ℝ × ℝ)} {S : Finset (ℝ × ℝ)} (hS : S.Nonempty)
    (hP : P = convexHull ℝ (S : Set (ℝ × ℝ))) (_hPint : (interior P).Nonempty)
    {Q : Fin n → Set (ℝ × ℝ)} {SQ : Fin n → Finset (ℝ × ℝ)}
    (hSQ : ∀ i, (SQ i).Nonempty)
    (hQ : ∀ i, Q i = convexHull ℝ (SQ i : Set (ℝ × ℝ)))
    (hQint : ∀ i, (interior (Q i)).Nonempty)
    (hU : (⋃ i, Q i) = P)
    (hdisj : Pairwise fun i j => Disjoint (interior (Q i)) (interior (Q j)))
    {r : ℝ}
    (_hrP : r ≠ xMin S hS ∧ r ≠ xMax S hS)
    (hrQ : ∀ i, r ≠ xMin (SQ i) (hSQ i) ∧ r ≠ xMax (SQ i) (hSQ i)) :
    vLen P r = ∑ i, vLen (Q i) r := by
  have hPc := isCompact_of_eq_convexHull hP
  have hPv := convex_of_eq_convexHull hP
  have hQc : ∀ i, IsCompact (Q i) := fun i => isCompact_of_eq_convexHull (hQ i)
  have hQv : ∀ i, Convex ℝ (Q i) := fun i => convex_of_eq_convexHull (hQ i)
  by_cases hneP : (vSlice P r).Nonempty
  · let O : Fin n → Set ℝ := fun i =>
      if (vSlice (Q i) r).Nonempty then
        Set.Ioo (sInf (vSlice (Q i) r)) (sSup (vSlice (Q i) r))
      else ∅
    have hO_meas : ∀ i, MeasurableSet (O i) := by
      intro i
      dsimp [O]
      split_ifs
      · exact measurableSet_Ioo
      · exact MeasurableSet.empty
    have hO_disj : Pairwise (Function.onFun Disjoint O) := by
      intro i j hij
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro y hyi hyj
      dsimp [O] at hyi hyj
      split_ifs at hyi with hnei
      · split_ifs at hyj with hnej
        · have hri := (vSlice_nonempty_iff (hSQ i) (hQ i) (hQint i) r).mp hnei
          have hrj := (vSlice_nonempty_iff (hSQ j) (hQ j) (hQint j) r).mp hnej
          have hri' : r ∈ Set.Ioo (xMin (SQ i) (hSQ i)) (xMax (SQ i) (hSQ i)) :=
            ⟨lt_of_le_of_ne hri.1 (hrQ i).1.symm, lt_of_le_of_ne hri.2 (hrQ i).2⟩
          have hrj' : r ∈ Set.Ioo (xMin (SQ j) (hSQ j)) (xMax (SQ j) (hSQ j)) :=
            ⟨lt_of_le_of_ne hrj.1 (hrQ j).1.symm, lt_of_le_of_ne hrj.2 (hrQ j).2⟩
          have hi := mem_interior_of_mem_Ioo_vSlice (hSQ i) (hQ i) hri' hyi
          have hj := mem_interior_of_mem_Ioo_vSlice (hSQ j) (hQ j) hrj' hyj
          exact Set.disjoint_left.mp (hdisj hij) hi hj
        · exact hyj
      · exact hyi
    have hO_vol : ∀ i, volume (O i) = ENNReal.ofReal (vLen (Q i) r) := by
      intro i
      dsimp [O, vLen]
      split_ifs
      · exact Real.volume_Ioo
      · simp
    have hI_vol : ∀ i, volume (vSlice (Q i) r) = ENNReal.ofReal (vLen (Q i) r) := by
      intro i
      unfold vLen
      split_ifs with hnei
      · conv_lhs => rw [vSlice_eq_Icc (hQc i) (hQv i) hnei, Real.volume_Icc]
      · rw [Set.not_nonempty_iff_eq_empty.mp hnei, measure_empty, ENNReal.ofReal_zero]
    have hO_sub : (⋃ i, O i) ⊆ vSlice P r := by
      intro y hy
      rw [Set.mem_iUnion] at hy
      obtain ⟨i, hyi⟩ := hy
      dsimp [O] at hyi
      split_ifs at hyi with hnei
      · have hyQ : y ∈ vSlice (Q i) r := by
          rw [vSlice_eq_Icc (hQc i) (hQv i) hnei]
          exact Set.Ioo_subset_Icc_self hyi
        show (r, y) ∈ P
        rw [← hU]
        exact Set.mem_iUnion.mpr ⟨i, hyQ⟩
      · exact False.elim hyi
    have hP_sub : vSlice P r ⊆ ⋃ i, vSlice (Q i) r := by
      intro y hy
      have hy' : (r, y) ∈ ⋃ i, Q i := hU.symm ▸ hy
      rw [Set.mem_iUnion] at hy' ⊢
      exact hy'
    have hle1 : ∑ i, ENNReal.ofReal (vLen (Q i) r) ≤ volume (vSlice P r) := by
      calc ∑ i, ENNReal.ofReal (vLen (Q i) r)
          = ∑ i, volume (O i) := by simp_rw [hO_vol]
        _ = ∑' i, volume (O i) := (tsum_fintype _).symm
        _ = volume (⋃ i, O i) := (measure_iUnion hO_disj hO_meas).symm
        _ ≤ volume (vSlice P r) := measure_mono hO_sub
    have hle2 : volume (vSlice P r) ≤ ∑ i, ENNReal.ofReal (vLen (Q i) r) := by
      calc volume (vSlice P r)
          ≤ volume (⋃ i, vSlice (Q i) r) := measure_mono hP_sub
        _ ≤ ∑ i, volume (vSlice (Q i) r) := measure_iUnion_fintype_le volume _
        _ = ∑ i, ENNReal.ofReal (vLen (Q i) r) := by simp_rw [hI_vol]
    have hvol_eq : volume (vSlice P r) = ∑ i, ENNReal.ofReal (vLen (Q i) r) :=
      le_antisymm hle2 hle1
    have hvolP : volume (vSlice P r) = ENNReal.ofReal (vLen P r) := by
      conv_lhs => rw [vSlice_eq_Icc hPc hPv hneP, Real.volume_Icc]
      simp [vLen, hneP]
    rw [hvolP, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => vLen_nonneg (hQc i) r)] at hvol_eq
    exact (ENNReal.ofReal_eq_ofReal_iff (vLen_nonneg hPc r)
      (Finset.sum_nonneg (fun i _ => vLen_nonneg (hQc i) r))).mp hvol_eq
  · have hP0 : vLen P r = 0 := by simp [vLen, hneP]
    have hQ0 : ∀ i, vLen (Q i) r = 0 := by
      intro i
      have hnei : ¬ (vSlice (Q i) r).Nonempty := by
        rintro ⟨y, hy⟩
        exact hneP ⟨y, hU ▸ Set.mem_iUnion.mpr ⟨i, hy⟩⟩
      simp [vLen, hnei]
    simp [hP0, hQ0]

private lemma vertical_slice_symm {n : ℕ}
    {P : Set (ℝ × ℝ)} {S : Finset (ℝ × ℝ)} (hS : S.Nonempty)
    (hP : P = convexHull ℝ (S : Set (ℝ × ℝ))) (hPint : (interior P).Nonempty)
    {Q : Fin n → Set (ℝ × ℝ)} {SQ : Fin n → Finset (ℝ × ℝ)}
    (hSQ : ∀ i, (SQ i).Nonempty)
    (hQ : ∀ i, Q i = convexHull ℝ (SQ i : Set (ℝ × ℝ)))
    (hQint : ∀ i, (interior (Q i)).Nonempty)
    (hQsym : ∀ i, IsCentrallySymmetric (Q i))
    (hU : (⋃ i, Q i) = P)
    (hdisj : Pairwise fun i j => Disjoint (interior (Q i)) (interior (Q j))) :
    vLen P (xMin S hS) = vLen P (xMax S hS) := by
  let T : Finset ℝ :=
    insert (xMin S hS) (insert (xMax S hS)
      ((Finset.univ.image (fun i => xMin (SQ i) (hSQ i))) ∪
       (Finset.univ.image (fun i => xMax (SQ i) (hSQ i)))))
  have hminP : xMin S hS ∈ T := Finset.mem_insert_self _ _
  have hmaxP : xMax S hS ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hminQ : ∀ i, xMin (SQ i) (hSQ i) ∈ T := fun i =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have hmaxQ : ∀ i, xMax (SQ i) (hSQ i) ∈ T := fun i =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have hEq_off : ∀ r ∉ T, vLen P r = ∑ i, vLen (Q i) r := by
    intro r hrT
    refine vLen_eq_sum_of_not_mem_bad hS hP hPint hSQ hQ hQint hU hdisj ?_ ?_
    · exact ⟨fun h => hrT (h ▸ hminP), fun h => hrT (h ▸ hmaxP)⟩
    · intro i
      exact ⟨fun h => hrT (h ▸ hminQ i), fun h => hrT (h ▸ hmaxQ i)⟩
  have hlimR : ∀ r0 ∈ T, limR P S hS r0 = ∑ i, limR (Q i) (SQ i) (hSQ i) r0 := by
    intro r0 _
    have h1 := tendsto_vLen_nhdsGT hS hP hPint r0
    have h2 : Tendsto (fun r => ∑ i, vLen (Q i) r) (𝓝[>] r0)
        (𝓝 (∑ i, limR (Q i) (SQ i) (hSQ i) r0)) :=
      tendsto_finsetSum _ (fun i _ => tendsto_vLen_nhdsGT (hSQ i) (hQ i) (hQint i) r0)
    have hev : vLen P =ᶠ[𝓝[>] r0] (fun r => ∑ i, vLen (Q i) r) := by
      have hfin : (T.erase r0 : Set ℝ).Finite := (T.erase r0).finite_toSet
      have hopen : IsOpen (T.erase r0 : Set ℝ)ᶜ := hfin.isClosed.isOpen_compl
      have hmem : (T.erase r0 : Set ℝ)ᶜ ∈ 𝓝 r0 :=
        hopen.mem_nhds (by simp)
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with r hr1 hr2
      apply hEq_off r
      intro hrT
      have hne : r ≠ r0 := ne_of_gt hr2
      exact hr1 (Finset.mem_erase.mpr ⟨hne, hrT⟩)
    exact tendsto_nhds_unique h1 (h2.congr' hev.symm)
  have hlimL : ∀ r0 ∈ T, limL P S hS r0 = ∑ i, limL (Q i) (SQ i) (hSQ i) r0 := by
    intro r0 _
    have h1 := tendsto_vLen_nhdsLT hS hP hPint r0
    have h2 : Tendsto (fun r => ∑ i, vLen (Q i) r) (𝓝[<] r0)
        (𝓝 (∑ i, limL (Q i) (SQ i) (hSQ i) r0)) :=
      tendsto_finsetSum _ (fun i _ => tendsto_vLen_nhdsLT (hSQ i) (hQ i) (hQint i) r0)
    have hev : vLen P =ᶠ[𝓝[<] r0] (fun r => ∑ i, vLen (Q i) r) := by
      have hfin : (T.erase r0 : Set ℝ).Finite := (T.erase r0).finite_toSet
      have hopen : IsOpen (T.erase r0 : Set ℝ)ᶜ := hfin.isClosed.isOpen_compl
      have hmem : (T.erase r0 : Set ℝ)ᶜ ∈ 𝓝 r0 :=
        hopen.mem_nhds (by simp)
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with r hr1 hr2
      apply hEq_off r
      intro hrT
      have hne : r ≠ r0 := ne_of_lt hr2
      exact hr1 (Finset.mem_erase.mpr ⟨hne, hrT⟩)
    exact tendsto_nhds_unique h1 (h2.congr' hev.symm)
  have hsub : vLen P (xMin S hS) - vLen P (xMax S hS) = 0 := by
    rw [← sum_jump_eq hS hP hPint hminP hmaxP]
    calc ∑ r ∈ T, (limR P S hS r - limL P S hS r)
        = ∑ r ∈ T, ∑ i, (limR (Q i) (SQ i) (hSQ i) r - limL (Q i) (SQ i) (hSQ i) r) := by
          refine Finset.sum_congr rfl (fun r hr => ?_)
          rw [hlimR r hr, hlimL r hr, ← Finset.sum_sub_distrib]
      _ = ∑ i, ∑ r ∈ T, (limR (Q i) (SQ i) (hSQ i) r - limL (Q i) (SQ i) (hSQ i) r) :=
          Finset.sum_comm
      _ = ∑ i, (vLen (Q i) (xMin (SQ i) (hSQ i)) - vLen (Q i) (xMax (SQ i) (hSQ i))) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          exact sum_jump_eq (hSQ i) (hQ i) (hQint i) (hminQ i) (hmaxQ i)
      _ = 0 := by
          refine Finset.sum_eq_zero (fun i _ => ?_)
          rw [vLen_xMin_eq_xMax_of_symm (hSQ i) (hQ i) (hQint i) (hQsym i), sub_self]
  linarith

private noncomputable def shearEquiv (t : ℝ) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    ({ toFun := fun p => (p.1 + t * p.2, p.2)
       map_add' := fun p q => Prod.ext (by dsimp; ring) rfl
       map_smul' := fun a p => Prod.ext (by dsimp; ring) rfl
       cont := (continuous_fst.add (continuous_const.mul continuous_snd)).prodMk continuous_snd })
    ({ toFun := fun p => (p.1 - t * p.2, p.2)
       map_add' := fun p q => Prod.ext (by dsimp; ring) rfl
       map_smul' := fun a p => Prod.ext (by dsimp; ring) rfl
       cont := (continuous_fst.sub (continuous_const.mul continuous_snd)).prodMk continuous_snd })
    (fun p => Prod.ext (by dsimp; ring) rfl)
    (fun p => Prod.ext (by dsimp; ring) rfl)

private lemma shear_convexHull (t : ℝ) (S : Finset (ℝ × ℝ)) :
    (shearEquiv t : ℝ × ℝ → ℝ × ℝ) '' convexHull ℝ (S : Set (ℝ × ℝ)) =
      convexHull ℝ ((S.image (shearEquiv t) : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
  rw [Finset.coe_image]
  exact (shearEquiv t).toLinearEquiv.toLinearMap.image_convexHull (S : Set (ℝ × ℝ))

private lemma shear_symm (t : ℝ) {K : Set (ℝ × ℝ)} (hK : IsCentrallySymmetric K) :
    IsCentrallySymmetric ((shearEquiv t : ℝ × ℝ → ℝ × ℝ) '' K) := by
  obtain ⟨c, hc⟩ := hK
  refine ⟨shearEquiv t c, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨(2 : ℝ) • c - x, hc x hx, ?_⟩
  rw [map_sub, map_smul]

private lemma vLen_shear_xMax {S : Finset (ℝ × ℝ)} (hS : S.Nonempty)
    {K : Set (ℝ × ℝ)} (hK : K = convexHull ℝ (S : Set (ℝ × ℝ))) (t : ℝ) :
    let M := S.sup' hS (fun p => p.1 + t * p.2)
    let F := S.filter (fun p => p.1 + t * p.2 = M)
    ∃ hF : F.Nonempty,
      vLen ((shearEquiv t : ℝ × ℝ → ℝ × ℝ) '' K)
        (xMax (S.image (shearEquiv t)) (hS.image _)) =
        F.sup' hF Prod.snd - F.inf' hF Prod.snd := by
  classical
  set M := S.sup' hS (fun p => p.1 + t * p.2)
  set F := S.filter (fun p => p.1 + t * p.2 = M)
  obtain ⟨p0, hp0S, hp0⟩ := Finset.exists_mem_eq_sup' hS (fun p => p.1 + t * p.2)
  have hF : F.Nonempty := ⟨p0, Finset.mem_filter.mpr ⟨hp0S, hp0.symm⟩⟩
  refine ⟨hF, ?_⟩
  have hM_eq : xMax (S.image (shearEquiv t)) (hS.image _) = M := by
    unfold xMax
    rw [Finset.sup'_image]
    rfl
  rw [hM_eq]
  have hslice : vSlice ((shearEquiv t : ℝ × ℝ → ℝ × ℝ) '' K) M =
      Set.Icc (F.inf' hF Prod.snd) (F.sup' hF Prod.snd) := by
    have hKc := isCompact_of_eq_convexHull hK
    have hKv := convex_of_eq_convexHull hK
    have hK'c : IsCompact ((shearEquiv t : ℝ × ℝ → ℝ × ℝ) '' K) :=
      hKc.image (shearEquiv t).continuous
    have hK'v : Convex ℝ ((shearEquiv t : ℝ × ℝ → ℝ × ℝ) '' K) :=
      hKv.linear_image (shearEquiv t).toLinearEquiv.toLinearMap
    ext y
    constructor
    · intro hy
      rcases hy with ⟨x, hxK, hxe⟩
      have hx1 : x.1 + t * x.2 = M := congrArg Prod.fst hxe
      have hx2 : x.2 = y := congrArg Prod.snd hxe
      rw [hK, convexHull_eq] at hxK
      obtain ⟨ι, u, w, z, hw0, hw1, hzS, hcomb⟩ := hxK
      have hM_ge : ∀ i ∈ u, (z i).1 + t * (z i).2 ≤ M := fun i hi =>
        Finset.le_sup' (fun p : ℝ × ℝ => p.1 + t * p.2) (hzS i hi)
      have hsum_eq : ∑ i ∈ u, w i * ((z i).1 + t * (z i).2) = M := by
        have h1 : x.1 = ∑ i ∈ u, w i * (z i).1 := by
          rw [← hcomb]; simp [Finset.centerMass_eq_of_sum_1 _ _ hw1, Prod.fst_sum]
        have h2 : x.2 = ∑ i ∈ u, w i * (z i).2 := by
          rw [← hcomb]; simp [Finset.centerMass_eq_of_sum_1 _ _ hw1, Prod.snd_sum]
        rw [← hx1, h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => by ring)
      have hall_eq : ∀ i ∈ u, w i ≠ 0 → z i ∈ F := by
        intro i hi hwi
        have hpos : 0 < w i := lt_of_le_of_ne (hw0 i hi) hwi.symm
        have hzero : ∑ j ∈ u, w j * (M - ((z j).1 + t * (z j).2)) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, hsum_eq, sub_self]
        have hnn : ∀ j ∈ u, 0 ≤ w j * (M - ((z j).1 + t * (z j).2)) := fun j hj =>
          mul_nonneg (hw0 j hj) (sub_nonneg.mpr (hM_ge j hj))
        have hzi := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero i hi
        have hsub0 : M - ((z i).1 + t * (z i).2) = 0 :=
          (mul_eq_zero.mp hzi).resolve_left hpos.ne'
        exact Finset.mem_filter.mpr ⟨hzS i hi, by linarith⟩
      have hy_eq : y = ∑ i ∈ u, w i * (z i).2 := by
        rw [← hx2, ← hcomb]; simp [Finset.centerMass_eq_of_sum_1 _ _ hw1, Prod.snd_sum]
      rw [hy_eq]
      constructor
      · calc F.inf' hF Prod.snd = ∑ i ∈ u, w i * F.inf' hF Prod.snd := by
              rw [← Finset.sum_mul, hw1, one_mul]
          _ ≤ ∑ i ∈ u, w i * (z i).2 := by
              refine Finset.sum_le_sum (fun i hi => ?_)
              by_cases hwi : w i = 0
              · simp [hwi]
              · exact mul_le_mul_of_nonneg_left (Finset.inf'_le Prod.snd (hall_eq i hi hwi)) (hw0 i hi)
      · calc ∑ i ∈ u, w i * (z i).2 ≤ ∑ i ∈ u, w i * F.sup' hF Prod.snd := by
              refine Finset.sum_le_sum (fun i hi => ?_)
              by_cases hwi : w i = 0
              · simp [hwi]
              · exact mul_le_mul_of_nonneg_left (Finset.le_sup' Prod.snd (hall_eq i hi hwi)) (hw0 i hi)
          _ = F.sup' hF Prod.snd := by rw [← Finset.sum_mul, hw1, one_mul]
    · intro hy
      obtain ⟨pmin, hpminF, hmin_eq⟩ := Finset.exists_mem_eq_inf' hF Prod.snd
      obtain ⟨pmax, hpmaxF, hmax_eq⟩ := Finset.exists_mem_eq_sup' hF Prod.snd
      have h1 : pmin.2 ∈ vSlice ((shearEquiv t : ℝ × ℝ → ℝ × ℝ) '' K) M := by
        refine ⟨pmin, hK ▸ subset_convexHull ℝ _ (Finset.mem_filter.mp hpminF).1, ?_⟩
        ext
        · exact (Finset.mem_filter.mp hpminF).2
        · rfl
      have h2 : pmax.2 ∈ vSlice ((shearEquiv t : ℝ × ℝ → ℝ × ℝ) '' K) M := by
        refine ⟨pmax, hK ▸ subset_convexHull ℝ _ (Finset.mem_filter.mp hpmaxF).1, ?_⟩
        ext
        · exact (Finset.mem_filter.mp hpmaxF).2
        · rfl
      rw [← hmin_eq] at h1
      rw [← hmax_eq] at h2
      exact (vSlice_convex hK'v M).ordConnected.out h1 h2 hy
  have hle : F.inf' hF Prod.snd ≤ F.sup' hF Prod.snd :=
    (Finset.inf'_le Prod.snd hF.choose_spec).trans (Finset.le_sup' Prod.snd hF.choose_spec)
  have hne : (vSlice ((shearEquiv t : ℝ × ℝ → ℝ × ℝ) '' K) M).Nonempty := by
    rw [hslice]; exact Set.nonempty_Icc.mpr hle
  rw [vLen, if_pos hne, hslice, csSup_Icc hle, csInf_Icc hle]

private lemma vLen_shear_xMin {S : Finset (ℝ × ℝ)} (hS : S.Nonempty)
    {K : Set (ℝ × ℝ)} (hK : K = convexHull ℝ (S : Set (ℝ × ℝ))) (t : ℝ) :
    let m := S.inf' hS (fun p => p.1 + t * p.2)
    let F := S.filter (fun p => p.1 + t * p.2 = m)
    ∃ hF : F.Nonempty,
      vLen ((shearEquiv t : ℝ × ℝ → ℝ × ℝ) '' K)
        (xMin (S.image (shearEquiv t)) (hS.image _)) =
        F.sup' hF Prod.snd - F.inf' hF Prod.snd := by
  classical
  set m := S.inf' hS (fun p => p.1 + t * p.2)
  set F := S.filter (fun p => p.1 + t * p.2 = m)
  obtain ⟨p0, hp0S, hp0⟩ := Finset.exists_mem_eq_inf' hS (fun p => p.1 + t * p.2)
  have hF : F.Nonempty := ⟨p0, Finset.mem_filter.mpr ⟨hp0S, hp0.symm⟩⟩
  refine ⟨hF, ?_⟩
  have hm_eq : xMin (S.image (shearEquiv t)) (hS.image _) = m := by
    unfold xMin
    rw [Finset.inf'_image]
    rfl
  rw [hm_eq]
  have hslice : vSlice ((shearEquiv t : ℝ × ℝ → ℝ × ℝ) '' K) m =
      Set.Icc (F.inf' hF Prod.snd) (F.sup' hF Prod.snd) := by
    have hKv := convex_of_eq_convexHull hK
    have hK'v : Convex ℝ ((shearEquiv t : ℝ × ℝ → ℝ × ℝ) '' K) :=
      hKv.linear_image (shearEquiv t).toLinearEquiv.toLinearMap
    ext y
    constructor
    · intro hy
      rcases hy with ⟨x, hxK, hxe⟩
      have hx1 : x.1 + t * x.2 = m := congrArg Prod.fst hxe
      have hx2 : x.2 = y := congrArg Prod.snd hxe
      rw [hK, convexHull_eq] at hxK
      obtain ⟨ι, u, w, z, hw0, hw1, hzS, hcomb⟩ := hxK
      have hm_le : ∀ i ∈ u, m ≤ (z i).1 + t * (z i).2 := fun i hi =>
        Finset.inf'_le (fun p : ℝ × ℝ => p.1 + t * p.2) (hzS i hi)
      have hsum_eq : ∑ i ∈ u, w i * ((z i).1 + t * (z i).2) = m := by
        have h1 : x.1 = ∑ i ∈ u, w i * (z i).1 := by
          rw [← hcomb]; simp [Finset.centerMass_eq_of_sum_1 _ _ hw1, Prod.fst_sum]
        have h2 : x.2 = ∑ i ∈ u, w i * (z i).2 := by
          rw [← hcomb]; simp [Finset.centerMass_eq_of_sum_1 _ _ hw1, Prod.snd_sum]
        rw [← hx1, h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => by ring)
      have hall_eq : ∀ i ∈ u, w i ≠ 0 → z i ∈ F := by
        intro i hi hwi
        have hpos : 0 < w i := lt_of_le_of_ne (hw0 i hi) hwi.symm
        have hzero : ∑ j ∈ u, w j * (((z j).1 + t * (z j).2) - m) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, hsum_eq, sub_self]
        have hnn : ∀ j ∈ u, 0 ≤ w j * (((z j).1 + t * (z j).2) - m) := fun j hj =>
          mul_nonneg (hw0 j hj) (sub_nonneg.mpr (hm_le j hj))
        have hzi := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero i hi
        have hsub0 : ((z i).1 + t * (z i).2) - m = 0 :=
          (mul_eq_zero.mp hzi).resolve_left hpos.ne'
        exact Finset.mem_filter.mpr ⟨hzS i hi, by linarith⟩
      have hy_eq : y = ∑ i ∈ u, w i * (z i).2 := by
        rw [← hx2, ← hcomb]; simp [Finset.centerMass_eq_of_sum_1 _ _ hw1, Prod.snd_sum]
      rw [hy_eq]
      constructor
      · calc F.inf' hF Prod.snd = ∑ i ∈ u, w i * F.inf' hF Prod.snd := by
              rw [← Finset.sum_mul, hw1, one_mul]
          _ ≤ ∑ i ∈ u, w i * (z i).2 := by
              refine Finset.sum_le_sum (fun i hi => ?_)
              by_cases hwi : w i = 0
              · simp [hwi]
              · exact mul_le_mul_of_nonneg_left (Finset.inf'_le Prod.snd (hall_eq i hi hwi)) (hw0 i hi)
      · calc ∑ i ∈ u, w i * (z i).2 ≤ ∑ i ∈ u, w i * F.sup' hF Prod.snd := by
              refine Finset.sum_le_sum (fun i hi => ?_)
              by_cases hwi : w i = 0
              · simp [hwi]
              · exact mul_le_mul_of_nonneg_left (Finset.le_sup' Prod.snd (hall_eq i hi hwi)) (hw0 i hi)
          _ = F.sup' hF Prod.snd := by rw [← Finset.sum_mul, hw1, one_mul]
    · intro hy
      obtain ⟨pmin, hpminF, hmin_eq⟩ := Finset.exists_mem_eq_inf' hF Prod.snd
      obtain ⟨pmax, hpmaxF, hmax_eq⟩ := Finset.exists_mem_eq_sup' hF Prod.snd
      have h1 : pmin.2 ∈ vSlice ((shearEquiv t : ℝ × ℝ → ℝ × ℝ) '' K) m := by
        refine ⟨pmin, hK ▸ subset_convexHull ℝ _ (Finset.mem_filter.mp hpminF).1, ?_⟩
        ext
        · exact (Finset.mem_filter.mp hpminF).2
        · rfl
      have h2 : pmax.2 ∈ vSlice ((shearEquiv t : ℝ × ℝ → ℝ × ℝ) '' K) m := by
        refine ⟨pmax, hK ▸ subset_convexHull ℝ _ (Finset.mem_filter.mp hpmaxF).1, ?_⟩
        ext
        · exact (Finset.mem_filter.mp hpmaxF).2
        · rfl
      rw [← hmin_eq] at h1
      rw [← hmax_eq] at h2
      exact (vSlice_convex hK'v m).ordConnected.out h1 h2 hy
  have hle : F.inf' hF Prod.snd ≤ F.sup' hF Prod.snd :=
    (Finset.inf'_le Prod.snd hF.choose_spec).trans (Finset.le_sup' Prod.snd hF.choose_spec)
  have hne : (vSlice ((shearEquiv t : ℝ × ℝ → ℝ × ℝ) '' K) m).Nonempty := by
    rw [hslice]; exact Set.nonempty_Icc.mpr hle
  rw [vLen, if_pos hne, hslice, csSup_Icc hle, csInf_Icc hle]

private lemma sup_local_affine (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) (t0 : ℝ) :
    let M0 := S.sup' hS (fun p => p.1 + t0 * p.2)
    let F := S.filter (fun p => p.1 + t0 * p.2 = M0)
    ∀ hF : F.Nonempty, ∃ δ > 0,
      (∀ t, t0 ≤ t → t < t0 + δ →
        S.sup' hS (fun p => p.1 + t * p.2) = M0 + (t - t0) * F.sup' hF Prod.snd) ∧
      (∀ t, t0 - δ < t → t ≤ t0 →
        S.sup' hS (fun p => p.1 + t * p.2) = M0 + (t - t0) * F.inf' hF Prod.snd) := by
  classical
  intro M0 F hF
  let R := S.filter (fun p => p.1 + t0 * p.2 < M0)
  have hgap : ∃ δ > 0, ∀ p ∈ R, ∀ q ∈ F, ∀ t, |t - t0| < δ →
      p.1 + t * p.2 ≤ q.1 + t * q.2 := by
    by_cases hR : R.Nonempty
    · let gap := R.inf' hR (fun p => M0 - (p.1 + t0 * p.2))
      have hgap_pos : 0 < gap := by
        rw [Finset.lt_inf'_iff]
        intro p hp
        exact sub_pos.mpr (Finset.mem_filter.mp hp).2
      let B := S.sup' hS (fun p => |p.2|) + 1
      have hB_pos : 0 < B := by
        have h0 : 0 ≤ S.sup' hS (fun p => |p.2|) :=
          le_trans (abs_nonneg _) (Finset.le_sup' (fun p : ℝ × ℝ => |p.2|) hS.choose_spec)
        linarith
      refine ⟨gap / (2 * B), div_pos hgap_pos (by linarith), ?_⟩
      intro p hp q hq t ht
      have hpg : gap ≤ M0 - (p.1 + t0 * p.2) := Finset.inf'_le _ hp
      have hqM : q.1 + t0 * q.2 = M0 := (Finset.mem_filter.mp hq).2
      have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
      have hqS : q ∈ S := (Finset.mem_filter.mp hq).1
      have hpB : |p.2| ≤ B := by
        linarith [Finset.le_sup' (fun p : ℝ × ℝ => |p.2|) hpS]
      have hqB : |q.2| ≤ B := by
        linarith [Finset.le_sup' (fun p : ℝ × ℝ => |p.2|) hqS]
      have hdiff : |(t - t0) * (p.2 - q.2)| < gap := by
        rw [abs_mul]
        have h1 : |p.2 - q.2| ≤ 2 * B := by
          have := abs_sub p.2 q.2
          linarith
        calc |t - t0| * |p.2 - q.2| ≤ |t - t0| * (2 * B) :=
              mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          _ < (gap / (2 * B)) * (2 * B) :=
              mul_lt_mul_of_pos_right ht (by linarith)
          _ = gap := by field_simp [show (2 : ℝ) * B ≠ 0 by linarith]
      have h2 := (abs_lt.mp hdiff).2
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hR
      exact ⟨1, zero_lt_one, fun p hp => by simp [hR] at hp⟩
  obtain ⟨δ, hδ, hdom⟩ := hgap
  refine ⟨δ, hδ, ?_, ?_⟩
  · intro t ht0 ht1
    obtain ⟨qmax, hqmaxF, hqmax_eq⟩ := Finset.exists_mem_eq_sup' hF Prod.snd
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro p hpS
      by_cases hpF : p ∈ F
      · have hpM : p.1 + t0 * p.2 = M0 := (Finset.mem_filter.mp hpF).2
        have hle : p.2 ≤ F.sup' hF Prod.snd := Finset.le_sup' Prod.snd hpF
        have hdt : 0 ≤ t - t0 := sub_nonneg.mpr ht0
        nlinarith
      · have hpR : p ∈ R := by
          refine Finset.mem_filter.mpr ⟨hpS, lt_of_le_of_ne (Finset.le_sup' (fun q : ℝ × ℝ => q.1 + t0 * q.2) hpS) ?_⟩
          intro heq
          exact hpF (Finset.mem_filter.mpr ⟨hpS, heq⟩)
        have hd := hdom p hpR qmax hqmaxF t (abs_lt.mpr ⟨by linarith, by linarith⟩)
        have hqM : qmax.1 + t0 * qmax.2 = M0 := (Finset.mem_filter.mp hqmaxF).2
        rw [hqmax_eq]
        linarith
    · have hqS : qmax ∈ S := (Finset.mem_filter.mp hqmaxF).1
      have hqM : qmax.1 + t0 * qmax.2 = M0 := (Finset.mem_filter.mp hqmaxF).2
      have hle := Finset.le_sup' (fun p : ℝ × ℝ => p.1 + t * p.2) hqS
      rw [hqmax_eq]
      linarith
  · intro t ht1 ht0
    obtain ⟨qmin, hqminF, hqmin_eq⟩ := Finset.exists_mem_eq_inf' hF Prod.snd
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro p hpS
      by_cases hpF : p ∈ F
      · have hpM : p.1 + t0 * p.2 = M0 := (Finset.mem_filter.mp hpF).2
        have hge : F.inf' hF Prod.snd ≤ p.2 := Finset.inf'_le Prod.snd hpF
        have hdt : t - t0 ≤ 0 := sub_nonpos.mpr ht0
        nlinarith
      · have hpR : p ∈ R := by
          refine Finset.mem_filter.mpr ⟨hpS, lt_of_le_of_ne (Finset.le_sup' (fun q : ℝ × ℝ => q.1 + t0 * q.2) hpS) ?_⟩
          intro heq
          exact hpF (Finset.mem_filter.mpr ⟨hpS, heq⟩)
        have hd := hdom p hpR qmin hqminF t (abs_lt.mpr ⟨by linarith, by linarith⟩)
        have hqM : qmin.1 + t0 * qmin.2 = M0 := (Finset.mem_filter.mp hqminF).2
        rw [hqmin_eq]
        linarith
    · have hqS : qmin ∈ S := (Finset.mem_filter.mp hqminF).1
      have hqM : qmin.1 + t0 * qmin.2 = M0 := (Finset.mem_filter.mp hqminF).2
      have hle := Finset.le_sup' (fun p : ℝ × ℝ => p.1 + t * p.2) hqS
      rw [hqmin_eq]
      linarith

private lemma inf_local_affine (S : Finset (ℝ × ℝ)) (hS : S.Nonempty) (t0 : ℝ) :
    let m0 := S.inf' hS (fun p => p.1 + t0 * p.2)
    let F := S.filter (fun p => p.1 + t0 * p.2 = m0)
    ∀ hF : F.Nonempty, ∃ δ > 0,
      (∀ t, t0 ≤ t → t < t0 + δ →
        S.inf' hS (fun p => p.1 + t * p.2) = m0 + (t - t0) * F.inf' hF Prod.snd) ∧
      (∀ t, t0 - δ < t → t ≤ t0 →
        S.inf' hS (fun p => p.1 + t * p.2) = m0 + (t - t0) * F.sup' hF Prod.snd) := by
  classical
  intro m0 F hF
  let R := S.filter (fun p => m0 < p.1 + t0 * p.2)
  have hgap : ∃ δ > 0, ∀ p ∈ R, ∀ q ∈ F, ∀ t, |t - t0| < δ →
      q.1 + t * q.2 ≤ p.1 + t * p.2 := by
    by_cases hR : R.Nonempty
    · let gap := R.inf' hR (fun p => (p.1 + t0 * p.2) - m0)
      have hgap_pos : 0 < gap := by
        rw [Finset.lt_inf'_iff]
        intro p hp
        exact sub_pos.mpr (Finset.mem_filter.mp hp).2
      let B := S.sup' hS (fun p => |p.2|) + 1
      have hB_pos : 0 < B := by
        have h0 : 0 ≤ S.sup' hS (fun p => |p.2|) :=
          le_trans (abs_nonneg _) (Finset.le_sup' (fun p : ℝ × ℝ => |p.2|) hS.choose_spec)
        linarith
      refine ⟨gap / (2 * B), div_pos hgap_pos (by linarith), ?_⟩
      intro p hp q hq t ht
      have hpg : gap ≤ (p.1 + t0 * p.2) - m0 := Finset.inf'_le _ hp
      have hqm : q.1 + t0 * q.2 = m0 := (Finset.mem_filter.mp hq).2
      have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
      have hqS : q ∈ S := (Finset.mem_filter.mp hq).1
      have hpB : |p.2| ≤ B := by
        linarith [Finset.le_sup' (fun p : ℝ × ℝ => |p.2|) hpS]
      have hqB : |q.2| ≤ B := by
        linarith [Finset.le_sup' (fun p : ℝ × ℝ => |p.2|) hqS]
      have hdiff : |(t - t0) * (q.2 - p.2)| < gap := by
        rw [abs_mul]
        have h1 : |q.2 - p.2| ≤ 2 * B := by
          have := abs_sub q.2 p.2
          linarith
        calc |t - t0| * |q.2 - p.2| ≤ |t - t0| * (2 * B) :=
              mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          _ < (gap / (2 * B)) * (2 * B) :=
              mul_lt_mul_of_pos_right ht (by linarith)
          _ = gap := by field_simp [show (2 : ℝ) * B ≠ 0 by linarith]
      have h2 := (abs_lt.mp hdiff).2
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hR
      exact ⟨1, zero_lt_one, fun p hp => by simp [hR] at hp⟩
  obtain ⟨δ, hδ, hdom⟩ := hgap
  refine ⟨δ, hδ, ?_, ?_⟩
  · intro t ht0 ht1
    obtain ⟨qmin, hqminF, hqmin_eq⟩ := Finset.exists_mem_eq_inf' hF Prod.snd
    apply le_antisymm
    · have hqS : qmin ∈ S := (Finset.mem_filter.mp hqminF).1
      have hqm : qmin.1 + t0 * qmin.2 = m0 := (Finset.mem_filter.mp hqminF).2
      have hle := Finset.inf'_le (fun p : ℝ × ℝ => p.1 + t * p.2) hqS
      rw [hqmin_eq]
      linarith
    · rw [Finset.le_inf'_iff]
      intro p hpS
      by_cases hpF : p ∈ F
      · have hpm : p.1 + t0 * p.2 = m0 := (Finset.mem_filter.mp hpF).2
        have hge : F.inf' hF Prod.snd ≤ p.2 := Finset.inf'_le Prod.snd hpF
        have hdt : 0 ≤ t - t0 := sub_nonneg.mpr ht0
        nlinarith
      · have hpR : p ∈ R := by
          refine Finset.mem_filter.mpr ⟨hpS, lt_of_le_of_ne (Finset.inf'_le (fun q : ℝ × ℝ => q.1 + t0 * q.2) hpS) ?_⟩
          intro heq
          exact hpF (Finset.mem_filter.mpr ⟨hpS, heq.symm⟩)
        have hd := hdom p hpR qmin hqminF t (abs_lt.mpr ⟨by linarith, by linarith⟩)
        have hqm : qmin.1 + t0 * qmin.2 = m0 := (Finset.mem_filter.mp hqminF).2
        rw [hqmin_eq]
        linarith
  · intro t ht1 ht0
    obtain ⟨qmax, hqmaxF, hqmax_eq⟩ := Finset.exists_mem_eq_sup' hF Prod.snd
    apply le_antisymm
    · have hqS : qmax ∈ S := (Finset.mem_filter.mp hqmaxF).1
      have hqm : qmax.1 + t0 * qmax.2 = m0 := (Finset.mem_filter.mp hqmaxF).2
      have hle := Finset.inf'_le (fun p : ℝ × ℝ => p.1 + t * p.2) hqS
      rw [hqmax_eq]
      linarith
    · rw [Finset.le_inf'_iff]
      intro p hpS
      by_cases hpF : p ∈ F
      · have hpm : p.1 + t0 * p.2 = m0 := (Finset.mem_filter.mp hpF).2
        have hle : p.2 ≤ F.sup' hF Prod.snd := Finset.le_sup' Prod.snd hpF
        have hdt : t - t0 ≤ 0 := sub_nonpos.mpr ht0
        nlinarith
      · have hpR : p ∈ R := by
          refine Finset.mem_filter.mpr ⟨hpS, lt_of_le_of_ne (Finset.inf'_le (fun q : ℝ × ℝ => q.1 + t0 * q.2) hpS) ?_⟩
          intro heq
          exact hpF (Finset.mem_filter.mpr ⟨hpS, heq.symm⟩)
        have hd := hdom p hpR qmax hqmaxF t (abs_lt.mpr ⟨by linarith, by linarith⟩)
        have hqm : qmax.1 + t0 * qmax.2 = m0 := (Finset.mem_filter.mp hqmaxF).2
        rw [hqmax_eq]
        linarith

private lemma global_affine_of_locally_affine {g : ℝ → ℝ}
    (hloc : ∀ t0 : ℝ, ∃ s : ℝ, ∀ᶠ t in 𝓝 t0, g t = g t0 + s * (t - t0)) :
    ∃ a b : ℝ, ∀ t : ℝ, g t = a + b * t := by
  have hderiv : ∀ t0 : ℝ, ∃ s : ℝ, HasDerivAt g s t0 ∧ ∀ᶠ t in 𝓝 t0, deriv g t = s := by
    intro t0
    obtain ⟨s, hev⟩ := hloc t0
    obtain ⟨U, hU_sub, hU_open, ht0U⟩ := eventually_nhds_iff.mp hev
    have hhas : ∀ t ∈ U, HasDerivAt g s t := by
      intro t ht
      have hev_t : g =ᶠ[𝓝 t] fun x => g t0 + s * (x - t0) :=
        Filter.eventually_of_mem (hU_open.mem_nhds ht) (fun x hx => hU_sub x hx)
      have hlin : HasDerivAt (fun x => g t0 + s * (x - t0)) s t := by
        simpa using ((hasDerivAt_id t).sub_const t0).const_mul s |>.const_add (g t0)
      exact hlin.congr_of_eventuallyEq hev_t
    refine ⟨s, hhas t0 ht0U, ?_⟩
    exact Filter.eventually_of_mem (hU_open.mem_nhds ht0U) (fun t ht => (hhas t ht).deriv)
  have hlc : IsLocallyConstant (deriv g) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t0
    obtain ⟨s, hhas, hev⟩ := hderiv t0
    rw [hhas.deriv]
    exact hev
  have hconst : ∀ t : ℝ, deriv g t = deriv g 0 := fun t =>
    hlc.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ t) (Set.mem_univ 0)
  have hdiff : ∀ t : ℝ, DifferentiableAt ℝ g t := fun t => (hderiv t).choose_spec.1.differentiableAt
  let b := deriv g 0
  let f := fun t : ℝ => g t - b * t
  have hf_deriv : ∀ t : ℝ, HasDerivAt f 0 t := by
    intro t
    have h1 : HasDerivAt g b t := by
      change HasDerivAt g (deriv g 0) t
      rw [← hconst t]
      exact (hdiff t).hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => b * x) b t := by
      simpa using (hasDerivAt_id t).const_mul b
    have h3 : HasDerivAt (fun x : ℝ => g x - b * x) (b - b) t := h1.sub h2
    rw [sub_self] at h3
    exact h3
  have hf_const : ∀ t : ℝ, f t = f 0 := fun t =>
    is_const_of_deriv_eq_zero (fun x => (hf_deriv x).differentiableAt)
      (fun x => (hf_deriv x).deriv) t 0
  refine ⟨g 0, b, fun t => ?_⟩
  have h := hf_const t
  dsimp [f] at h
  linarith

end OMA_mo_381781_Proof

open OMA_mo_381781_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_381781.main) := by
  rintro ⟨P, hP_conv, hP_int, hP_not_zono, n, Q, hQ_zono, hU, hdisj⟩
  apply hP_not_zono
  -- Extract finite vertex sets for each Q i
  choose SQ hQ_eq hQ_int using fun i => (hQ_zono i).1
  have hQ_sym : ∀ i, IsCentrallySymmetric (Q i) := fun i => (hQ_zono i).2
  have hSQ_ne : ∀ i, (SQ i).Nonempty := fun i => finset_nonempty_of_interior (hQ_eq i) (hQ_int i)
  -- Build finite vertex set S for P
  let S : Finset (ℝ × ℝ) := Finset.univ.biUnion SQ
  have hP_eq : P = convexHull ℝ (S : Set (ℝ × ℝ)) := by
    apply Set.Subset.antisymm
    · rw [← hU]
      refine Set.iUnion_subset (fun i => ?_)
      rw [hQ_eq i]
      refine convexHull_mono ?_
      intro x hx
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
    · refine convexHull_min ?_ hP_conv
      intro x hx
      obtain ⟨i, -, hxi⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hx)
      rw [← hU]
      exact Set.mem_iUnion.mpr ⟨i, hQ_eq i ▸ subset_convexHull ℝ _ hxi⟩
  have hS_ne : S.Nonempty := finset_nonempty_of_interior hP_eq hP_int
  -- Step 1: P is a convex polygon
  refine ⟨⟨S, hP_eq, hP_int⟩, ?_⟩
  -- Step 2: For every t : ℝ, opposite face lengths along (1, t) are equal
  have hface_eq : ∀ t : ℝ,
      let M := S.sup' hS_ne (fun p => p.1 + t * p.2)
      let m := S.inf' hS_ne (fun p => p.1 + t * p.2)
      let Fp := S.filter (fun p => p.1 + t * p.2 = M)
      let Fn := S.filter (fun p => p.1 + t * p.2 = m)
      ∃ (hFp : Fp.Nonempty) (hFn : Fn.Nonempty),
        Fp.sup' hFp Prod.snd - Fp.inf' hFp Prod.snd =
        Fn.sup' hFn Prod.snd - Fn.inf' hFn Prod.snd := by
    intro t
    let e := shearEquiv t
    let P' := (e : ℝ × ℝ → ℝ × ℝ) '' P
    let S' := S.image e
    let Q' : Fin n → Set (ℝ × ℝ) := fun i => (e : ℝ × ℝ → ℝ × ℝ) '' (Q i)
    let SQ' : Fin n → Finset (ℝ × ℝ) := fun i => (SQ i).image e
    have hP'_eq : P' = convexHull ℝ (S' : Set (ℝ × ℝ)) := by
      dsimp [P', S']; rw [hP_eq]; exact shear_convexHull t S
    have hQ'_eq : ∀ i, Q' i = convexHull ℝ (SQ' i : Set (ℝ × ℝ)) := fun i => by
      dsimp [Q', SQ']; rw [hQ_eq i]; exact shear_convexHull t (SQ i)
    have hP'_int : (interior P').Nonempty := by
      rw [show P' = e.toHomeomorph '' P from rfl, ← e.toHomeomorph.image_interior]
      exact hP_int.image _
    have hQ'_int : ∀ i, (interior (Q' i)).Nonempty := fun i => by
      rw [show Q' i = e.toHomeomorph '' (Q i) from rfl, ← e.toHomeomorph.image_interior]
      exact (hQ_int i).image _
    have hQ'_sym : ∀ i, IsCentrallySymmetric (Q' i) := fun i => shear_symm t (hQ_sym i)
    have hU' : (⋃ i, Q' i) = P' := by
      dsimp [P', Q']; rw [← Set.image_iUnion, hU]
    have hdisj' : Pairwise fun i j => Disjoint (interior (Q' i)) (interior (Q' j)) := by
      intro i j hij
      rw [show Q' i = e.toHomeomorph '' (Q i) from rfl,
          show Q' j = e.toHomeomorph '' (Q j) from rfl,
          ← e.toHomeomorph.image_interior, ← e.toHomeomorph.image_interior]
      exact Set.disjoint_image_of_injective e.injective (hdisj hij)
    have hveq := vertical_slice_symm (hS_ne.image e) hP'_eq hP'_int
      (fun i => (hSQ_ne i).image e) hQ'_eq hQ'_int hQ'_sym hU' hdisj'
    obtain ⟨hFp, hMax⟩ := vLen_shear_xMax hS_ne hP_eq t
    obtain ⟨hFn, hMin⟩ := vLen_shear_xMin hS_ne hP_eq t
    exact ⟨hFp, hFn, by linarith⟩
  -- Step 3: g(t) = max (p.1 + t p.2) + min (p.1 + t p.2) is globally affine
  let g : ℝ → ℝ := fun t =>
    S.sup' hS_ne (fun p => p.1 + t * p.2) + S.inf' hS_ne (fun p => p.1 + t * p.2)
  have hg_loc : ∀ t0 : ℝ, ∃ s : ℝ, ∀ᶠ t in 𝓝 t0, g t = g t0 + s * (t - t0) := by
    intro t0
    obtain ⟨hFp, hFn, hfeq⟩ := hface_eq t0
    obtain ⟨δ1, hδ1, hR1, hL1⟩ := sup_local_affine S hS_ne t0 hFp
    obtain ⟨δ2, hδ2, hR2, hL2⟩ := inf_local_affine S hS_ne t0 hFn
    let Fp0 := S.filter (fun p => p.1 + t0 * p.2 = S.sup' hS_ne (fun p => p.1 + t0 * p.2))
    let Fn0 := S.filter (fun p => p.1 + t0 * p.2 = S.inf' hS_ne (fun p => p.1 + t0 * p.2))
    let s := Fp0.sup' hFp Prod.snd + Fn0.inf' hFn Prod.snd
    have hs_alt : s = Fp0.inf' hFp Prod.snd + Fn0.sup' hFn Prod.snd := by
      dsimp [s, Fp0, Fn0]; linarith
    refine ⟨s, ?_⟩
    filter_upwards [Ioo_mem_nhds (sub_lt_self t0 (lt_min hδ1 hδ2))
      (lt_add_of_pos_right t0 (lt_min hδ1 hδ2))] with t ht
    have hδ1L : t0 - δ1 < t := by linarith [min_le_left δ1 δ2, ht.1]
    have hδ2L : t0 - δ2 < t := by linarith [min_le_right δ1 δ2, ht.1]
    have hδ1R : t < t0 + δ1 := by linarith [min_le_left δ1 δ2, ht.2]
    have hδ2R : t < t0 + δ2 := by linarith [min_le_right δ1 δ2, ht.2]
    by_cases hge : t0 ≤ t
    · dsimp [g, s, Fp0, Fn0]
      rw [hR1 t hge hδ1R, hR2 t hge hδ2R]
      ring
    · have hle : t ≤ t0 := le_of_not_ge hge
      dsimp [g]
      rw [hL1 t hδ1L hle, hL2 t hδ2L hle, hs_alt]
      dsimp [Fp0, Fn0]
      ring
  obtain ⟨a, b, hg_aff⟩ := global_affine_of_locally_affine hg_loc
  -- Step 4: Support function identity for all w : ℝ × ℝ
  let h : (ℝ × ℝ) → ℝ := fun w => S.sup' hS_ne (fun p => p.1 * w.1 + p.2 * w.2)
  have hh_pos : ∀ (w : ℝ × ℝ), 0 < w.1 → h w - h (-w) = a * w.1 + b * w.2 := by
    intro w hw
    let t := w.2 / w.1
    have h1 : h w = w.1 * S.sup' hS_ne (fun p => p.1 + t * p.2) := by
      dsimp [h]
      apply le_antisymm
      · rw [Finset.sup'_le_iff]
        intro p hp
        have hle := Finset.le_sup' (fun q : ℝ × ℝ => q.1 + t * q.2) hp
        have heq : p.1 * w.1 + p.2 * w.2 = w.1 * (p.1 + t * p.2) := by
          dsimp [t]; field_simp [hw.ne']
        rw [heq]
        exact mul_le_mul_of_nonneg_left hle hw.le
      · obtain ⟨p, hpS, hp⟩ := Finset.exists_mem_eq_sup' hS_ne (fun q : ℝ × ℝ => q.1 + t * q.2)
        rw [hp]
        have heq : w.1 * (p.1 + t * p.2) = p.1 * w.1 + p.2 * w.2 := by
          dsimp [t]; field_simp [hw.ne']
        rw [heq]
        exact Finset.le_sup' (fun q : ℝ × ℝ => q.1 * w.1 + q.2 * w.2) hpS
    have h2 : h (-w) = - (w.1 * S.inf' hS_ne (fun p => p.1 + t * p.2)) := by
      dsimp [h]
      apply le_antisymm
      · rw [Finset.sup'_le_iff]
        intro p hp
        have hge := Finset.inf'_le (fun q : ℝ × ℝ => q.1 + t * q.2) hp
        have heq : p.1 * (-w.1) + p.2 * (-w.2) = -(w.1 * (p.1 + t * p.2)) := by
          dsimp [t]; field_simp [hw.ne']; ring
        change p.1 * (-w.1) + p.2 * (-w.2) ≤ _
        rw [heq]
        nlinarith
      · obtain ⟨p, hpS, hp⟩ := Finset.exists_mem_eq_inf' hS_ne (fun q : ℝ × ℝ => q.1 + t * q.2)
        rw [hp]
        have heq : -(w.1 * (p.1 + t * p.2)) = p.1 * (-w.1) + p.2 * (-w.2) := by
          dsimp [t]; field_simp [hw.ne']; ring
        rw [heq]
        exact Finset.le_sup' (fun q : ℝ × ℝ => q.1 * (-w.1) + q.2 * (-w.2)) hpS
    have hgt := hg_aff t
    dsimp [g] at hgt
    rw [h1, h2]
    have h3 : w.1 * (a + b * t) = a * w.1 + b * w.2 := by
      dsimp [t]; field_simp [hw.ne']
    linarith [show w.1 * (S.sup' hS_ne (fun p => p.1 + t * p.2) +
        S.inf' hS_ne (fun p => p.1 + t * p.2)) = a * w.1 + b * w.2 by rw [hgt, h3]]
  have hh_cont : Continuous h := by
    have hcont_aux : ∀ (s : Finset (ℝ × ℝ)) (hs : s.Nonempty),
        Continuous (fun w : ℝ × ℝ => s.sup' hs (fun q => q.1 * w.1 + q.2 * w.2)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
      | @insert p s hps ih =>
        intro hs
        by_cases hs' : s.Nonempty
        · have heq : (fun w : ℝ × ℝ => (insert p s).sup' hs (fun q => q.1 * w.1 + q.2 * w.2)) =
            fun w => max (p.1 * w.1 + p.2 * w.2) (s.sup' hs' (fun q => q.1 * w.1 + q.2 * w.2)) := by
            ext w; exact Finset.sup'_insert hs' (fun q : ℝ × ℝ => q.1 * w.1 + q.2 * w.2)
          rw [heq]
          exact (by fun_prop : Continuous fun w : ℝ × ℝ => p.1 * w.1 + p.2 * w.2).max (ih hs')
        · rw [Finset.not_nonempty_iff_eq_empty] at hs'
          subst hs'
          have heq : (fun w : ℝ × ℝ => (insert p ∅ : Finset (ℝ × ℝ)).sup' hs
              (fun q => q.1 * w.1 + q.2 * w.2)) = fun w => p.1 * w.1 + p.2 * w.2 := by
            ext w; exact Finset.sup'_singleton _
          rw [heq]
          fun_prop
    exact hcont_aux S hS_ne
  have hh_all : ∀ w : ℝ × ℝ, h w - h (-w) = a * w.1 + b * w.2 := by
    intro w
    rcases lt_trichotomy w.1 0 with hneg | hzero | hpos
    · have h1 := hh_pos (-w) (by simp [hneg])
      simp only [neg_neg, Prod.fst_neg, Prod.snd_neg] at h1
      linarith
    · let φ : ℝ → ℝ := fun ε => h (ε, w.2) - h (-ε, -w.2) - (a * ε + b * w.2)
      have hφ_cont : Continuous φ := by
        have hc1 : Continuous (fun ε : ℝ => h (ε, w.2)) :=
          hh_cont.comp (continuous_id.prodMk continuous_const)
        have hc2 : Continuous (fun ε : ℝ => h (-ε, -w.2)) :=
          hh_cont.comp (continuous_neg.prodMk continuous_const)
        exact (hc1.sub hc2).sub ((continuous_const.mul continuous_id).add continuous_const)
      have hφ_zero : Tendsto φ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hev : φ =ᶠ[𝓝[>] (0 : ℝ)] fun _ => (0 : ℝ) := by
          filter_upwards [self_mem_nhdsWithin] with ε hε
          have hε' := hh_pos (ε, w.2) hε
          simp only [Prod.neg_mk] at hε'
          dsimp [φ]
          linarith
        exact tendsto_const_nhds.congr' hev.symm
      have hφ0 : φ 0 = 0 :=
        tendsto_nhds_unique (hφ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hφ_zero
      dsimp [φ] at hφ0
      have hw_eq : w = (0, w.2) := Prod.ext hzero rfl
      rw [hw_eq]
      simp only [Prod.neg_mk, neg_zero] at hφ0 ⊢
      linarith
    · exact hh_pos w hpos
  -- Step 5: Hahn-Banach concludes P is centrally symmetric about c = (a/2, b/2)
  refine ⟨(a / 2, b / 2), fun x hx => ?_⟩
  by_contra hnot
  have hP_closed : IsClosed P := (isCompact_of_eq_convexHull hP_eq).isClosed
  obtain ⟨f, u, hfP, hfu⟩ := geometric_hahn_banach_closed_point hP_conv hP_closed hnot
  let w : ℝ × ℝ := (f (1, 0), f (0, 1))
  have hf_eq : ∀ z : ℝ × ℝ, f z = z.1 * w.1 + z.2 * w.2 := by
    intro z
    have hz : z = z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul]
    simp [w, smul_eq_mul]
  have hhw_lt : h w < u := by
    dsimp [h]
    rw [Finset.sup'_lt_iff]
    intro p hpS
    rw [← hf_eq p]
    exact hfP p (hP_eq ▸ subset_convexHull ℝ _ hpS)
  have hnegx_le : x.1 * (-w.1) + x.2 * (-w.2) ≤ h (-w) := by
    have hsub : (S : Set (ℝ × ℝ)) ⊆ {z : ℝ × ℝ | z.1 * (-w.1) + z.2 * (-w.2) ≤ h (-w)} := by
      intro z hz
      exact Finset.le_sup' (fun q : ℝ × ℝ => q.1 * (-w.1) + q.2 * (-w.2)) hz
    have hcv : Convex ℝ {z : ℝ × ℝ | z.1 * (-w.1) + z.2 * (-w.2) ≤ h (-w)} := by
      intro z₁ hz₁ z₂ hz₂ t₁ t₂ ht₁ ht₂ ht
      change z₁.1 * (-w.1) + z₁.2 * (-w.2) ≤ h (-w) at hz₁
      change z₂.1 * (-w.1) + z₂.2 * (-w.2) ≤ h (-w) at hz₂
      show (t₁ * z₁.1 + t₂ * z₂.1) * (-w.1) + (t₁ * z₁.2 + t₂ * z₂.2) * (-w.2) ≤ h (-w)
      calc (t₁ * z₁.1 + t₂ * z₂.1) * (-w.1) + (t₁ * z₁.2 + t₂ * z₂.2) * (-w.2)
          = t₁ * (z₁.1 * (-w.1) + z₁.2 * (-w.2)) + t₂ * (z₂.1 * (-w.1) + z₂.2 * (-w.2)) := by ring
        _ ≤ t₁ * h (-w) + t₂ * h (-w) :=
          add_le_add (mul_le_mul_of_nonneg_left hz₁ ht₁) (mul_le_mul_of_nonneg_left hz₂ ht₂)
        _ = h (-w) := by rw [← add_mul, ht, one_mul]
    exact convexHull_min hsub hcv (hP_eq ▸ hx)
  have hfy : f ((2 : ℝ) • (a / 2, b / 2) - x) =
      (a * w.1 + b * w.2) + (x.1 * (-w.1) + x.2 * (-w.2)) := by
    rw [hf_eq]
    simp [smul_eq_mul]
    ring
  have hid := hh_all w
  linarith
