import OMAStatements.S_mo_116828
import Mathlib

namespace OMA_mo_116828

private inductive Tripod : Type
  | origin : Tripod
  | ray (i : Fin 3) (r : ℝ) (hr : 0 < r) : Tripod

private def tripodDist : Tripod → Tripod → ℝ
  | .origin, .origin => 0
  | .origin, .ray _ r _ => r
  | .ray _ r _, .origin => r
  | .ray i r _, .ray j s _ => if i = j then |r - s| else r + s

private lemma tripodDist_self (x : Tripod) : tripodDist x x = 0 := by
  cases x with
  | origin => rfl
  | ray i r hr => simp [tripodDist]

private lemma tripodDist_comm (x y : Tripod) : tripodDist x y = tripodDist y x := by
  cases x with
  | origin =>
    cases y <;> rfl
  | ray i r hr =>
    cases y with
    | origin => rfl
    | ray j s hs =>
      simp only [tripodDist]
      by_cases h : i = j
      · subst h
        simp [abs_sub_comm]
      · have h' : j ≠ i := Ne.symm h
        simp [h, h', add_comm]

private lemma tripodDist_eq_zero {x y : Tripod} (h : tripodDist x y = 0) : x = y := by
  cases x with
  | origin =>
    cases y with
    | origin => rfl
    | ray j s hs =>
      simp [tripodDist] at h
      linarith
  | ray i r hr =>
    cases y with
    | origin =>
      simp [tripodDist] at h
      linarith
    | ray j s hs =>
      simp only [tripodDist] at h
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, abs_eq_zero, sub_eq_zero] at h
        subst h
        rfl
      · simp only [hij, ↓reduceIte] at h
        linarith

private lemma tripodDist_triangle (x y z : Tripod) :
    tripodDist x z ≤ tripodDist x y + tripodDist y z := by
  cases x with
  | origin =>
    cases y with
    | origin =>
      cases z <;> simp [tripodDist]
    | ray j s hs =>
      cases z with
      | origin =>
        simp [tripodDist]
        linarith
      | ray k t ht =>
        simp only [tripodDist]
        split_ifs
        · linarith [neg_le_abs (s - t)]
        · linarith
  | ray i r hr =>
    cases y with
    | origin =>
      cases z with
      | origin => simp [tripodDist]
      | ray k t ht =>
        simp only [tripodDist]
        split_ifs
        · rw [abs_le]
          constructor <;> linarith
        · linarith
    | ray j s hs =>
      cases z with
      | origin =>
        simp only [tripodDist]
        split_ifs
        · linarith [le_abs_self (r - s)]
        · linarith
      | ray k t ht =>
        simp only [tripodDist]
        by_cases hij : i = j <;> by_cases hjk : j = k <;> by_cases hik : i = k
        · subst hij
          subst hjk
          simp only [↓reduceIte]
          exact abs_sub_le r s t
        · exact False.elim (hik (hij.trans hjk))
        · exact False.elim (hjk (hij.symm.trans hik))
        · subst hij
          simp only [hjk, ↓reduceIte]
          linarith [le_abs_self (r - s)]
        · exact False.elim (hij (hik.trans hjk.symm))
        · subst hjk
          simp only [hij, ↓reduceIte]
          linarith [neg_le_abs (s - t)]
        · subst hik
          simp only [hij, hjk, ↓reduceIte]
          rw [abs_le]
          constructor <;> linarith
        · simp only [hij, hjk, hik, ↓reduceIte]
          linarith

private instance instMetricSpaceTripod : MetricSpace Tripod where
  dist := tripodDist
  dist_self := tripodDist_self
  dist_comm := tripodDist_comm
  dist_triangle := tripodDist_triangle
  eq_of_dist_eq_zero := tripodDist_eq_zero

private noncomputable def mkRay (i : Fin 3) (r : ℝ) : Tripod :=
  if h : 0 < r then .ray i r h else .origin

private lemma mkRay_zero (i : Fin 3) : mkRay i 0 = .origin := by
  simp [mkRay]

private lemma mkRay_of_pos (i : Fin 3) {r : ℝ} (hr : 0 < r) : mkRay i r = .ray i r hr := by
  simp [mkRay, hr]

private lemma dist_mkRay_same (i : Fin 3) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (mkRay i r) (mkRay i s) = |r - s| := by
  change tripodDist (mkRay i r) (mkRay i s) = |r - s|
  unfold mkRay
  split_ifs with hr' hs' hs'
  · simp [tripodDist]
  · have hs0 : s = 0 := le_antisymm (not_lt.mp hs') hs
    subst hs0
    simp [tripodDist, abs_of_pos hr']
  · have hr0 : r = 0 := le_antisymm (not_lt.mp hr') hr
    subst hr0
    simp [tripodDist, abs_of_pos hs']
  · have hr0 : r = 0 := le_antisymm (not_lt.mp hr') hr
    have hs0 : s = 0 := le_antisymm (not_lt.mp hs') hs
    subst hr0
    subst hs0
    simp [tripodDist]

private lemma dist_mkRay_diff {i j : Fin 3} (hij : i ≠ j) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (mkRay i r) (mkRay j s) = r + s := by
  change tripodDist (mkRay i r) (mkRay j s) = r + s
  unfold mkRay
  split_ifs with hr' hs' hs'
  · simp [tripodDist, hij]
  · have hs0 : s = 0 := le_antisymm (not_lt.mp hs') hs
    subst hs0
    simp [tripodDist]
  · have hr0 : r = 0 := le_antisymm (not_lt.mp hr') hr
    subst hr0
    simp [tripodDist]
  · have hr0 : r = 0 := le_antisymm (not_lt.mp hr') hr
    have hs0 : s = 0 := le_antisymm (not_lt.mp hs') hs
    subst hr0
    subst hs0
    simp [tripodDist]

private lemma exists_mkRay (x : Tripod) : ∃ i : Fin 3, ∃ r : ℝ, 0 ≤ r ∧ x = mkRay i r := by
  cases x with
  | origin => exact ⟨0, 0, le_refl 0, (mkRay_zero 0).symm⟩
  | ray i r hr => exact ⟨i, r, hr.le, (mkRay_of_pos i hr).symm⟩

private lemma tripod_complete : CompleteSpace Tripod := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  let rad : Tripod → ℝ := fun x => dist Tripod.origin x
  have hrad_cauchy : CauchySeq (fun n => rad (u n)) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have h1 : rad (u m) - rad (u n) ≤ dist (u m) (u n) := by
      have htri := dist_triangle Tripod.origin (u n) (u m)
      rw [dist_comm (u n) (u m)] at htri
      linarith
    have h2 : rad (u n) - rad (u m) ≤ dist (u m) (u n) := by
      have htri := dist_triangle Tripod.origin (u m) (u n)
      linarith
    have habs : |rad (u m) - rad (u n)| ≤ dist (u m) (u n) := abs_le.mpr ⟨by linarith, h1⟩
    exact lt_of_le_of_lt habs (hN m hm n hn)
  obtain ⟨R, hR_lim⟩ := cauchySeq_tendsto_of_complete hrad_cauchy
  have hR_nonneg : 0 ≤ R := ge_of_tendsto' hR_lim fun n => dist_nonneg
  by_cases hR0 : R = 0
  · refine ⟨Tripod.origin, ?_⟩
    rw [tendsto_iff_dist_tendsto_zero]
    have hlim' : Filter.Tendsto (fun n => dist (u n) Tripod.origin) Filter.atTop (nhds 0) := by
      simpa [rad, dist_comm, hR0] using hR_lim
    exact hlim'
  · have hR_pos : 0 < R := lt_of_le_of_ne hR_nonneg (Ne.symm hR0)
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hR_lim) (R / 2) (by linarith)
    obtain ⟨N₂, hN₂⟩ := (Metric.cauchySeq_iff.mp hu) R hR_pos
    let N := max N₁ N₂
    have hrad_gt : ∀ n ≥ N, R / 2 < rad (u n) := by
      intro n hn
      have hlt := hN₁ n (le_trans (le_max_left N₁ N₂) hn)
      rw [Real.dist_eq, abs_lt] at hlt
      linarith
    have hrad_N : R / 2 < rad (u N) := hrad_gt N (le_refl N)
    cases hN_eq : u N with
    | origin =>
      have h0 : rad (u N) = 0 := by simp [rad, hN_eq]
      linarith
    | ray i₀ r₀ hr₀ =>
      have hr₀_gt : R / 2 < r₀ := by
        have hEq : rad (u N) = r₀ := by
          change tripodDist Tripod.origin (u N) = r₀
          rw [hN_eq]
          rfl
        linarith
      refine ⟨Tripod.ray i₀ R hR_pos, ?_⟩
      rw [tendsto_iff_dist_tendsto_zero]
      have hdist_ev : (fun n => dist (u n) (Tripod.ray i₀ R hR_pos)) =ᶠ[Filter.atTop]
          (fun n => dist (rad (u n)) R) := by
        rw [Filter.eventuallyEq_iff_exists_mem]
        refine ⟨Set.Ici N, Filter.Ici_mem_atTop N, fun n hn => ?_⟩
        have hrad_n : R / 2 < rad (u n) := hrad_gt n hn
        cases hn_eq : u n with
        | origin =>
          have h0 : rad (u n) = 0 := by simp [rad, hn_eq]
          linarith
        | ray j s hs =>
          have hs_gt : R / 2 < s := by
            have hEq : rad (u n) = s := by
              change tripodDist Tripod.origin (u n) = s
              rw [hn_eq]
              rfl
            linarith
          have hij : j = i₀ := by
            by_contra hne
            have hne' : i₀ ≠ j := Ne.symm hne
            have hlt : dist (u N) (u n) < R :=
              hN₂ N (le_max_right N₁ N₂) n (le_trans (le_max_right N₁ N₂) hn)
            have hval : dist (u N) (u n) = r₀ + s := by
              change tripodDist (u N) (u n) = r₀ + s
              rw [hN_eq, hn_eq]
              simp [tripodDist, hne']
            linarith
          subst hij
          have hrad_val : rad (Tripod.ray j s hs) = s := rfl
          dsimp only
          rw [hn_eq, Real.dist_eq, hrad_val]
          change tripodDist (Tripod.ray j s hs) (Tripod.ray j R hR_pos) = |s - R|
          simp [tripodDist]
      have hlim_zero : Filter.Tendsto (fun n => dist (rad (u n)) R) Filter.atTop (nhds 0) :=
        tendsto_iff_dist_tendsto_zero.mp hR_lim
      exact hlim_zero.congr' hdist_ev.symm

private lemma exists_geodesic_same (i : Fin 3) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ∃ γ : ℝ → Tripod,
      γ 0 = mkRay i r ∧
      γ 1 = mkRay i s ∧
      (∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
        dist (γ t₁) (γ t₂) = |t₁ - t₂| * dist (mkRay i r) (mkRay i s)) ∧
      (∀ z : Tripod, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        dist z (γ t) ^ 2 ≤
          (1 - t) * dist z (mkRay i r) ^ 2 + t * dist z (mkRay i s) ^ 2 -
            t * (1 - t) * dist (mkRay i r) (mkRay i s) ^ 2) := by
  let γ : ℝ → Tripod := fun t => mkRay i ((1 - t) * r + t * s)
  have hnonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (1 - t) * r + t * s := by
    intro t ht
    nlinarith [ht.1, ht.2]
  refine ⟨γ, ?_, ?_, ?_, ?_⟩
  · simp [γ]
  · simp [γ]
  · intro t₁ ht₁ t₂ ht₂
    rw [dist_mkRay_same i (hnonneg t₁ ht₁) (hnonneg t₂ ht₂), dist_mkRay_same i hr hs]
    have heq : ((1 - t₁) * r + t₁ * s) - ((1 - t₂) * r + t₂ * s) = (t₁ - t₂) * (s - r) := by ring
    rw [heq, abs_mul, abs_sub_comm s r]
  · intro z t ht
    obtain ⟨k, w, hw, rfl⟩ := exists_mkRay z
    by_cases hki : k = i
    · subst hki
      rw [dist_mkRay_same k hw (hnonneg t ht), dist_mkRay_same k hw hr,
        dist_mkRay_same k hw hs, dist_mkRay_same k hr hs]
      simp only [sq_abs]
      exact le_of_eq (by ring)
    · rw [dist_mkRay_diff hki hw (hnonneg t ht), dist_mkRay_diff hki hw hr,
        dist_mkRay_diff hki hw hs, dist_mkRay_same i hr hs]
      simp only [sq_abs]
      exact le_of_eq (by ring)

private lemma exists_geodesic_diff {i j : Fin 3} (hij : i ≠ j) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) :
    ∃ γ : ℝ → Tripod,
      γ 0 = mkRay i r ∧
      γ 1 = mkRay j s ∧
      (∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
        dist (γ t₁) (γ t₂) = |t₁ - t₂| * dist (mkRay i r) (mkRay j s)) ∧
      (∀ z : Tripod, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        dist z (γ t) ^ 2 ≤
          (1 - t) * dist z (mkRay i r) ^ 2 + t * dist z (mkRay j s) ^ 2 -
            t * (1 - t) * dist (mkRay i r) (mkRay j s) ^ 2) := by
  let u : ℝ → ℝ := fun t => (1 - t) * r - t * s
  let γ : ℝ → Tripod := fun t => if 0 ≤ u t then mkRay i (u t) else mkRay j (-u t)
  refine ⟨γ, ?_, ?_, ?_, ?_⟩
  · have hu0 : 0 ≤ u 0 := by simp [u]; linarith
    dsimp only [γ]
    rw [if_pos hu0]
    simp [u]
  · have hu1 : ¬ (0 ≤ u 1) := by simp [u]; linarith
    dsimp only [γ]
    rw [if_neg hu1]
    simp [u]
  · intro t₁ _ t₂ _
    rw [dist_mkRay_diff hij hr.le hs.le]
    have hdist : dist (γ t₁) (γ t₂) = |u t₁ - u t₂| := by
      dsimp only [γ]
      split_ifs with h1 h2 h2
      · exact dist_mkRay_same i h1 h2
      · have h2' : 0 ≤ -u t₂ := by linarith
        rw [dist_mkRay_diff hij h1 h2', abs_of_nonneg (by linarith)]
        ring
      · have h1' : 0 ≤ -u t₁ := by linarith
        rw [dist_mkRay_diff hij.symm h1' h2, abs_of_nonpos (by linarith)]
        ring
      · have h1' : 0 ≤ -u t₁ := by linarith
        have h2' : 0 ≤ -u t₂ := by linarith
        rw [dist_mkRay_same j h1' h2']
        have hsub : -u t₁ - -u t₂ = -(u t₁ - u t₂) := by ring
        rw [hsub, abs_neg]
    rw [hdist]
    have heq : u t₁ - u t₂ = -(t₁ - t₂) * (r + s) := by dsimp [u]; ring
    rw [heq, abs_mul, abs_neg, abs_of_pos (show 0 < r + s by linarith)]
  · intro z t ht
    obtain ⟨k, w, hw, rfl⟩ := exists_mkRay z
    rw [dist_mkRay_diff hij hr.le hs.le]
    by_cases hki : k = i
    · subst hki
      have hzγ : dist (mkRay k w) (γ t) = |w - u t| := by
        dsimp only [γ]
        split_ifs with hu
        · exact dist_mkRay_same k hw hu
        · have hu' : 0 ≤ -u t := by linarith
          rw [dist_mkRay_diff hij hw hu', abs_of_nonneg (by linarith)]
          ring
      rw [hzγ, dist_mkRay_same k hw hr.le, dist_mkRay_diff hij hw hs.le]
      simp only [sq_abs]
      dsimp only [u]
      exact le_of_eq (by ring)
    · by_cases hkj : k = j
      · subst hkj
        have hzγ : dist (mkRay k w) (γ t) = |w + u t| := by
          dsimp only [γ]
          split_ifs with hu
          · rw [dist_mkRay_diff hij.symm hw hu, abs_of_nonneg (by linarith)]
          · have hu' : 0 ≤ -u t := by linarith
            rw [dist_mkRay_same k hw hu']
            congr 1
            ring
        rw [hzγ, dist_mkRay_diff hij.symm hw hr.le, dist_mkRay_same k hw hs.le]
        simp only [sq_abs]
        dsimp only [u]
        exact le_of_eq (by ring)
      · have hzγ : dist (mkRay k w) (γ t) = w + |u t| := by
          dsimp only [γ]
          split_ifs with hu
          · rw [dist_mkRay_diff hki hw hu, abs_of_nonneg hu]
          · have hu' : 0 ≤ -u t := by linarith
            rw [dist_mkRay_diff hkj hw hu', abs_of_neg (lt_of_not_ge hu)]
        rw [hzγ, dist_mkRay_diff hki hw hr.le, dist_mkRay_diff hkj hw hs.le]
        have habs : |u t| ≤ (1 - t) * r + t * s := by
          rw [abs_le]
          dsimp only [u]
          constructor <;> nlinarith [ht.1, ht.2]
        have hsq : |u t| ^ 2 = ((1 - t) * r - t * s) ^ 2 := sq_abs (u t)
        nlinarith [habs, hsq, hw]

private lemma tripod_hadamard : OMA.S_mo_116828.IsHadamardSpace Tripod := by
  refine ⟨tripod_complete, ?_⟩
  intro x y
  cases x with
  | origin =>
    cases y with
    | origin =>
      simpa [mkRay_zero] using exists_geodesic_same 0 (le_refl 0) (le_refl 0)
    | ray j s hs =>
      simpa [mkRay_zero, mkRay_of_pos j hs] using exists_geodesic_same j (le_refl 0) hs.le
  | ray i r hr =>
    cases y with
    | origin =>
      simpa [mkRay_zero, mkRay_of_pos i hr] using exists_geodesic_same i hr.le (le_refl 0)
    | ray j s hs =>
      by_cases hij : i = j
      · subst hij
        simpa [mkRay_of_pos i hr, mkRay_of_pos i hs] using exists_geodesic_same i hr.le hs.le
      · simpa [mkRay_of_pos i hr, mkRay_of_pos j hs] using exists_geodesic_diff hij hr hs

private lemma midpoint_ray_unit {i j : Fin 3} (hij : i ≠ j) :
    OMA.S_mo_116828.IsMidpoint (Tripod.ray i 1 one_pos) (Tripod.ray j 1 one_pos) Tripod.origin := by
  constructor
  · change tripodDist (Tripod.ray i 1 one_pos) Tripod.origin =
      tripodDist (Tripod.ray i 1 one_pos) (Tripod.ray j 1 one_pos) / 2
    norm_num [tripodDist, hij]
  · change tripodDist (Tripod.ray j 1 one_pos) Tripod.origin =
      tripodDist (Tripod.ray i 1 one_pos) (Tripod.ray j 1 one_pos) / 2
    norm_num [tripodDist, hij]

end OMA_mo_116828

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_116828.main) := by
  intro hmain
  have hne_pts : OMA_mo_116828.Tripod.origin ≠ OMA_mo_116828.Tripod.ray 0 1 one_pos := by
    intro h
    cases h
  obtain ⟨f, hf, hne⟩ :=
    hmain OMA_mo_116828.Tripod OMA_mo_116828.tripod_hadamard
      OMA_mo_116828.Tripod.origin (OMA_mo_116828.Tripod.ray 0 1 one_pos) hne_pts
  have h01 : f OMA_mo_116828.Tripod.origin =
      (f (OMA_mo_116828.Tripod.ray 0 1 one_pos) + f (OMA_mo_116828.Tripod.ray 1 1 one_pos)) / 2 :=
    hf _ _ _ (OMA_mo_116828.midpoint_ray_unit (by decide : (0 : Fin 3) ≠ 1))
  have h12 : f OMA_mo_116828.Tripod.origin =
      (f (OMA_mo_116828.Tripod.ray 1 1 one_pos) + f (OMA_mo_116828.Tripod.ray 2 1 one_pos)) / 2 :=
    hf _ _ _ (OMA_mo_116828.midpoint_ray_unit (by decide : (1 : Fin 3) ≠ 2))
  have h20 : f OMA_mo_116828.Tripod.origin =
      (f (OMA_mo_116828.Tripod.ray 2 1 one_pos) + f (OMA_mo_116828.Tripod.ray 0 1 one_pos)) / 2 :=
    hf _ _ _ (OMA_mo_116828.midpoint_ray_unit (by decide : (2 : Fin 3) ≠ 0))
  exact hne (by linarith)
