import OMAStatements.S_mo_473112

/-!
# Proof of MathOverflow 473112: Dispersion points of Lipschitz functions

We prove the three components of `OMA.S_mo_473112.main`:
1. General upper bound `dimH (dispersionPoints f) ≤ m` by decomposing `dispersionPoints f` into a
   countable family `D f k l ∩ ball q (1 / (2 * (l + 1)))` on each of which `f` is antilipschitz
   with constant `k + 1`.
2. Countability for `m = 1` and `n ≥ 2` by connectedness of spheres and radial paths in punctured
   balls, splitting `D f k l` into `1 / (l + 1)`-separated strict local minima and maxima.
3. Explicit `1`-Lipschitz example `x ↦ (x₁, ..., x_{m-1}, ‖(x_m, ..., x_n)‖)` whose dispersion
   set is `ℝ^{m-1} × {0}^{n-m+1}` (nonempty, of Hausdorff dimension `m - 1`).
-/

namespace OMA.P_mo_473112

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

private def D {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (k l : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ y ∈ ball x (1 / (l + 1 : ℝ)), (1 / (k + 1 : ℝ)) * ‖y - x‖ ≤ ‖f y - f x‖}

private lemma dispersionPoints_subset_iUnion_D {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    OMA.S_mo_473112.dispersionPoints f ⊆ ⋃ (k : ℕ) (l : ℕ), D f k l := by
  intro x hx
  have hpos : 0 < Filter.liminf (fun y => ‖f y - f x‖ / ‖y - x‖) (𝓝[≠] x) := hx
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) (𝓝[≠] x) (fun y => ‖f y - f x‖ / ‖y - x‖) :=
    isBoundedUnder_of ⟨0, fun y => div_nonneg (norm_nonneg (f y - f x)) (norm_nonneg (y - x))⟩
  have hev := Filter.eventually_lt_of_lt_liminf hk hbdd
  obtain ⟨δ, hδ, hball⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hev
  obtain ⟨l, hl⟩ := exists_nat_one_div_lt hδ
  refine mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨l, fun y hy => ?_⟩⟩
  rcases eq_or_ne y x with rfl | hyx
  · simp
  · have hyδ : y ∈ ball x δ := mem_ball.mpr ((mem_ball.mp hy).trans hl)
    have hlt := hball ⟨hyδ, hyx⟩
    have hn : 0 < ‖y - x‖ := norm_sub_pos_iff.mpr hyx
    exact ((lt_div_iff₀ hn).mp hlt).le

private lemma dimH_D_inter_ball_le {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (k l : ℕ) (q : EuclideanSpace ℝ (Fin n)) :
    dimH (D f k l ∩ ball q (1 / (2 * (l + 1 : ℝ)))) ≤ (m : ENNReal) := by
  let S := ↥(D f k l ∩ ball q (1 / (2 * (l + 1 : ℝ))))
  let g : S → EuclideanSpace ℝ (Fin m) := fun x => f x.1
  have hg : AntilipschitzWith (k + 1 : NNReal) g := by
    rw [antilipschitzWith_iff_le_mul_dist]
    intro x y
    have hxq : dist x.1 q < 1 / (2 * (l + 1 : ℝ)) := mem_ball.mp x.2.2
    have hyq : dist y.1 q < 1 / (2 * (l + 1 : ℝ)) := mem_ball.mp y.2.2
    have hyx : y.1 ∈ ball x.1 (1 / (l + 1 : ℝ)) := by
      rw [mem_ball]
      calc dist y.1 x.1 ≤ dist y.1 q + dist q x.1 := dist_triangle y.1 q x.1
        _ = dist y.1 q + dist x.1 q := by rw [dist_comm q x.1]
        _ < 1 / (2 * (l + 1 : ℝ)) + 1 / (2 * (l + 1 : ℝ)) := add_lt_add hyq hxq
        _ = 1 / (l + 1 : ℝ) := by field_simp; ring
    have hD := x.2.1 y.1 hyx
    have hmul : ‖y.1 - x.1‖ ≤ ((k + 1 : NNReal) : ℝ) * ‖f y.1 - f x.1‖ := by
      have hkpos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      calc ‖y.1 - x.1‖ = (k + 1 : ℝ) * ((1 / (k + 1 : ℝ)) * ‖y.1 - x.1‖) := by
            field_simp
        _ ≤ (k + 1 : ℝ) * ‖f y.1 - f x.1‖ := mul_le_mul_of_nonneg_left hD hkpos.le
        _ = ((k + 1 : NNReal) : ℝ) * ‖f y.1 - f x.1‖ := by norm_cast
    calc dist x y = dist y.1 x.1 := by rw [Subtype.dist_eq, dist_comm]
      _ = ‖y.1 - x.1‖ := dist_eq_norm _ _
      _ ≤ ((k + 1 : NNReal) : ℝ) * ‖f y.1 - f x.1‖ := hmul
      _ = ((k + 1 : NNReal) : ℝ) * ‖f x.1 - f y.1‖ := by rw [norm_sub_rev]
      _ = ((k + 1 : NNReal) : ℝ) * dist (g x) (g y) := by rw [← dist_eq_norm]
  calc dimH (D f k l ∩ ball q (1 / (2 * (l + 1 : ℝ))))
      = dimH ((Subtype.val : S → EuclideanSpace ℝ (Fin n)) '' univ) := by
        rw [Subtype.coe_image_univ]
    _ = dimH (univ : Set S) := isometry_subtype_coe.dimH_image univ
    _ ≤ dimH (g '' univ) := hg.le_dimH_image univ
    _ ≤ dimH (univ : Set (EuclideanSpace ℝ (Fin m))) := dimH_mono (subset_univ _)
    _ = (m : ENNReal) := by rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin]

private lemma dimH_dispersionPoints_le {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    dimH (OMA.S_mo_473112.dispersionPoints f) ≤ (m : ENNReal) := by
  obtain ⟨Q, hQc, hQd⟩ := TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin n))
  have : Countable Q := hQc.to_subtype
  have hsub : OMA.S_mo_473112.dispersionPoints f ⊆
      ⋃ (k : ℕ) (l : ℕ) (q : Q), (D f k l ∩ ball q.1 (1 / (2 * (l + 1 : ℝ)))) := by
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp (dispersionPoints_subset_iUnion_D f hx)
    obtain ⟨l, hxD⟩ := mem_iUnion.mp hk
    obtain ⟨q, hqQ, hqx⟩ := hQd.exists_dist_lt x (by positivity : (0 : ℝ) < 1 / (2 * (l + 1 : ℝ)))
    exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨l, mem_iUnion.mpr ⟨⟨q, hqQ⟩, hxD, mem_ball.mpr hqx⟩⟩⟩
  refine (dimH_mono hsub).trans ?_
  simp only [dimH_iUnion]
  exact iSup_le fun k => iSup_le fun l => iSup_le fun q => dimH_D_inter_ball_le f k l q.1

private lemma countable_of_pairwise_dist {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {r : ℝ} (hr : 0 < r) (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ dist x y) :
    S.Countable := by
  obtain ⟨Q, hQc, hQd⟩ := TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin n))
  have : Countable Q := hQc.to_subtype
  choose φ hφQ hφd using fun (x : S) => hQd.exists_dist_lt x.1 (half_pos hr)
  let ψ : S → Q := fun x => ⟨φ x, hφQ x⟩
  have hinj : Function.Injective ψ := by
    intro x y hxy
    by_contra hne
    have hxy' : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    have h1 := hsep x.1 x.2 y.1 y.2 hxy'
    have hφeq : φ x = φ y := congrArg Subtype.val hxy
    have h2 : dist x.1 y.1 < r := by
      calc dist x.1 y.1 ≤ dist x.1 (φ x) + dist (φ x) y.1 := dist_triangle _ _ _
        _ = dist x.1 (φ x) + dist y.1 (φ y) := by rw [hφeq, dist_comm (φ y) y.1]
        _ < r / 2 + r / 2 := add_lt_add (hφd x) (hφd y)
        _ = r := add_halves r
    linarith
  exact hinj.countable

private lemma norm_fin1 {v : EuclideanSpace ℝ (Fin 1)} : ‖v‖ = |v.ofLp 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma countable_D_of_one {n : ℕ} (hn : 2 ≤ n)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin 1)) (hf : Continuous f) (k l : ℕ) :
    (D f k l).Countable := by
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x => (f x).ofLp 0
  have hφ : Continuous φ := (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp hf
  let r : ℝ := 1 / (l + 1 : ℝ)
  have hr : 0 < r := by positivity
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < n)
  let Dmin : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ y ∈ ball x r \ {x}, φ x < φ y}
  let Dmax : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ y ∈ ball x r \ {x}, φ y < φ x}
  have hsub : D f k l ⊆ Dmin ∪ Dmax := by
    intro x hx
    have hnz : ∀ y ∈ ball x r \ {x}, φ y - φ x ≠ 0 := by
      intro y hy heq
      have hD := hx y hy.1
      have h1 : ‖f y - f x‖ = 0 := by
        rw [norm_fin1, PiLp.sub_apply]
        simp [φ, heq]
      rw [h1] at hD
      have hkpos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
      have hyx : 0 < ‖y - x‖ := norm_sub_pos_iff.mpr hy.2
      linarith [mul_pos hkpos hyx]
    let S := sphere x (r / 2)
    have hSsub : S ⊆ ball x r \ {x} := fun z hz => by
      have hdz : dist z x = r / 2 := mem_sphere.mp hz
      refine ⟨mem_ball.mpr (by linarith), fun h => ?_⟩
      subst h
      rw [dist_self] at hdz
      linarith
    have hSconn := isConnected_sphere hrank x (half_pos hr).le
    have himg : IsPreconnected ((fun w => φ w - φ x) '' S) :=
      hSconn.isPreconnected.image _ (hφ.sub continuous_const).continuousOn
    have himgsub : (fun w => φ w - φ x) '' S ⊆ Iio 0 ∪ Ioi 0 := by
      rintro _ ⟨w, hw, rfl⟩
      exact lt_or_gt_of_ne (hnz w (hSsub hw))
    have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi 0) :=
      Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ =>
        absurd ((mem_Ioi.mp h2).trans (mem_Iio.mp h1)) (lt_irrefl 0)
    have hcases := himg.subset_or_subset isOpen_Iio isOpen_Ioi hdisj himgsub
    have hrad : ∀ y ∈ ball x r \ {x}, ∀ z ∈ S,
        (0 < φ y - φ x ↔ 0 < φ z - φ x) := by
      intro y hy z hz
      let s : ℝ := ‖y - x‖
      have hspos : 0 < s := norm_sub_pos_iff.mpr hy.2
      have hslt : s < r := by simpa [s, dist_eq_norm] using mem_ball.mp hy.1
      let γ : ℝ → EuclideanSpace ℝ (Fin n) :=
        fun t => x + ((1 - t) + t * (r / (2 * s))) • (y - x)
      have hγcont : Continuous γ :=
        continuous_const.add (((continuous_const.sub continuous_id).add
          (continuous_id.mul continuous_const)).smul continuous_const)
      have hγmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball x r \ {x} := by
        intro t ht
        have hcpos : 0 < (1 - t) + t * (r / (2 * s)) := by
          rcases eq_or_lt_of_le ht.1 with rfl | htpos
          · norm_num
          · have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
            have h2 : 0 < t * (r / (2 * s)) := mul_pos htpos (div_pos hr (by positivity))
            linarith
        have hnorm : ‖γ t - x‖ = ((1 - t) + t * (r / (2 * s))) * s := by
          rw [show γ t - x = ((1 - t) + t * (r / (2 * s))) • (y - x) from add_sub_cancel_left _ _,
            norm_smul, Real.norm_of_nonneg hcpos.le]
        have hnormlt : ‖γ t - x‖ < r := by
          rw [hnorm]
          calc ((1 - t) + t * (r / (2 * s))) * s
              = (1 - t) * s + t * (r / 2) := by field_simp
            _ < (1 - t) * r + t * r := by
                have h1 : (1 - t) * s ≤ (1 - t) * r :=
                  mul_le_mul_of_nonneg_left hslt.le (sub_nonneg.mpr ht.2)
                rcases eq_or_lt_of_le ht.1 with rfl | htpos
                · linarith
                · have h2 : t * (r / 2) < t * r := by nlinarith
                  linarith
            _ = r := by ring
        have hnormpos : 0 < ‖γ t - x‖ := by rw [hnorm]; exact mul_pos hcpos hspos
        exact ⟨mem_ball.mpr (by rwa [dist_eq_norm]), fun h => by
          rw [h, sub_self, norm_zero] at hnormpos; exact lt_irrefl 0 hnormpos⟩
      have hγimg : IsPreconnected ((fun t => φ (γ t) - φ x) '' Icc 0 1) :=
        isPreconnected_Icc.image _ ((hφ.comp hγcont).sub continuous_const).continuousOn
      have hγsub : (fun t => φ (γ t) - φ x) '' Icc 0 1 ⊆ Iio 0 ∪ Ioi 0 := by
        rintro _ ⟨t, ht, rfl⟩
        exact lt_or_gt_of_ne (hnz (γ t) (hγmem t ht))
      have hγ1 : γ 1 ∈ S := by
        rw [mem_sphere, dist_eq_norm, show γ 1 - x = (r / (2 * s)) • (y - x) by simp [γ],
          norm_smul, Real.norm_of_nonneg (div_pos hr (by positivity)).le]
        change (r / (2 * s)) * s = r / 2
        field_simp
      have h01 : 0 < φ (γ 0) - φ x ↔ 0 < φ (γ 1) - φ x := by
        rcases hγimg.subset_or_subset isOpen_Iio isOpen_Ioi hdisj hγsub with hI | hI
        · have h0 : φ (γ 0) - φ x < 0 := hI ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
          have h1 : φ (γ 1) - φ x < 0 := hI ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
          exact ⟨fun h => absurd (h.trans h0) (lt_irrefl 0), fun h => absurd (h.trans h1) (lt_irrefl 0)⟩
        · have h0 : 0 < φ (γ 0) - φ x := hI ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
          have h1 : 0 < φ (γ 1) - φ x := hI ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
          exact ⟨fun _ => h1, fun _ => h0⟩
      have hγ0 : γ 0 = y := by simp [γ]
      rw [hγ0] at h01
      rcases hcases with hI | hI
      · have ha : φ (γ 1) - φ x < 0 := hI ⟨γ 1, hγ1, rfl⟩
        have hb : φ z - φ x < 0 := hI ⟨z, hz, rfl⟩
        rw [h01]
        exact ⟨fun h => absurd (h.trans ha) (lt_irrefl 0), fun h => absurd (h.trans hb) (lt_irrefl 0)⟩
      · have ha : 0 < φ (γ 1) - φ x := hI ⟨γ 1, hγ1, rfl⟩
        have hb : 0 < φ z - φ x := hI ⟨z, hz, rfl⟩
        rw [h01]
        exact ⟨fun _ => hb, fun _ => ha⟩
    obtain ⟨z₀, hz₀⟩ := hSconn.nonempty
    rcases lt_or_gt_of_ne (hnz z₀ (hSsub hz₀)) with hlt | hgt
    · right
      intro y hy
      have hny : ¬ 0 < φ y - φ x := by
        rw [hrad y hy z₀ hz₀]
        linarith
      have hne := hnz y hy
      exact sub_lt_zero.mp ((lt_or_gt_of_ne hne).resolve_right hny)
    · left
      intro y hy
      have hpy : 0 < φ y - φ x := (hrad y hy z₀ hz₀).mpr hgt
      linarith
  have hc1 : Dmin.Countable := countable_of_pairwise_dist hr fun x hx y hy hxy => by
    by_contra hlt
    push Not at hlt
    have h1 := hx y ⟨mem_ball.mpr (by rwa [dist_comm]), hxy.symm⟩
    have h2 := hy x ⟨mem_ball.mpr hlt, hxy⟩
    linarith
  have hc2 : Dmax.Countable := countable_of_pairwise_dist hr fun x hx y hy hxy => by
    by_contra hlt
    push Not at hlt
    have h1 := hx y ⟨mem_ball.mpr (by rwa [dist_comm]), hxy.symm⟩
    have h2 := hy x ⟨mem_ball.mpr hlt, hxy⟩
    linarith
  exact (hc1.union hc2).mono hsub

private noncomputable def tailVec (m n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j : Fin n => if m - 1 ≤ j.val then x.ofLp j else 0

private lemma tailVec_norm_sq (m n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖tailVec m n x‖ ^ 2 = ∑ j : Fin n, if m - 1 ≤ j.val then (x.ofLp j) ^ 2 else 0 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  dsimp [tailVec]
  split_ifs <;> simp

private noncomputable def fEx (m n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m =>
    if h : i.val + 1 < m ∧ i.val < n then x.ofLp ⟨i.val, h.2⟩ else ‖tailVec m n x‖

private lemma fEx_dist_sq {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖fEx m n x - fEx m n y‖ ^ 2 =
      (∑ i : Fin (m - 1), (x.ofLp ⟨i.val, by omega⟩ - y.ofLp ⟨i.val, by omega⟩) ^ 2) +
        (‖tailVec m n x‖ - ‖tailVec m n y‖) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  let e : Fin m ≃ Fin (m - 1) ⊕ Unit :=
    { toFun := fun i => if h : i.val < m - 1 then Sum.inl ⟨i.val, h⟩ else Sum.inr ()
      invFun := fun
        | Sum.inl i => ⟨i.val, by omega⟩
        | Sum.inr () => ⟨m - 1, by omega⟩
      left_inv := fun i => by
        ext
        dsimp
        split_ifs with h
        · simp
        · simp; omega
      right_inv := fun s => by
        rcases s with i | ⟨⟩
        · simp [i.isLt]
        · simp }
  rw [← Equiv.sum_comp e.symm]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hi : i.val + 1 < m ∧ i.val < n := ⟨by omega, by omega⟩
    simp [e, fEx, hi]
  · have hm1 : ¬ (m - 1 + 1 < m ∧ m - 1 < n) := fun h => by omega
    simp [e, fEx, hm1]

private lemma sum_head_eq {m n : ℕ} (hmn : m < n) (a : Fin n → ℝ) :
    (∑ i : Fin (m - 1), a ⟨i.val, by omega⟩) =
      ∑ j : Fin n, if j.val < m - 1 then a j else 0 := by
  have hsplit : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < m - 1), a j) =
      ∑ j : Fin n, if j.val < m - 1 then a j else 0 := by
    rw [Finset.sum_filter]
  rw [← hsplit]
  refine Finset.sum_nbij (fun i : Fin (m - 1) => (⟨i.val, by omega⟩ : Fin n))
    (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
    (fun _ _ _ _ hab => Fin.ext (congrArg (Fin.val : Fin n → ℕ) hab))
    (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ => rfl)

private lemma lipschitz_fEx {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    LipschitzWith 1 (fEx m n) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  rw [← Real.sqrt_sq (norm_nonneg (fEx m n x - fEx m n y)),
      ← Real.sqrt_sq (norm_nonneg (x - y))]
  apply Real.sqrt_le_sqrt
  rw [fEx_dist_sq hm hmn x y]
  have htri : (‖tailVec m n x‖ - ‖tailVec m n y‖) ^ 2 ≤ ‖tailVec m n x - tailVec m n y‖ ^ 2 := by
    rw [← sq_abs (‖tailVec m n x‖ - ‖tailVec m n y‖)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2
  have htail : ‖tailVec m n x - tailVec m n y‖ ^ 2 =
      ∑ j : Fin n, if m - 1 ≤ j.val then (x.ofLp j - y.ofLp j) ^ 2 else 0 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    dsimp [tailVec]
    split_ifs <;> simp
  have hhead : (∑ i : Fin (m - 1), (x.ofLp ⟨i.val, by omega⟩ - y.ofLp ⟨i.val, by omega⟩) ^ 2) =
      ∑ j : Fin n, if j.val < m - 1 then (x.ofLp j - y.ofLp j) ^ 2 else 0 :=
    sum_head_eq hmn (fun j => (x.ofLp j - y.ofLp j) ^ 2)
  have hsum : ‖x - y‖ ^ 2 =
      (∑ j : Fin n, if j.val < m - 1 then (x.ofLp j - y.ofLp j) ^ 2 else 0) +
      (∑ j : Fin n, if m - 1 ≤ j.val then (x.ofLp j - y.ofLp j) ^ 2 else 0) := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    by_cases hj : j.val < m - 1
    · have hj' : ¬ (m - 1 ≤ j.val) := by omega
      simp [hj, hj']
    · have hj' : m - 1 ≤ j.val := by omega
      simp [hj, hj']
  linarith

private lemma dispersionPoints_fEx {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    OMA.S_mo_473112.dispersionPoints (fEx m n) =
      {x : EuclideanSpace ℝ (Fin n) | ∀ j : Fin n, m - 1 ≤ j.val → x.ofLp j = 0} := by
  ext x
  constructor
  · intro hx j₀ hj₀
    by_contra hx0
    have hex : ∃ j₁ : Fin n, m - 1 ≤ j₁.val ∧ j₁ ≠ j₀ := by
      by_cases h : j₀.val = m - 1
      · refine ⟨⟨m, hmn⟩, by change m - 1 ≤ m; omega, fun hEq => ?_⟩
        have := congrArg Fin.val hEq
        dsimp at this
        omega
      · refine ⟨⟨m - 1, by omega⟩, le_rfl, fun hEq => ?_⟩
        have := congrArg Fin.val hEq
        dsimp at this
        omega
    obtain ⟨j₁, hj₁, hne⟩ := hex
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t => WithLp.toLp 2 fun j : Fin n =>
      if j = j₀ then x.ofLp j₀ * Real.cos t - x.ofLp j₁ * Real.sin t
      else if j = j₁ then x.ofLp j₀ * Real.sin t + x.ofLp j₁ * Real.cos t
      else x.ofLp j
    have hγf : ∀ t : ℝ, fEx m n (γ t) = fEx m n x := by
      intro t
      have htn : ‖tailVec m n (γ t)‖ = ‖tailVec m n x‖ := by
        rw [← Real.sqrt_sq (norm_nonneg (tailVec m n (γ t))),
            ← Real.sqrt_sq (norm_nonneg (tailVec m n x))]
        apply congrArg Real.sqrt
        rw [tailVec_norm_sq, tailVec_norm_sq]
        have hj0γ : (γ t).ofLp j₀ = x.ofLp j₀ * Real.cos t - x.ofLp j₁ * Real.sin t := by
          simp [γ]
        have hj1γ : (γ t).ofLp j₁ = x.ofLp j₀ * Real.sin t + x.ofLp j₁ * Real.cos t := by
          simp [γ, hne]
        have hpair : ∀ j : Fin n,
            (if m - 1 ≤ j.val then ((γ t).ofLp j) ^ 2 else 0) =
            (if m - 1 ≤ j.val then (x.ofLp j) ^ 2 else 0) +
              (if j = j₀ then ((γ t).ofLp j₀) ^ 2 - (x.ofLp j₀) ^ 2 else 0) +
              (if j = j₁ then ((γ t).ofLp j₁) ^ 2 - (x.ofLp j₁) ^ 2 else 0) := by
          intro j
          by_cases h1 : j = j₀
          · subst h1; simp [hj₀, hne.symm]
          · by_cases h2 : j = j₁
            · subst h2; simp [hj₁, h1]
            · simp [γ, h1, h2]
        simp_rw [hpair, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        have hsc : ((γ t).ofLp j₀) ^ 2 + ((γ t).ofLp j₁) ^ 2 =
            (x.ofLp j₀) ^ 2 + (x.ofLp j₁) ^ 2 := by
          rw [hj0γ, hj1γ]
          linear_combination ((x.ofLp j₀) ^ 2 + (x.ofLp j₁) ^ 2) * Real.sin_sq_add_cos_sq t
        linarith
      ext i
      dsimp [fEx]
      split_ifs with hi
      · have hj₀' : (⟨i.val, hi.2⟩ : Fin n) ≠ j₀ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        have hj₁' : (⟨i.val, hi.2⟩ : Fin n) ≠ j₁ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        simp [γ, hj₀', hj₁']
      · exact htn
    have hγne : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ≠ x := by
      intro t ht heq
      have h0 : (γ t).ofLp j₀ = x.ofLp j₀ := congrArg (fun v => v.ofLp j₀) heq
      have h1 : (γ t).ofLp j₁ = x.ofLp j₁ := congrArg (fun v => v.ofLp j₁) heq
      have hj0γ : (γ t).ofLp j₀ = x.ofLp j₀ * Real.cos t - x.ofLp j₁ * Real.sin t := by
        simp [γ]
      have hj1γ : (γ t).ofLp j₁ = x.ofLp j₀ * Real.sin t + x.ofLp j₁ * Real.cos t := by
        simp [γ, hne]
      rw [hj0γ] at h0
      rw [hj1γ] at h1
      have hsq : ((x.ofLp j₀ * Real.cos t - x.ofLp j₁ * Real.sin t - x.ofLp j₀) ^ 2 +
          (x.ofLp j₀ * Real.sin t + x.ofLp j₁ * Real.cos t - x.ofLp j₁) ^ 2) = 0 := by
        rw [h0, h1]; ring
      have hid : (x.ofLp j₀ * Real.cos t - x.ofLp j₁ * Real.sin t - x.ofLp j₀) ^ 2 +
          (x.ofLp j₀ * Real.sin t + x.ofLp j₁ * Real.cos t - x.ofLp j₁) ^ 2 =
          2 * (1 - Real.cos t) * (x.ofLp j₀ ^ 2 + x.ofLp j₁ ^ 2) := by
        linear_combination ((x.ofLp j₀) ^ 2 + (x.ofLp j₁) ^ 2) * Real.sin_sq_add_cos_sq t
      rw [hid] at hsq
      have hcos : Real.cos t < 1 := by
        rw [← Real.cos_zero]
        exact Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le)
          ⟨ht.1.le, by linarith [ht.2, Real.pi_gt_three]⟩ ht.1
      have hxsq : 0 < x.ofLp j₀ ^ 2 + x.ofLp j₁ ^ 2 := by positivity
      linarith [mul_pos (mul_pos two_pos (sub_pos.mpr hcos)) hxsq]
    have hγcont : Continuous γ := by
      refine (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp (continuous_pi fun j => ?_)
      dsimp
      split_ifs
      · exact (continuous_const.mul Real.continuous_cos).sub (continuous_const.mul Real.continuous_sin)
      · exact (continuous_const.mul Real.continuous_sin).add (continuous_const.mul Real.continuous_cos)
      · exact continuous_const
    have hγ0 : γ 0 = x := by
      ext j
      dsimp [γ]
      split_ifs with h1 h2
      · simp [h1]
      · simp [h2]
      · rfl
    have htend : Tendsto γ (𝓝[>] 0) (𝓝[≠] x) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · rw [← hγ0]
        exact hγcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        exact hγne t ht
    have hfreq : ∃ᶠ y in 𝓝[≠] x, ‖fEx m n y - fEx m n x‖ / ‖y - x‖ ≤ 0 := by
      have hfreq0 : ∃ᶠ t in 𝓝[>] (0 : ℝ), ‖fEx m n (γ t) - fEx m n x‖ / ‖γ t - x‖ ≤ 0 := by
        refine (Eventually.of_forall fun t => ?_).frequently
        rw [hγf t, sub_self, norm_zero, zero_div]
      exact htend.frequently hfreq0
    have hbdd : Filter.IsBoundedUnder (· ≥ ·) (𝓝[≠] x) (fun y => ‖fEx m n y - fEx m n x‖ / ‖y - x‖) :=
      isBoundedUnder_of ⟨0, fun y =>
        div_nonneg (norm_nonneg (fEx m n y - fEx m n x)) (norm_nonneg (y - x))⟩
    have hle := Filter.liminf_le_of_frequently_le hfreq hbdd
    exact absurd hx (not_lt.mpr hle)
  · intro hx
    have htailx : tailVec m n x = 0 := by
      ext j
      dsimp [tailVec]
      split_ifs with hj
      · exact hx j hj
      · rfl
    have heq : ∀ y : EuclideanSpace ℝ (Fin n), ‖fEx m n y - fEx m n x‖ = ‖y - x‖ := by
      intro y
      rw [← Real.sqrt_sq (norm_nonneg (fEx m n y - fEx m n x)),
          ← Real.sqrt_sq (norm_nonneg (y - x))]
      apply congrArg Real.sqrt
      rw [fEx_dist_sq hm hmn y x, htailx, norm_zero, sub_zero, tailVec_norm_sq]
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have hhead : (∑ i : Fin (m - 1), (y.ofLp ⟨i.val, by omega⟩ - x.ofLp ⟨i.val, by omega⟩) ^ 2) =
          ∑ j : Fin n, if j.val < m - 1 then (y.ofLp j - x.ofLp j) ^ 2 else 0 :=
        sum_head_eq hmn (fun j => (y.ofLp j - x.ofLp j) ^ 2)
      have htail2 : (∑ j : Fin n, if m - 1 ≤ j.val then (y.ofLp j) ^ 2 else 0) =
          ∑ j : Fin n, if m - 1 ≤ j.val then (y.ofLp j - x.ofLp j) ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hj
        · rw [hx j hj, sub_zero]
        · rfl
      rw [hhead, htail2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      by_cases hj : j.val < m - 1
      · have hj' : ¬ (m - 1 ≤ j.val) := by omega
        simp [hj, hj']
      · have hj' : m - 1 ≤ j.val := by omega
        simp [hj, hj']
    have hcongr : (fun y => ‖fEx m n y - fEx m n x‖ / ‖y - x‖) =ᶠ[𝓝[≠] x] fun _ => (1 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hne : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)
      rw [heq y, div_self hne]
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
      rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]
      omega
    change 0 < Filter.liminf (fun y => ‖fEx m n y - fEx m n x‖ / ‖y - x‖) (𝓝[≠] x)
    rw [Filter.liminf_congr hcongr, Filter.liminf_const]
    norm_num

private lemma dimH_dispersionPoints_fEx {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    dimH (OMA.S_mo_473112.dispersionPoints (fEx m n)) = ((m - 1 : ℕ) : ENNReal) := by
  rw [dispersionPoints_fEx hm hmn]
  let emb : EuclideanSpace ℝ (Fin (m - 1)) → EuclideanSpace ℝ (Fin n) := fun z =>
    WithLp.toLp 2 fun j : Fin n => if h : j.val < m - 1 then z.ofLp ⟨j.val, h⟩ else 0
  have hemb : Isometry emb := by
    rw [isometry_iff_dist_eq]
    intro a b
    rw [dist_eq_norm, dist_eq_norm]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hsum : (∑ j : Fin n, ‖(emb a - emb b).ofLp j‖ ^ 2) =
        ∑ j : Fin n, if h : j.val < m - 1 then (a.ofLp ⟨j.val, h⟩ - b.ofLp ⟨j.val, h⟩) ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      dsimp [emb]
      split_ifs <;> simp
    rw [hsum, Finset.sum_dite]
    simp only [Finset.sum_const_zero, add_zero]
    symm
    refine Finset.sum_nbij (fun i : Fin (m - 1) =>
        ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩⟩)
      ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro x _ y _ hxy; ext; exact congrArg (fun t => t.1.val) hxy
    · intro ⟨j, hj⟩ _
      have hj' := (Finset.mem_filter.mp hj).2
      exact ⟨⟨j.val, hj'⟩, Finset.mem_univ _, by ext; rfl⟩
    · intro i _
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have hrange : emb '' univ = {x : EuclideanSpace ℝ (Fin n) | ∀ j : Fin n, m - 1 ≤ j.val → x.ofLp j = 0} := by
    ext x
    constructor
    · rintro ⟨z, _, rfl⟩ j hj
      have hj' : ¬ j.val < m - 1 := by omega
      simp [emb, hj']
    · intro hx
      refine ⟨WithLp.toLp 2 fun i : Fin (m - 1) => x.ofLp ⟨i.val, by omega⟩, mem_univ _, ?_⟩
      ext j
      dsimp [emb]
      split_ifs with hj
      · rfl
      · exact (hx j (by omega)).symm
  rw [← hrange, hemb.dimH_image univ, Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin]

end OMA.P_mo_473112

theorem OMA.solution : type_of% @OMA.S_mo_473112.main := by
  refine ⟨?_, ?_⟩
  · intro n hn f ⟨K, hK⟩
    have hcount : (OMA.S_mo_473112.dispersionPoints f).Countable := by
      refine Set.Countable.mono (OMA.P_mo_473112.dispersionPoints_subset_iUnion_D f) ?_
      exact Set.countable_iUnion fun k => Set.countable_iUnion fun l =>
        OMA.P_mo_473112.countable_D_of_one hn f hK.continuous k l
    exact ⟨hcount, hcount.dimH_zero⟩
  · intro m n hm hmn
    refine ⟨fun f _ => OMA.P_mo_473112.dimH_dispersionPoints_le f, ?_⟩
    refine ⟨OMA.P_mo_473112.fEx m n, 1, OMA.P_mo_473112.lipschitz_fEx hm hmn, ?_,
      OMA.P_mo_473112.dimH_dispersionPoints_fEx hm hmn⟩
    refine ⟨0, ?_⟩
    rw [OMA.P_mo_473112.dispersionPoints_fEx hm hmn]
    intro j _
    rfl
