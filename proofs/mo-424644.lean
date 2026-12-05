import OMAStatements.S_mo_424644

open Set Filter Metric
open scoped unitInterval Topology

namespace SlowApproximation

private theorem near_zero (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ t : I, 0 < t ∧ ∀ p : Polynomial ℝ, p.natDegree < d →
      ‖p.toContinuousMapOn (Set.Icc 0 1)‖ ≤ 10 → |p.eval (t:ℝ) - p.eval 0| < ε := by
  let L := (Polynomial.toContinuousMapOnAlgHom (Set.Icc (0:ℝ) 1)).toLinearMap
  let V := (Polynomial.degreeLT ℝ d).map L
  letI : FiniteDimensional ℝ V := inferInstanceAs
    (FiniteDimensional ℝ ((Polynomial.degreeLT ℝ d).map L))
  letI : ProperSpace V := FiniteDimensional.proper ℝ V
  let B := closedBall (0 : V) 10
  letI : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : V) 10)
  let ev : B × I → ℝ := fun z => (z.1.val.val) z.2
  have hc : Continuous ev := by
    dsimp [ev]
    fun_prop
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hc) ε hε
  let t : I := ⟨min 1 (δ/2), by exact ⟨le_min (by norm_num) (by linarith), min_le_left ..⟩⟩
  have ht : (0:ℝ) < t := lt_min (by norm_num) (by linarith)
  have hlt : (t:ℝ) < δ := lt_of_le_of_lt (min_le_right ..) (by linarith)
  refine ⟨t, ht, ?_⟩
  intro p hp hn
  have hpd : p ∈ Polynomial.degreeLT ℝ d := Polynomial.mem_degreeLT.mpr
    (lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast hp))
  let v : V := ⟨_, ⟨p, hpd, rfl⟩⟩
  let b : B := ⟨v, by simpa [B, mem_closedBall, dist_zero_right, v, L] using hn⟩
  have hh : dist (b, t) (b, (0:I)) < δ := by
    simpa [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq, abs_of_pos ht] using And.intro hδ hlt
  exact (show |p.eval (t:ℝ) - p.eval 0| < ε from hu hh)

private noncomputable def weight (m : ℕ) : ℝ := 8 / 2 / 2^m

private theorem wpos (m : ℕ) : 0 < weight m := by unfold weight; positivity

private theorem sumW : Summable weight := summable_geometric_two' 8

private theorem total : (∑' m, weight m) = 8 := tsum_geometric_two' 8

private noncomputable def ramp (t : I) (m : ℕ) (x : I) : ℝ :=
  weight m * min 1 ((x:ℝ) / t)

private theorem rpos (t : I) (m : ℕ) (x : I) : 0 ≤ ramp t m x :=
  mul_nonneg (wpos m).le (le_min zero_le_one (div_nonneg x.2.1 t.2.1))

private theorem rbound (t : I) (m : ℕ) (x : I) : ramp t m x ≤ weight m := by
  exact (mul_le_mul_of_nonneg_left (min_le_left ..) (wpos m).le).trans_eq (mul_one _)

private theorem endpoints (f : I → ℝ) (hm : StrictMono f) :
    {x : I | IsLocalExtr f x}.Finite := by
  apply (Set.toFinite ({0,1} : Set I)).subset
  intro x hx
  by_contra h
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at h
  haveI := nhdsLT_neBot_of_exists_lt (b := x) ⟨0, lt_of_le_of_ne (unitInterval.nonneg x) (Ne.symm h.1)⟩
  haveI := nhdsGT_neBot_of_exists_gt (a := x) ⟨1, lt_of_le_of_ne (unitInterval.le_one x) h.2⟩
  rcases hx with hmin | hmax
  · obtain ⟨y, hy, hf⟩ := (show ∀ᶠ y in 𝓝 x, f x ≤ f y from hmin).exists_lt
    exact (not_le_of_gt (hm hy)) hf
  · obtain ⟨y, hy, hf⟩ := (show ∀ᶠ y in 𝓝 x, f y ≤ f x from hmax).exists_gt
    exact (not_le_of_gt (hm hy)) hf

end SlowApproximation

open SlowApproximation

theorem OMA.solution : type_of% @OMA.S_mo_424644.main := by
  classical
  intro k
  let D (m : ℕ) := (Finset.range (2^(m+1))).sup k
  choose t ht hall using fun m => near_zero (D m) (1/(2:ℝ)^m) (by positivity)
  let r (m : ℕ) := ramp (t m) m
  have hs (x : I) : Summable (fun m => r m x) :=
    sumW.of_nonneg_of_le (fun m => rpos _ _ _) (fun m => rbound _ _ _)
  let f : C(I, ℝ) := ⟨fun x => (x:ℝ) + ∑' m, r m x, by
    apply continuous_subtype_val.add
    apply continuous_tsum (fun m => by unfold r ramp; fun_prop) sumW
    intro m x
    rw [Real.norm_eq_abs, abs_of_nonneg (rpos _ _ _)]
    exact rbound _ _ _⟩
  have hmono : StrictMono f := by
    intro x y hxy
    apply add_lt_add_of_lt_of_le (show (x:ℝ) < y from hxy)
    apply Summable.tsum_le_tsum _ (hs x) (hs y)
    intro m
    exact mul_le_mul_of_nonneg_left
      (min_le_min_left _ (div_le_div_of_nonneg_right hxy.le (t m).2.1)) (wpos m).le
  refine ⟨f, endpoints f hmono, 1, ?_⟩
  intro n hn p he
  by_contra! hdegree
  let m := Nat.log 2 n
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnm : (2:ℝ)^m ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hk : k n ≤ D m := Finset.le_sup
    (Finset.mem_range.mpr (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n))
  have herr (x : I) : |f x - p.eval (x:ℝ)| < 1/(n:ℝ) :=
    lt_of_le_of_lt ((f-p.toContinuousMapOn (Set.Icc 0 1)).norm_coe_le_norm x) he
  have f0 : f 0 = 0 := by simp [f, r, ramp]
  have fnorm : ‖f‖ ≤ 9 := by
    apply (ContinuousMap.norm_le _ (by norm_num)).mpr
    intro x
    have h1 : 0 ≤ ∑' m, r m x := tsum_nonneg (fun m => rpos (t m) m x)
    have h2 := Summable.tsum_le_tsum (fun m => rbound (t m) m x) (hs x) sumW
    rw [total] at h2
    change |(x:ℝ) + ∑' m, r m x| ≤ 9
    rw [abs_of_nonneg (add_nonneg x.2.1 h1)]
    linarith [x.2.2]
  have hinv : 1 / (n:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hn'
  have pnorm : ‖p.toContinuousMapOn (Set.Icc 0 1)‖ ≤ 10 := by
    have hh := norm_sub_le f (f - p.toContinuousMapOn (Set.Icc 0 1))
    rw [sub_sub_cancel] at hh
    linarith
  have hw := hall m p (lt_of_lt_of_le hdegree hk) pnorm
  have ht' : (0:ℝ) < t m := ht m
  have peak : weight m ≤ f (t m) := by
    have hh := (hs (t m)).le_tsum m (fun i _ => rpos _ _ _)
    have hr : r m (t m) = weight m := by simp [r, ramp, ne_of_gt ht']
    rw [hr] at hh
    change _ ≤ (t m : ℝ) + ∑' i, r i (t m)
    linarith
  have a := abs_lt.mp (herr (t m))
  have b := abs_lt.mp (herr 0)
  rw [f0] at b
  have c := abs_lt.mp hw
  have H : 1/(n:ℝ) ≤ 1/(2:ℝ)^m := one_div_le_one_div_of_le (by positivity) hnm
  have eq : weight m = 4*(1/(2:ℝ)^m) := by unfold weight; ring
  rw [eq] at peak
  change -(1/(n:ℝ)) < 0 - p.eval 0 ∧ 0 - p.eval 0 < 1/(n:ℝ) at b
  linarith [show (0:ℝ) < 1/(2:ℝ)^m by positivity]
