import OMAStatements.S_mo_358182
import Mathlib

open OMA.S_mo_358182

theorem OMA.solution : type_of% @OMA.S_mo_358182.main := by
  constructor
  · intro M T _ _ π P
    rw [ContinuousMap.compactOpen, induced_generateFrom_eq]
    congr 1
    ext A
    constructor
    · rintro ⟨B, ⟨K,hK,U,hU,rfl⟩, rfl⟩
      exact ⟨K,hK,U,hU,rfl⟩
    · rintro ⟨K,hK,U,hU,rfl⟩
      exact ⟨_, ⟨K,hK,U,hU,rfl⟩, rfl⟩
  intro q hq
  have ht : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ p ∈ q, ∀ x ∈ p.1, ∀ y : ℝ, |y-1| < r → (x,y) ∈ p.2 := by
    induction q with
    | nil => exact ⟨1, zero_lt_one, le_rfl, by simp⟩
    | cons p q ih =>
      obtain ⟨hk, hu, hw⟩ := hq p (by simp)
      obtain ⟨r, hr, hr1, hqr⟩ := ih (fun a ha => hq a (List.mem_cons_of_mem _ ha))
      let s : ℝ → ℝ × ℝ := fun x => (x,1)
      have hs : Continuous s := continuous_id.prodMk continuous_const
      have hsub : s '' p.1 ⊆ p.2 := by
        rintro _ ⟨x,hx,rfl⟩
        exact hw x hx
      obtain ⟨d, hd, hdU⟩ := (hk.image hs).exists_thickening_subset_open hu hsub
      refine ⟨min r d, lt_min hr hd, (min_le_left ..).trans hr1, ?_⟩
      intro a ha x hx y hy
      rcases List.mem_cons.mp ha with h|h
      · subst a
        apply hdU
        apply Metric.mem_thickening_iff.mpr
        refine ⟨s x, ⟨x,hx,rfl⟩, ?_⟩
        simpa [Prod.dist_eq, s, Real.dist_eq] using (lt_of_lt_of_le hy (min_le_right r d))
      · exact hqr a h x hx y (hy.trans_le (min_le_left ..))
  obtain ⟨r,hr,hr1,ht⟩ := ht
  let e : ℝ := r/2
  have he : 0 < e := by dsimp [e]; linarith
  have her : e < r := by dsimp [e]; linarith
  let n : ℝ := 2/e
  let f : ℝ → ℝ := fun x => 1 + e * Real.sin (n*x)
  have hb (x : ℝ) : |f x - 1| ≤ e := by
    simp only [f, add_sub_cancel_left, abs_mul, abs_of_pos he]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (n*x)) he.le
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · dsimp [f]; fun_prop
  · intro x
    have := (abs_le.mp (hb x)).1
    linarith
  · intro p hp x hx
    exact ht p hp x hx (f x) ((hb x).trans_lt her)
  · have hn : HasDerivAt (fun x : ℝ => n*x) n 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul n
    have hd := ((hn.sin).const_mul e).const_add 1
    have hfd : HasDerivAt f (e*n) 0 := by simpa [f] using hd
    rw [hfd.deriv]
    have hen : e*n = 2 := by dsimp [n]; field_simp
    norm_num [hen]
