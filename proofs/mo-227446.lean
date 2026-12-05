import OMAStatements.S_mo_227446

open OMA.S_mo_227446 SimpleGraph in
theorem OMA.solution : type_of% @OMA.S_mo_227446.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro V W G H f
    have lift (h : ∀ u v, G.Reachable u v → H.Reachable (f u) (f v)) :
        ∃ g, onComponents G H f g :=
      ⟨Quot.lift (fun v => H.connectedComponentMk (f v))
        (fun u v e => ConnectedComponent.sound (h u v e)), fun _ => rfl⟩
    have preserves {g} (hg : onComponents G H f g) (u v) (e : G.Reachable u v) :
        H.Reachable (f u) (f v) := by
      apply ConnectedComponent.exact
      rw [← hg u, ← hg v, ConnectedComponent.sound e]
    refine ⟨⟨lift, fun ⟨g,hg⟩ => preserves hg⟩, ?_⟩
    constructor
    · intro h
      obtain ⟨g,hg⟩ := lift (fun u v => (h u v).1)
      refine ⟨g,hg,?_⟩
      apply ConnectedComponent.ind₂
      intro u v e
      apply ConnectedComponent.sound
      apply (h u v).2
      exact ConnectedComponent.exact (by simpa only [hg u,hg v] using e)
    · rintro ⟨g,hg,inj⟩ u v
      refine ⟨preserves hg u v, fun e => ConnectedComponent.exact (inj ?_)⟩
      rw [hg u,hg v,ConnectedComponent.sound e]
  · intro n
    let p (x : ℝ) := if x = 0 then 0 else Real.exp x
    have nonneg x : 0 ≤ p x := by unfold p; split_ifs <;> positivity
    have zero x : p x = 0 ↔ x = 0 := by simp [p, Real.exp_ne_zero]
    have inj : Function.Injective p := by
      intro x y e
      by_cases hx : x = 0
      · simpa [hx, (zero y).1 (e.symm.trans ((zero x).2 hx))]
      have hy : y ≠ 0 := by simpa [← zero y, ← e, zero x] using hx
      exact Real.exp_injective (by simpa [p,hx,hy] using e)
    refine ⟨fun v i => p (v i), fun u v e => funext (fun i => inj (congrFun e i)), ?_⟩
    intro u v
    rw [dotProduct, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (nonneg _) (nonneg _)),
      Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    simp [mul_eq_zero,zero,or_comm]
  · intro n
    constructor
    · rintro ⟨T,h⟩
      let F : (Fin n → ℝ) →ₗ[ℝ] ℝ := (dotProductBilin ℝ ℝ (T fun _ => 1)).comp T
      have hinj : Function.Injective F := (injective_iff_map_eq_zero F).2 (by
        intro v e
        have hsum := (h v (fun _ => 1)).1 e
        ext i
        have hi := (Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))).1 hsum i (Finset.mem_univ i)
        simpa using hi)
      simpa using LinearMap.finrank_le_finrank_of_injective hinj
    · intro hn
      interval_cases n
      · exact ⟨LinearMap.id, by simp [respectsSupport,dotProduct]⟩
      · exact ⟨LinearMap.id, by
          intro u v
          simp [dotProduct,mul_eq_zero,or_comm]⟩
