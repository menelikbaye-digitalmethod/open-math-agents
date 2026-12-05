import OMAStatements.S_mo_149809

open OMA.S_mo_149809
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_149809.main := by
  intro R M ι _ _ _ _ P
  classical
  let N := ⨅ i, P i
  let q := LinearMap.pi (fun i => (P i).mkQ)
  have hker : LinearMap.ker q = N := by
    change LinearMap.ker (LinearMap.pi (fun i => (P i).mkQ)) = _
    simp only [LinearMap.ker_pi, Submodule.ker_mkQ, N]
  let f := N.liftQ q hker.ge
  have hf (x : M) (i : ι) : f (N.mkQ x) i = (P i).mkQ x := rfl
  have zero_iff (i : ι) (x : M) : (P i).mkQ x = 0 ↔ x ∈ P i :=
    Submodule.Quotient.mk_eq_zero (P i)
  constructor
  · intro h
    have injective : Function.Injective f := by
      apply LinearMap.ker_eq_bot.mp
      rw [LinearMap.ker_eq_bot']
      intro a ha
      obtain ⟨x, rfl⟩ := N.mkQ_surjective a
      apply (Submodule.Quotient.mk_eq_zero N).mpr
      apply (Submodule.mem_iInf P).mpr
      intro i
      exact (zero_iff i x).mp ((hf x i).symm.trans (congrFun ha i))
    have surjective : Function.Surjective f := by
      intro a
      have reps (i : ι) : ∃ x, x ∈ otherIntersection P i ∧ (P i).mkQ x = a i := by
        obtain ⟨z, hz⟩ := (P i).mkQ_surjective (a i)
        have hzmem : z ∈ P i ⊔ otherIntersection P i := h i ▸ Submodule.mem_top
        obtain ⟨u, hu, x, hx, rfl⟩ := Submodule.mem_sup.mp hzmem
        refine ⟨x, hx, ?_⟩
        simpa only [map_add, (zero_iff i u).mpr hu, zero_add] using hz
      choose x hx hqa using reps
      refine ⟨N.mkQ (∑ j, x j), ?_⟩
      funext i
      rw [hf, map_sum, Finset.sum_eq_single i]
      · exact hqa i
      · intro j _ hji
        exact (zero_iff i (x j)).mpr ((Submodule.mem_iInf _).mp (hx j) ⟨i, hji.symm⟩)
      · simp
    exact ⟨LinearEquiv.ofBijective f ⟨injective, surjective⟩, fun x => funext (hf x)⟩
  · rintro ⟨e, he⟩ i
    apply top_unique
    intro z _
    let a : (j : ι) → M ⧸ P j := Pi.single i ((P i).mkQ z)
    obtain ⟨w, hw⟩ := e.surjective a
    obtain ⟨x, rfl⟩ := N.mkQ_surjective w
    have values (j : ι) : (P j).mkQ x = a j := by
      exact congrFun ((he x).symm.trans hw) j
    have hxi : (P i).mkQ x = (P i).mkQ z := by
      simpa only [a, Pi.single_eq_same] using values i
    refine Submodule.mem_sup.mpr ⟨z - x, ?_, x, ?_, sub_add_cancel z x⟩
    · exact (zero_iff i (z - x)).mp (by rw [map_sub, hxi, sub_self])
    · apply (Submodule.mem_iInf _).mpr
      intro j
      exact (zero_iff j.val x).mp (by simpa only [a, Pi.single_eq_of_ne j.property] using values j.val)
