import OMAStatements.S_mo_308953

open OMA.S_mo_308953

theorem OMA.solution : type_of% @OMA.S_mo_308953.main := by
  intro X _ A
  refine ⟨?_, fun h x f hf h01 y hy z hz => ?_⟩
  · rintro h x U V ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ hd hc
    have hn0 (y) : u y ^ 2 + v y ^ 2 ≠ 0 := fun hz =>
      Set.disjoint_left.1 hd (by show u y = 0; nlinarith [sq_nonneg (u y), sq_nonneg (v y)])
        (by show v y = 0; nlinarith [sq_nonneg (u y), sq_nonneg (v y)])
    let f (y : X) := u y ^ 2 / (u y ^ 2 + v y ^ 2)
    have hf : Continuous f := (hu.pow 2).div ((hu.pow 2).add (hv.pow 2)) hn0
    have hl {y} (hy : u y = 0) : f y = 0 := by simp [f, hy]
    have hr {y} (hy : v y = 0) : f y = 1 := by
      simp only [f, hy, zero_pow two_ne_zero, add_zero]
      exact div_self (by simpa [hy] using hn0 y)
    by_contra! hn
    obtain ⟨y, hy, hyu⟩ := Set.not_subset.1 hn.1
    obtain ⟨z, hz, hzv⟩ := Set.not_subset.1 hn.2
    have e := h x f hf (fun w hw => (hc hw).imp hl hr) y hy z hz
    rw [hr ((hc hy).resolve_left hyu), hl ((hc hz).resolve_right hzv)] at e
    norm_num at e
  · rcases h x {w | f w = 0} {w | f w = 1} ⟨f, hf, rfl⟩
      ⟨fun w => f w - 1, hf.sub continuous_const, Set.ext fun _ => sub_eq_zero.symm⟩
      (Set.disjoint_left.2 fun _ (h0 : f _ = 0) (h1 : f _ = 1) => by linarith) h01 with h0 | h1
    · exact (h0 hy : f y = 0).trans (h0 hz).symm
    · exact (h1 hy : f y = 1).trans (h1 hz).symm
