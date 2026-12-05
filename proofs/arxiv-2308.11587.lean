import OMAStatements.S_arxiv_2308_11587

open OMA.S_arxiv_2308_11587

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_11587.main := by
  classical
  intro V _ k ell m _ _ _ _ _ C _ hsm
  rcases eq_or_ne m 0 with rfl | hm
  · exact ⟨fun _ => false, fun i => i.elim0⟩
  have cnt (D : Clause V k ell) : Fintype.card {c : V → Bool // Fails D c} ≤ 2 ^ (Fintype.card V - k + ell) := by
    let rep (j : Fin ell) : Fin k := (D.covers j).choose
    have hr (j : Fin ell) : D.part (rep j) = j := (D.covers j).choose_spec
    let enc (c : {c : V → Bool // Fails D c}) : Fin ell ⊕ {v : V // v ∉ Set.range D.position} → Bool :=
      Sum.elim (fun j => c.1 (D.position (rep j))) fun v => c.1 v.1
    have hinj : Function.Injective enc := fun f g h => Subtype.ext <| funext fun v => by
      by_cases hv : v ∈ Set.range D.position
      · obtain ⟨i, rfl⟩ := hv
        exact (f.2 _ _ (hr _).symm).trans ((congrFun h (.inl _)).trans (g.2 _ _ (hr _)))
      · exact congrFun h (.inr ⟨v, hv⟩)
    have hrng : Fintype.card (Set.range D.position) = k := by
      simpa using (Fintype.card_congr (Equiv.ofInjective D.position D.position.injective)).symm
    have hcd := Fintype.card_le_of_injective enc hinj
    rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_subtype_compl, hrng] at hcd
    simpa [Nat.add_comm] using hcd
  let i0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
  have hk : k ≤ Fintype.card V := by simpa using Fintype.card_le_of_injective (C i0).position (C i0).position.injective
  have hell : ell ≤ k := by simpa using Fintype.card_le_of_surjective (C i0).part (C i0).covers
  by_contra! hno
  let enc (f : V → Bool) : Σ i : Fin m, {g : V → Bool // Fails (C i) g} := ⟨(hno f).choose, f, (hno f).choose_spec⟩
  have hc : 2 ^ Fintype.card V ≤ ∑ i : Fin m, Fintype.card {g : V → Bool // Fails (C i) g} := by
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective enc fun _ _ h => congrArg (·.2.1) h
  have hlt : ∑ i : Fin m, Fintype.card {g : V → Bool // Fails (C i) g} < 2 ^ Fintype.card V :=
    calc _ ≤ ∑ _ : Fin m, 2 ^ (Fintype.card V - k + ell) := Finset.sum_le_sum fun i _ => cnt (C i)
      _ = m * 2 ^ (Fintype.card V - k + ell) := by simp
      _ < 2 ^ (k - ell) * 2 ^ (Fintype.card V - k + ell) := Nat.mul_lt_mul_of_pos_right hsm (by positivity)
      _ = 2 ^ Fintype.card V := by rw [← pow_add]; congr 1; omega
  exact hc.not_gt hlt
