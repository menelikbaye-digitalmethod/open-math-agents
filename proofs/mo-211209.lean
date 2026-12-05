import OMAStatements.S_mo_211209

open SimpleGraph OMA.S_mo_211209 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_211209.main) := by
  classical
  rintro ⟨⟨_, _, _, _, _, hg⟩, _⟩
  refine (fun {V} {G : SimpleGraph V} {k u v} (hg : IsGadget G k u v) => ?_) hg
  obtain ⟨_, _, hk, heven, hdistinct⟩ := hg
  obtain ⟨c⟩ := chromaticNumber_le_iff_colorable.mp hk.le
  let a := c u; let b := c v
  let H : SimpleGraph V := {
    Adj x y := G.Adj x y ∧ (c x = a ∨ c x = b) ∧ (c y = a ∨ c y = b)
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
    loopless := ⟨fun _ h => G.irrefl h.1⟩
  }
  have hle : H ≤ G := fun _ _ h => h.1
  have hcol : ∀ {x y} (p : H.Walk x y), (c x = a ∨ c x = b) → ∀ {z}, z ∈ p.support → c z = a ∨ c z = b := by
    intro x y p hx z hz
    induction p with
    | nil => simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz.symm ▸ hx
    | cons h p ih => rw [Walk.support_cons, List.mem_cons] at hz; exact hz.elim (fun e => e.symm ▸ h.2.1) (ih h.2.2)
  by_cases hr : H.Reachable u v
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    have hch : (p.mapLe hle).IsChordless := by
      have hd (i : ℕ) (hi : i ≤ p.length) : H.dist u (p.getVert i) = i := by
        have ht := length_eq_dist_of_subwalk hp (p.isSubwalk_take i)
        rw [Walk.take_length, inf_eq_left.mpr hi] at ht; exact ht.symm
      rw [Walk.isChordless_iff_forall_mem_edges]
      intro x y hx hy hxy
      rw [Walk.support_mapLe_eq_support] at hx hy
      have hxyH : H.Adj x y := ⟨hxy, hcol p (.inl rfl) hx, hcol p (.inl rfl) hy⟩
      obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx
      obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hy
      have hij : i ≠ j := fun h => hxy.ne (congrArg p.getVert h)
      have hdiff := hxyH.diff_dist_adj (u := u)
      rw [hd i hi, hd j hj] at hdiff
      rw [Walk.edges_mapLe_eq_edges, p.mk_mem_edges_iff_exists]
      rcases (by omega : j = i + 1 ∨ i = j + 1) with rfl | rfl
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨j, by omega, Sym2.eq_swap⟩
    have hev : ∀ {x y} (p : H.Walk x y), Even p.length ↔ c x = c y := by
      intro x y p; induction p with
      | nil => simp
      | cons h p ih =>
        have hend := hcol p h.2.2 p.end_mem_support
        have hne := c.valid h.1
        rw [Walk.length_cons, Nat.even_add_one, ih]
        rcases h.2.1 with hx | hx <;> rcases h.2.2 with hy | hy <;> rcases hend with hz | hz <;> grind
    exact hdistinct c ((hev p).mp (by simpa only [Walk.length_mapLe] using heven _ ((p.isPath_of_length_eq_dist hp).mapLe _) hch))
  · let f x := if H.Reachable u x then Equiv.swap a b (c x) else c x
    have hb {x y} (hxy : G.Adj x y) (hx : H.Reachable u x) (hy : ¬ H.Reachable u y) : Equiv.swap a b (c x) ≠ c y := by
      obtain ⟨p⟩ := hx
      have hcx := hcol p (.inl rfl) p.end_mem_support
      have hcy : ¬ (c y = a ∨ c y = b) := fun hc => hy (p.reachable.trans (show H.Adj x y from ⟨hxy, hcx, hc⟩).reachable)
      rcases hcx with hx | hx
      · rw [hx, Equiv.swap_apply_left]; exact fun he => hcy (.inr he.symm)
      · rw [hx, Equiv.swap_apply_right]; exact fun he => hcy (.inl he.symm)
    refine hdistinct (Coloring.mk f fun {x y} hxy => ?_) ?_
    · by_cases hx : H.Reachable u x <;> by_cases hy : H.Reachable u y
      · simpa only [f, if_pos hx, if_pos hy] using (Equiv.swap a b).injective.ne (c.valid hxy)
      · simpa only [f, if_pos hx, if_neg hy] using hb hxy hx hy
      · simpa only [f, if_neg hx, if_pos hy] using (hb hxy.symm hy hx).symm
      · simpa only [f, if_neg hx, if_neg hy] using c.valid hxy
    · change f u = f v
      simp [f, hr, Reachable.refl, a, b]
