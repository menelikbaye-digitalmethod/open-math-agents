import FormalConjectures.Wikipedia.MeynielConjecture

/-! Pure path-uniqueness proof that a finite tree has cop number 1: the cop starts at a root `c0`
and advances along the unique path from `c0` to the robber, preserving the invariant that the cop
lies on the unique path from `c0` to the robber while increasing its depth by 1 each round. -/

open SimpleGraph

theorem OMA.solution : type_of% @MeynielConjecture.meyniel_conjecture.variants.tree := by
  classical
  intro V _ ⟨c0⟩ G hc ha
  have huniq : ∀ {u v : V} (p q : G.Walk u v), p.IsPath → q.IsPath → p = q := fun p q hp hq =>
    congrArg Subtype.val ((ha.subsingleton_path _ _).elim ⟨p, hp⟩ ⟨q, hq⟩)
  have hwins : ∀ n c r (p : G.Walk c0 r) (hp : p.IsPath) (hm : c ∈ p.support),
      Fintype.card V ≤ n + (p.takeUntil c hm).length + 1 →
      MeynielConjecture.CopsCatchWithin G 1 n (fun _ => c) r := by
    intro n; induction n with
    | zero =>
      intro c r p hp hm hn
      have h1 : p.length + 1 ≤ Fintype.card V := by
        rw [← Walk.length_support]; exact hp.support_nodup.length_le_card
      have h2 := congrArg Walk.length (p.take_spec hm)
      rw [Walk.length_append] at h2
      exact ⟨0, Walk.eq_of_length_eq_zero (by omega : (p.dropUntil c hm).length = 0)⟩
    | succ n ih =>
      intro c r p hp hm hn
      by_cases hcr : c = r; · exact .inl ⟨0, hcr⟩
      cases hq : p.dropUntil c hm with
      | nil => exact absurd rfl hcr
      | @cons _ c' _ hadj q =>
        have hspec := p.take_spec hm
        rw [hq] at hspec
        have hc'm : c' ∈ p.support := by
          rw [← hspec, Walk.support_append]
          exact List.mem_append_right _ (by simp)
        have hdepth : (p.takeUntil c' hc'm).length = (p.takeUntil c hm).length + 1 := by
          have hsub : (p.takeUntil c hm).concat hadj = p.takeUntil c' hc'm :=
            huniq _ _ ((hp.takeUntil hm).concat (fun hc' => by
              have hnd := hp.support_nodup
              rw [← hspec, Walk.support_append] at hnd
              exact (List.nodup_append.mp hnd).2.2 c' hc' c' (by simp) rfl) hadj) (hp.takeUntil hc'm)
          rw [← hsub, Walk.length_concat]
        refine .inr ⟨fun _ => c', fun _ => .inr hadj, ?_⟩
        by_cases hc'r : c' = r; · exact .inl ⟨0, hc'r⟩
        refine .inr fun r' hs => ?_
        rcases hs with rfl | hrr
        · exact ih c' r p hp hc'm (by omega)
        · by_cases hr' : r' ∈ p.support
          · have hdrop : p.dropUntil r' hr' = Walk.cons hrr.symm .nil :=
              huniq _ _ (hp.dropUntil hr') (Walk.IsPath.cons Walk.IsPath.nil (by simp [hrr.ne']))
            have hmem : c' ∈ (p.takeUntil r' hr').support := by
              have hs := congrArg Walk.support (p.take_spec hr')
              rw [Walk.support_append, hdrop] at hs
              rcases List.mem_append.mp (hs ▸ hc'm) with h1 | h1
              · exact h1
              · simp [hc'r] at h1
            have hteq := huniq _ _ ((hp.takeUntil hr').takeUntil hmem) (hp.takeUntil hc'm)
            exact ih c' r' _ (hp.takeUntil hr') hmem (by rw [hteq]; omega)
          · have hp' : (p.concat hrr).IsPath := hp.concat hr' hrr
            have hmem : c' ∈ (p.concat hrr).support := by
              rw [Walk.support_concat]; exact List.mem_append_left _ hc'm
            have hteq := huniq _ _ (hp'.takeUntil hmem) (hp.takeUntil hc'm)
            exact ih c' r' _ hp' hmem (by rw [hteq]; omega)
  have : Nonempty V := ⟨c0⟩
  exact le_antisymm (Nat.sInf_le ⟨fun _ => c0, fun r => by
    obtain ⟨w⟩ := hc c0 r
    exact ⟨Fintype.card V, hwins _ c0 r w.toPath.1 w.toPath.2 (Walk.start_mem_support _) (by omega)⟩⟩)
    (MeynielConjecture.one_le_copNumber G)
