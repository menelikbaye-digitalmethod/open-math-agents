import OMAStatements.S_arxiv_2303_08771

open SimpleGraph OMA.S_arxiv_2303_08771

private theorem alt {V : Type} {G : SimpleGraph V} {n : ℕ} (f : V → Fin (n + 1))
    (κ : Fin (n + 1)) : ∀ {u v : V} (p : G.Walk u v),
    (∀ e ∈ p.edges, Sym2.lift ⟨fun a b => f a + f b, fun _ _ => add_comm _ _⟩ e = κ) →
    ∀ x ∈ p.support, f x = f u ∨ f x = κ - f u
  | _, _, .nil, _, _, hx => Or.inl (by rw [List.mem_singleton.mp hx])
  | a, _, .cons (v := w) _ q, hc, x, hx => by
    have hw : f w = κ - f a := eq_sub_of_add_eq' (hc s(a, w) List.mem_cons_self)
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inl rfl
    · rcases alt f κ q (fun e he => hc e (List.mem_cons_of_mem _ he)) x hx with h | h
      · exact Or.inr (h.trans hw)
      · exact Or.inl (by rw [h, hw, sub_sub_cancel])

private theorem woody {V : Type} {G : SimpleGraph V} {k : ℕ} (f : V → Fin k)
    (hf : IsAcyclicColoring G f) : ∃ c : Sym2 V → Fin k, IsStronglyWoody G c := by
  cases k with
  | zero => exact ⟨fun x => f x.out.1, fun u => (f u).elim0⟩
  | succ n =>
    refine ⟨Sym2.lift ⟨fun a b => f a + f b, fun _ _ => add_comm _ _⟩,
      fun u v p hp hl hadj ⟨κ, hκ⟩ => ?_⟩
    have hnot : s(v, u) ∉ p.edges := by
      rcases p with _ | ⟨h, q⟩
      · simp at hl
      · rw [Walk.cons_isPath_iff] at hp
        intro hmem
        rw [Walk.edges_cons, List.mem_cons] at hmem
        rcases hmem with he | he
        · rcases Sym2.eq_iff.mp he with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hadj.ne rfl
          · cases q with
            | nil => simp at hl
            | cons _ r =>
              have hp' := hp.1
              rw [Walk.cons_isPath_iff] at hp'
              exact hp'.2 r.end_mem_support
        · exact hp.2 (q.snd_mem_support_of_mem_edges he)
    refine hf.2 v (.cons hadj.symm p) ((Walk.cons_isCycle_iff _ _).mpr ⟨hp, hnot⟩)
      ⟨f u, κ - f u, fun x hx => ?_⟩
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact alt f κ p hκ _ p.end_mem_support
    · exact alt f κ p hκ x hx

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_08771.main := by
  intro V _ G
  let e := Fintype.equivFin V
  have hne : {k : ℕ | ∃ f : V → Fin k, IsAcyclicColoring G f}.Nonempty := by
    refine ⟨Fintype.card V, e, fun u v h uv => h.ne (e.injective uv), fun u p hp ⟨a, b, hab⟩ => ?_⟩
    cases p with
    | nil => exact hp.ne_nil rfl
    | @cons _ v _ h₁ q =>
      cases q with
      | nil => exact h₁.ne rfl
      | @cons _ w _ h₂ r =>
        rw [Walk.cons_isCycle_iff] at hp
        have huw : u ≠ w := by rintro rfl; exact hp.2 (by simp [Sym2.eq_swap])
        rcases hab u (by simp) with hu | hu <;>
          rcases hab v (by simp) with hv | hv <;>
          rcases hab w (by simp) with hw | hw <;>
          first
          | exact h₁.ne (e.injective (hu.trans hv.symm))
          | exact huw (e.injective (hu.trans hw.symm))
          | exact h₂.ne (e.injective (hv.trans hw.symm))
  obtain ⟨f, hf⟩ := Nat.sInf_mem hne
  exact Nat.sInf_le (woody f hf)
