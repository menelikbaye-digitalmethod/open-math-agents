import OMAStatements.S_arxiv_2104_04626

-- Credit: @Oceanswave
/-! Direct proof of `arxiv-2104.04626`: fixed-point-free maps respecting a locally finite digraph exist iff it has a directed cycle, via Tychonoff compactness on `V → Bool` and minimal cycle negation. -/

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_04626.main := by
  intro V E hfin
  classical
  constructor
  · rintro ⟨F, hresp, hfix⟩
    by_contra hacyc
    have hfinFP : ∀ S : Finset V, ∃ x : V → Bool, ∀ v ∈ S, F x v = x v := fun S => by
      let R : {v // v ∈ S} → {v // v ∈ S} → Prop := fun a b => Relation.TransGen E b.1 a.1
      have : IsTrans {v // v ∈ S} R := ⟨fun _ _ _ h1 h2 => h2.trans h1⟩
      have : Std.Irrefl R := ⟨fun a ha => hacyc ⟨a.1, ha⟩⟩
      let wf : WellFounded R := Finite.wellFounded_of_trans_of_irrefl R
      let g : {v // v ∈ S} → Bool := wf.fix fun v rec => F (fun w => if hw : w ∈ S then if hlt : Relation.TransGen E v.1 w then rec ⟨w, hw⟩ hlt else false else false) v.1
      refine ⟨fun w => if hw : w ∈ S then g ⟨w, hw⟩ else false, fun v hv => ?_⟩
      dsimp only
      rw [dif_pos hv]
      conv_rhs => dsimp only [g]; rw [WellFounded.fix_eq]
      refine hresp v _ _ fun w hEw => ?_
      split_ifs with hw hlt <;> first | rfl | exact (hlt (Relation.TransGen.single hEw)).elim
    let T (S : Finset V) : Set (V → Bool) := ⋂ v ∈ S, {x | F x v = x v}
    have hTcl : ∀ S, IsClosed (T S) := fun S => isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_eq (continuous_discrete_rng.mpr fun b => isOpen_iff_forall_mem_open.mpr fun x hx =>
        ⟨⋂ w ∈ (hfin v).toFinset, (fun y : V → Bool => y w) ⁻¹' {x w},
          fun y hy => (hresp v y x fun w hEw => Set.mem_iInter₂.mp hy w ((hfin v).mem_toFinset.mpr hEw)).trans hx,
          isOpen_biInter_finset fun w _ => (isOpen_discrete {x w}).preimage (continuous_apply w),
          Set.mem_iInter₂.mpr fun _ _ => rfl⟩) (continuous_apply v)
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed T
      (fun S₁ S₂ => ⟨S₁ ∪ S₂, fun y hy => Set.mem_iInter₂.mpr fun v hv => Set.mem_iInter₂.mp hy v (Finset.mem_union_left _ hv),
        fun y hy => Set.mem_iInter₂.mpr fun v hv => Set.mem_iInter₂.mp hy v (Finset.mem_union_right _ hv)⟩)
      (fun S => by obtain ⟨x, hx⟩ := hfinFP S; exact ⟨x, Set.mem_iInter₂.mpr hx⟩) (fun S => (hTcl S).isCompact) hTcl
    exact hfix x (funext fun v => Set.mem_iInter₂.mp (Set.mem_iInter.mp hx {v}) v (Finset.mem_singleton_self v))
  · rintro ⟨v₀, hv₀⟩
    have hwalk : ∀ u v, Relation.TransGen E u v → ∃ (n : ℕ) (p : ℕ → V), p 0 = u ∧ p (n + 1) = v ∧ ∀ i ≤ n, E (p i) (p (i + 1)) := fun u v huv => by
      induction huv using Relation.TransGen.head_induction_on with
      | @single u h => exact ⟨0, fun i => if i = 0 then u else v, rfl, rfl, fun i hi => by rw [Nat.le_zero.mp hi]; exact h⟩
      | @head u _ h _ ih =>
        obtain ⟨n, p, hp0, hlast, hstep⟩ := ih
        exact ⟨n + 1, fun i => match i with | 0 => u | i + 1 => p i, rfl, hlast, fun i hi => by cases i with | zero => simpa [hp0] using h | succ i => exact hstep i (Nat.le_of_succ_le_succ hi)⟩
    have hex : ∃ n : ℕ, ∃ p : ℕ → V, p (n + 1) = p 0 ∧ ∀ i ≤ n, E (p i) (p (i + 1)) :=
      match hwalk v₀ v₀ hv₀ with | ⟨n, p, hp0, hlast, hstep⟩ => ⟨n, p, hlast.trans hp0.symm, hstep⟩
    let n := Nat.find hex
    obtain ⟨p, hwrap, hedge⟩ := Nat.find_spec hex
    have hne : ∀ a b, a < b → b ≤ n → p a ≠ p b := fun a b hab hbn hpab =>
      Nat.find_min hex (show b - a - 1 < n by omega)
        ⟨fun i => p (a + i),
          by dsimp only; rw [show a + (b - a - 1 + 1) = b by omega, add_zero]; exact hpab.symm,
          fun i hi => by dsimp only; rw [← add_assoc]; exact hedge (a + i) (by omega)⟩
    let F : (V → Bool) → V → Bool := fun x v => if h : ∃ i ≤ n, v = p i then if Classical.choose h = 0 then !(x (p 1)) else x (p (Classical.choose h + 1)) else false
    refine ⟨F, fun v x y hxy => ?_, fun x hFx => ?_⟩
    · dsimp only [F]
      split_ifs with h h0
      · obtain ⟨_, h2⟩ := Classical.choose_spec h
        have he : E (p 0) (p 1) := hedge 0 (Nat.zero_le n)
        have hv0 : v = p 0 := h2.trans (congrArg p h0)
        rw [hxy _ (hv0.symm ▸ he)]
      · obtain ⟨h1, h2⟩ := Classical.choose_spec h
        have he : E (p (Classical.choose h)) (p (Classical.choose h + 1)) := hedge _ h1
        exact hxy _ (by convert he using 1)
      · rfl
    · have hpi : ∀ i ≤ n, x (p i) = if i = 0 then !(x (p 1)) else x (p (i + 1)) := fun i hi => by
        have h : ∃ j ≤ n, p i = p j := ⟨i, hi, rfl⟩
        obtain ⟨hj, hij⟩ := Classical.choose_spec h
        have hch : Classical.choose h = i := le_antisymm (not_lt.mp fun hgt => hne _ _ hgt hj hij) (not_lt.mp fun hlt => hne _ _ hlt hi hij.symm)
        simpa only [F, dif_pos h, hch] using (congrFun hFx (p i)).symm
      have hchain : ∀ d ≤ n, x (p 1) = x (p (d + 1)) :=
        Nat.rec (motive := fun d => d ≤ n → x (p 1) = x (p (d + 1))) (fun _ => rfl) fun d ih hd => (ih (by omega)).trans (by simpa [Nat.succ_ne_zero] using hpi (d + 1) hd)
      have hcontra : x (p 1) = !(x (p 1)) := (hchain n le_rfl).trans (by rw [hwrap]; simpa using hpi 0 (Nat.zero_le n))
      cases hx1 : x (p 1) <;> simp [hx1] at hcontra
