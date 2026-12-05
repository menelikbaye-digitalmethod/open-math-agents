import OMAStatements.S_arxiv_2502_04540

-- Reduction arxiv-2502.04540.R1 of Cops and robbers for hyperbolic and virtually free groups
-- Credit: @goncalomsdias
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Sketch. Split the conjunction into the weak and the strong dichotomy, each stated for groups
-- in `Type`. main transfers an arbitrary-universe finitely presented group G to a presented group
-- PresentedGroup s with s ⊆ FreeGroup (Fin n) (Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup).
-- The Cayley graphs are isomorphic, and the weak and strong games are invariant under graph
-- isomorphism (moves, walks, positions and distances are transported along the isomorphism;
-- proved below).
--   H1 (weak dichotomy, known): every finitely presented group has weak cop number 1 or ∞.
--       Esperet, Gahlawat, Giocanti, "Coarse cops and robber in graphs and groups",
--       European J. Combin. 135 (2026) 104356. For Cayley graphs this also follows from Lehner,
--       "On weak cop numbers of transitive graphs", arXiv:2502.19724, since Cayley graphs of a
--       finitely generated group are connected and vertex-transitive.
--   H2 (strong dichotomy): open (Conjecture 6.3 of arXiv:2502.04540, strong part).

namespace OMA.R_arxiv_2502_04540_R1

open OMA.S_arxiv_2502_04540

/-- The weak cop-number dichotomy for finitely presented groups (in `Type`). -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Group.IsFinitelyPresented G] (S : Finset G),
    Subgroup.closure (S : Set G) = ⊤ →
      (WeakWin (cayleyGraph S) 1 ∨ ¬ ∃ k, WeakWin (cayleyGraph S) k)

/-- The strong cop-number dichotomy for finitely presented groups (in `Type`). -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Group.IsFinitelyPresented G] (S : Finset G),
    Subgroup.closure (S : Set G) = ⊤ →
      (StrongWin (cayleyGraph S) 1 ∨ ¬ ∃ k, StrongWin (cayleyGraph S) k)

section transfer

variable {V W : Type*} {Γ : SimpleGraph V} {Δ : SimpleGraph W}

theorem dist_iso (e : Γ ≃g Δ) (x y : V) : Δ.dist (e x) (e y) = Γ.dist x y := by
  by_cases h : Γ.Reachable x y
  · have h' : Δ.Reachable (e x) (e y) := h.map e.toHom
    apply le_antisymm
    · obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
      calc Δ.dist (e x) (e y) ≤ (p.map e.toHom).length := SimpleGraph.dist_le _
        _ = Γ.dist x y := by rw [SimpleGraph.Walk.length_map, hp]
    · obtain ⟨q, hq⟩ := h'.exists_walk_length_eq_dist
      have := SimpleGraph.dist_le (q.map e.symm.toHom)
      rw [SimpleGraph.Walk.length_map, hq] at this
      simpa using this
  · have h' : ¬ Δ.Reachable (e x) (e y) := fun hr => h (by simpa using hr.map e.symm.toHom)
    rw [SimpleGraph.dist_eq_zero_of_not_reachable h, SimpleGraph.dist_eq_zero_of_not_reachable h']

theorem position_map (f : Γ →g Δ) (start : V) (moves : ℕ → Move Γ) (t : ℕ) :
    position (f start)
        (fun t => (⟨f (moves t).departure, f (moves t).arrival, (moves t).walk.map f⟩ : Move Δ)) t
      = f (position start moves t) := by
  cases t <;> rfl

theorem legal_map (f : Γ →g Δ) {sp : ℕ} {start : V} {moves : ℕ → Move Γ}
    (h : LegalMoves sp start moves) :
    LegalMoves sp (f start)
      (fun t => (⟨f (moves t).departure, f (moves t).arrival, (moves t).walk.map f⟩ : Move Δ)) := by
  intro t
  refine ⟨?_, ?_⟩
  · rw [position_map]; exact congrArg f (h t).1
  · simpa [SimpleGraph.Walk.length_map] using (h t).2

theorem win_iso (e : Γ ≃g Δ) {k : ℕ} {base : V} {cs rs reach R : ℕ}
    (h : HasWinningStrategy Γ k base cs rs reach R) :
    HasWinningStrategy Δ k (e base) cs rs reach R := by
  obtain ⟨s, hs⟩ := h
  let s' : CopStrategy Δ k := ⟨fun i => e (s.initial i), fun st hist i =>
    (⟨e (s.move (e.symm st) (hist.map fun m =>
        (⟨e.symm m.departure, e.symm m.arrival, m.walk.map e.symm.toHom⟩ : Move Γ)) i).departure,
      e (s.move (e.symm st) (hist.map fun m =>
        (⟨e.symm m.departure, e.symm m.arrival, m.walk.map e.symm.toHom⟩ : Move Γ)) i).arrival,
      (s.move (e.symm st) (hist.map fun m =>
        (⟨e.symm m.departure, e.symm m.arrival, m.walk.map e.symm.toHom⟩ : Move Γ)) i).walk.map
          e.toHom⟩ : Move Δ)⟩
  refine ⟨s', ?_⟩
  intro start' robber' hleg'
  let robber : ℕ → Move Γ := fun t =>
    ⟨e.symm (robber' t).departure, e.symm (robber' t).arrival, (robber' t).walk.map e.symm.toHom⟩
  have hleg : LegalMoves rs (e.symm start') robber := legal_map e.symm.toHom hleg'
  obtain ⟨hcops, hcap⟩ := hs (e.symm start') robber hleg
  let C : Fin k → ℕ → Move Γ := fun i t => s.move (e.symm start') ((List.range t).map robber) i
  have hfun : (fun (i : Fin k) (t : ℕ) => s'.move start' ((List.range t).map robber') i)
      = fun i t => (⟨e (C i t).departure, e (C i t).arrival, (C i t).walk.map e.toHom⟩ : Move Δ) := by
    funext i t
    have hl : ((List.range t).map robber').map (fun m =>
        (⟨e.symm m.departure, e.symm m.arrival, m.walk.map e.symm.toHom⟩ : Move Γ))
        = (List.range t).map robber := by
      rw [List.map_map]; rfl
    show (⟨e (s.move (e.symm start') (((List.range t).map robber').map fun m =>
        (⟨e.symm m.departure, e.symm m.arrival, m.walk.map e.symm.toHom⟩ : Move Γ)) i).departure,
      e (s.move (e.symm start') (((List.range t).map robber').map fun m =>
        (⟨e.symm m.departure, e.symm m.arrival, m.walk.map e.symm.toHom⟩ : Move Γ)) i).arrival,
      (s.move (e.symm start') (((List.range t).map robber').map fun m =>
        (⟨e.symm m.departure, e.symm m.arrival, m.walk.map e.symm.toHom⟩ : Move Γ)) i).walk.map
          e.toHom⟩ : Move Δ) = _
    rw [hl]
  have hpos : ∀ t, position start' robber' t = e (position (e.symm start') robber t) := by
    intro t
    cases t with
    | zero => simp [position]
    | succ t => simp [position, robber]
  intro cops
  have hc : cops = fun i t =>
      (⟨e (C i t).departure, e (C i t).arrival, (C i t).walk.map e.toHom⟩ : Move Δ) := hfun
  rw [hc]
  refine ⟨fun i => legal_map e.toHom (hcops i), ?_⟩
  rcases hcap with ⟨t, i, hc⟩ | ⟨T, hT⟩
  · left
    refine ⟨t, i, ?_⟩
    rcases hc with ⟨x, hx, hd⟩ | ⟨x, hx, hd⟩
    · left
      refine ⟨e x, ?_, ?_⟩
      · show e x ∈ ((C i t).walk.map e.toHom).support
        rw [SimpleGraph.Walk.support_map]; exact List.mem_map_of_mem hx
      · rw [hpos, dist_iso]; exact hd
    · right
      have hx' : x ∈ ((robber' t).walk.map e.symm.toHom).support := hx
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hx'
      obtain ⟨y, hy, rfl⟩ := hx'
      refine ⟨y, hy, ?_⟩
      have hd' : Γ.dist (C i t).arrival (e.symm y) ≤ reach := hd
      rw [← dist_iso e, RelIso.apply_symm_apply] at hd'
      exact hd'
  · right
    refine ⟨T, fun t ht x hx => ?_⟩
    have hx' : e.symm x ∈ (robber t).walk.support := by
      show e.symm x ∈ ((robber' t).walk.map e.symm.toHom).support
      rw [SimpleGraph.Walk.support_map]; exact List.mem_map_of_mem hx
    have := hT t ht _ hx'
    rwa [← dist_iso e, RelIso.apply_symm_apply] at this

theorem weakWin_iso (e : Γ ≃g Δ) {k : ℕ} (h : WeakWin Γ k) : WeakWin Δ k := by
  refine ⟨h.1, fun base => ?_⟩
  obtain ⟨cs, reach, hcs, hr, hw⟩ := h.2 (e.symm base)
  refine ⟨cs, reach, hcs, hr, fun rs R hrs hR => ?_⟩
  simpa using win_iso e (hw rs R hrs hR)

theorem strongWin_iso (e : Γ ≃g Δ) {k : ℕ} (h : StrongWin Γ k) : StrongWin Δ k := by
  refine ⟨h.1, fun base => ?_⟩
  obtain ⟨cs, hcs, hw⟩ := h.2 (e.symm base)
  refine ⟨cs, hcs, fun rs hrs => ?_⟩
  obtain ⟨reach, hr, hR⟩ := hw rs hrs
  exact ⟨reach, hr, fun R hRpos => by simpa using win_iso e (hR R hRpos)⟩

end transfer

theorem cayley_iso {G H : Type*} [Group G] [Group H] (e : G ≃* H) (S : Finset G) :
    Nonempty (cayleyGraph S ≃g cayleyGraph (S.map e.toEquiv.toEmbedding)) :=
  ⟨{ toEquiv := e.toEquiv
     map_rel_iff' := by
      intro x y
      simp only [cayleyGraph, Finset.mem_map_equiv, MulEquiv.toEquiv_eq_coe]
      simp [← map_inv, ← map_mul] }⟩

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2502_04540.main := by
  intro h1 h2 G _ _ S hS
  obtain ⟨n, s, hs, ⟨e⟩⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (G := G)
  have : Group.IsFinitelyPresented (PresentedGroup s) := Group.IsFinitelyPresented.equiv e
  set S' := S.map e.toEquiv.toEmbedding
  have hS' : Subgroup.closure (S' : Set (PresentedGroup s)) = ⊤ := by
    have : (S' : Set (PresentedGroup s)) = (e : G →* PresentedGroup s) '' (S : Set G) := by
      ext x; simp [S']
    rw [this, ← MonoidHom.map_closure, hS]
    exact Subgroup.map_top_of_surjective _ e.surjective
  obtain ⟨iso⟩ := cayley_iso e S
  refine ⟨?_, ?_⟩
  · rcases h1 (PresentedGroup s) S' hS' with hw | hw
    · exact Or.inl (weakWin_iso iso.symm hw)
    · exact Or.inr fun ⟨k, hk⟩ => hw ⟨k, weakWin_iso iso hk⟩
  · rcases h2 (PresentedGroup s) S' hS' with hw | hw
    · exact Or.inl (strongWin_iso iso.symm hw)
    · exact Or.inr fun ⟨k, hk⟩ => hw ⟨k, strongWin_iso iso hk⟩

end OMA.R_arxiv_2502_04540_R1
