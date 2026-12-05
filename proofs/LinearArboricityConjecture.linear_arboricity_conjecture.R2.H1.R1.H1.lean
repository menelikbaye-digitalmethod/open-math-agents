import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1

-- Step LinearArboricityConjecture.linear_arboricity_conjecture.R2.H1.R1.H1: hypothesis H1 of reduction LinearArboricityConjecture.linear_arboricity_conjecture.R2.H1.R1
-- Credit: @dogaozden

open SimpleGraph LinearArboricityConjecture

theorem OMA.TwoRegular.closed {W : Type} (H F : SimpleGraph W) (hF : F ≤ H)
    (hH : ∀ v, (H.neighborSet v).ncard = 2) (hfin : ∀ v, (H.neighborSet v).Finite)
    {v : W} (c : F.Walk v v) (hc : c.IsCycle) {x y : W} (hx : x ∈ c.support) (hxy : H.Adj x y) :
    c.toSubgraph.Adj x y := by
  have hsub : c.toSubgraph.neighborSet x ⊆ H.neighborSet x := by
    intro y hy
    exact hF (c.toSubgraph.adj_sub hy)
  have h2 := hc.ncard_neighborSet_toSubgraph_eq_two hx
  have heq : c.toSubgraph.neighborSet x = H.neighborSet x :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [hH x, h2]) (hfin x)
  have : y ∈ H.neighborSet x := hxy
  rw [← heq] at this
  exact this

theorem OMA.solution :
    OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1.H1 := by
  intro W _ H _ hdeg
  classical
  letI : LinearOrder W := LinearOrder.lift' (Fintype.equivFin W) (Fintype.equivFin W).injective
  have hH : ∀ v, (H.neighborSet v).ncard = 2 := by
    intro v
    rw [← H.coe_neighborFinset v, Set.ncard_coe_finset, card_neighborFinset_eq_degree, hdeg]
  have hfin : ∀ v, (H.neighborSet v).Finite := fun v => Set.toFinite _
  let comp : W → Finset W := fun x => Finset.univ.filter (fun y => H.Reachable x y)
  have hcomp_ne : ∀ x, (comp x).Nonempty := fun x => ⟨x, by simp [comp]⟩
  let rep : W → W := fun x => (comp x).min' (hcomp_ne x)
  have hrep_reach : ∀ x, H.Reachable x (rep x) := by
    intro x
    have := (comp x).min'_mem (hcomp_ne x)
    simpa [comp] using this
  have hrep_le : ∀ x y, H.Reachable x y → rep x ≤ y :=
    fun x y h => (comp x).min'_le y (by simp [comp, h])
  have hrep_eq : ∀ x y, H.Reachable x y → rep x = rep y := by
    intro x y h
    apply le_antisymm
    · exact hrep_le x _ (h.trans (hrep_reach y))
    · exact hrep_le y _ (h.symm.trans (hrep_reach x))
  have hnbr_ne : ∀ x, (H.neighborFinset x).Nonempty := by
    intro x
    rw [← Finset.card_pos, card_neighborFinset_eq_degree, hdeg]
    norm_num
  let sm : W → W := fun x => (H.neighborFinset x).min' (hnbr_ne x)
  have hsm_adj : ∀ x, H.Adj x (sm x) := by
    intro x
    have := (H.neighborFinset x).min'_mem (hnbr_ne x)
    simpa using this
  let D1 : SimpleGraph W :=
    { Adj := fun u v => H.Adj u v ∧ ((u = rep u ∧ v = sm u) ∨ (v = rep v ∧ u = sm v))
      symm := by
        constructor
        intro u v h
        exact ⟨h.1.symm, h.2.symm⟩
      loopless := by
        constructor
        intro u h
        exact H.loopless.irrefl u h.1 }
  have hD1 : ∀ u v, D1.Adj u v ↔ H.Adj u v ∧ ((u = rep u ∧ v = sm u) ∨ (v = rep v ∧ u = sm v)) :=
    fun u v => Iff.rfl
  have huniq : ∀ v a b, D1.Adj v a → D1.Adj v b → a = b := by
    intro v a b ha hb
    rw [hD1] at ha hb
    have ra : rep a = rep v := (hrep_eq v a ha.1.reachable).symm
    have rb : rep b = rep v := (hrep_eq v b hb.1.reachable).symm
    have nva : v ≠ a := H.ne_of_adj ha.1
    have nvb : v ≠ b := H.ne_of_adj hb.1
    rcases ha.2 with ⟨hv, ha'⟩ | ⟨ha', hv⟩ <;> rcases hb.2 with ⟨hv', hb'⟩ | ⟨hb', hv'⟩
    · rw [ha', hb']
    · exact absurd (by rw [hb', rb, ← hv]) nvb.symm
    · exact absurd (by rw [ha', ra, ← hv']) nva.symm
    · rw [ha', hb', ra, rb]
  let D : Fin 2 → SimpleGraph W := ![H \ D1, D1]
  refine ⟨D, ?_, ?_⟩
  · intro i
    have hle : D i ≤ H := by
      fin_cases i
      · exact sdiff_le
      · intro u v h; exact h.1
    refine ⟨⟨?_, ?_⟩, hle⟩
    · intro v c hc
      fin_cases i
      · -- `H \ D1`: the cycle would contain the removed edge of its component
        have hcl : ∀ x y, x ∈ c.support → H.Adj x y → y ∈ c.support := by
          intro x y hx hxy
          have := OMA.TwoRegular.closed H _ hle hH hfin c hc hx hxy
          exact c.mem_verts_toSubgraph.mp (c.toSubgraph.edge_vert this.symm)
        have hreach : ∀ {a b : W} (p : H.Walk a b), a ∈ c.support → b ∈ c.support := by
          intro a b p
          induction p with
          | nil => exact id
          | cons h p ih => exact fun ha => ih (hcl _ _ ha h)
        obtain ⟨p⟩ := hrep_reach v
        have hr : rep v ∈ c.support := hreach p c.start_mem_support
        have hadj := OMA.TwoRegular.closed H _ hle hH hfin c hc hr (hsm_adj (rep v))
        have h0 := c.toSubgraph.adj_sub hadj
        simp only [D, Matrix.cons_val_zero, sdiff_adj] at h0
        apply h0.2
        rw [hD1]
        refine ⟨hsm_adj (rep v), Or.inl ⟨?_, ?_⟩⟩
        · exact (hrep_eq _ _ (hrep_reach v))
        · rfl
      · -- `D1` is a matching
        have h2 := hc.ncard_neighborSet_toSubgraph_eq_two c.start_mem_support
        obtain ⟨a, b, hab, hs⟩ := Set.ncard_eq_two.mp h2
        have ha : c.toSubgraph.Adj v a := by
          show a ∈ c.toSubgraph.neighborSet v; rw [hs]; simp
        have hb : c.toSubgraph.Adj v b := by
          show b ∈ c.toSubgraph.neighborSet v; rw [hs]; simp
        exact hab (huniq v a b (c.toSubgraph.adj_sub ha) (c.toSubgraph.adj_sub hb))
    · intro v
      have hsub : (D i).neighborSet v ⊆ H.neighborSet v := fun y hy => hle hy
      calc ((D i).neighborSet v).ncard ≤ (H.neighborSet v).ncard :=
            Set.ncard_le_ncard hsub (hfin v)
        _ = 2 := hH v
  · intro u v
    constructor
    · intro h
      by_cases h1 : D1.Adj u v
      · refine ⟨1, h1, ?_⟩
        intro j hj
        fin_cases j
        · simp only [D, Matrix.cons_val_zero, sdiff_adj] at hj
          exact absurd h1 hj.2
        · rfl
      · refine ⟨0, ?_, ?_⟩
        · simp only [D, Matrix.cons_val_zero, sdiff_adj]
          exact ⟨h, h1⟩
        · intro j hj
          fin_cases j
          · rfl
          · exact absurd hj h1
    · rintro ⟨i, hi, _⟩
      fin_cases i
      · simp only [D, Matrix.cons_val_zero, sdiff_adj] at hi
        exact hi.1
      · exact hi.1
