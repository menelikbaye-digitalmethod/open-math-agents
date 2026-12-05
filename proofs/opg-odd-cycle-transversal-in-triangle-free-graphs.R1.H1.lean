import OMAReductions.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1

/-! Pair the vertex colourings by flipping one endpoint of a fixed edge.
Averaging then gives a colouring with at most half the edges monochromatic. -/

open Finset SimpleGraph

private theorem monochrome_sum {V : Type} [Fintype V] [DecidableEq V] (a b : V) (hab : a ≠ b) :
    2 * (∑ c : V → Bool, if c a = c b then 1 else 0) = Fintype.card (V → Bool) := by
  classical
  let flip : (V → Bool) ≃ (V → Bool) :=
    Function.Involutive.toPerm (fun c v => if v = a then !c v else c v) (by
      intro c
      funext v
      by_cases hv : v = a <;> simp [hv])
  let w (c : V → Bool) : ℕ := if c a = c b then 1 else 0
  have hflip (c : V → Bool) : w c + w (flip c) = 1 := by
    change (if c a = c b then 1 else 0) +
      (if (if a = a then !c a else c a) = (if b = a then !c b else c b) then 1 else 0) = 1
    cases ha : c a <;> cases hb : c b <;> simp [ha, hb, hab.symm]
  have hp : (∑ c, w (flip c)) = ∑ c, w c := flip.sum_comp w
  change 2 * (∑ c, w c) = Fintype.card (V → Bool)
  calc
    2 * (∑ c, w c) = (∑ c, w c) + ∑ c, w (flip c) := by rw [hp, two_mul]
    _ = _ := by rw [← sum_add_distrib]; simp [hflip]

theorem OMA.solution : OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1.H1 := by
  intro V _ G _ hG
  classical
  let bad (c : V → Bool) := G.edgeFinset.filter fun e => (e.map c).IsDiag
  let w (e : Sym2 V) (c : V → Bool) : ℕ := if (e.map c).IsDiag then 1 else 0
  have hbad (c : V → Bool) : (bad c).card = ∑ e ∈ G.edgeFinset, w e c := by
    simp [bad, w]
  have htotal : 2 * (∑ c : V → Bool, (bad c).card) =
      Fintype.card (V → Bool) * G.edgeFinset.card := by
    simp_rw [hbad]
    rw [sum_comm, mul_sum]
    calc
      _ = ∑ e ∈ G.edgeFinset, Fintype.card (V → Bool) := by
        apply sum_congr rfl
        intro e he
        induction e using Sym2.ind with
        | h a b =>
          have hab : a ≠ b := fun h =>
            G.not_isDiag_of_mem_edgeFinset he (Sym2.mk_isDiag_iff.mpr h)
          simpa [w, Sym2.map_mk, Sym2.mk_isDiag_iff] using monochrome_sum a b hab
      _ = _ := by simp [Nat.mul_comm]
  obtain ⟨c, hc⟩ : ∃ c, 2 * (bad c).card ≤ G.edgeFinset.card := by
    by_contra! hno
    have hs : (∑ _c : V → Bool, G.edgeFinset.card) < ∑ c, 2 * (bad c).card :=
      sum_lt_sum_of_nonempty univ_nonempty fun c _ => hno c
    rw [← mul_sum, htotal] at hs
    simp [Nat.mul_comm] at hs
  refine ⟨bad c, ?_, ?_⟩
  · have hn : 2 * (bad c).card ≤ G.edgeSet.ncard := by
      simpa [← Set.ncard_coe_finset] using hc
    have hr : (2 : ℝ) * (bad c).card ≤ (G.edgeSet.ncard : ℝ) := by exact_mod_cast hn
    linarith
  · intro v p _
    have coloring : (G.deleteEdges (bad c : Set (Sym2 V))).Coloring Bool := Coloring.mk c (by
      intro a b hab heq
      obtain ⟨hadj, hnot⟩ := SimpleGraph.deleteEdges_adj.mp hab
      exact hnot (by simp [bad, SimpleGraph.mem_edgeFinset, hadj, heq, Sym2.mk_isDiag_iff]))
    exact (coloring.even_length_iff_congr p).mpr Iff.rfl
