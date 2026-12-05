import OMAReductions.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R1

-- Credit: @Oceanswave

/-!
# Arc-disjoint directed 2-cycles in symmetric regular digraphs

A loopless symmetric `k`-regular digraph `G` on `V` defines a `k`-regular simple graph `H`.
Any vertex and its `k` out-neighbors show `k + 1 ≤ |V|`, so by the handshaking lemma
`H` has at least `(k + 1) * k / 2 = (k + 1).choose 2` edges. Mapping each of `(k + 1).choose 2`
distinct edges `{u, v}` of `H` to the directed `2`-cycle `u → v → u` yields pairwise arc-disjoint
directed cycles in `G`.
-/

open scoped Classical

theorem OMA.solution :
    OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R1.H1 := by
  intro V _ _ hne G _ k hloop hout _ hsym
  let H : SimpleGraph V := { Adj := G.Adj, symm := ⟨fun _ _ h => hsym _ _ h⟩, loopless := ⟨hloop⟩ }
  have hdeg : ∀ v : V, H.degree v = k := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hout v]
    congr 1
    ext w
    rw [H.mem_neighborFinset v w, Finset.mem_filter]
    exact ⟨fun h => ⟨Finset.mem_univ w, h⟩, fun h => h.2⟩
  have hcardV : k + 1 ≤ Fintype.card V := by
    obtain ⟨v₀⟩ := hne
    have hnot : v₀ ∉ Finset.univ.filter (fun w => G.Adj v₀ w) := fun h =>
      hloop v₀ ((Finset.mem_filter).mp h).2
    have hins : (insert v₀ (Finset.univ.filter (fun w => G.Adj v₀ w))).card = k + 1 := by
      rw [Finset.card_insert_of_notMem hnot, hout v₀]
    rw [← hins, ← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ _)
  have hedge : (k + 1).choose 2 ≤ H.edgeFinset.card := by
    have hhand := H.sum_degrees_eq_twice_card_edges
    have hsum : ∑ v : V, H.degree v = Fintype.card V * k := by
      simp_rw [hdeg]
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hmul : (k + 1) * k ≤ 2 * H.edgeFinset.card := by
      calc (k + 1) * k ≤ Fintype.card V * k := Nat.mul_le_mul_right k hcardV
        _ = 2 * H.edgeFinset.card := hsum.symm.trans hhand
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    omega
  let eqv : H.edgeFinset ≃ Fin H.edgeFinset.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe H.edgeFinset)
  let edge : Fin ((k + 1).choose 2) → H.edgeFinset := fun j => eqv.symm (Fin.castLE hedge j)
  let p : Fin ((k + 1).choose 2) → V × V := fun j => (edge j).1.out
  have hmk : ∀ j, s((p j).1, (p j).2) = (edge j).1 := fun j => (edge j).1.out_eq
  have hadj : ∀ j, G.Adj (p j).1 (p j).2 := fun j => by
    have hm : s((p j).1, (p j).2) ∈ H.edgeSet := by
      rw [hmk j]; exact H.mem_edgeFinset.mp (edge j).2
    exact H.mem_edgeSet.mp hm
  have h0 : finRotate 2 0 = 1 := finRotate_of_lt (by omega : 0 < 1)
  have h1 : finRotate 2 1 = 0 := finRotate_last
  have hfin2 : ∀ t : Fin 2, t = 0 ∨ t = 1 := fun ⟨v, hv⟩ => by
    rcases v with _ | _ | _
    · exact Or.inl rfl
    · exact Or.inr rfl
    · omega
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let cyc : ∀ _j : Fin ((k + 1).choose 2), Fin 2 → V :=
    fun j i => if i = 0 then (p j).1 else (p j).2
  have hcyc0 : ∀ j, cyc j 0 = (p j).1 := fun _ => if_pos rfl
  have hcyc1 : ∀ j, cyc j 1 = (p j).2 := fun _ => if_neg h10
  refine ⟨fun _ => 2, cyc, ?_, ?_⟩
  · intro j
    refine ⟨le_rfl, ?_, ?_⟩
    · intro a b hab
      rcases hfin2 a with rfl | rfl <;> rcases hfin2 b with rfl | rfl
      · rfl
      · rw [hcyc0, hcyc1] at hab; exact absurd hab (H.ne_of_adj (hadj j))
      · rw [hcyc1, hcyc0] at hab; exact absurd hab.symm (H.ne_of_adj (hadj j))
      · rfl
    · intro i
      rcases hfin2 i with rfl | rfl
      · rw [h0, hcyc0, hcyc1]; exact hadj j
      · rw [h1, hcyc1, hcyc0]; exact hsym _ _ (hadj j)
  · intro i j hij
    refine (Set.disjoint_left).mpr ?_
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    have hsym2 : ∀ l (t : Fin 2), s(cyc l t, cyc l (finRotate 2 t)) = (edge l).1 := by
      intro l t
      rcases hfin2 t with rfl | rfl
      · rw [h0, hcyc0, hcyc1, hmk l]
      · rw [h1, hcyc1, hcyc0, Sym2.eq_swap, hmk l]
    have heq : (edge j).1 = (edge i).1 := by
      calc (edge j).1 = s(cyc j b, cyc j (finRotate 2 b)) := (hsym2 j b).symm
        _ = s(cyc i a, cyc i (finRotate 2 a)) := congrArg (fun q : V × V => s(q.1, q.2)) hb
        _ = (edge i).1 := hsym2 i a
    have hcast : Fin.castLE hedge j = Fin.castLE hedge i := eqv.symm.injective (Subtype.ext heq)
    exact hij (Fin.ext (congrArg Fin.val hcast).symm)
