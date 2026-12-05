import OMAReductions.R_opg_seymours_self_minor_conjecture_R2_H2_R2

open OMA.S_opg_seymours_self_minor_conjecture

namespace SeymourFinitePieces

/-- Infinitely many disjoint finite pieces of the same positive size attached through a common
finite boundary admit an injective edge-preserving shift that omits a vertex. -/
theorem finitePieces {V : Type*} (G : SimpleGraph V) (F : Finset V) (k : ℕ)
    (p : ℕ × Fin (k+1) ↪ V)
    (outside : ∀ i a, p (i,a) ∉ F)
    (sealedPiece : ∀ i a y, G.Adj (p (i,a)) y → y ∈ F ∨ ∃ b, y = p (i,b)) :
    ∃ s : V ↪ V, (∀ x y, G.Adj x y → G.Adj (s x) (s y)) ∧ ¬ Function.Surjective s := by
  classical
  let colour (i : ℕ) : (Fin (k+1) → Fin (k+1) → Bool) × (Fin (k+1) → F → Bool) :=
    (fun a b => decide (G.Adj (p (i,a)) (p (i,b))),
     fun a b => decide (G.Adj (p (i,a)) b.val))
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber colour
  have unbounded (m : ℕ) : ∃ n > m, colour n = c := by
    obtain ⟨n, hn, hmn⟩ := (Set.infinite_coe_iff.mp hc).exists_gt m
    exact ⟨n, hmn, hn⟩
  obtain ⟨t, ht, hcol⟩ := Nat.exists_strictMono_subsequence unbounded
  let q : ℕ × Fin (k+1) ↪ V :=
    (Function.Embedding.prodMap ⟨t, ht.injective⟩ (Function.Embedding.refl _)).trans p
  let next (w : ℕ × Fin (k+1)) := (w.1+1,w.2)
  let f : V → V := Function.extend q (fun w => q (next w)) id
  have onPiece (w) : f (q w) = q (next w) := q.injective.extend_apply _ _ w
  have offPiece (v) (hv : v ∉ Set.range q) : f v = v := Function.extend_apply' _ _ v hv
  have inj : Function.Injective f := by
    intro x y h
    by_cases hx : x ∈ Set.range q
    · obtain ⟨i, rfl⟩ := hx
      by_cases hy : y ∈ Set.range q
      · obtain ⟨j, rfl⟩ := hy
        rw [onPiece, onPiece] at h
        have eq := q.injective h
        have hfst : i.1 + 1 = j.1 + 1 := congrArg Prod.fst eq
        have hsnd : (next i).2 = (next j).2 := congrArg Prod.snd eq
        exact congrArg q (Prod.ext (Nat.succ.inj hfst) hsnd)
      · rw [onPiece, offPiece _ hy] at h
        exact (hy ⟨_, h⟩).elim
    · by_cases hy : y ∈ Set.range q
      · obtain ⟨j, rfl⟩ := hy
        rw [offPiece _ hx, onPiece] at h
        exact (hx ⟨_, h.symm⟩).elim
      · simpa only [offPiece _ hx, offPiece _ hy] using h
  have boundaryFixed (v) (hv : v ∈ F) : f v = v := by
    apply offPiece
    rintro ⟨⟨i,a⟩, rfl⟩
    exact outside (t i) a hv
  have moveEdge (i : ℕ) (a : Fin (k+1)) (y : V) (h : G.Adj (q (i,a)) y) :
      G.Adj (f (q (i,a))) (f y) := by
    have same := (hcol i).trans (hcol (i+1)).symm
    rcases sealedPiece (t i) a y h with hy | ⟨b, rfl⟩
    · rw [onPiece, boundaryFixed y hy]
      have eq := congrArg (fun u => u.2 a ⟨y, hy⟩) same
      change decide (G.Adj (q (i,a)) y) = decide (G.Adj (q (i+1,a)) y) at eq
      exact of_decide_eq_true (eq.symm.trans (decide_eq_true h))
    · change G.Adj (f (q (i,a))) (f (q (i,b)))
      rw [onPiece, onPiece]
      have eq := congrArg (fun u => u.1 a b) same
      change decide (G.Adj (q (i,a)) (q (i,b))) = decide (G.Adj (q (i+1,a)) (q (i+1,b))) at eq
      exact of_decide_eq_true (eq.symm.trans (decide_eq_true h))
  refine ⟨⟨f, inj⟩, ?_, ?_⟩
  · intro x y h
    by_cases hx : x ∈ Set.range q
    · obtain ⟨⟨i,a⟩, rfl⟩ := hx
      exact moveEdge i a y h
    · by_cases hy : y ∈ Set.range q
      · obtain ⟨⟨j,b⟩, rfl⟩ := hy
        exact (moveEdge j b x h.symm).symm
      · change G.Adj (f x) (f y)
        rwa [offPiece _ hx, offPiece _ hy]
  · intro surj
    obtain ⟨x, hx⟩ := surj (q (0,0))
    change f x = q (0,0) at hx
    by_cases inside : x ∈ Set.range q
    · obtain ⟨⟨i,a⟩, rfl⟩ := inside
      rw [onPiece] at hx
      exact Nat.succ_ne_zero i (congrArg Prod.fst (q.injective hx))
    · rw [offPiece _ inside] at hx
      exact inside ⟨_, hx.symm⟩

end SeymourFinitePieces

theorem OMA.solution : OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R2.H1 := by
  classical
  intro V G F k many
  let D := G.induce ((F : Set V)ᶜ)
  let S : Set D.ConnectedComponent := {C | Nonempty (Fin (k+1) ≃ C.supp)}
  let seq : ℕ ↪ S := many.natEmbedding S
  let comp (i : ℕ) : D.ConnectedComponent := (seq i).val
  let label (i : ℕ) : Fin (k+1) ≃ (comp i).supp := (seq i).property.some
  let vert (i : ℕ) (a : Fin (k+1)) : V := (label i a).val.val
  have disjointLabels (x y : ℕ × Fin (k+1)) (h : vert x.1 x.2 = vert y.1 y.2) : x = y := by
    obtain ⟨i,a⟩ := x
    obtain ⟨j,b⟩ := y
    have eq : (label i a).val = (label j b).val := Subtype.ext h
    have ci := ((comp i).mem_supp_iff _).1 (label i a).property
    have cj := ((comp j).mem_supp_iff _).1 (label j b).property
    have cij : comp i = comp j := ci.symm.trans ((congrArg D.connectedComponentMk eq).trans cj)
    have ij : i = j := seq.injective (Subtype.ext cij)
    subst j
    exact Prod.ext rfl ((label i).injective (Subtype.ext eq))
  let p : ℕ × Fin (k+1) ↪ V := ⟨fun w => vert w.1 w.2, fun {x y} h => disjointLabels x y h⟩
  have outside (i : ℕ) (a : Fin (k+1)) : p (i,a) ∉ F := (label i a).val.property
  have sealedPiece (i : ℕ) (a : Fin (k+1)) (y : V) (edge : G.Adj (p (i,a)) y) :
      y ∈ F ∨ ∃ b, y = p (i,b) := by
    by_cases hy : y ∈ F
    · exact Or.inl hy
    · let w : ((F : Set V)ᶜ : Set V) := ⟨y,hy⟩
      have adj : D.Adj (label i a).val w := edge
      have hw := ((comp i).mem_supp_congr_adj adj).mp (label i a).property
      obtain ⟨b, hb⟩ := (label i).surjective ⟨w,hw⟩
      exact Or.inr ⟨b, (congrArg (fun z : (comp i).supp => z.val.val) hb).symm⟩
  obtain ⟨f, edges, proper⟩ := SeymourFinitePieces.finitePieces G F k p outside sealedPiece
  obtain ⟨z, hz⟩ : ∃ z, ∀ v, f v ≠ z := by
    simpa only [Function.Surjective, not_forall, not_exists] using proper
  refine ⟨fun v => {f v}, ⟨fun _ => SimpleGraph.Connected.of_subsingleton, ?_, ?_⟩,
    Or.inl ⟨z, ?_⟩⟩
  · intro u v ne
    exact Set.disjoint_singleton.mpr (fun h => ne (f.injective h))
  · intro u v e
    exact ⟨f u,rfl,f v,rfl,edges u v e⟩
  · intro v hv
    exact hz v (Set.mem_singleton_iff.mp hv).symm
