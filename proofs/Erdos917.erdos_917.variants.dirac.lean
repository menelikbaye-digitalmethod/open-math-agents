import FormalConjectures.ErdosProblems.«917»

/-! Dirac's construction (as in the incumbent): the join of two odd cycles of length `2n+1` on
`Fin (4n+2)`, vertex `i` on side `i % 2` at position `i / 2`; it is `6`-critical with
`(2n+1)(2n+3)` edges. Reused from the incumbent: this encoding, the helper turning an `ℕ`-valued
proper map into a colouring, the `6`-colouring `3 * side + (3-colouring of the cycle)`, the
edge-deletion colourings (cycle edge: its side gets 2 colours along the cut path; cross edge: both
endpoints get colour 4 and each side is 2-coloured along its cut path), the odd-cycle induction
showing each side needs a third colour, the six-colours-in-five contradiction, and counting edges by
an injective map. New: the graph is `fromRel` of a one-directional relation, vertex criticality is
reduced to the edge colouring of an edge at that vertex, the top subgraph is handled by `topIso`,
all colourings are one function checked by `split_ifs` and `omega` (after splitting on the edge direction and on cycle versus cross edge, to save memory) (which also does the pigeonhole on
`Fin 5`), and the edges are counted with `Nat.card_le_card_of_injective` from
`Fin (2n+1) × Fin (2n+3)`. -/

open SimpleGraph

namespace OMA

def dg (n : ℕ) : SimpleGraph (Fin (4*n+2)) :=
  .fromRel fun i j => i.1%2 ≠ j.1%2 ∨ i.1/2+1 = j.1/2 ∨ i.1/2+2*n = j.1/2

def g (n u v i : ℕ) : ℕ :=
  if i%2 = u%2 then
    if u%2 = v%2 then (i/2 + min 1 (i/2+2+min (u/2) (v/2) - 2*max (u/2) (v/2)))%2
    else if i/2 = u/2 then 4 else (i/2 + min 1 (i/2-u/2))%2
  else if u%2 = v%2 then (if i/2 = 2*n then 4 else 2+i/2%2)
  else if i/2 = v/2 then 4 else 2+(i/2 + min 1 (i/2-v/2))%2

lemma glt {n u v i} : g n u v i < 5 := by unfold g; split_ifs <;> omega

set_option maxHeartbeats 4000000 in
lemma gp {n} (hn : 0 < n) {u v a b : Fin (4*n+2)} (huv : (dg n).Adj u v) (h : (dg n).Adj a b)
    (e : s(a,b) ∉ ({s(u,v)} : Set _)) : g n u v a ≠ g n u v b := by
  simp [dg, Fin.ext_iff] at huv h e
  rcases h with ⟨-, h | h⟩ <;> by_cases hs : u.1%2 = v%2 <;> simp only [g, hs, ↓reduceIte] <;>
    split_ifs <;> omega

lemma col {V : Type*} {H : SimpleGraph V} {k : ℕ} (f : V → ℕ) (hlt : ∀ v, f v < k)
    (hne : ∀ {a b}, H.Adj a b → f a ≠ f b) : H.Colorable k :=
  ⟨⟨fun v => ⟨f v, hlt v⟩, fun h e => hne h (congrArg Fin.val e)⟩⟩

lemma nc {n} (hn : 0 < n) (f : ℕ → Fin 5) (hf : ∀ i j, i < 4*n+2 ∧ j < 4*n+2 ∧ i ≠ j ∧
    (i%2 ≠ j%2 ∨ i/2+1 = j/2 ∨ i/2+2*n = j/2) → f i ≠ f j) : False := by
  have two : ∀ s < 2, ¬ ∀ a ≤ 2*n, f (2*a+s) = f (2*0+s) ∨ f (2*a+s) = f (2*1+s) := by
    intro s hs h
    have : ∀ k ≤ n, f (2*(2*k)+s) = f (2*0+s) := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        have := ih (by omega)
        have := h (2*k) (by omega)
        have := h (2*k+1) (by omega)
        have := h (2*(k+1)) (by omega)
        have := hf (2*(2*k)+s) (2*(2*k+1)+s) (by omega)
        have := hf (2*(2*k+1)+s) (2*(2*(k+1))+s) (by omega)
        omega
    exact hf (2*0+s) (2*(2*n)+s) (by omega) (this n le_rfl).symm
  have h0 := two 0 (by omega)
  have h1 := two 1 (by omega)
  push Not at h0 h1
  obtain ⟨a, ha, h0⟩ := h0
  obtain ⟨b, hb, h1⟩ := h1
  have X : ∀ a b, a ≤ 2*n ∧ b ≤ 2*n → f (2*a+0) ≠ f (2*b+1) := fun a b _ => hf _ _ (by omega)
  have := X 0 0
  have := X 0 1
  have := X 1 0
  have := X 1 1
  have := X a 0
  have := X a 1
  have := X 0 b
  have := X 1 b
  have := X a b
  have := hf (2*0+0) (2*1+0)
  have := hf (2*0+1) (2*1+1)
  omega

lemma crit {n} (hn : 0 < n) : Erdos917.IsKCritical (dg n) 6 := by
  have hc : (dg n).chromaticNumber = (6 : ℕ) :=
    (chromaticNumber_eq_iff_colorable_not_colorable (n := 5)).2
      ⟨col (fun x => 3*(x.1%2) + if x.1/2 = 2*n then 2 else x.1/2%2) (fun _ => by split_ifs <;> omega)
        fun h => by simp [dg, Fin.ext_iff] at h; split_ifs <;> omega,
       fun ⟨c⟩ => nc hn (fun k => if h : k < 4*n+2 then c ⟨k,h⟩ else 0) fun i j ⟨hi, hj, hij, h⟩ => by
        simp only [dif_pos hi, dif_pos hj]
        exact c.valid (by simp [dg, Fin.ext_iff]; omega)⟩
  have L : ∀ {V : Type} {H : SimpleGraph V}, H.Colorable 5 → H.chromaticNumber < (dg n).chromaticNumber :=
    fun h => h.chromaticNumber_le.trans_lt (by rw [hc]; norm_num)
  refine ⟨⟨hc, fun v => ?_⟩, fun e he => ?_⟩
  · have hvw : (dg n).Adj v ⟨1 - v%2, by omega⟩ := by simp [dg, Fin.ext_iff]; omega
    exact (L (col (fun x => g n v _ x.1) (fun _ => glt) fun h => by
      exact gp hn hvw h.2.2 (by simp_all))).trans_eq (chromaticNumber_congr Subgraph.topIso).symm
  · induction e using Sym2.ind
    exact L (col (fun x => g n _ _ x) (fun _ => glt) fun h => (deleteEdges_adj.1 h).elim (gp hn he))

end OMA

theorem OMA.solution : type_of% @Erdos917.erdos_917.variants.dirac := by
  intro n hn
  refine le_trans ?_ (Erdos917.edgeSet_ncard_le_f (OMA.crit hn))
  refine (?_ : _ = Nat.card (Fin (2*n+1) × Fin (2*n+3))).trans_le
    (Nat.card_le_card_of_injective (β := (OMA.dg n).edgeSet) (fun p => ⟨s(⟨2*p.1+(p.2-2*n-1), by omega⟩,
      ⟨if p.2.1 ≤ 2*n then 2*p.2+1 else if p.1.1 < 2*n then 2*p.1+(p.2-2*n-1)+2 else p.2-2*n-1,
        by split_ifs <;> omega⟩), by simp [OMA.dg, Fin.ext_iff]; split_ifs <;> omega⟩) ?_)
  · simp; ring
  · rintro p q h
    simp [Fin.ext_iff, Prod.ext_iff] at h ⊢
    split_ifs at h <;> omega
