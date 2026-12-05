import OMAStatements.S_mo_163997
import Mathlib

/-!
# Sharp asymptotic cost of deleting edges to bound chordality

For each fixed k > 3 the worst-case deletion budget divided by n² tends to 1/2.
The construction has many independent parts. A column in a later part can be
adjacent to a row in an earlier part only if its word has a nonzero digit at
that row's coordinate. In any retained k-chordal subgraph, shattering a large
set of row coordinates would exhibit an induced cycle of length greater than
k. Sauer–Shelah bounds the number of traces, and counting the admissible words
in each large trace bounds the retained edges. Unused vertices are isolated.

Source: https://mathoverflow.net/questions/163997
Credit: @l0rinc
-/

/-!
# Edge deletion and traces on independent vertex sets

If many rows are shattered by the neighborhoods of an independent column set,
the consecutive pairs around a polygon witness an induced cycle.
A dense host in which every subgraph with few traces is sparse therefore needs
nearly n²/2 deletions. The upper bound follows by deleting all edges.
-/
namespace BoundedChordality.Limit
open OMA.S_mo_163997
open Classical Filter

/-- Bounded chordality bounds the number of different column neighborhoods. -/
def H1 : Prop := ∀ (n k : ℕ) (H : SimpleGraph (Fin n)), IsKChordal H k →
    ∀ (L c : ℕ) (row : Fin L ↪ Fin n) (col : Fin c → Fin n),
    (∀ i j, ¬ H.Adj (row i) (row j)) → (∀ i j, ¬ H.Adj (col i) (col j)) →
    (∀ i j, row i ≠ col j) →
    (Finset.univ.image (fun j : Fin c => Finset.univ.filter
      (fun i : Fin L => H.Adj (row i) (col j)))).card ≤
      ∑ t ∈ Finset.range (k+4), L.choose t

/-- Existence of dense hosts in which all subgraphs of bounded trace complexity are sparse. -/
def H2 : Prop := ∀ (k : ℕ), 3 < k → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ G : SimpleGraph (Fin n), (1/2-ε)*(n:ℝ)^2 ≤ G.edgeSet.ncard ∧
    ∀ H : SimpleGraph (Fin n), H ≤ G → (∀ (L c : ℕ) (row : Fin L ↪ Fin n) (col : Fin c → Fin n),
    (∀ i j, ¬ H.Adj (row i) (row j)) → (∀ i j, ¬ H.Adj (col i) (col j)) →
    (∀ i j, row i ≠ col j) →
    (Finset.univ.image (fun j : Fin c => Finset.univ.filter
      (fun i : Fin L => H.Adj (row i) (col j)))).card ≤
      ∑ t ∈ Finset.range (k+4), L.choose t) →
      (H.edgeSet.ncard : ℝ) ≤ ε*(n:ℝ)^2

private theorem empty_chordal (n k : ℕ) : IsKChordal (⊥ : SimpleGraph (Fin n)) k := by
  intro v w hc _
  cases w with
  | nil => simp
  | cons h _ => exact False.elim h

private theorem edge_bound {n : ℕ} (G : SimpleGraph (Fin n)) : G.edgeSet.ncard ≤ n.choose 2 := by
  classical
  rw [Set.ncard_eq_toFinset_card]
  simpa [SimpleGraph.edgeFinset] using
    (SimpleGraph.card_edgeFinset_le_card_choose_two (G := G))

private theorem budget_bound (n k : ℕ) : ∀ G : SimpleGraph (Fin n),
    ∃ H : SimpleGraph (Fin n), H ≤ G ∧ IsKChordal H k ∧
      (G.edgeSet \ H.edgeSet).ncard ≤ n.choose 2 := by
  intro G
  exact ⟨⊥,bot_le,empty_chordal n k,by simpa using edge_bound G⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_163997.main := by
  classical
  intro traces hosts k hk
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hosts k hk (ε/3) (by positivity), eventually_ge_atTop 1] with n host hn
  obtain ⟨G,hG,hsmall⟩ := host
  have feasible : {b : ℕ | ∀ G : SimpleGraph (Fin n),
      ∃ H : SimpleGraph (Fin n), H ≤ G ∧ IsKChordal H k ∧ (G.edgeSet \ H.edgeSet).ncard ≤ b}.Nonempty :=
    ⟨n.choose 2, budget_bound n k⟩
  obtain ⟨H,hHG,hH,hcost⟩ := (Nat.sInf_mem feasible : _ ) G
  change (G.edgeSet \ H.edgeSet).ncard ≤ deletionBudget n k at hcost
  have hh := hsmall H hHG (traces n k H hH)
  have hc : ((G.edgeSet \ H.edgeSet).ncard : ℝ) + H.edgeSet.ncard = G.edgeSet.ncard := by
    exact_mod_cast Set.ncard_sdiff_add_ncard_of_subset (SimpleGraph.edgeSet_mono hHG)
  have hcost' : ((G.edgeSet \ H.edgeSet).ncard : ℝ) ≤ deletionBudget n k := by exact_mod_cast hcost
  have hupper : deletionBudget n k ≤ n.choose 2 := Nat.sInf_le (budget_bound n k)
  have htwice : 2 * deletionBudget n k ≤ n^2 := by
    have := Nat.mul_le_mul_left 2 hupper
    rw [Nat.choose_two_right] at this
    have hdiv := Nat.div_mul_le_self (n*(n-1)) 2
    have hprod := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    rw [pow_two]; omega
  have hu : 2*(deletionBudget n k : ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast htwice
  have hn' : 0 < (n:ℝ)^2 := by positivity
  rw [Real.dist_eq,abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ hn']
    nlinarith [mul_pos hε hn']
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ hn']
    nlinarith [mul_pos hε hn']
end BoundedChordality.Limit

/-!
# A shattered set in a bipartite graph forces a long induced cycle

If a family of column traces shatters m ≥ 3 independent rows, take a column
realizing each consecutive pair in a cyclic order on those rows. This gives
an induced cycle of length 2m. The Sauer–Shelah lemma then bounds the
number of column neighborhoods in every graph of bounded chordality.

Source: https://mathoverflow.net/questions/163997
Credit: @l0rinc
-/

namespace BoundedChordality
open SimpleGraph OMA.S_mo_163997

private theorem canonical_edge {r : ℕ} {a b : Fin (r+3)} (h : (cycleGraph (r+3)).Adj a b) :
    s(a,b) ∈ (cycleGraph.cycle r).edges := by
  classical
  let G := cycleGraph (r+3)
  let c := cycleGraph.cycle r
  have incl : c.edges.toFinset ⊆ G.edgeFinset := by
    intro e he
    exact G.mem_edgeFinset.mpr (c.edges_subset_edgeSet (List.mem_toFinset.mp he))
  have card : G.edgeFinset.card = r+3 := by
    have H := G.sum_degrees_eq_twice_card_edges
    have deg (v : Fin (r+3)) : G.degree v = 2 := cycleGraph_degree_three_le
    simp only [deg,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at H
    norm_cast at H
    omega
  have ce : c.edges.toFinset.card = r+3 := by
    rw [List.toFinset_card_of_nodup (cycleGraph.isCycle_cycle (n:=r)).isTrail.edges_nodup,
      Walk.length_edges,cycleGraph.length_cycle]
  have eq := Finset.eq_of_subset_of_card_le incl (by omega)
  apply List.mem_toFinset.mp
  rw [show (cycleGraph.cycle r).edges.toFinset = G.edgeFinset from eq]
  exact G.mem_edgeFinset.mpr h

theorem cycle_bound {n k d : ℕ} {H : SimpleGraph (Fin n)} (hH : IsKChordal H k)
    (hd : 3 ≤ d) (f : cycleGraph d ↪g H) : d ≤ k := by
  obtain ⟨r, hr⟩ : ∃ r, d=r+3 := ⟨d-3,by omega⟩
  subst d
  let c := cycleGraph.cycle r
  have hcycle : (c.map f.toHom).IsCycle :=
    (Walk.isCycle_map_iff_of_injective f.injective).mpr cycleGraph.isCycle_cycle
  have chordless : (c.map f.toHom).IsChordless := by
    apply Walk.isChordless_iff_forall_mem_edges.mpr
    intro a b ha hb hab
    obtain ⟨a',_,rfl⟩ := List.mem_map.mp (Walk.support_map _ _ ▸ ha)
    obtain ⟨b',_,rfl⟩ := List.mem_map.mp (Walk.support_map _ _ ▸ hb)
    rw [Walk.edges_map]
    exact List.mem_map.mpr ⟨_,canonical_edge (f.map_rel_iff.mp hab),rfl⟩
  simpa [c,cycleGraph.length_cycle] using hH _ _ hcycle chordless

private def nextRow {m : ℕ} (a : Fin m) : Fin m :=
  ⟨if a.val + 1 = m then 0 else a.val + 1, by split <;> omega⟩

private theorem next_twice_ne {m : ℕ} (hm : 3 ≤ m) (a : Fin m) :
    nextRow (nextRow a) ≠ a := by
  intro h
  have hh := congrArg Fin.val h
  simp only [nextRow] at hh
  split_ifs at hh <;> omega

private theorem cycle_adj_val {m : ℕ} (hm : 2 ≤ m) (a b : Fin m) :
    (cycleGraph m).Adj a b ↔
      a.val+1=b.val ∨ b.val+1=a.val ∨
      (a.val+1=m ∧ b.val=0) ∨ (b.val+1=m ∧ a.val=0) := by
  rw [cycleGraph_adj']
  rcases le_or_gt a b with hab|hab
  · have hb := Fin.sub_val_of_le hab
    rcases eq_or_lt_of_le hab with rfl|ht
    · simp; omega
    · have ha := Fin.coe_sub_iff_lt.mpr ht
      rw [ha,hb]
      omega
  · have ha := Fin.sub_val_of_le hab.le
    have hb := Fin.coe_sub_iff_lt.mpr hab
    rw [ha,hb]
    omega

private def half {m : ℕ} (x : Fin (2*m)) : Fin m := ⟨x.val/2, by omega⟩

private theorem encode_adj {m : ℕ} (hm : 3 ≤ m) (a b : Fin (2*m)) :
    (cycleGraph (2*m)).Adj a b ↔
      if a.val%2=0 then
        b.val%2 ≠ 0 ∧ (half a = half b ∨ half a = nextRow (half b))
      else b.val%2 = 0 ∧ (half b = half a ∨ half b = nextRow (half a)) := by
  rw [cycle_adj_val (by omega)]
  simp only [half, nextRow, Fin.ext_iff]
  by_cases ha : a.val/2+1=m <;> by_cases hb : b.val/2+1=m <;>
    by_cases h : a.val%2=0 <;> simp only [ha,hb,h,if_true,if_false] <;> omega

private theorem alternating_cycle {n k m : ℕ} (H : SimpleGraph (Fin n)) (hc : IsKChordal H k)
    (hm : 3 ≤ m) (row col : Fin m → Fin n) (hr : Function.Injective row)
    (hr0 : ∀ i j, ¬ H.Adj (row i) (row j)) (hc0 : ∀ i j, ¬ H.Adj (col i) (col j))
    (hsep : ∀ i j, row i ≠ col j)
    (cross : ∀ i j, H.Adj (row i) (col j) ↔ i=j ∨ i=nextRow j) : 2*m ≤ k := by
  have ci : Function.Injective col := by
    intro i j e
    by_contra hn
    have e₁ : i = nextRow j :=
      ((cross i j).mp (e ▸ (cross i i).mpr (Or.inl rfl))).resolve_left hn
    have e₂ : j = nextRow i :=
      ((cross j i).mp (e.symm ▸ (cross j j).mpr (Or.inl rfl))).resolve_left (Ne.symm hn)
    exact next_twice_ne hm i (e₂ ▸ e₁.symm)
  let v (a : Fin (2*m)) := if a.val%2=0 then row (half a) else col (half a)
  have vi : Function.Injective v := by
    intro a b h
    by_cases ha : a.val%2=0 <;> by_cases hb : b.val%2=0 <;> simp only [v,ha,hb,if_true,if_false] at h
    · have h' := congrArg Fin.val (hr h)
      apply Fin.ext
      change a.val/2=b.val/2 at h'
      omega
    · exact (hsep _ _ h).elim
    · exact (hsep _ _ h.symm).elim
    · have h' := congrArg Fin.val (ci h)
      apply Fin.ext
      change a.val/2=b.val/2 at h'
      omega
  apply cycle_bound hc (by omega : 3 ≤ 2*m)
  refine ⟨⟨v, vi⟩, ?_⟩
  intro a b
  rw [encode_adj hm]
  by_cases ha : a.val%2=0 <;> by_cases hb : b.val%2=0 <;>
    simp [v,ha,hb,hr0,hc0,cross,SimpleGraph.adj_comm (G:=H) (col _) (row _)]

open Classical in
theorem trace_card {n k L c : ℕ} {H : SimpleGraph (Fin n)} (hH : IsKChordal H k)
    (row : Fin L ↪ Fin n) (col : Fin c → Fin n)
    (hrow : ∀ i j, ¬ H.Adj (row i) (row j)) (hcol : ∀ i j, ¬ H.Adj (col i) (col j))
    (hsep : ∀ i j, row i ≠ col j) :
    (Finset.univ.image (fun j : Fin c => Finset.univ.filter (fun i : Fin L => H.Adj (row i) (col j)))).card
      ≤ ∑ t ∈ Finset.range (k+4), L.choose t := by
  classical
  let trace (j : Fin c) := Finset.univ.filter fun i : Fin L => H.Adj (row i) (col j)
  let F := Finset.univ.image trace
  have bound : F.vcDim ≤ k+3 := by
    apply Finset.sup_le
    intro s hs
    by_contra! h
    let m := s.card
    have hm : 3 ≤ m := by dsimp [m]; omega
    let r : Fin m ↪ Fin L := (s.orderEmbOfFin rfl).toEmbedding
    have rm (i : Fin m) : r i ∈ s := s.orderEmbOfFin_mem rfl i
    have sh := Finset.mem_shatterer.mp hs
    have ex (i : Fin m) : ∃ j : Fin c, ∀ b : Fin m,
        H.Adj (row (r b)) (col j) ↔ b=i ∨ b=nextRow i := by
      have sub : {r i,r (nextRow i)} ⊆ s := by simp [Finset.insert_subset_iff,rm]
      obtain ⟨t,ht,eq⟩ := sh sub
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
      refine ⟨j,fun b => ?_⟩
      have e := Finset.ext_iff.mp eq (r b)
      simpa [trace,rm] using e
    choose j hj using ex
    have cBound := alternating_cycle H hH hm (fun i => row (r i)) (fun i => col (j i))
        (row.injective.comp r.injective) (fun _ _ => hrow _ _) (fun _ _ => hcol _ _)
        (fun _ _ => hsep _ _) (fun a b => hj b a)
    dsimp [m] at cBound
    omega
  calc
    F.card ≤ F.shatterer.card := Finset.card_le_card_shatterer F
    _ ≤ _ := F.card_shatterer_le_sum_vcDim
    _ ≤ _ := by
      simp only [Fintype.card_fin]
      apply Finset.sum_le_sum_of_subset
      intro t ht
      exact Finset.mem_range.mpr (by have := Finset.mem_Iic.mp ht; omega)

end BoundedChordality

private theorem trace_bound_checked : BoundedChordality.Limit.H1 := by
  intro n k H hH L c row col hr hc hs
  exact BoundedChordality.trace_card hH row col hr hc hs

/-!
# Dense multipartite word graphs with sparse bounded-trace subgraphs

Each part has vertices labeled by a word, a copy index, and a row coordinate.
Between an earlier and a later part the edge is present exactly when the
later word is nonzero at the earlier coordinate. Fixing T row coordinates
cuts the common neighborhood by the factor ((q−1)/q)^T. Only polynomially
many traces can occur in the subgraphs under consideration, so choosing the
row-block size sufficiently large makes their retained density small.
Rounding down complete parts and adjoining isolated vertices gives a host
at every sufficiently large order.

Source: https://mathoverflow.net/questions/163997
Credit: @l0rinc
-/

namespace BoundedChordality
open Finset
open scoped BigOperators

theorem word_count {L q : ℕ} [NeZero q] (S : Finset (Fin L)) :
    (univ.filter (fun w : Fin L → Fin q => ∀ i ∈ S, w i ≠ 0)).card =
    (q-1)^S.card * q^(L-S.card) := by
  classical
  have he : univ.filter (fun w : Fin L → Fin q => ∀ i ∈ S, w i ≠ 0) =
      Fintype.piFinset (fun i => if i ∈ S then univ.erase (0 : Fin q) else univ) := by
    ext w
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · intro h i; split_ifs with hi <;> simp [hi,h]
    · intro h i hi; simpa [hi] using h i
  rw [he,Fintype.card_piFinset]
  have term (i : Fin L) :
      (if i ∈ S then univ.erase (0 : Fin q) else univ).card = if i ∈ S then q-1 else q := by
    split_ifs <;> simp
  simp_rw [term]
  rw [prod_ite]
  simp [filter_not,card_sdiff_of_subset]

theorem column_count {L q c : ℕ} [NeZero q] (S : Finset (Fin L)) :
    (univ.filter (fun j : Fin c × (Fin L → Fin q) => ∀ i ∈ S, j.2 i ≠ 0)).card =
    c * ((q-1)^S.card * q^(L-S.card)) := by
  classical
  have he : univ.filter (fun j : Fin c × (Fin L → Fin q) => ∀ i ∈ S, j.2 i ≠ 0) =
      (univ : Finset (Fin c)) ×ˢ univ.filter (fun w : Fin L → Fin q => ∀ i ∈ S, w i ≠ 0) := by
    ext; simp
  rw [he,card_product,word_count]; simp

/-- Count a block of rows against arbitrary repeated column words. A column can
keep neighbors only in positions at which its word is nonzero. -/
theorem sparse_block {L q c d T D : ℕ} [NeZero q] (hL : L = d*T) (hT : T ≤ L)
    (hwidth : d*D*(q-1)^T ≤ q^T)
    (f : Fin c × (Fin L → Fin q) → Finset (Fin L))
    (hword : ∀ j i, i ∈ f j → j.2 i ≠ 0)
    (htrace : (univ.image f).card ≤ D) :
    d * ∑ j, (f j).card ≤ 2*L*(c*q^L) := by
  classical
  let I := univ.image f
  let mult (s : Finset (Fin L)) := (univ.filter fun j => f j = s).card
  let X := c*((q-1)^T*q^(L-T))
  have large {s : Finset (Fin L)} (hs : T ≤ s.card) : mult s ≤ X := by
    obtain ⟨u,hus,hu⟩ := Finset.exists_subset_card_eq hs
    have sub : (univ.filter fun j => f j = s) ⊆
        univ.filter (fun j : Fin c × (Fin L → Fin q) => ∀ i ∈ u, j.2 i ≠ 0) := by
      intro j hj
      refine mem_filter.mpr ⟨mem_univ _,fun i hi => hword j i ?_⟩
      rw [(mem_filter.mp hj).2]; exact hus hi
    simpa [mult,X,column_count,hu] using card_le_card sub
  have each (s : Finset (Fin L)) : s.card*mult s ≤ T*mult s + L*X := by
    by_cases h : s.card ≤ T
    · exact (Nat.mul_le_mul_right _ h).trans (Nat.le_add_right _ _)
    · have h' : s.card ≤ L := by simpa using card_le_univ s
      exact (Nat.mul_le_mul h' (large (by omega))).trans (Nat.le_add_left _ _)
  have he : ∑ j, (f j).card = ∑ s ∈ I, s.card*mult s := by
    rw [← sum_fiberwise_of_maps_to (s:=univ) (t:=I) (g:=f)
      (fun j _ => mem_image.mpr ⟨j,mem_univ _,rfl⟩) (fun j => (f j).card)]
    apply sum_congr rfl
    intro s _
    calc
      _ = ∑ j ∈ univ.filter (fun j => f j=s), s.card :=
        sum_congr rfl (fun j hj => congrArg card (mem_filter.mp hj).2)
      _ = _ := by simp [mult,Nat.mul_comm]
  have hcnt : ∑ s ∈ I, mult s = c*q^L := by
    simpa [I,mult] using (card_eq_sum_card_image f univ).symm
  have hb : ∑ j, (f j).card ≤ T*(c*q^L) + D*(L*X) := by
    rw [he]
    calc
      _ ≤ ∑ s ∈ I, (T*mult s+L*X) := sum_le_sum (fun s _ => each s)
      _ = T*(c*q^L) + I.card*(L*X) := by rw [sum_add_distrib,← mul_sum,hcnt]; simp
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ htrace) _
  have hx : d*D*X ≤ c*q^L := by
    calc
      _ = (c*q^(L-T))*(d*D*(q-1)^T) := by simp [X]; ring
      _ ≤ (c*q^(L-T))*q^T := Nat.mul_le_mul_left _ hwidth
      _ = _ := by rw [Nat.mul_assoc,Nat.pow_sub_mul_pow q hT]
  calc
    _ ≤ d*(T*(c*q^L)+D*(L*X)) := Nat.mul_le_mul_left _ hb
    _ = L*(c*q^L)+L*(d*D*X) := by rw [hL]; ring
    _ ≤ L*(c*q^L)+L*(c*q^L) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hx) _
    _ = _ := by ring
end BoundedChordality

namespace BoundedChordality
open Finset
open scoped BigOperators
open Classical

abbrev Part (L q B : ℕ) := (Fin L → Fin q) × Fin B × Fin L

private def reorder (L q B : ℕ) : Fin (B*L) × (Fin L → Fin q) ≃ Part L q B :=
  (Equiv.prodComm _ _).trans ((Equiv.refl _).prodCongr finProdFinEquiv.symm)

theorem sparse_rows {L q B d T D : ℕ} [NeZero q] (hL : L = d*T) (hT : T ≤ L)
    (hwidth : d*D*(q-1)^T ≤ q^T) (f : Part L q B → Finset (Fin L))
    (hword : ∀ j i, i ∈ f j → j.1 i ≠ 0) (htrace : (univ.image f).card ≤ D) :
    d * ∑ j, (f j).card ≤ 2*L*(B*L*q^L) := by
  let e := reorder L q B
  have he : univ.image (f ∘ e) = univ.image f := by
    rw [← image_image, image_univ_of_surjective e.surjective]
  have h := sparse_block hL hT hwidth (f ∘ e) (fun j i hi => hword (e j) i hi)
    (by rwa [he])
  simpa only [Function.comp_apply, e.sum_comp (fun j => (f j).card)] using h

/-- Count a bipartite graph by the neighborhoods of every right-hand vertex. -/
theorem incidence_card {α β : Type*} [Fintype α] [Fintype β] (R : α → β → Prop) :
    (univ.filter (fun x : α × β => R x.1 x.2)).card =
      ∑ a, (univ.filter (fun b => R a b)).card := by
  simp only [card_filter,Fintype.sum_prod_type]

theorem pair_sparse {L q B d T D : ℕ} [NeZero q] (hL : L = d*T) (hT : T ≤ L)
    (hwidth : d*D*(q-1)^T ≤ q^T) (R : Part L q B → Part L q B → Prop)
    (hword : ∀ x y, R x y → y.1 x.2.2 ≠ 0)
    (htrace : ∀ (w : Fin L → Fin q) (b : Fin B),
      (univ.image (fun y => univ.filter (fun i => R (w,b,i) y))).card ≤ D) :
    d * (univ.filter (fun x : Part L q B × Part L q B => R x.1 x.2)).card ≤ 2*(B*L*q^L)^2 := by
  have h w b := sparse_rows hL hT hwidth (fun y => univ.filter (fun i => R (w,b,i) y))
    (fun y i hi => hword (w,b,i) y (mem_filter.mp hi).2) (htrace w b)
  rw [incidence_card,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have swap_sum (w : Fin L → Fin q) (b : Fin B) :
      ∑ i, (univ.filter (fun y => R (w,b,i) y)).card =
      ∑ y, (univ.filter (fun i => R (w,b,i) y)).card := by
    simp only [card_filter]; exact sum_comm
  simp_rw [swap_sum,mul_sum]
  have bound := sum_le_sum (s:= (univ : Finset (Fin L → Fin q)))
    (fun w _ => sum_le_sum (s:= (univ : Finset (Fin B))) (fun b _ => h w b))
  simp only [mul_sum] at bound
  apply bound.trans
  simp
  exact le_of_eq (by ring)
theorem pair_density {L q B : ℕ} [NeZero q] (hL : 0 < L) :
    q * (univ.filter (fun x : Part L q B × Part L q B => x.2.1 x.1.2.2 ≠ 0)).card =
    (q-1)*(B*L*q^L)^2 := by
  let e := reorder L q B
  have one (i : Fin L) :
      (univ.filter (fun y : Part L q B => y.1 i ≠ 0)).card =
        (B*L)*((q-1)*q^(L-1)) := by
    have hh := column_count (c:=B*L) (q:=q) ({i} : Finset (Fin L))
    simp only [mem_singleton,forall_eq,card_singleton,pow_one] at hh
    rw [← hh]
    apply card_bij' (fun y _ => e.symm y) (fun j _ => e j)
    · intro y hy; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩
    · intro j hj; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
    · intro y _; exact e.apply_symm_apply y
    · intro j _; exact e.symm_apply_apply j
  have hh : (univ.filter (fun x : Part L q B × Part L q B => x.2.1 x.1.2.2 ≠ 0)).card =
      ∑ x : Part L q B, (univ.filter (fun y : Part L q B => y.1 x.2.2 ≠ 0)).card :=
    by simp only [card_filter,Fintype.sum_prod_type]
  rw [hh]
  simp_rw [one]
  simp [Part]
  have hpow : q^L = q^(L-1)*q := by nth_rw 1 [show L=L-1+1 by omega]; rw [pow_succ]
  rw [hpow]
  ring
end BoundedChordality

namespace BoundedChordality
open Finset
open scoped BigOperators
open Classical

variable {r n : ℕ} {C : Type*}

private def tagEdge (v : Fin r × C ↪ Fin n) (x : (Fin r × Fin r) × (C × C)) : Sym2 (Fin n) :=
  s(v (x.1.1,x.2.1), v (x.1.2,x.2.2))

/-- The oriented labels i < j give a single representative of each undirected edge. -/
def partGraph (v : Fin r × C ↪ Fin n) (P : C → C → Prop) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet {e | ∃ i j : Fin r, i < j ∧ ∃ x y : C, P x y ∧ e=s(v (i,x),v (j,y))}

theorem partGraph_adj (v : Fin r × C ↪ Fin n) (P : C → C → Prop) {i j : Fin r} {x y : C} :
    (partGraph v P).Adj (v (i,x)) (v (j,y)) ↔ (i < j ∧ P x y) ∨ (j < i ∧ P y x) := by
  rw [partGraph,SimpleGraph.fromEdgeSet_adj]
  change ((∃ a b : Fin r, a < b ∧ ∃ w z : C, P w z ∧ s(v (i,x),v (j,y))=s(v (a,w),v (b,z))) ∧ _) ↔ _
  constructor
  · rintro ⟨⟨a,b,hab,w,z,hp,he⟩,_⟩
    rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (v.injective h₁)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (v.injective h₂)
      exact Or.inl ⟨hab,hp⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (v.injective h₁)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (v.injective h₂)
      exact Or.inr ⟨hab,hp⟩
  · rintro (⟨hi,hp⟩ | ⟨hi,hp⟩)
    · exact ⟨⟨i,j,hi,x,y,hp,rfl⟩,fun h => hi.ne (Prod.mk.inj (v.injective h)).1⟩
    · exact ⟨⟨j,i,hi,y,x,hp,Sym2.eq_swap⟩,fun h => hi.ne' (Prod.mk.inj (v.injective h)).1⟩

/-- Count a subgraph's edges once, grouped by the two active parts. Isolated
vertices outside v's image do not enter the sum. -/
theorem partGraph_count [Fintype C] (v : Fin r × C ↪ Fin n) (P : C → C → Prop)
    (H : SimpleGraph (Fin n)) (h : H ≤ partGraph v P) :
    H.edgeSet.ncard =
      ∑ ij ∈ (univ : Finset (Fin r × Fin r)).filter (fun ij => ij.1 < ij.2),
        (univ.filter (fun xy : C × C => H.Adj (v (ij.1,xy.1)) (v (ij.2,xy.2)))).card := by
  classical
  let active := (univ : Finset ((Fin r × Fin r) × (C × C))).filter (fun t =>
    t.1.1<t.1.2 ∧ H.Adj (v (t.1.1,t.2.1)) (v (t.1.2,t.2.2)))
  have eq : H.edgeFinset = active.image (tagEdge v) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet]
      constructor
      · intro hab
        obtain ⟨⟨i,j,hij,x,y,_,he⟩,_⟩ := (SimpleGraph.fromEdgeSet_adj _).mp (h hab)
        refine mem_image.mpr ⟨((i,j),(x,y)), mem_filter.mpr ⟨mem_univ _,hij,?_⟩,he.symm⟩
        rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact hab
        · exact hab.symm
      · intro he
        obtain ⟨⟨⟨i,j⟩,x,y⟩,hm,he⟩ := mem_image.mp he
        have ha := (mem_filter.mp hm).2.2
        rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact ha
        · exact ha.symm
  have inj : Set.InjOn (tagEdge v) active := by
    rintro ⟨⟨i,j⟩,x,y⟩ ha ⟨⟨i',j'⟩,x',y'⟩ hb he
    have hij := (mem_filter.mp ha).2.1
    have hij' := (mem_filter.mp hb).2.1
    rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (v.injective h₁)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (v.injective h₂)
      rfl
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (v.injective h₁)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (v.injective h₂)
      exact False.elim (lt_asymm hij hij')
  have card : H.edgeSet.ncard = H.edgeFinset.card := by
    rw [Set.ncard_eq_toFinset_card]; simp [SimpleGraph.edgeFinset]
  rw [card,eq,card_image_iff.mpr inj]
  simp only [active,card_filter,Fintype.sum_prod_type,Finset.sum_filter,Finset.sum_ite_irrel,
    ite_and,Finset.sum_const_zero]

end BoundedChordality

namespace BoundedChordality
open Finset Classical
open scoped BigOperators

private theorem ordered_parts (r : ℕ) :
    ((univ : Finset (Fin r × Fin r)).filter fun ij => ij.1 < ij.2).card = r.choose 2 := by
  rw [card_filter,Fintype.sum_prod_type,Finset.sum_comm]
  have one (j : Fin r) : (∑ i : Fin r, if i < j then 1 else 0 : ℕ) = j.val := by
    rw [← card_filter]
    have eq : (univ.filter fun i : Fin r => i < j) = Iio j := by ext; simp
    rw [eq,Fin.card_Iio]
  simp_rw [one]
  calc
    _ = ∑ i ∈ range r, i := Fin.sum_univ_eq_sum_range (fun i : ℕ => i) _
    _ = _ := by rw [sum_range_id,Nat.choose_two_right]

/-- Place the active vertices in the first part of Fin n and leave the rest isolated. -/
noncomputable def partEmbedding {r L B n : ℕ} (h : r*(B*L*r^L) ≤ n) :
    Fin r × Part L r B ↪ Fin n :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by
    simp [Part,Nat.mul_assoc,Nat.mul_comm] at h ⊢
    exact h))

/-- The prescribed word graph has exactly the density (r−1)/r between distinct parts. -/
theorem host_full_count {r L B n : ℕ} [NeZero r] (hL : 0 < L)
    (v : Fin r × Part L r B ↪ Fin n) :
    r*(partGraph v (fun x y => y.1 x.2.2 ≠ 0)).edgeSet.ncard =
      r.choose 2 * ((r-1)*(B*L*r^L)^2) := by
  let P := fun (x y : Part L r B) => y.1 x.2.2 ≠ 0
  let G := partGraph v P
  change r*G.edgeSet.ncard = _
  rw [partGraph_count v P G le_rfl,mul_sum]
  have h (ij : Fin r × Fin r) (hij : ij.1 < ij.2) :
      r*(univ.filter (fun xy : Part L r B × Part L r B =>
        G.Adj (v (ij.1,xy.1)) (v (ij.2,xy.2)))).card = (r-1)*(B*L*r^L)^2 := by
    have e : (univ.filter (fun xy : Part L r B × Part L r B => G.Adj (v (ij.1,xy.1)) (v (ij.2,xy.2)))) =
        univ.filter (fun xy : Part L r B × Part L r B => P xy.1 xy.2) := by
      ext xy; simp [G,partGraph_adj,hij,not_lt_of_ge hij.le]
    rw [e]; exact pair_density hL
  rw [sum_congr rfl fun ij hij => h ij (mem_filter.mp hij).2]
  simp [ordered_parts]

/-- A common edge bound for each pair of parts bounds the entire spanning subgraph. -/
theorem host_sparse_count {C : Type*} [Fintype C] {r n : ℕ} (v : Fin r × C ↪ Fin n)
    (P : C → C → Prop) (H : SimpleGraph (Fin n)) (hle : H ≤ partGraph v P) (U : ℕ)
    (hpair : ∀ i j : Fin r, i < j →
      r*(univ.filter (fun xy : C × C => H.Adj (v (i,xy.1)) (v (j,xy.2)))).card ≤ U) :
    r*H.edgeSet.ncard ≤ r.choose 2 * U := by
  rw [partGraph_count v P H hle,mul_sum]
  calc
    _ ≤ ∑ _ij ∈ (univ : Finset (Fin r × Fin r)).filter fun ij => ij.1 < ij.2, U :=
      sum_le_sum fun ij hij => hpair ij.1 ij.2 (mem_filter.mp hij).2
    _ = _ := by simp [ordered_parts]

end BoundedChordality

namespace BoundedChordality
open Finset
open Classical

theorem sparse_graph_pair {n k L q B d T : ℕ} [NeZero q]
    (hL : L = d*T) (hT : T ≤ L)
    (hwidth : d*(∑ t ∈ range (k+4), L.choose t)*(q-1)^T ≤ q^T)
    (H : SimpleGraph (Fin n)) (A E : Part L q B ↪ Fin n)
    (hA : ∀ i j, ¬ H.Adj (A i) (A j)) (hE : ∀ i j, ¬ H.Adj (E i) (E j))
    (hsep : ∀ i j, A i ≠ E j) (hword : ∀ i j, H.Adj (A i) (E j) → j.1 i.2.2 ≠ 0)
    (bound : ∀ (l c : ℕ) (row : Fin l ↪ Fin n) (col : Fin c → Fin n),
      (∀ i j, ¬ H.Adj (row i) (row j)) → (∀ i j, ¬ H.Adj (col i) (col j)) →
      (∀ i j, row i ≠ col j) →
      (univ.image (fun j : Fin c => univ.filter (fun i : Fin l => H.Adj (row i) (col j)))).card ≤
      ∑ t ∈ range (k+4), l.choose t) :
    d * (univ.filter (fun z : Part L q B × Part L q B => H.Adj (A z.1) (E z.2))).card ≤
      2*(B*L*q^L)^2 := by
  apply pair_sparse hL hT hwidth (fun x y => H.Adj (A x) (E y)) hword
  intro w b
  let row : Fin L ↪ Fin n := ⟨fun i => A (w,b,i), by intro i j h; simpa using A.injective h⟩
  let e := (Fintype.equivFin (Part L q B)).symm
  let f := fun y : Part L q B => univ.filter fun i : Fin L => H.Adj (row i) (E y)
  have h := bound L _ row (fun j => E (e j)) (fun _ _ => hA _ _) (fun _ _ => hE _ _)
    (fun _ _ => hsep _ _)
  change (univ.image (f ∘ e)).card ≤ _ at h
  rw [← image_image,image_univ_of_surjective e.surjective] at h
  exact h
end BoundedChordality

namespace BoundedChordality

open Filter Finset

/-- The exponentially small probability of surviving a long trace dominates
the polynomial trace count on a block of width d*T. -/
theorem choose_width (k d q : ℕ) (hd : 0 < d) (hq : 2 ≤ q) :
    ∃ T : ℕ, 0 < T ∧
      d * (∑ t ∈ range (k+4), (d*T).choose t) * (q-1)^T ≤ q^T := by
  let b := k+4
  let C := (d*b*d^b : ℕ)
  let r := ((q-1 : ℕ) : ℝ) / q
  have hqR : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0<q)
  have hr : r < 1 := by
    dsimp [r]
    rw [div_lt_one hqR]
    exact_mod_cast (by omega : q-1 < q)
  have hh := (tendsto_pow_const_mul_const_pow_of_lt_one b (by dsimp [r]; positivity) hr).const_mul (C:ℝ)
  rw [mul_zero] at hh
  have he := hh.eventually_lt_const (by norm_num : (0:ℝ)<1)
  obtain ⟨T,ht,hT⟩ := (he.and (eventually_ge_atTop (1:ℕ))).exists
  refine ⟨T,by omega,?_⟩
  have hD : (∑ t ∈ range b, (d*T).choose t) ≤ b*(d*T)^b := by
    calc
      _ ≤ ∑ _t ∈ range b, (d*T)^b := by
        apply sum_le_sum
        intro t ht
        exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right (by positivity) (mem_range.mp ht).le)
      _ = _ := by simp
  have hR : C*T^b*(q-1)^T ≤ q^T := by
    have val : (C:ℝ) * (T:ℝ)^b * ((q-1:ℕ):ℝ)^T ≤ (q:ℝ)^T := by
      have ht' : (C:ℝ)*((T:ℝ)^b*r^T) ≤ 1 := ht.le
      dsimp [r] at ht'
      rw [div_pow] at ht'
      rw [←mul_div_assoc, ←mul_div_assoc, div_le_one (by positivity)] at ht'
      simpa only [mul_assoc] using ht'
    exact_mod_cast val
  calc
    _ ≤ d*(b*(d*T)^b)*(q-1)^T := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hD)
    _ = C*T^b*(q-1)^T := by simp [C,mul_pow,mul_assoc]
    _ ≤ _ := hR

private theorem rounded_density {r m n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hr : 2 ≤ r) (hlarge : 2 ≤ ε * r)
    (lower : r*m ≤ n) (upper : n ≤ (r+1)*m) :
    (1/2-ε)*(n:ℝ)^2 ≤ (r.choose 2:ℝ)*(1-1/(r:ℝ))*(m:ℝ)^2 ∧
    (r.choose 2:ℝ)*(2/(r:ℝ))*(m:ℝ)^2 ≤ ε*(n:ℝ)^2 := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast (by omega : 0<r)
  have hlo : (r:ℝ)*m ≤ n := by exact_mod_cast lower
  have hhi : (n:ℝ) ≤ ((r:ℝ)+1)*m := by exact_mod_cast upper
  have hls : ((r:ℝ)*m)^2 ≤ (n:ℝ)^2 := by gcongr
  have hus : (n:ℝ)^2 ≤ (((r:ℝ)+1)*m)^2 := by gcongr
  have hbudget : 2*(r:ℝ)*(m:ℝ)^2 ≤ ε*(n:ℝ)^2 := calc
    _ ≤ (ε*r)*((r:ℝ)*(m:ℝ)^2) := by
      rw [mul_assoc]; gcongr
    _ = ε*((r:ℝ)*m)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hls hε.le
  rw [Nat.cast_choose_two]
  have hA : (r:ℝ)*(r-1)/2*(1-1/r)*(m:ℝ)^2 = (((r:ℝ)-1)*m)^2/2 := by
    field_simp
  have hB : (r:ℝ)*(r-1)/2*(2/r)*(m:ℝ)^2 = ((r:ℝ)-1)*m^2 := by
    field_simp
  rw [hA,hB]
  constructor
  · nlinarith only [hus,hbudget]
  · nlinarith [mul_nonneg hrR.le (sq_nonneg (m:ℝ)),sq_nonneg (m:ℝ)]

/-- Integral parameters for the word host. There are r independent parts with
m active vertices each and fewer than r*L*r^L unused vertices. -/
theorem host_parameters (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r T : ℕ, 2 ≤ r ∧ 0 < T ∧
      r * (∑ t ∈ range (k+4), (r*T).choose t) * (r-1)^T ≤ r^T ∧
      ∀ᶠ n : ℕ in atTop,
        let L := r*T
        let B := n/(r*L*r^L)
        let m := B*L*r^L
        0 < B ∧ r*m ≤ n ∧
        (1/2-ε)*(n:ℝ)^2 ≤ (r.choose 2:ℝ)*(1-1/(r:ℝ))*(m:ℝ)^2 ∧
        (r.choose 2:ℝ)*(2/(r:ℝ))*(m:ℝ)^2 ≤ ε*(n:ℝ)^2 := by
  obtain ⟨a,ha⟩ := exists_nat_gt (2/ε)
  let r := a+2
  have hr : 2 ≤ r := by dsimp [r]; omega
  have hlarge : 2 ≤ ε * r := by
    have := (div_lt_iff₀ hε).mp ha
    dsimp [r]; push_cast; nlinarith
  obtain ⟨T,ht,hwidth⟩ := choose_width k r r (by omega) hr
  refine ⟨r,T,hr,ht,hwidth,?_⟩
  let L := r*T
  let P := r*L*r^L
  have hL : 0<L := by dsimp [L]; positivity
  have hP : 0<P := by dsimp [P]; positivity
  filter_upwards [eventually_ge_atTop (P*P)] with n hn
  let B := n/P
  let m := B*L*r^L
  have hB : P ≤ B := (Nat.le_div_iff_mul_le hP).mpr hn
  have hBw : B ≤ m := by
    dsimp [m]
    exact (Nat.le_mul_of_pos_right _ hL).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have eq : r*m = P*B := by dsimp [m,P]; ring
  have hmul : n % P + P*B = n := Nat.mod_add_div n P
  have hmod : n % P < m := (Nat.mod_lt n hP).trans_le (hB.trans hBw)
  change 0<B ∧ r*m ≤ n ∧ _
  have hlo : r*m ≤ n := by rw [eq]; omega
  have hhi : n ≤ (r+1)*m := by rw [Nat.add_mul,one_mul,eq]; omega
  exact ⟨by omega,hlo,rounded_density hε hr hlarge hlo hhi⟩

end BoundedChordality

namespace BoundedChordality

open Filter Finset Classical

/-- The arithmetic and padding lift a finite word host to all sufficiently large orders. -/
theorem h2_of_finite (finiteHost : ∀ (k r T B n : ℕ), 2 ≤ r → 0 < T → 0 < B →
    let L := r*T
    let m := B*L*r^L
    r * (∑ t ∈ range (k+4), L.choose t) * (r-1)^T ≤ r^T → r*m ≤ n →
    ∃ G : SimpleGraph (Fin n), r*G.edgeSet.ncard = r.choose 2*((r-1)*m^2) ∧
    ∀ H : SimpleGraph (Fin n), H ≤ G →
      (∀ (L c : ℕ) (row : Fin L ↪ Fin n) (col : Fin c → Fin n),
       (∀ i j, ¬ H.Adj (row i) (row j)) → (∀ i j, ¬ H.Adj (col i) (col j)) →
       (∀ i j, row i ≠ col j) →
       (univ.image (fun j : Fin c => univ.filter (fun i : Fin L => H.Adj (row i) (col j)))).card ≤
         ∑ t ∈ range (k+4), L.choose t) →
       r*H.edgeSet.ncard ≤ r.choose 2*(2*m^2)) : BoundedChordality.Limit.H2 := by
  intro k _ ε hε
  obtain ⟨r,T,hr,hT,hwidth,he⟩ := host_parameters k hε
  filter_upwards [he] with n hn
  let L := r*T
  let B := n/(r*L*r^L)
  let m := B*L*r^L
  change 0<B ∧ r*m ≤ n ∧ _ at hn
  obtain ⟨hB,hactive,hdense,hsparse⟩ := hn
  change (1/2-ε)*(n:ℝ)^2 ≤ (r.choose 2:ℝ)*(1-1/(r:ℝ))*(m:ℝ)^2 at hdense
  change (r.choose 2:ℝ)*(2/(r:ℝ))*(m:ℝ)^2 ≤ ε*(n:ℝ)^2 at hsparse
  obtain ⟨G,heq,hs⟩ := finiteHost k r T B n hr hT hB hwidth hactive
  have hrR : (0:ℝ) < r := by exact_mod_cast (by omega : 0<r)
  have heqR : (r:ℝ)*G.edgeSet.ncard = (r.choose 2:ℝ)*((r-1)*m^2) := by
    have castSub : ((r-1:ℕ):ℝ) = (r:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ r)]; norm_num
    rw [← castSub]
    exact_mod_cast (show r*G.edgeSet.ncard = r.choose 2*((r-1)*m^2) from heq)
  refine ⟨G,hdense.trans ?_,?_⟩
  · apply (mul_le_mul_iff_right₀ hrR).mp
    rw [heqR]
    field_simp
    linarith
  · intro H hsub traces
    have hh := hs H hsub traces
    have hhR : (r:ℝ)*H.edgeSet.ncard ≤ (r.choose 2:ℝ)*(2*m^2) := by
      exact_mod_cast (show r*H.edgeSet.ncard ≤ r.choose 2*(2*m^2) from hh)
    apply le_trans _ hsparse
    apply (mul_le_mul_iff_right₀ hrR).mp
    calc
      _ ≤ _ := hhR
      _ = _ := by field_simp

end BoundedChordality

namespace BoundedChordality
open Finset
open Classical

theorem word_host_pair {n k L q B d T r : ℕ} [NeZero q]
    (hL : L = d*T) (hT : T ≤ L)
    (hwidth : d*(∑ t ∈ range (k+4), L.choose t)*(q-1)^T ≤ q^T)
    (v : Fin r × Part L q B ↪ Fin n)
    (H : SimpleGraph (Fin n)) (h : H ≤ partGraph v (fun x y => y.1 x.2.2 ≠ 0))
    (bound : ∀ (l c : ℕ) (row : Fin l ↪ Fin n) (col : Fin c → Fin n),
      (∀ i j, ¬ H.Adj (row i) (row j)) → (∀ i j, ¬ H.Adj (col i) (col j)) →
      (∀ i j, row i ≠ col j) →
      (univ.image (fun j : Fin c => univ.filter (fun i : Fin l => H.Adj (row i) (col j)))).card ≤
      ∑ t ∈ range (k+4), l.choose t)
    {i j : Fin r} (hij : i < j) :
    d * (univ.filter (fun z : Part L q B × Part L q B => H.Adj (v (i,z.1)) (v (j,z.2)))).card ≤
      2*(B*L*q^L)^2 := by
  let slot (a : Fin r) : Part L q B ↪ Fin n :=
    ⟨fun x => v (a,x), fun _ _ he => (Prod.mk.inj (v.injective he)).2⟩
  have indep (a : Fin r) (x y : Part L q B) : ¬ H.Adj (slot a x) (slot a y) := by
    intro he
    simpa using (partGraph_adj v (fun x y => y.1 x.2.2 ≠ 0)).mp (h he)
  apply sparse_graph_pair hL hT hwidth H (slot i) (slot j) (indep i) (indep j) _ _ bound
  · intro x y he; exact hij.ne (Prod.mk.inj (v.injective he)).1
  · intro x y he
    rcases (partGraph_adj v (fun x y => y.1 x.2.2 ≠ 0)).mp (h he) with hgood|hbad
    · exact hgood.2
    · exact False.elim (lt_asymm hij hbad.1)
end BoundedChordality

namespace BoundedChordality
open Finset Classical

/-- An explicit finite r-partite graph, with padding to n vertices. -/
theorem finite_host {n k r L B T : ℕ} (hr : 2 ≤ r) (ht : 0 < T) (hL : L=r*T)
    (hwidth : r*(∑ t ∈ range (k+4), L.choose t)*(r-1)^T ≤ r^T)
    (hfit : r*(B*L*r^L) ≤ n) :
    ∃ G : SimpleGraph (Fin n),
      r*G.edgeSet.ncard = r.choose 2*((r-1)*(B*L*r^L)^2) ∧
      ∀ H : SimpleGraph (Fin n), H ≤ G →
      (∀ (l c : ℕ) (row : Fin l ↪ Fin n) (col : Fin c → Fin n),
        (∀ i j, ¬ H.Adj (row i) (row j)) → (∀ i j, ¬ H.Adj (col i) (col j)) →
        (∀ i j, row i ≠ col j) →
        (univ.image (fun j : Fin c => univ.filter (fun i : Fin l => H.Adj (row i) (col j)))).card ≤
        ∑ t ∈ range (k+4), l.choose t) →
      r*H.edgeSet.ncard ≤ r.choose 2*(2*(B*L*r^L)^2) := by
  have : NeZero r := ⟨by omega⟩
  let v := partEmbedding hfit
  let P := fun (x y : Part L r B) => y.1 x.2.2 ≠ 0
  have hlpos : 0<L := by rw [hL]; positivity
  have htL : T≤L := by rw [hL]; exact Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨partGraph v P,host_full_count hlpos v,?_⟩
  intro H hH htr
  apply host_sparse_count v P H hH
  exact fun _i _j hij => word_host_pair hL htL hwidth v H hH htr hij

end BoundedChordality

private theorem host_bound_checked : BoundedChordality.Limit.H2 := by
  apply BoundedChordality.h2_of_finite
  intro k r T B n hr hT _
  dsimp only
  intro hwidth hfit
  exact BoundedChordality.finite_host hr hT rfl hwidth hfit

theorem OMA.solution : type_of% @OMA.S_mo_163997.main :=
  BoundedChordality.Limit.main trace_bound_checked host_bound_checked
