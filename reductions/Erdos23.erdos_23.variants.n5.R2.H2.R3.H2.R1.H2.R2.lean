import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1

-- Reduction Erdos23.erdos_23.variants.n5.R2.H2.R3.H2.R1.H2.R2 of step Erdos23.erdos_23.variants.n5.R2.H2.R3.H2.R1.H2
-- Credit: @git-xuan

namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R2

open Finset SimpleGraph
open scoped Classical BigOperators

/- The neighborhood cut identity is adapted from the merged reduction
   by qu1r0ra (PR 66867). The two-sided neighborhood representation,
   the high-degree edge and the six-column case split are independent. -/
private lemma neighborhood_cut (K : SimpleGraph (Fin 22)) (tri : K.CliqueFree 3) (v : Fin 22) :
    let c (i : Fin 22) := decide (K.Adj v i)
    (∑ i, ∑ j, if K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) +
      2 * (∑ i ∈ K.neighborFinset v, K.degree i) = 2 * K.edgeFinset.card := by
  intro c
  let w (i j : Fin 22) := if K.Adj i j then (1 : ℕ) else 0
  let P := ∑ i ∈ K.neighborFinset v, K.degree i
  have sym (i j : Fin 22) : w i j = w j i := by simp only [w, K.adj_comm i j]
  have row (i : Fin 22) : (∑ j, w i j) = K.degree i := by
    rw [← K.card_neighborFinset_eq_degree, K.neighborFinset_eq_filter, card_filter]
  have first : (∑ i, ∑ j, w v i * w i j) = P := by
    simp_rw [← mul_sum, row]
    simp only [P, w, K.neighborFinset_eq_filter, sum_filter, ite_mul, one_mul, zero_mul]
  have second : (∑ i, ∑ j, w v j * w i j) = P := by
    rw [sum_comm, ← first]
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by rw [sym j i]))
  have edge (i j : Fin 22) :
      (if K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) +
        w v i * w i j + w v j * w i j = w i j := by
    by_cases h : K.Adj i j <;> by_cases a : K.Adj v i <;> by_cases b : K.Adj v j <;>
      simp [w, c, h, a, b]
    exact (tri _ (is3Clique_triple_iff.mpr ⟨a, b, h⟩)).elim
  have total := sum_congr (s₁ := univ) rfl
    (fun i _ => sum_congr (s₁ := univ) rfl (fun j _ => edge i j))
  simp only [sum_add_distrib, first, second, row, K.sum_degrees_eq_twice_card_edges] at total
  change _ + 2 * P = _
  omega

private lemma high_edge (K : SimpleGraph (Fin 22))
    (few : (univ.filter (fun i => K.degree i ≤ 7)).card ≤ 9) :
    ∃ u v, K.Adj u v ∧ 8 ≤ K.degree u ∧ 8 ≤ K.degree v := by
  classical
  let L := univ.filter (fun i => K.degree i ≤ 7)
  let H := Lᶜ
  have high {i} (hi : i ∈ H) : 8 ≤ K.degree i := by
    simpa [H, L, Nat.succ_le_iff] using hi
  by_contra! no
  have incident (i) (hi : i ∈ H) : K.neighborFinset i ⊆ L := by
    intro j hj
    apply mem_filter.mpr
    exact ⟨mem_univ _, by have := no i j ((K.mem_neighborFinset i j).mp hj) (high hi); omega⟩
  let w (i j : Fin 22) : ℕ := if K.Adj i j then 1 else 0
  have row (s : Finset (Fin 22)) (i) :
      (∑ j ∈ s, w i j) = (s ∩ K.neighborFinset i).card := by
    rw [← card_filter]
    congr 1
    ext j
    simp
  have cross : (∑ i ∈ H, K.degree i) ≤ ∑ j ∈ L, K.degree j := by
    calc
      _ = ∑ i ∈ H, ∑ j ∈ L, w i j := by
        refine sum_congr rfl (fun i hi => ?_)
        rw [row, inter_eq_right.mpr (incident i hi), K.card_neighborFinset_eq_degree]
      _ = ∑ j ∈ L, ∑ i ∈ H, w j i := by
        rw [sum_comm]
        exact sum_congr rfl (fun j _ => sum_congr rfl (fun i _ => by simp only [w, K.adj_comm i j]))
      _ ≤ _ := by
        refine sum_le_sum (fun j _ => ?_)
        rw [row, ← K.card_neighborFinset_eq_degree]
        exact card_le_card inter_subset_right
  have hi := sum_le_sum (s := H) (fun i hi => high hi)
  have lo := sum_le_sum (s := L) (fun i (hi : i ∈ L) => (mem_filter.mp hi).2)
  have hc : H.card = 22 - L.card := by simp only [H, card_compl, Fintype.card_fin]
  change L.card ≤ 9 at few
  simp only [sum_const, Nat.nsmul_eq_mul] at hi lo
  omega

private lemma common (K : SimpleGraph (Fin 22))
    (sat : Maximal (fun T : SimpleGraph (Fin 22) => T.CliqueFree 3) K)
    {i j : Fin 22} (ne : i ≠ j) (hn : ¬ K.Adj i j) :
    ∃ k, K.Adj i k ∧ K.Adj j k := by
  obtain ⟨s, hi, hj, a, b⟩ := exists_of_maximal_cliqueFree_not_adj (n := 2) sat ne hn
  have cs := a.card_eq
  rw [card_insert_of_notMem hi] at cs
  obtain ⟨k, hk⟩ := card_pos.mp (show 0 < s.card by omega)
  exact ⟨k, a.1 (mem_insert_self ..) (mem_insert_of_mem hk) (fun e => hi (e ▸ hk)),
    b.1 (mem_insert_self ..) (mem_insert_of_mem hk) (fun e => hj (e ▸ hk))⟩

private lemma signature (K : SimpleGraph (Fin 22))
    (sat : Maximal (fun T : SimpleGraph (Fin 22) => T.CliqueFree 3) K)
    {u v : Fin 22} (uv : K.Adj u v) :
    let P := K.neighborFinset u
    let Q := K.neighborFinset v
    let X := (P ∪ Q)ᶜ
    let t := fun i => K.neighborFinset i ∩ X
    Disjoint P Q ∧ ∀ i j, K.Adj i j ↔
      i ∈ t j ∨ j ∈ t i ∨
      ((i ∈ P ∧ j ∈ Q ∨ i ∈ Q ∧ j ∈ P) ∧ Disjoint (t i) (t j)) := by
  intro P Q X t
  have tri {i j k : Fin 22} (a : K.Adj i j) (b : K.Adj i k) (c : K.Adj j k) : False :=
    sat.1 _ (is3Clique_triple_iff.mpr ⟨a,b,c⟩)
  have apart : Disjoint P Q := disjoint_left.mpr (fun k pk qk =>
    tri uv ((K.mem_neighborFinset u k).mp pk) ((K.mem_neighborFinset v k).mp qk))
  have indP {i j} (a : i ∈ P) (b : j ∈ P) : ¬K.Adj i j :=
    tri ((K.mem_neighborFinset u i).mp a) ((K.mem_neighborFinset u j).mp b)
  have indQ {i j} (a : i ∈ Q) (b : j ∈ Q) : ¬K.Adj i j :=
    tri ((K.mem_neighborFinset v i).mp a) ((K.mem_neighborFinset v j).mp b)
  have cross {i j} (a : i ∈ P) (b : j ∈ Q) (d : Disjoint (t i) (t j)) : K.Adj i j := by
    by_contra hn
    have ne : i ≠ j := by
      rintro rfl
      exact Finset.disjoint_left.mp apart a b
    obtain ⟨k, ik, jk⟩ := common K sat ne hn
    have kx : k ∈ X := by
      simp only [X, mem_compl, mem_union, not_or]
      exact ⟨fun kp => indP a kp ik, fun kq => indQ b kq jk⟩
    exact disjoint_left.mp d (mem_inter.mpr ⟨(K.mem_neighborFinset i k).mpr ik,kx⟩)
      (mem_inter.mpr ⟨(K.mem_neighborFinset j k).mpr jk,kx⟩)
  refine ⟨apart, fun i j => ⟨fun h => ?_, fun rhs => ?_⟩⟩
  · by_cases ix : i ∈ X
    · exact Or.inl (mem_inter.mpr ⟨(K.mem_neighborFinset j i).mpr h.symm,ix⟩)
    by_cases jx : j ∈ X
    · exact Or.inr (Or.inl (mem_inter.mpr ⟨(K.mem_neighborFinset i j).mpr h,jx⟩))
    apply Or.inr ∘ Or.inr
    refine ⟨?_, disjoint_left.mpr (fun k ik jk => tri h
      ((K.mem_neighborFinset i k).mp (mem_inter.mp ik).1)
      ((K.mem_neighborFinset j k).mp (mem_inter.mp jk).1))⟩
    simp only [X, mem_compl, not_not, mem_union] at ix jx
    rcases ix with ip | iq <;> rcases jx with jp | jq
    · exact (indP ip jp h).elim
    · exact Or.inl ⟨ip,jq⟩
    · exact Or.inr ⟨iq,jp⟩
    · exact (indQ iq jq h).elim
  · rcases rhs with a | b | ⟨h, d⟩
    · exact ((K.mem_neighborFinset j i).mp (mem_inter.mp a).1).symm
    · exact (K.mem_neighborFinset i j).mp (mem_inter.mp b).1
    · rcases h with ⟨ip,jq⟩ | ⟨iq,jp⟩
      · exact cross ip jq d
      · exact (cross jp iq d.symm).symm


/-- Signature tables with at most five columns. -/
def H1 : Prop :=
  ∀ (P Q : Finset (Fin 22)) (t : Fin 22 → Finset (Fin 22)),
    let X := (P ∪ Q)ᶜ
    let A (i j : Fin 22) := i ∈ t j ∨ j ∈ t i ∨
      ((i ∈ P ∧ j ∈ Q ∨ i ∈ Q ∧ j ∈ P) ∧ Disjoint (t i) (t j))
    let N (i : Fin 22) := univ.filter (A i)
    Disjoint P Q → 8 ≤ P.card → 8 ≤ Q.card → X.card ≤ 5 →
    (∀ i, t i ⊆ X) → (∀ i, i ∉ t i) →
    (∃ i ∈ P, t i = ∅) → (∃ i ∈ Q, t i = ∅) →
    (∀ i ∈ X, ∀ j ∈ X, j ∈ t i ↔ i ∈ t j) →
    (∀ i j, A i j → Disjoint (N i) (N j)) →
    (∀ i j, i ≠ j → ¬ A i j → ¬ Disjoint (N i) (N j)) →
    (∀ i, 7 ≤ (N i).card) → (univ.filter (fun i => (N i).card ≤ 7)).card ≤ 9 →
    (∀ i, 2 * ((∑ j ∈ N i, (N j).card) + 17) ≤ ∑ j, (N j).card) →
    ∃ c : Fin 22 → Bool, (∑ i, ∑ j, if A i j ∧ c i = c j then (1 : ℕ) else 0) < 34

/-- Six columns, two sides of size eight and no high-degree edge of sum seventeen. -/
def H2 : Prop :=
  ∀ (P Q : Finset (Fin 22)) (t : Fin 22 → Finset (Fin 22)),
    let X := (P ∪ Q)ᶜ
    let A (i j : Fin 22) := i ∈ t j ∨ j ∈ t i ∨
      ((i ∈ P ∧ j ∈ Q ∨ i ∈ Q ∧ j ∈ P) ∧ Disjoint (t i) (t j))
    let N (i : Fin 22) := univ.filter (A i)
    Disjoint P Q → P.card = 8 → Q.card = 8 → X.card = 6 →
    (∀ i, t i ⊆ X) → (∀ i, i ∉ t i) →
    (∃ i ∈ P, t i = ∅) → (∃ i ∈ Q, t i = ∅) →
    (∀ i ∈ X, ∀ j ∈ X, j ∈ t i ↔ i ∈ t j) →
    (∀ i j, A i j → Disjoint (N i) (N j)) →
    (∀ i j, i ≠ j → ¬ A i j → ¬ Disjoint (N i) (N j)) →
    (∀ i, 7 ≤ (N i).card) → (univ.filter (fun i => (N i).card ≤ 7)).card ≤ 9 →
    (∀ i, 2 * ((∑ j ∈ N i, (N j).card) + 17) ≤ ∑ j, (N j).card) →
    (∀ i j, A i j → 8 ≤ (N i).card → 8 ≤ (N j).card → (N i).card + (N j).card ≤ 16) →
    ∃ c : Fin 22 → Bool, (∑ i, ∑ j, if A i j ∧ c i = c j then (1 : ℕ) else 0) < 34

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1.H2 := by
  intro small six G tri least minG
  by_contra failure
  have fewG : (univ.filter (fun i => G.degree i ≤ 7)).card ≤ 9 := by
    by_contra! many
    exact failure (Or.inr many)
  obtain ⟨K, sub, sat⟩ := Finite.exists_le_maximal
    (p := fun T : SimpleGraph (Fin 22) => T.CliqueFree 3) tri
  have de (i : Fin 22) : G.degree i ≤ K.degree i := G.degree_le_of_le sub
  have lower (i : Fin 22) : 7 ≤ K.degree i := (minG i).trans (de i)
  have few : (univ.filter (fun i => K.degree i ≤ 7)).card ≤ 9 :=
    (card_le_card (fun i hi => mem_filter.mpr
      ⟨mem_univ _, (de i).trans (mem_filter.mp hi).2⟩)).trans fewG
  have floor (c : Fin 22 → Bool) :
      34 ≤ ∑ i, ∑ j, if K.Adj i j ∧ c i = c j then (1 : ℕ) else 0 := by
    have h := least.2 (Set.mem_range_self c)
    refine h.trans (sum_le_sum (fun i _ => sum_le_sum (fun j _ => ?_)))
    by_cases same : G.Adj i j ∧ c i = c j
    · simp [same, show K.Adj i j ∧ c i = c j from ⟨sub same.1, same.2⟩]
    · simp [same]
  have bounds (i : Fin 22) :
      2 * ((∑ j ∈ K.neighborFinset i, K.degree j) + 17) ≤ ∑ j, K.degree j := by
    have h := neighborhood_cut K sat.1 i
    dsimp only at h
    have hc := floor (fun j => decide (K.Adj i j))
    rw [K.sum_degrees_eq_twice_card_edges]
    omega
  obtain ⟨u, v, uv, hu, hv, best⟩ :
      ∃ u v, K.Adj u v ∧ 8 ≤ K.degree u ∧ 8 ≤ K.degree v ∧
        (17 ≤ K.degree u + K.degree v ∨
         ∀ i j, K.Adj i j → 8 ≤ K.degree i → 8 ≤ K.degree j → K.degree i + K.degree j ≤ 16) := by
    by_cases above : ∃ u v, K.Adj u v ∧ 8 ≤ K.degree u ∧ 8 ≤ K.degree v ∧ 17 ≤ K.degree u + K.degree v
    · obtain ⟨u,v,uv,hu,hv,h⟩ := above
      exact ⟨u,v,uv,hu,hv,Or.inl h⟩
    · obtain ⟨u,v,uv,hu,hv⟩ := high_edge K few
      refine ⟨u,v,uv,hu,hv,Or.inr (fun i j ij hi hj => ?_)⟩
      by_contra! h
      exact above ⟨i,j,ij,hi,hj,h⟩
  let P := K.neighborFinset u
  let Q := K.neighborFinset v
  let X := (P ∪ Q)ᶜ
  let t (i : Fin 22) := K.neighborFinset i ∩ X
  let A (i j : Fin 22) := i ∈ t j ∨ j ∈ t i ∨
    ((i ∈ P ∧ j ∈ Q ∨ i ∈ Q ∧ j ∈ P) ∧ Disjoint (t i) (t j))
  let N (i : Fin 22) := univ.filter (A i)
  obtain ⟨apart, repr⟩ := signature K sat uv
  change Disjoint P Q at apart
  change ∀ i j, K.Adj i j ↔ A i j at repr
  have nr (i) : N i = K.neighborFinset i := by
    ext j
    simpa only [N, mem_filter, mem_univ, true_and, K.mem_neighborFinset] using (repr i j).symm
  have nd (i) : (N i).card = K.degree i := by rw [nr, K.card_neighborFinset_eq_degree]
  have tsub (i) : t i ⊆ X := inter_subset_right
  have ir (i) : i ∉ t i := fun hi => K.loopless.irrefl i ((K.mem_neighborFinset i i).mp (mem_inter.mp hi).1)
  have emptyP : ∃ i ∈ P, t i = ∅ := by
    refine ⟨v,(K.mem_neighborFinset u v).mpr uv,eq_empty_iff_forall_notMem.mpr (fun k hk => ?_)⟩
    exact (mem_compl.mp (mem_inter.mp hk).2) (mem_union_right P (mem_inter.mp hk).1)
  have emptyQ : ∃ i ∈ Q, t i = ∅ := by
    refine ⟨u,(K.mem_neighborFinset v u).mpr uv.symm,eq_empty_iff_forall_notMem.mpr (fun k hk => ?_)⟩
    exact (mem_compl.mp (mem_inter.mp hk).2) (mem_union_left Q (mem_inter.mp hk).1)
  have symmetric (i) (hi : i ∈ X) (j) (hj : j ∈ X) : j ∈ t i ↔ i ∈ t j := by
    simp only [t, mem_inter, K.mem_neighborFinset, hi, hj, and_true, K.adj_comm i j]
  have triangles (i j) (h : A i j) : Disjoint (N i) (N j) := by
    rw [nr, nr]
    exact disjoint_left.mpr (fun k ik jk => sat.1 _ (is3Clique_triple_iff.mpr
      ⟨(repr i j).mpr h, (K.mem_neighborFinset i k).mp ik, (K.mem_neighborFinset j k).mp jk⟩))
  have saturated (i j) (ne : i ≠ j) (hn : ¬ A i j) : ¬ Disjoint (N i) (N j) := by
    obtain ⟨k,ik,jk⟩ := common K sat ne (fun h => hn ((repr i j).mp h))
    rw [nr, nr]
    exact fun d => disjoint_left.mp d ((K.mem_neighborFinset i k).mpr ik) ((K.mem_neighborFinset j k).mpr jk)
  have lowerN (i) : 7 ≤ (N i).card := by simpa only [nd] using lower i
  have fewN : (univ.filter (fun i => (N i).card ≤ 7)).card ≤ 9 := by simpa only [nd] using few
  have boundsN (i) : 2 * ((∑ j ∈ N i, (N j).card) + 17) ≤ ∑ j, (N j).card := by
    simpa only [nr, K.card_neighborFinset_eq_degree] using bounds i
  have cp : P.card = K.degree u := K.card_neighborFinset_eq_degree u
  have cq : Q.card = K.degree v := K.card_neighborFinset_eq_degree v
  have sizes : X.card + (P.card + Q.card) = 22 := by
    rw [← card_union_of_disjoint apart]
    simpa [X] using card_compl_add_card (P ∪ Q)
  suffices cut : ∃ c : Fin 22 → Bool, (∑ i, ∑ j, if A i j ∧ c i = c j then (1 : ℕ) else 0) < 34 by
    obtain ⟨c,hc⟩ := cut
    simp only [← repr] at hc
    exact (not_lt_of_ge (floor c)) hc
  by_cases short : X.card ≤ 5
  · exact small P Q t apart (by omega) (by omega) short tsub ir emptyP emptyQ symmetric triangles saturated lowerN fewN boundsN
  · have nx : X.card = 6 := by omega
    have p8 : P.card = 8 := by omega
    have q8 : Q.card = 8 := by omega
    have edgeBound (i j) (h : A i j) (hi : 8 ≤ (N i).card) (hj : 8 ≤ (N j).card) :
        (N i).card + (N j).card ≤ 16 := by
      simp only [nd] at hi hj ⊢
      rcases best with big | cap
      · omega
      · exact cap i j ((repr i j).mpr h) hi hj
    exact six P Q t apart p8 q8 nx tsub ir emptyP emptyQ symmetric triangles saturated lowerN fewN boundsN edgeBound

end OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R2
