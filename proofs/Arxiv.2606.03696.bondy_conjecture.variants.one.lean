import FormalConjectures.Arxiv.«2606.03696».BondyLongestCycles

/-! Dirac's theorem via a maximal path and Pósa-style chord closure. -/

open SimpleGraph Finset

namespace OMA.Dirac

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def Cyc (G : SimpleGraph V) (c : List V) : Prop :=
  c.IsChain G.Adj ∧ ∀ a ∈ c.getLast?, ∀ b ∈ c.head?, G.Adj a b

lemma rot {c : List V} (hc : Cyc G c) {q : V} (hq : q ∈ c) :
    ∃ c' : List V, c'.Perm c ∧ c'.IsChain G.Adj ∧ c'.head? = some q := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hq
  refine ⟨(q :: B) ++ A, List.perm_append_comm, ?_, by simp⟩
  have hch := List.isChain_append.1 hc.1
  refine List.isChain_append.2 ⟨hch.2.1, hch.1, fun x hx y hy => hc.2 x ?_ y ?_⟩
  · rw [List.getLast?_append, Option.mem_def.1 hx]; rfl
  · rw [List.head?_append, Option.mem_def.1 hy]; rfl

lemma cycle_of_list (c : List V) (hnd : c.Nodup) (hc : Cyc G c) (h3 : 3 ≤ c.length) :
    c.length ∈ G.cycleLengths := by
  have hne : c ≠ [] := by rintro rfl; simp at h3
  set W := Walk.ofSupport c hne hc.1
  have hpath : W.IsPath := Walk.IsPath.mk' (by rw [Walk.support_ofSupport]; exact hnd)
  have hadj : G.Adj (c.head hne) (c.getLast hne) :=
    (hc.2 _ (List.getLast?_eq_some_getLast hne) _ (List.head?_eq_some_head hne)).symm
  refine ⟨c.head hne, Walk.cons hadj W.reverse, ?_, by
    rw [Walk.length_cons, Walk.length_reverse, Walk.length_ofSupport]; omega⟩
  rw [Walk.cons_isCycle_iff, Walk.edges_reverse, List.mem_reverse]
  refine ⟨hpath.reverse, ?_⟩
  have hedge : ∀ {u v : V} (p : G.Walk u v), p.IsPath → 2 ≤ p.length → s(u, v) ∉ p.edges := by
    intro u v p hp hlen
    cases p with
    | nil => simp at hlen
    | @cons _ w _ hadj' p' =>
      intro hm
      have hnd' := (List.nodup_cons.1 (Walk.support_cons _ _ ▸ hp.support_nodup)).1
      rcases List.mem_cons.1 (Walk.edges_cons _ _ ▸ hm) with h | h
      · rcases Sym2.eq_iff.1 h with ⟨-, rfl⟩ | ⟨rfl, -⟩
        · cases p' with
          | nil => simp at hlen
          | cons _ _ => exact (List.nodup_cons.1 hp.of_cons.support_nodup).1 (Walk.end_mem_support _)
        · exact hadj'.ne rfl
      · exact hnd' (Walk.fst_mem_support_of_mem_edges p' h)
  exact hedge W hpath (by rw [Walk.length_ofSupport]; omega)

theorem dirac [DecidableRel G.Adj] (h3 : 3 ≤ Fintype.card V)
    (hconn : ∀ a b : V, G.Reachable a b) (hdeg : ∀ v, Fintype.card V ≤ 2 * G.degree v) :
    ∃ c : List V, c.Nodup ∧ Cyc G c ∧ c.length = Fintype.card V := by
  classical
  set n := Fintype.card V
  obtain ⟨v0⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  let PP (k : ℕ) : Prop := ∃ l : List V, (l.Nodup ∧ l.IsChain G.Adj) ∧ l.length = k
  have h1 : PP 1 := ⟨[v0], ⟨by simp, List.isChain_singleton _⟩, rfl⟩
  set M := Nat.findGreatest PP n
  obtain ⟨l, ⟨hlnd, hlch⟩, hlM⟩ : PP M := Nat.findGreatest_spec (by omega) h1
  have hmax : ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → l'.length ≤ M :=
    fun l' h1 h2 => Nat.le_findGreatest h1.length_le_card ⟨l', ⟨h1, h2⟩, rfl⟩
  have hM1 : 1 ≤ M := Nat.le_findGreatest (by omega) h1
  have hl_ne : l ≠ [] := by rintro rfl; simp at hlM; omega
  have hmn : l.length ≤ n := hlnd.length_le_card
  have ext : ∀ {l' : List V} (hne' : l' ≠ []), l'.Nodup → l'.IsChain G.Adj → l'.length = M →
      ∀ y, G.Adj (l'.head hne') y → y ∈ l' := fun {l'} hne' hnd' hch' hlen' y hy => by
    by_contra hyl
    have := hmax (y :: l') (List.nodup_cons.2 ⟨hyl, hnd'⟩) (List.IsChain.cons_of_ne_nil hne' hch' hy.symm)
    simp [hlen'] at this
  have ext0 : ∀ y, G.Adj l[0] y → y ∈ l := fun y hy => ext hl_ne hlnd hlch hlM y (by simpa [List.head_eq_getElem] using hy)
  have extL : ∀ y, G.Adj l[l.length - 1] y → y ∈ l := fun y hy => by
    have hne' : l.reverse ≠ [] := by simp [hl_ne]
    have hch' : l.reverse.IsChain G.Adj := List.isChain_reverse.2 (hlch.imp fun _ _ h => h.symm)
    have hhd : l.reverse.head hne' = l[l.length - 1] := by
      rw [List.head_reverse, List.getLast_eq_getElem]
    exact List.mem_reverse.1 (ext hne' (List.nodup_reverse.2 hlnd) hch' (by simp [hlM]) y (hhd ▸ hy))
  set m := l.length
  let S := univ.filter fun j : Fin (m - 1) => G.Adj l[0] l[j.1 + 1]
  let T := univ.filter fun j : Fin (m - 1) => G.Adj l[j.1] l[m - 1]
  have hS : G.degree l[0] ≤ S.card := by
    rw [← card_neighborFinset_eq_degree]
    refine (card_le_card fun y hy => ?_).trans (card_image_le (f := fun j : Fin (m - 1) => l[j.1 + 1]))
    have hy' : G.Adj l[0] y := (mem_neighborFinset ..).1 hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (ext0 y hy')
    have hk0 : k ≠ 0 := fun h => by subst h; exact hy'.ne rfl
    exact mem_image.2 ⟨⟨k - 1, by omega⟩, by simp [S, show k - 1 + 1 = k by omega, hy'], by simp [show k - 1 + 1 = k by omega]⟩
  have hT : G.degree l[m - 1] ≤ T.card := by
    rw [← card_neighborFinset_eq_degree]
    refine (card_le_card fun y hy => ?_).trans (card_image_le (f := fun j : Fin (m - 1) => l[j.1]))
    have hy' : G.Adj l[m - 1] y := (mem_neighborFinset ..).1 hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (extL y hy')
    have hkm : k ≠ m - 1 := fun h => by subst h; exact hy'.ne rfl
    exact mem_image.2 ⟨⟨k, by omega⟩, mem_filter.2 ⟨mem_univ _, hy'.symm⟩, rfl⟩
  obtain ⟨j, hjS, hjT⟩ : ∃ j, j ∈ S ∧ j ∈ T := by
    by_contra hcon
    have hle := card_le_card (subset_univ (S ∪ T))
    rw [card_union_of_disjoint (disjoint_left.2 (by simpa using hcon)), card_univ, Fintype.card_fin] at hle
    have := hdeg l[0]; have := hdeg l[m - 1]; omega
  have hA : G.Adj l[0] l[j.1 + 1] := (mem_filter.1 hjS).2
  have hB : G.Adj l[j.1] l[m - 1] := (mem_filter.1 hjT).2
  set c := l.take (j.1 + 1) ++ (l.drop (j.1 + 1)).reverse
  have hperm : c.Perm l := by
    simpa [List.take_append_drop] using List.Perm.append_left (l.take (j.1 + 1)) (List.reverse_perm (l.drop (j.1 + 1)))
  have hcnd : c.Nodup := hperm.nodup_iff.2 hlnd
  have hj1 : j.1 < l.length := by omega
  have hj2 : j.1 + 1 < l.length := by omega
  have hcyc : Cyc G c := by
    refine ⟨List.isChain_append.2 ⟨hlch.take _, List.isChain_reverse.2 ((hlch.drop _).imp fun _ _ h => h.symm),
      fun x hx y hy => ?_⟩, fun a ha b hb => ?_⟩
    · rw [List.getLast?_take, if_neg (by omega), Nat.add_sub_cancel, List.getElem?_eq_getElem hj1] at hx
      rw [List.head?_reverse, List.getLast?_drop, if_neg (by omega), List.getLast?_eq_some_getLast hl_ne,
        List.getLast_eq_getElem] at hy
      simp only [Option.mem_def, Option.some_or, Option.some.injEq] at hx hy
      exact hx ▸ hy ▸ hB
    · dsimp only [c] at ha hb
      rw [List.getLast?_append, List.getLast?_reverse, List.head?_drop, List.getElem?_eq_getElem hj2] at ha
      rw [List.head?_append, List.head?_take, if_neg (by omega), List.head?_eq_some_head hl_ne,
        List.head_eq_getElem] at hb
      simp only [Option.mem_def, Option.some_or, Option.some.injEq] at ha hb
      exact ha ▸ hb ▸ hA.symm
  have hall : ∀ w, w ∈ l := fun w => by
    by_contra hw
    obtain ⟨p⟩ := hconn l[0] w
    obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {x | x ∈ l} (List.getElem_mem _) hw
    obtain ⟨c', hc'p, hc'ch, hc'h⟩ := rot hcyc (hperm.mem_iff.2 hd1)
    have htr := hc'p.trans hperm
    have := hmax (d.snd :: c') (List.nodup_cons.2 ⟨fun h => hd2 (htr.mem_iff.1 h), htr.nodup_iff.2 hlnd⟩)
      (List.isChain_cons.2 ⟨fun y hy => by rw [hc'h] at hy; simp at hy; exact hy ▸ d.adj.symm, hc'ch⟩)
    rw [List.length_cons, htr.length_eq] at this; omega
  have hmn' : m = n := by
    have h1 : l.toFinset = univ := Finset.ext fun w => by simp [hall w]
    have h2 := List.toFinset_card_of_nodup hlnd
    rw [h1, card_univ] at h2; omega
  exact ⟨c, hcnd, hcyc, by rw [hperm.length_eq]; exact hmn'⟩

end OMA.Dirac

open OMA.Dirac in
theorem OMA.solution : type_of% @Arxiv.«2606.03696».bondy_conjecture.variants.one := by
  intro V _ _ G _ hG hd a C hC hlong u v P hP
  exfalso
  classical
  set n := Fintype.card V
  have h3 := hC.three_le_length
  have hCle : C.length + 1 ≤ n := by
    have hsub : C.support.tail.toFinset ⊆ univ.erase u.1 := fun x hx =>
      mem_erase.2 ⟨fun h => u.2 (h ▸ List.mem_of_mem_tail (List.mem_toFinset.1 hx)), mem_univ _⟩
    have := card_le_card hsub
    rw [List.toFinset_card_of_nodup hC.support_nodup, card_erase_of_mem (mem_univ _),
      card_univ, List.length_tail, Walk.length_support] at this
    omega
  have hdeg : ∀ w, n ≤ 2 * G.degree w := fun w => by
    have : (G.minDegree : ℝ) ≤ G.degree w := by exact_mod_cast G.minDegree_le_degree w
    exact_mod_cast (by linarith : (n : ℝ) ≤ 2 * G.degree w)
  have hconn : ∀ x y : V, G.Reachable x y := fun x y =>
    ((hG.2 ∅ (by simp)).preconnected ⟨x, by simp⟩ ⟨y, by simp⟩).map (Embedding.induce _).toHom
  obtain ⟨c, hcnd, hcyc, hclen⟩ := dirac (by omega) hconn hdeg
  have hbdd : BddAbove G.cycleLengths := ⟨n, by
    rintro _ ⟨_, w, hw, rfl⟩
    have := hw.support_nodup.length_le_card
    rw [List.length_tail, Walk.length_support] at this; omega⟩
  have := le_csSup hbdd (cycle_of_list c hcnd hcyc (by omega))
  rw [hclen] at this
  have hcirc : G.circumference = C.length := hlong.symm
  unfold circumference at hcirc
  omega
