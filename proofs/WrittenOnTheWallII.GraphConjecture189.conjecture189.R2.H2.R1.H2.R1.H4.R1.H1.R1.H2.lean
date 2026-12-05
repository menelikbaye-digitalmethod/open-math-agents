import OMAReductions.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H1_R1
-- Written on the Wall II, Graph 189. Integration by @ali-hamdan-007.
-- R2 by @carl2sheriff, with R1 path and metric arguments by
-- @computerfreak97 (PR 2971) and philipsaint's Dirac formalization.
-- The linked-set theorem of Ma, Ning and Zhao was formalized by @koolkao,
-- https://github.com/lefttosolve2/open-math-agents/pull/7971
-- Sources and credits are in github.com/ali-hamdan-007/open-math-agents,
-- research/parallel-lean-results, research/graph189/full/direct/continuation.
-- Source module Graph189TraceClosurePublic
section
section
namespace Graph189
open SimpleGraph Finset
private theorem append_chain {V : Type*} {G : SimpleGraph V} {L R : List V}
    {a b : V} (hl : L.IsChain G.Adj) (hr : R.IsChain G.Adj)
    (ha : L.getLast? = some a) (hb : R.head? = some b) (h : G.Adj a b) :
    (L ++ R).IsChain G.Adj := by
  apply hl.append hr
  intro x hx y hy
  rw [ha] at hx
  rw [hb] at hy
  have hax : a = x := by simpa using hx
  have hby : b = y := by simpa using hy
  exact hax ▸ hby ▸ h
private theorem reverse_chain {V : Type*} {G : SimpleGraph V} {L : List V}
    (h : L.IsChain G.Adj) : L.reverse.IsChain G.Adj :=
  List.isChain_reverse.mpr (h.imp fun _ _ h => h.symm)
private theorem split_at_pair {V : Type*} (l : List V) (i : ℕ) (hi : i + 1 < l.length) :
    ∃ P Q, l = P ++ l[i]'(by omega) :: l[i + 1] :: Q := by
  refine ⟨l.take i, l.drop (i + 2), ?_⟩
  conv_lhs => rw [← List.take_append_drop i l]
  rw [List.drop_eq_getElem_cons (by omega : i < l.length), List.drop_eq_getElem_cons hi]
private theorem trace_of_list {V : Type*} [DecidableEq V] {G : SimpleGraph V} (l : List V)
    (hn : l.Nodup) (hc : l.IsChain G.Adj) (hall : ∀ z : V, z ∈ l) (hne : l ≠ []) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  let p := Walk.ofSupport l hne hc
  have hs : p.support = l := Walk.support_ofSupport hne hc
  exact ⟨_, _, p, (Walk.IsPath.mk' (by rwa [hs])).isHamiltonian_of_mem (fun z => by
    rw [hs]
    exact hall z)⟩
private theorem trace_of_permuted_chain {V : Type*} [DecidableEq V] {G : SimpleGraph V} {l W : List V}
    (hn : l.Nodup) (hall : ∀ z : V, z ∈ l) (h : W.Perm l) (hc : W.IsChain G.Adj)
    (x : V) : ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  have hm (z : V) : z ∈ W := h.mem_iff.mpr (hall z)
  exact trace_of_list W (h.nodup_iff.mpr hn) hc hm (List.ne_nil_of_mem (hm x))
private theorem augmented_chain_excluding {V : Type*} {G : SimpleGraph V} {l : List V}
    {x y : V} (hc : l.IsChain (G ⊔ edge x y).Adj) (h : x ∉ l ∨ y ∉ l) :
    l.IsChain G.Adj := by
  apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
  intro a b P Q he
  have ha : a ∈ l := by rw [he]; simp
  have hb : b ∈ l := by rw [he]; simp
  have hab := List.isChain_iff_forall_rel_of_append_cons_cons.mp hc he
  rcases hab with hab | hab
  · exact hab
  · have hr := (edge_adj x y a b).mp hab
    rcases hr.1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (h.elim (fun hn => hn ha) (fun hn => hn hb)).elim
    · exact (h.elim (fun hn => hn hb) (fun hn => hn ha)).elim
private theorem repair_left {V : Type*} {G : SimpleGraph V} {L R : List V}
    {x y u v : V} (hl : L.IsChain G.Adj) (hr : R.IsChain G.Adj)
    (hx : L.getLast? = some x) (hy : R.head? = some y)
    (hxu : G.Adj x u) (hyv : G.Adj y v)
    {P Q : List V} (hcut : L = P ++ u :: v :: Q) :
    ∃ W : List V, W.Perm (L ++ R) ∧ W.IsChain G.Adj := by
  let L₁ := P ++ [u]
  let L₂ := v :: Q
  have hl12 : L = L₁ ++ L₂ := by simpa [L₁,L₂,List.append_assoc] using hcut
  have hl₁ : L₁.IsChain G.Adj := (hl12 ▸ hl).left_of_append
  have hl₂ : L₂.IsChain G.Adj := (hl12 ▸ hl).right_of_append
  have hx₂ : L₂.getLast? = some x := by
    rw [hl12, List.getLast?_append_of_ne_nil _ (by simp [L₂])] at hx
    exact hx
  have hv₂ : L₂.head? = some v := by simp [L₂]
  have hrevH : L₂.reverse.head? = some x := by rwa [List.head?_reverse]
  have hrevL : L₂.reverse.getLast? = some v := by rwa [List.getLast?_reverse]
  have hlast : L₁.getLast? = some u := by simp [L₁]
  refine ⟨L₁ ++ (L₂.reverse ++ R), ?_, ?_⟩
  · apply (((List.reverse_perm L₂).append_right R).append_left L₁).trans
    exact List.Perm.of_eq ((List.append_assoc L₁ L₂ R).symm.trans
      (congrArg (· ++ R) hl12.symm))
  · have hjoin := append_chain (reverse_chain hl₂) hr hrevL hy hyv.symm
    apply append_chain hl₁ hjoin hlast _ hxu.symm
    simp [hrevH]
private theorem repair_right {V : Type*} {G : SimpleGraph V} {L R : List V}
    {x y u v : V} (hl : L.IsChain G.Adj) (hr : R.IsChain G.Adj)
    (hx : L.getLast? = some x) (hy : R.head? = some y)
    (hxu : G.Adj x u) (hyv : G.Adj y v)
    {P Q : List V} (hcut : R = P ++ u :: v :: Q) :
    ∃ W : List V, W.Perm (L ++ R) ∧ W.IsChain G.Adj := by
  have hy' : R.reverse.getLast? = some y := by rwa [List.getLast?_reverse]
  have hx' : L.reverse.head? = some x := by rwa [List.head?_reverse]
  have hcut' : R.reverse = Q.reverse ++ v :: u :: P.reverse := by
    rw [hcut]
    simp [List.reverse_append, List.reverse_cons, List.append_assoc]
  obtain ⟨W, hW, hc⟩ :=
    repair_left (reverse_chain hr) (reverse_chain hl) hy' hx' hyv hxu hcut'
  refine ⟨W, hW.trans ?_, hc⟩
  rw [← List.reverse_append]
  exact List.reverse_perm _
private theorem split_closure {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (hd : Fintype.card V ≤ G.degree x + G.degree y + 1)
    (P Q : List V) (hn : (P ++ x :: y :: Q).Nodup)
    (hc : (P ++ x :: y :: Q).IsChain (G ⊔ edge x y).Adj)
    (hall : ∀ z : V, z ∈ P ++ x :: y :: Q) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  let L := P ++ [x]
  let R := y :: Q
  let l := L ++ R
  have hLRe : l = P ++ x :: y :: Q := by simp [l,L,R,List.append_assoc]
  rw [← hLRe] at hn hc hall
  have hno_x : x ∉ R := by
    intro h
    exact (List.nodup_append.mp hn).2.2 x (by simp [L]) x h rfl
  have hno_y : y ∉ L := by
    intro h
    exact (List.nodup_append.mp hn).2.2 y h y (by simp [R]) rfl
  have hl := augmented_chain_excluding (x := x) (y := y) hc.left_of_append (Or.inr hno_y)
  have hr := augmented_chain_excluding (x := x) (y := y) hc.right_of_append (Or.inl hno_x)
  have hx : L.getLast? = some x := by simp [L]
  have hy : R.head? = some y := by simp [R]
  have hLe : L ≠ [] := by simp [L]
  have hRe : R ≠ [] := by simp [R]
  let s := L.head hLe
  let t := R.getLast hRe
  have hs : L.head? = some s := List.head?_eq_some_head hLe
  have ht : R.getLast? = some t := List.getLast?_eq_some_getLast hRe
  have hst : l.head? = some s := by simp [l,hs]
  have htt : l.getLast? = some t := by simp [l,ht]
  by_cases hxt : G.Adj x t
  · apply trace_of_permuted_chain hn hall ((List.reverse_perm R).append_left L) _ x
    apply append_chain hl (reverse_chain hr) hx _ hxt
    rwa [List.head?_reverse]
  by_cases hys : G.Adj y s
  · apply trace_of_permuted_chain hn hall ((List.reverse_perm L).append_right R) _ x
    apply append_chain (reverse_chain hl) hr _ hy hys.symm
    rwa [List.getLast?_reverse]
  have hlen : l.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hn]
    have he : l.toFinset = univ := by ext z; simp [hall]
    simp [he]
  let I := Fin (l.length - 1)
  let u (i : I) : V := l[i.val]'(by have := i.isLt; omega)
  let v (i : I) : V := l[i.val+1]'(by have := i.isLt; omega)
  let S : Finset I := univ.filter fun i => G.Adj x (u i)
  let T : Finset I := univ.filter fun i => G.Adj y (v i)
  have hS : G.degree x ≤ S.card := by
    have hsub : G.neighborFinset x ⊆ S.image u := by
      intro z hz
      have hzx := (mem_neighborFinset G x z).mp hz
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hall z)
      have hjlt : j < l.length - 1 := by
        by_contra! hh
        have hj' : j + 1 = l.length := by omega
        have hz : l[j] = t := by
          have hlne : l ≠ [] := List.ne_nil_of_mem (hall x)
          have hget : l.getLast hlne = t := List.getLast_of_getLast?_eq_some htt
          rw [List.getLast_eq_getElem] at hget
          have he : j = l.length - 1 := by omega
          exact he ▸ hget
        exact hxt (hz ▸ hzx)
      refine mem_image.mpr ⟨⟨j,hjlt⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      exact hzx
    exact (card_le_card hsub).trans card_image_le
  have hT : G.degree y ≤ T.card := by
    have hsub : G.neighborFinset y ⊆ T.image v := by
      intro z hz
      have hzy := (mem_neighborFinset G y z).mp hz
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hall z)
      have hj0 : 0 < j := by
        by_contra! hh
        have he : j = 0 := by omega
        have hlne : l ≠ [] := List.ne_nil_of_mem (hall x)
        have hget : l.head hlne = s := List.head_of_head?_eq_some hst
        rw [List.head_eq_getElem] at hget
        subst j
        exact hys (hget ▸ hzy)
      have hjlt : j - 1 < l.length - 1 := by omega
      let i : I := ⟨j - 1, hjlt⟩
      have hi : v i = l[j] := by
        change l[j - 1 + 1]'(by omega) = l[j]
        congr 1
        omega
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi.symm ▸ hzy⟩, hi⟩
    exact (card_le_card hsub).trans card_image_le
  have hpidx : P.length < l.length - 1 := by rw [hLRe]; simp
  let i₀ : I := ⟨P.length, hpidx⟩
  have hu₀ : u i₀ = x := by
    change (L ++ R)[P.length]'(by simp [L, R]) = x
    rw [List.getElem_append_left (by simp [L]), List.getElem_append_right le_rfl]
    simp
  have hv₀ : v i₀ = y := by
    change (L ++ R)[P.length + 1]'(by simp [L, R]) = y
    rw [List.getElem_append_right (by simp [L])]
    simp [L, R]
  have hout : i₀ ∉ S ∪ T := by
    simp [S,T,hu₀,hv₀]
  have hcap : (S ∪ T).card < l.length - 1 := by
    have hne : S ∪ T ≠ (univ : Finset I) := fun h => hout (h ▸ mem_univ _)
    have hh := card_lt_card (ssubset_univ_iff.mpr hne)
    simpa [I] using hh
  obtain ⟨i, hiS, hiT⟩ : ∃ i, i ∈ S ∧ i ∈ T := by
    by_contra! h
    have hdis : Disjoint S T := disjoint_left.mpr h
    have hcard := card_union_of_disjoint hdis
    omega
  have hxu : G.Adj x (u i) := (mem_filter.mp hiS).2
  have hyv : G.Adj y (v i) := (mem_filter.mp hiT).2
  have hin : i.val ≠ P.length := by
    intro h
    have hi0 : i = i₀ := Fin.ext h
    exact hout (mem_union_left _ (hi0 ▸ hiS))
  have hit := i.isLt
  have hLv : L.length = P.length + 1 := by simp [L]
  rcases lt_or_gt_of_ne hin with hbefore | hafter
  · have hixy : i.val + 1 < L.length := by omega
    obtain ⟨A,B,hAB⟩ := split_at_pair L i.val hixy
    have hu : u i = L[i.val]'(by omega) := List.getElem_append_left (by omega)
    have hv : v i = L[i.val+1] := List.getElem_append_left hixy
    rw [← hu, ← hv] at hAB
    obtain ⟨W, hw, hWc⟩ := repair_left hl hr hx hy hxu hyv hAB
    exact trace_of_permuted_chain hn hall hw hWc x
  · let j := i.val - L.length
    have hlen' : l.length = L.length + R.length := List.length_append
    have hj : j + 1 < R.length := by dsimp [j]; omega
    obtain ⟨A,B,hAB⟩ := split_at_pair R j hj
    have hu : u i = R[j]'(by omega) := List.getElem_append_right (by omega)
    have hv : v i = R[j+1] := by
      unfold v
      change (L ++ R)[i.val+1] = R[j+1]
      rw [List.getElem_append_right (by omega)]
      congr 1
      dsimp [j]
      omega
    rw [← hu, ← hv] at hAB
    obtain ⟨W, hw, hWc⟩ := repair_right hl hr hx hy hxu hyv hAB
    exact trace_of_permuted_chain hn hall hw hWc x
theorem traceable_of_sup_edge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (_hne : x ≠ y) (_hxy : ¬ G.Adj x y)
    (hd : Fintype.card V ≤ G.degree x + G.degree y + 1)
    (hpath : ∃ a b : V, ∃ p : (G ⊔ edge x y).Walk a b, p.IsHamiltonian) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  obtain ⟨a,b,p,hp⟩ := hpath
  let l := p.support
  have hn := hp.isPath.support_nodup
  have hall := hp.mem_support
  have hc := p.isChain_adj_support
  by_cases hG : l.IsChain G.Adj
  · exact trace_of_list l hn hG hall p.support_ne_nil
  obtain ⟨i, hi, hbad⟩ := List.exists_not_getElem_of_not_isChain hG
  obtain ⟨P,Q,he⟩ := split_at_pair l i hi
  have hu : (G ⊔ edge x y).Adj l[i] l[i+1] :=
    List.isChain_iff_forall_rel_of_append_cons_cons.mp hc he
  rcases hu with h | h
  · exact (hbad h).elim
  have hh := (edge_adj x y _ _).mp h
  rcases hh.1 with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · rw [hx,hy] at he
    exact split_closure hd P Q (he ▸ hn) (he ▸ hc) (he ▸ hall)
  · rw [hx,hy] at he
    have hc' : l.IsChain (G ⊔ edge y x).Adj := by simpa only [edge_comm y x] using hc
    exact split_closure (by omega) P Q (he ▸ hn) (he ▸ hc') (he ▸ hall)
end Graph189
end
end
-- Source module Graph189ExteriorGap
section
open SimpleGraph
namespace Graph189ExteriorGap
variable {V : Type*} {G : SimpleGraph V} {x y a b : V}
theorem gap_length_of_detour (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    (A J B : List V) (split : p.support = A ++ J ++ B)
    (q : G.Walk a b) (hq : q.IsPath) (disjoint : List.Disjoint q.support p.support)
    (left : ∀ z∈A.getLast?, G.Adj z a) (right : ∀ z∈B.head?, G.Adj b z) :
    q.support.length ≤ J.length := by
  classical
  let L := (A ++ q.support) ++ B
  have pnd := hp.support_nodup
  have pc := p.isChain_adj_support
  rw [split] at pnd pc disjoint
  have ca := pc.left_of_append.left_of_append
  have cb := pc.right_of_append
  have qsHead : q.support.head? = some a := by
    rw [List.head?_eq_some_head q.support_ne_nil, q.head_support]
  have qsLast : q.support.getLast? = some b := by
    rw [List.getLast?_eq_some_getLast q.support_ne_nil, q.getLast_support]
  have first : (A++q.support).IsChain G.Adj := by
    apply ca.append q.isChain_adj_support
    intro z hz w hw
    rw [qsHead] at hw
    have same : a=w := by simpa using hw
    exact same ▸ left z hz
  have chain : L.IsChain G.Adj := by
    apply first.append cb
    intro z hz w hw
    have last : (A++q.support).getLast? = some b := by
      simp [List.getLast?_append,qsLast]
    rw [last] at hz
    have same : b=z := by simpa using hz
    exact same ▸ right w hw
  have nd : L.Nodup := by
    refine List.Nodup.append ?_ pnd.of_append_right ?_
    · apply List.Nodup.append pnd.of_append_left.of_append_left hq.support_nodup
      rw [List.disjoint_left]
      intro z hzA hzQ
      exact List.disjoint_left.mp disjoint hzQ (by simp [hzA])
    · rw [List.disjoint_left]
      intro z hz hzB
      rcases List.mem_append.mp hz with hzA | hzQ
      · exact List.disjoint_left.mp pnd.disjoint (by simp [hzA]) hzB
      · exact List.disjoint_left.mp disjoint hzQ (by simp [hzB])
  have hn : L≠[] := by simp [L,q.support_ne_nil]
  let r := Walk.ofSupport L hn chain
  have rs : r.support = L := Walk.support_ofSupport hn chain
  have rlen := longest r (Walk.IsPath.mk' (by rwa [rs]))
  have lhs := r.length_support
  have rhs := p.length_support
  rw [rs] at lhs
  rw [split] at rhs
  simp only [L,List.length_append] at lhs rhs
  omega
end Graph189ExteriorGap
end
-- Source module Graph189ContactIntervals
section
open SimpleGraph
namespace Graph189ExteriorGap
variable {V : Type*} {G : SimpleGraph V} {x y a b : V}
theorem prefix_of_detour (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    (i : Fin p.support.length) (q : G.Walk a b) (hq : q.IsPath)
    (disjoint : List.Disjoint q.support p.support)
    (contact : G.Adj b p.support[i.val]) : q.support.length ≤ i.val := by
  let L := p.support
  have head : (L.drop i.val).head? = some L[i.val] := by
    simp [List.head?_drop]
  have gap := gap_length_of_detour p hp longest [] (L.take i.val) (L.drop i.val)
    (by simp [L]) q hq disjoint (by simp) (by
      intro z hz
      rw [head] at hz
      have eq : L[i.val] = z := by simpa using hz
      exact eq ▸ contact)
  have small := List.length_take_le i.val L
  omega
theorem suffix_of_detour (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    (i : Fin p.support.length) (q : G.Walk a b) (hq : q.IsPath)
    (disjoint : List.Disjoint q.support p.support)
    (contact : G.Adj p.support[i.val] a) : i.val + 1 + q.support.length ≤ p.support.length := by
  let L := p.support
  have last : (L.take (i.val+1)).getLast? = some L[i.val] := by
    exact (congrArg List.getLast? (List.take_succ_eq_append_getElem
      (l := L) (i := i.val) i.isLt)).trans List.getLast?_concat
  have gap := gap_length_of_detour p hp longest (L.take (i.val+1)) (L.drop (i.val+1)) []
    (by simp [L]) q hq disjoint (by
      intro z hz
      rw [last] at hz
      have eq : L[i.val] = z := by simpa using hz
      exact eq ▸ contact) (by simp)
  simp only [L,List.length_drop] at gap
  have hi := i.isLt
  omega
theorem interval_of_detour (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    (i j : Fin p.support.length) (hij : i < j) (q : G.Walk a b) (hq : q.IsPath)
    (disjoint : List.Disjoint q.support p.support)
    (left : G.Adj p.support[i.val] a) (right : G.Adj b p.support[j.val]) :
    i.val+1+q.support.length ≤ j.val := by
  let L := p.support
  let gap := j.val-(i.val+1)
  have ij : i.val+1+gap=j.val := by
    change i.val < j.val at hij
    dsimp [gap]
    omega
  have split : L = L.take (i.val+1) ++ (L.drop (i.val+1)).take gap ++ L.drop j.val := by
    rw [←List.take_add,ij,List.take_append_drop]
  have last : (L.take (i.val+1)).getLast? = some L[i.val] := by
    exact (congrArg List.getLast? (List.take_succ_eq_append_getElem
      (l := L) (i := i.val) i.isLt)).trans List.getLast?_concat
  have head : (L.drop j.val).head? = some L[j.val] := by
    simp [List.head?_drop]
  have bound := gap_length_of_detour p hp longest _ _ _ split q hq disjoint (by
    intro z hz
    rw [last] at hz
    have eq : L[i.val] = z := by simpa using hz
    exact eq ▸ left) (by
    intro z hz
    rw [head] at hz
    have eq : L[j.val] = z := by simpa using hz
    exact eq ▸ right)
  have small := List.length_take_le gap (L.drop (i.val+1))
  omega
end Graph189ExteriorGap
end
-- Source module Graph189ExteriorSpacing
section
open SimpleGraph
namespace Graph189ExteriorGap
variable {V : Type*} {G : SimpleGraph V} {x y : V}
theorem omitted_contact_internal (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {a : V} (outside : a∉p.support) (i : Fin p.support.length) (contact : G.Adj p.support[i.val] a) :
    0 < i.val ∧ i.val + 1 < p.support.length := by
  let q : G.Walk a a := Walk.nil
  have hq : q.IsPath := by simp [q]
  have hd : List.Disjoint q.support p.support := by simpa [q,List.disjoint_left] using outside
  have h₁ := prefix_of_detour p hp longest i q hq hd contact.symm
  have h₂ := suffix_of_detour p hp longest i q hq hd contact
  simp only [q,Walk.support_nil,List.length_singleton] at h₁ h₂
  omega
theorem omitted_contact_spacing (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {a : V} (outside : a∉p.support) (i j : Fin p.support.length) (ordered : i < j)
    (first : G.Adj p.support[i.val] a) (second : G.Adj p.support[j.val] a) :
    i.val+2 ≤ j.val := by
  let q : G.Walk a a := Walk.nil
  have hq : q.IsPath := by simp [q]
  have hd : List.Disjoint q.support p.support := by simpa [q,List.disjoint_left] using outside
  exact interval_of_detour p hp longest i j ordered q hq hd first second.symm
theorem adjacent_omitted_contact_spacing (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {a b : V} (ha : a∉p.support) (hb : b∉p.support) (ab : G.Adj a b)
    (i j : Fin p.support.length) (ordered : i < j)
    (first : G.Adj p.support[i.val] a) (second : G.Adj p.support[j.val] b) :
    i.val+3 ≤ j.val := by
  let q : G.Walk a b := Walk.cons ab Walk.nil
  have hq : q.IsPath := Walk.IsPath.mk' (by simp [q,ab.ne])
  have hd : List.Disjoint q.support p.support := by
    rw [List.disjoint_left]
    intro z hz h
    rcases (show z=a ∨ z=b by simpa [q] using hz) with rfl | rfl
    · exact ha h
    · exact hb h
  exact interval_of_detour p hp longest i j ordered q hq hd first second.symm
end Graph189ExteriorGap
end
-- Source module Graph189ContactColumns
section
open SimpleGraph Finset
namespace Graph189ExteriorGap
variable {V : Type*} {G : SimpleGraph V} {x y : V}
def crossIndices (A B : Finset ℕ) : Finset ℕ :=
  (A.image (fun i => i-1) ∪ (A∩B).image (fun i => i+1)) ∪ (B \ A)
private theorem card_crossIndices (A B : Finset ℕ) (positive : ∀ i∈A, 0 < i)
    (separated : ∀ i∈A, ∀ j∈B, i=j ∨ i+3 ≤ j ∨ j+3 ≤ i) :
    (crossIndices A B).card = A.card+B.card := by
  have dis₁ : Disjoint (A.image (fun i => i-1)) ((A∩B).image (fun i => i+1)) := by
    rw [Finset.disjoint_left]
    intro t ht hw
    obtain ⟨i,hi,ei⟩ := Finset.mem_image.mp ht
    obtain ⟨j,hj,ej⟩ := Finset.mem_image.mp hw
    have := positive i hi
    rcases separated i hi j (Finset.mem_inter.mp hj).2 with h | h | h <;> omega
  have dis₂ : Disjoint (A.image (fun i => i-1) ∪ (A∩B).image (fun i => i+1)) (B \ A) := by
    rw [Finset.disjoint_left]
    intro t ht hw
    have hb := (Finset.mem_sdiff.mp hw).1
    rcases Finset.mem_union.mp ht with h | h
    · obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp h
      have := positive i hi
      rcases separated i hi t hb with h | h | h <;> omega
    · obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp h
      rcases separated i (Finset.mem_inter.mp hi).1 t hb with h | h | h <;> omega
  have inj : Set.InjOn (fun i : ℕ => i-1) (A : Set ℕ) := by
    intro i hi j hj heq
    change i-1=j-1 at heq
    have := positive i hi
    have := positive j hj
    omega
  have cover : (B \ A) ∪ (A∩B) = B := by ext t; simp; tauto
  have dis : Disjoint (B \ A) (A∩B) := Finset.disjoint_left.mpr
    (fun _ h₁ h₂ => (Finset.mem_sdiff.mp h₁).2 (Finset.mem_inter.mp h₂).1)
  have hc := Finset.card_union_of_disjoint dis
  rw [cover] at hc
  rw [crossIndices,Finset.card_union_of_disjoint dis₂,Finset.card_union_of_disjoint dis₁,
    Finset.card_image_of_injOn inj,Finset.card_image_of_injective _
      (show Function.Injective (fun i : ℕ => i+1) by intro i j h; change i+1=j+1 at h; omega)]
  omega
noncomputable def contactPositions (p : G.Walk x y) (a : V) : Finset ℕ := by
  classical
  exact (Finset.range p.support.length).filter (fun i => G.Adj (p.getVert i) a)
theorem mem_contactPositions (p : G.Walk x y) (a : V) (i : ℕ) :
    i∈contactPositions p a ↔ i < p.support.length ∧ G.Adj (p.getVert i) a := by
  classical
  simp [contactPositions]
theorem get_at (p : G.Walk x y) {i : ℕ} (hi : i < p.support.length) :
    p.support[i] = p.getVert i := (p.getVert_eq_support_getElem (by
      have := p.length_support
      omega)).symm
theorem two_step_metric {a b z : V} (different : a≠b) (missing : ¬G.Adj a b)
    (az : G.Adj a z) (bz : G.Adj b z) : G.dist a b = 2 := by
  have h := SimpleGraph.edist_eq_two_iff.mpr ⟨different,missing,⟨z,az,bz⟩⟩
  simp [SimpleGraph.dist,h]
theorem cross_position_witnesses [DecidableEq V] (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {a b : V} (ha : a∉p.support) (hb : b∉p.support) (ab : G.Adj a b) :
    let A := contactPositions p a
    let B := contactPositions p b
    (crossIndices A B).card=A.card+B.card ∧
    (∀ i∈crossIndices A B, i < p.support.length ∧ G.dist a (p.getVert i)=2) := by
  classical
  let A := contactPositions p a
  let B := contactPositions p b
  have inside (i : ℕ) (h : i∈A) : 0 < i ∧ i+1 < p.support.length := by
    obtain ⟨hi,hc⟩ := (mem_contactPositions p a i).mp h
    exact omitted_contact_internal p hp longest ha ⟨i,hi⟩ (by simpa [get_at] using hc)
  have own (i j : ℕ) (hi : i∈A) (hj : j∈A) (lt : i < j) : i+2 ≤ j := by
    obtain ⟨ri,ci⟩ := (mem_contactPositions p a i).mp hi
    obtain ⟨rj,cj⟩ := (mem_contactPositions p a j).mp hj
    exact omitted_contact_spacing p hp longest ha ⟨i,ri⟩ ⟨j,rj⟩ lt
      (by simpa [get_at] using ci) (by simpa [get_at] using cj)
  have separate (i : ℕ) (hi : i∈A) (j : ℕ) (hj : j∈B) : i=j ∨ i+3 ≤ j ∨ j+3 ≤ i := by
    obtain ⟨ri,ci⟩ := (mem_contactPositions p a i).mp hi
    obtain ⟨rj,cj⟩ := (mem_contactPositions p b j).mp hj
    rcases lt_trichotomy i j with lt | same | gt
    · exact Or.inr (Or.inl (adjacent_omitted_contact_spacing p hp longest ha hb ab
        ⟨i,ri⟩ ⟨j,rj⟩ lt (by simpa [get_at] using ci) (by simpa [get_at] using cj)))
    · exact Or.inl same
    · exact Or.inr (Or.inr (adjacent_omitted_contact_spacing p hp longest hb ha ab.symm
        ⟨j,rj⟩ ⟨i,ri⟩ gt (by simpa [get_at] using cj) (by simpa [get_at] using ci)))
  have shell (i : ℕ) (hi : i∈crossIndices A B) : i < p.support.length ∧ G.dist a (p.getVert i)=2 := by
    have different (j : ℕ) : a≠p.getVert j := fun eq => ha (eq ▸ p.getVert_mem_support j)
    have ls := p.length_support
    have via (i j : ℕ) (hpi : i < p.support.length) (hj : j∈A) (no : i∉A)
        (ij : G.Adj (p.getVert i) (p.getVert j)) : G.dist a (p.getVert i)=2 := by
      have hc := ((mem_contactPositions p a j).mp hj).2
      exact two_step_metric (different _) (fun h => no ((mem_contactPositions p a i).mpr ⟨hpi,h.symm⟩)) hc.symm ij
    rcases Finset.mem_union.mp hi with h | h
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨pos,back⟩ := inside j hj
        have inrange : j-1 < p.support.length := by omega
        refine ⟨inrange,via (j-1) j inrange hj (fun hi => ?_) ?_⟩
        · have aux := own (j-1) j hi hj (by omega)
          omega
        · have edge := p.adj_getVert_succ (i := j-1) (by omega)
          rwa [show j-1+1=j by omega] at edge
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
        have jA := (Finset.mem_inter.mp hj).1
        obtain ⟨_,back⟩ := inside j jA
        refine ⟨back,via (j+1) j back jA (fun hi => ?_) ?_⟩
        · have aux := own j (j+1) jA hi (by omega)
          omega
        · exact (p.adj_getVert_succ (i := j) (by omega)).symm
    · obtain ⟨hB,hA⟩ := Finset.mem_sdiff.mp h
      obtain ⟨ri,ci⟩ := (mem_contactPositions p b i).mp hB
      exact ⟨ri,two_step_metric (different _) (fun h => hA ((mem_contactPositions p a i).mpr ⟨ri,h.symm⟩)) ab ci⟩
  exact ⟨card_crossIndices A B (fun i h => (inside i h).1) separate,shell⟩
theorem cross_positions_le_path_shell [DecidableEq V] (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {a b : V} (ha : a∉p.support) (hb : b∉p.support) (ab : G.Adj a b) :
    (contactPositions p a).card + (contactPositions p b).card ≤
      (p.support.toFinset.filter (fun z => G.dist a z=2)).card := by
  classical
  let A := contactPositions p a
  let B := contactPositions p b
  obtain ⟨count,shell⟩ := cross_position_witnesses p hp longest ha hb ab
  change (crossIndices A B).card=A.card+B.card at count
  have inj : Set.InjOn p.getVert ((crossIndices A B : Finset ℕ) : Set ℕ) := by
    intro i hi j hj same
    exact hp.getVert_injOn (by change i ≤ p.length; have := (shell i hi).1; have := p.length_support; omega)
      (by change j ≤ p.length; have := (shell j hj).1; have := p.length_support; omega) same
  have incl : (crossIndices A B).image p.getVert ⊆ p.support.toFinset.filter (fun z => G.dist a z=2) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (p.getVert_mem_support i),(shell i hi).2⟩
  have bound := Finset.card_le_card incl
  rw [Finset.card_image_of_injOn inj,count] at bound
  exact bound
end Graph189ExteriorGap
end
-- Source module Graph189ExteriorDegree
section
open SimpleGraph Finset
namespace Graph189ExteriorGap
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
theorem contact_card_neighbors (p : G.Walk x y) (hp : p.IsPath) (a : V) :
    (contactPositions p a).card = (G.neighborFinset a ∩ p.support.toFinset).card := by
  classical
  have inj : Set.InjOn p.getVert ((contactPositions p a : Finset ℕ) : Set ℕ) := by
    intro i hi j hj h
    have il := ((mem_contactPositions p a i).mp hi).1
    have jl := ((mem_contactPositions p a j).mp hj).1
    have ls := p.length_support
    exact hp.getVert_injOn (by change i ≤ p.length; omega) (by change j ≤ p.length; omega) h
  have eq : (contactPositions p a).image p.getVert = G.neighborFinset a ∩ p.support.toFinset := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
      have nb := ((mem_contactPositions p a i).mp hi).2.symm
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a _).mpr nb,List.mem_toFinset.mpr (p.getVert_mem_support i)⟩
    · intro hz
      obtain ⟨hadj,hm⟩ := Finset.mem_inter.mp hz
      have hza := ((G.mem_neighborFinset a z).mp hadj).symm
      obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hm)
      have eql : p.getVert i=z := (get_at p hi).symm.trans he
      exact Finset.mem_image.mpr ⟨i,(mem_contactPositions p a i).mpr ⟨hi,eql ▸ hza⟩,eql⟩
  rw [←eq,Finset.card_image_of_injOn inj]
theorem exterior_contact_degree (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {a b : V} (ha : a∉p.support) (hb : b∉p.support) (ab : G.Adj a b)
    {k : ℕ} (quota : (Finset.univ.filter (fun z => G.dist a z=2)).card ≤ k) :
    (G.neighborFinset a ∩ p.support.toFinset).card + G.degree b ≤
      k+1+((G.neighborFinset b \ p.support.toFinset) ∩ G.neighborFinset a).card := by
  classical
  let P := p.support.toFinset
  let A := G.neighborFinset a
  let B := G.neighborFinset b
  let D := B \ P
  let C := D ∩ A
  let X := (D.erase a) \ A
  let Q := P.filter (fun z => G.dist a z=2)
  have acol := cross_positions_le_path_shell p hp longest ha hb ab
  rw [contact_card_neighbors p hp a,contact_card_neighbors p hp b] at acol
  change (A∩P).card+(B∩P).card ≤ Q.card at acol
  have ain : a∈D := Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr ab.symm,
    fun h => ha (List.mem_toFinset.mp h)⟩
  have inter : (D.erase a) ∩ A = C := by
    ext z
    simp only [C,Finset.mem_inter,Finset.mem_erase]
    constructor
    · rintro ⟨⟨_,hd⟩,hA⟩
      exact ⟨hd,hA⟩
    · rintro ⟨hd,hA⟩
      exact ⟨⟨fun eq => G.irrefl (eq ▸ (G.mem_neighborFinset a z).mp hA),hd⟩,hA⟩
  have part₁ := Finset.card_sdiff_add_card_inter B P
  have part₂ := Finset.card_erase_add_one ain
  have part₃ := Finset.card_sdiff_add_card_inter (D.erase a) A
  rw [inter] at part₃
  change X.card+C.card=(D.erase a).card at part₃
  have shell (z : V) (hz : z∈X) : G.dist a z=2 := by
    obtain ⟨hD,hA⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨ne,hd⟩ := Finset.mem_erase.mp hD
    have hzB := (Finset.mem_sdiff.mp hd).1
    exact two_step_metric ne.symm (fun hadj => hA ((G.mem_neighborFinset a z).mpr hadj)) ab
      ((G.mem_neighborFinset b z).mp hzB).symm
  have dis : Disjoint Q X := Finset.disjoint_left.mpr (by
    intro z hQ hX
    have dm := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hX).1).2
    exact (Finset.mem_sdiff.mp dm).2 (Finset.mem_filter.mp hQ).1)
  have incl : Q ∪ X ⊆ Finset.univ.filter (fun z => G.dist a z=2) := by
    intro z hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_union.mp hz with h | h
    · exact (Finset.mem_filter.mp h).2
    · exact shell z h
  have total := (Finset.card_le_card incl).trans quota
  rw [Finset.card_union_of_disjoint dis] at total
  change D.card+(B∩P).card=B.card at part₁
  change (A∩P).card+B.card ≤ k+1+C.card
  omega
theorem cross_contact_degree (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {a b : V} (ha : a∉p.support) (hb : b∉p.support) (ab : G.Adj a b)
    {k : ℕ} (quota : (Finset.univ.filter (fun z => G.dist a z=2)).card ≤ k) :
    (G.neighborFinset a ∩ p.support.toFinset).card + G.degree b ≤
      k+(G.neighborFinset a \ p.support.toFinset).card := by
  classical
  let P := p.support.toFinset
  let A := G.neighborFinset a
  let B := G.neighborFinset b
  let C := (B \ P) ∩ A
  have bound := exterior_contact_degree p hp longest ha hb ab quota
  change (A∩P).card+G.degree b ≤ k+1+C.card at bound
  have absent : b∉C := by
    intro h
    have nb := (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).1).1
    exact G.irrefl ((G.mem_neighborFinset _ _).mp nb)
  have share : insert b C ⊆ A \ P := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | h
    · exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr ab,
        fun h => hb (List.mem_toFinset.mp h)⟩
    · obtain ⟨hD,hA⟩ := Finset.mem_inter.mp h
      exact Finset.mem_sdiff.mpr ⟨hA,(Finset.mem_sdiff.mp hD).2⟩
  have count := Finset.card_le_card share
  rw [Finset.card_insert_of_notMem absent] at count
  change (A∩P).card+G.degree b ≤ k+(A \ P).card
  omega
theorem half_degree_outside_longest (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {a b : V} (ha : a∉p.support) (hb : b∉p.support) (ab : G.Adj a b)
    {k : ℕ} (quota : (Finset.univ.filter (fun z => G.dist a z=2)).card ≤ k)
    (high : k ≤ G.degree b) :
    G.degree a ≤ 2*(G.neighborFinset a \ p.support.toFinset).card := by
  have cross := cross_contact_degree p hp longest ha hb ab quota
  have parts := Finset.card_sdiff_add_card_inter (G.neighborFinset a) p.support.toFinset
  change (G.neighborFinset a).card ≤ 2*(G.neighborFinset a \ p.support.toFinset).card
  omega
end Graph189ExteriorGap
end
-- Source module Graph189HighExteriorDegree
section
open SimpleGraph Finset
namespace Graph189ExteriorGap
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
theorem adjacent_ambient_degree_sum (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {a b : V} (ha : a∉p.support) (hb : b∉p.support) (ab : G.Adj a b)
    {k : ℕ} (quota : (Finset.univ.filter (fun z => G.dist a z=2)).card ≤ k) :
    G.degree a + G.degree b ≤ k+2*(G.neighborFinset a \ p.support.toFinset).card := by
  have cross := cross_contact_degree p hp longest ha hb ab quota
  have parts := Finset.card_sdiff_add_card_inter (G.neighborFinset a) p.support.toFinset
  change (G.neighborFinset a).card + G.degree b ≤ k+2*(G.neighborFinset a \ p.support.toFinset).card
  omega
theorem nonisolated_exterior_half (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {a : V} (ha : a∉p.support) (nonisolated : (G.neighborFinset a \ p.support.toFinset).Nonempty)
    {k : ℕ} (quota : (Finset.univ.filter (fun z => G.dist a z=2)).card ≤ k)
    (high : k ≤ G.degree a) (minimum : ∀ v : V, 3 ≤ G.degree v)
    (uniqueLow : ∀ u v : V, G.degree u < k → G.degree v < k → u=v) :
    (∃ b : V, b∉p.support ∧ G.Adj a b ∧ k ≤ G.degree b) ∧
      G.degree a ≤ 2*(G.neighborFinset a \ p.support.toFinset).card := by
  let E := G.neighborFinset a \ p.support.toFinset
  have member (z : V) (hz : z∈E) : z∉p.support ∧ G.Adj a z :=
    ⟨fun h => (Finset.mem_sdiff.mp hz).2 (List.mem_toFinset.mpr h),
      (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hz).1⟩
  obtain ⟨w,hw⟩ := nonisolated
  obtain ⟨hwo,aw⟩ := member w hw
  have sum := adjacent_ambient_degree_sum p hp longest ha hwo aw quota
  have card : 1 < E.card := by
    change G.degree a + G.degree w ≤ k + 2*E.card at sum
    have := minimum w
    omega
  obtain ⟨s,hs,t,ht,ne⟩ := Finset.one_lt_card.mp card
  have good : ∃ b∈E, k ≤ G.degree b := by
    by_cases highS : k ≤ G.degree s
    · exact ⟨s,hs,highS⟩
    · refine ⟨t,ht,?_⟩
      by_contra! lowT
      exact ne (uniqueLow s t (by omega) lowT)
  obtain ⟨b,hb,highB⟩ := good
  obtain ⟨off,adj⟩ := member b hb
  exact ⟨⟨b,off,adj,highB⟩,half_degree_outside_longest p hp longest ha off adj quota highB⟩
end Graph189ExteriorGap
end
-- Source module Graph189SingleExteriorShift
section
namespace Graph189ExteriorGap
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {x y : V}
theorem single_positions_lt_path_shell (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {a : V} (ha : a ∉ p.support) (touch : (contactPositions p a).Nonempty) :
    (contactPositions p a).card + 1 ≤
      (p.support.toFinset.filter (fun v => G.dist a v = 2)).card := by
  classical
  let A := contactPositions p a
  let m := A.max' touch
  have hm : m ∈ A := Finset.max'_mem _ _
  have internal (i : ℕ) (hi : i ∈ A) : 0 < i ∧ i+1 < p.support.length := by
    obtain ⟨ri,ci⟩ := (mem_contactPositions p a i).mp hi
    exact omitted_contact_internal p hp longest ha ⟨i,ri⟩ (by simpa [get_at] using ci)
  have spaced (i j : ℕ) (hi : i ∈ A) (hj : j ∈ A) (lt : i < j) : i+2 ≤ j := by
    obtain ⟨ri,ci⟩ := (mem_contactPositions p a i).mp hi
    obtain ⟨rj,cj⟩ := (mem_contactPositions p a j).mp hj
    exact omitted_contact_spacing p hp longest ha ⟨i,ri⟩ ⟨j,rj⟩ lt
      (by simpa [get_at] using ci) (by simpa [get_at] using cj)
  let B := A.image (fun i => i-1)
  let W := insert (m+1) B
  have different (i : ℕ) : a ≠ p.getVert i := fun eq => ha (eq ▸ p.getVert_mem_support i)
  have ls := p.length_support
  have via (i j : ℕ) (hi : i < p.support.length) (hj : j ∈ A) (no : i ∉ A)
      (edge : G.Adj (p.getVert i) (p.getVert j)) : G.dist a (p.getVert i) = 2 := by
    have c := ((mem_contactPositions p a j).mp hj).2
    exact two_step_metric (different _) (fun h => no ((mem_contactPositions p a i).mpr ⟨hi,h.symm⟩)) c.symm edge
  have valid (i : ℕ) (hi : i ∈ W) : i < p.support.length ∧ G.dist a (p.getVert i) = 2 := by
    rcases mem_insert.mp hi with rfl|h
    · have ht := (internal m hm).2
      refine ⟨ht,via _ m ht hm (fun mem => ?_) ((p.adj_getVert_succ (i:=m) (by omega)).symm)⟩
      have := spaced m (m+1) hm mem (by omega)
      omega
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨positive,back⟩ := internal j hj
      have lim : j-1 < p.support.length := by omega
      refine ⟨lim,via _ j lim hj (fun mem => ?_) ?_⟩
      · have := spaced (j-1) j mem hj (by omega)
        omega
      · have edge := p.adj_getVert_succ (i:=j-1) (by omega)
        rwa [show j-1+1=j by omega] at edge
  have maxoutside : m+1 ∉ B := by
    intro h
    obtain ⟨i,hi,eq⟩ := mem_image.mp h
    have lim : i ≤ m := Finset.le_max' _ _ hi
    omega
  have predinj : Set.InjOn (fun i : ℕ => i-1) (A : Set ℕ) := by
    intro i hi j hj eq
    have := (internal i hi).1
    have := (internal j hj).1
    change i-1=j-1 at eq
    omega
  have nodeinj : Set.InjOn p.getVert (W : Set ℕ) := by
    intro i hi j hj eq
    exact hp.getVert_injOn (by change i ≤ p.length; have := (valid i hi).1; omega)
      (by change j ≤ p.length; have := (valid j hj).1; omega) eq
  have sub : W.image p.getVert ⊆ p.support.toFinset.filter (fun v => G.dist a v = 2) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (p.getVert_mem_support _),(valid i hi).2⟩
  have count := card_le_card sub
  rw [card_image_of_injOn nodeinj,show W = insert (m+1) B from rfl,card_insert_of_notMem maxoutside,
    show B = A.image (fun i => i-1) from rfl,card_image_of_injOn predinj] at count
  exact count
end Graph189ExteriorGap
end
-- Source module Graph189MatchedOrder
section
open SimpleGraph Finset
namespace Graph189ExteriorGap
variable {V : Type*} {G : SimpleGraph V} {x y : V}
def ExteriorRoute (p : G.Walk x y) (a b : V) (k : ℕ) : Prop :=
  ∃ q : G.Walk a b, q.IsPath ∧ List.Disjoint q.support p.support ∧ k ≤ q.support.length
theorem longest_matched_route_order (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {a b}, ∀ r : G.Walk a b, r.IsPath → r.length ≤ p.length)
    {j middle left right : ℕ} (mark : Fin (j+1) ↪o Fin p.support.length)
    (port : Fin (j+1) → V) (contacts : ∀ i, G.Adj p.support[(mark i).val] (port i))
    (inner : ∀ i : Fin j, ExteriorRoute p (port i.castSucc) (port i.succ) middle)
    (before : ∃ a, ExteriorRoute p a (port 0) left)
    (after : ∃ b, ExteriorRoute p (port (Fin.last j)) b right) :
    left + j*(middle+1) + 1 + right ≤ p.support.length := by
  obtain ⟨a,q,hq,hdis,hlen⟩ := before
  have hfirst := prefix_of_detour p hp longest (mark 0) q hq hdis (contacts 0).symm
  obtain ⟨b,r,hr,hother,hend⟩ := after
  have hlast := suffix_of_detour p hp longest (mark (Fin.last j)) r hr hother (contacts _)
  have spread (i : Fin j) : (mark i.castSucc).val + 1 + middle ≤ (mark i.succ).val := by
    obtain ⟨t,ht,hd,hm⟩ := inner i
    have bound := interval_of_detour p hp longest _ _ (mark.strictMono i.castSucc_lt_succ)
      t ht hd (contacts _) (contacts _).symm
    omega
  have positions : ∀ i : Fin (j+1), left+i.val*(middle+1) ≤ (mark i).val := by
    intro i
    induction i using Fin.induction with
    | zero => simpa using hlen.trans hfirst
    | succ i ih =>
      have step := spread i
      simp only [Fin.val_succ,Fin.val_castSucc,Nat.succ_mul] at ih ⊢
      omega
  have last := positions (Fin.last j)
  simp only [Fin.val_last] at last
  omega
theorem card_outside_add_path [Fintype V] [DecidableEq V] (p : G.Walk x y) (hp : p.IsPath)
    (W : Finset V) (outside : ∀ z∈W, z∉p.support) :
    W.card+p.support.length ≤ Fintype.card V := by
  have dis : Disjoint W p.support.toFinset := Finset.disjoint_left.mpr (by
    intro z hz h
    exact outside z hz (List.mem_toFinset.mp h))
  have bound := (W ∪ p.support.toFinset).card_le_univ
  rw [Finset.card_union_of_disjoint dis,List.toFinset_card_of_nodup hp.support_nodup] at bound
  exact bound
theorem exterior_order_with_tails [Fintype V] [DecidableEq V] (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {a b}, ∀ r : G.Walk a b, r.IsPath → r.length ≤ p.length)
    (W : Finset V) (outside : ∀ z∈W, z∉p.support)
    {j N A : ℕ} (mark : Fin (j+1) ↪o Fin p.support.length) (port : Fin (j+1) → V)
    (contacts : ∀ i, G.Adj p.support[(mark i).val] (port i))
    (inner : ∀ i : Fin j, ExteriorRoute p (port i.castSucc) (port i.succ) N)
    (before : ∃ a, ExteriorRoute p a (port 0) (N+A))
    (after : ∃ b, ExteriorRoute p (port (Fin.last j)) b (N+A)) :
    W.card + (j+1) + (j+2)*N + 2*A ≤ Fintype.card V := by
  have lengths := longest_matched_route_order p hp longest mark port contacts inner before after
  have total := card_outside_add_path p hp W outside
  simp only [Nat.mul_add,Nat.mul_one,Nat.add_mul] at lengths ⊢
  omega
end Graph189ExteriorGap
end
-- Source module Graph189ExteriorHalf
section
open SimpleGraph Finset
namespace Graph189ExteriorGap
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
theorem high_exterior_half (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {a : V} (ha : a∉p.support) {k : ℕ}
    (quota : (Finset.univ.filter (fun z => G.dist a z=2)).card ≤ k)
    (high : k ≤ G.degree a) (minimum : ∀ v : V, 3 ≤ G.degree v)
    (uniqueLow : ∀ u v : V, G.degree u < k → G.degree v < k → u=v) :
    (∃ b : V, b∉p.support ∧ G.Adj a b ∧ k ≤ G.degree b) ∧
      G.degree a ≤ 2*(G.neighborFinset a \ p.support.toFinset).card := by
  classical
  apply nonisolated_exterior_half p hp longest ha _ quota high minimum uniqueLow
  by_contra! empty
  have parts := Finset.card_sdiff_add_card_inter (G.neighborFinset a) p.support.toFinset
  rw [empty,Finset.card_empty,zero_add] at parts
  have num := contact_card_neighbors p hp a
  have min := minimum a
  change 3 ≤ (G.neighborFinset a).card at min
  have touch : (contactPositions p a).Nonempty := Finset.card_pos.mp (by omega)
  have shift := single_positions_lt_path_shell p hp longest ha touch
  have sub : p.support.toFinset.filter (fun z => G.dist a z=2) ⊆
      Finset.univ.filter (fun z => G.dist a z=2) := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hz).2⟩
  have size := (Finset.card_le_card sub).trans quota
  change k ≤ (G.neighborFinset a).card at high
  omega
end Graph189ExteriorGap
end
-- Source module Graph189HallDeficiency
section
open Finset
namespace Graph189ExteriorGap
variable {L R : Type*} [Fintype L] [DecidableEq L] [DecidableEq R]
theorem hall_at_least (neighbors : L → Finset R) (s : ℕ) (small : s ≤ Fintype.card L)
    (hall : ∀ T : Finset L, T.card ≤ (T.biUnion neighbors).card + (Fintype.card L-s)) :
    ∃ U : Finset L, s ≤ U.card ∧ ∃ f : U ↪ R, ∀ u, f u ∈ neighbors u.val := by
  classical
  let d := Fintype.card L-s
  let choices := fun u : L => (neighbors u).disjSum (Finset.univ : Finset (Fin d))
  have full (T : Finset L) : T.card ≤ (T.biUnion choices).card := by
    by_cases empty : T=∅
    · simp [empty]
    obtain ⟨u,hu⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    have eq : T.biUnion choices = (T.biUnion neighbors).disjSum (Finset.univ : Finset (Fin d)) := by
      ext k
      cases k with
      | inl x => simp [choices]
      | inr y =>
        simp [choices]
        exact ⟨u,hu⟩
    rw [eq,Finset.card_disjSum,Finset.card_univ,Fintype.card_fin]
    exact hall T
  obtain ⟨f,hf,acceptable⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' choices).mp full
  let U := (Finset.univ : Finset L).filter (fun u => ∃ r : R, f u = Sum.inl r)
  have real (u : U) : ∃ r : R, f u.val = Sum.inl r := (Finset.mem_filter.mp u.property).2
  let g := fun u : U => (real u).choose
  have hg (u : U) : f u.val = Sum.inl (g u) := (real u).choose_spec
  have gi : Function.Injective g := by
    intro u v eq
    apply Subtype.ext
    apply hf
    exact (hg u).trans ((congrArg Sum.inl eq).trans (hg v).symm)
  let D := (Finset.univ : Finset L) \ U
  have dummy (u : D) : ∃ i : Fin d, f u.val = Sum.inr i := by
    cases eq : f u.val with
    | inr j => exact ⟨j,rfl⟩
    | inl r => exact ((Finset.mem_sdiff.mp u.property).2 (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,r,eq⟩)).elim
  let index := fun u : D => (dummy u).choose
  have di : Function.Injective index := by
    intro u v eq
    apply Subtype.ext
    apply hf
    exact (dummy u).choose_spec.trans ((congrArg Sum.inr eq).trans (dummy v).choose_spec.symm)
  have cap := Fintype.card_le_of_injective index di
  change Fintype.card D ≤ Fintype.card (Fin d) at cap
  simp only [Fintype.card_coe,Fintype.card_fin] at cap
  have part := Finset.card_sdiff_add_card_inter (Finset.univ : Finset L) U
  simp only [Finset.univ_inter,Finset.card_univ] at part
  change D.card+U.card=Fintype.card L at part
  refine ⟨U,by dsimp [d] at cap; omega,⟨g,gi⟩,?_⟩
  intro u
  have spec := acceptable u.val
  rw [hg] at spec
  simpa [choices] using spec
theorem hall_on_dense_vertices (neighbors : L → Finset R) (s : ℕ)
    (U : Finset L) (size : U.card=s) (degree : ∀ u∈U, s ≤ (neighbors u).card) :
    ∃ f : U ↪ R, ∀ u, f u ∈ neighbors u.val := by
  classical
  let links := fun u : U => neighbors u.val
  have h (T : Finset U) : T.card ≤ (T.biUnion links).card := by
    by_cases empty : T=∅
    · simp [empty]
    obtain ⟨u,hu⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    have subset : links u ⊆ T.biUnion links := by
      intro z hz
      exact Finset.mem_biUnion.mpr ⟨u,hu,hz⟩
    have small : T.card ≤ U.card := by simpa using T.card_le_univ
    exact (small.trans (size.le.trans (degree u.val u.property))).trans (Finset.card_le_card subset)
  obtain ⟨f,hi,good⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' links).mp h
  exact ⟨⟨f,hi⟩,good⟩
end Graph189ExteriorGap
end
-- Source module Graph189ExteriorAttachment
section
open Finset SimpleGraph
namespace Graph189ExteriorAttachment
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
theorem marks_of_many_neighbors (p : G.Walk x y) (W : Finset V) (j : ℕ)
    (size : j ≤ W.card)
    (rows : ∀ w ∈ W, j ≤ ((univ : Finset (Fin p.support.length)).filter
      (fun i => G.Adj p.support[i.val] w)).card) :
    ∃ marks : Finset (Fin p.support.length), marks.card = j ∧
      ∃ attach : marks ↪ W, ∀ i : marks, G.Adj p.support[i.val.val] (attach i).val := by
  classical
  obtain ⟨U,uw,us⟩ := exists_subset_card_eq size
  let N (w : V) := (univ : Finset (Fin p.support.length)).filter (fun i => G.Adj p.support[i.val] w)
  obtain ⟨f,edges⟩ := Graph189ExteriorGap.hall_on_dense_vertices N j U us (fun w hw => rows w (uw hw))
  let M := (univ : Finset U).image f
  let f' (u : U) : M := ⟨f u,mem_image_of_mem _ (mem_univ _)⟩
  have bij : Function.Bijective f' := by
    constructor
    · intro a b eq; exact f.injective (congrArg Subtype.val eq)
    · intro m
      obtain ⟨u,_,eq⟩ := mem_image.mp m.property
      exact ⟨u,Subtype.ext eq⟩
  let equiv := Equiv.ofBijective f' bij
  let inc : U ↪ W := ⟨fun u => ⟨u.val,uw u.property⟩,
    fun _ _ eq => Subtype.ext (congrArg (fun w : W => w.val) eq)⟩
  have card : M.card = U.card := by simpa using Fintype.card_congr equiv.symm
  refine ⟨M,card.trans us,equiv.symm.toEmbedding.trans inc,?_⟩
  intro m
  have eq : f (equiv.symm m) = m.val := congrArg Subtype.val (equiv.apply_symm_apply m)
  have edge := (mem_filter.mp (edges (equiv.symm m))).2
  rw [eq] at edge
  exact edge
end Graph189ExteriorAttachment
end
-- Source module Graph189ExteriorMatching
section
open SimpleGraph Finset
namespace Graph189ExteriorGap
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
omit [Fintype V] in
theorem route_of_induced_hamilton (p : G.Walk x y) (K : Finset V)
    (outside : ∀ z∈K, z∉p.support) {a b : K}
    {q : (G.induce (K : Set V)).Walk a b} (hq : q.IsHamiltonian) :
    ExteriorRoute p a.val b.val K.card := by
  let e := SimpleGraph.Embedding.induce (G := G) (K : Set V)
  let r := q.map e.toHom
  refine ⟨r, hq.isPath.map e.injective, ?_, ?_⟩
  · rw [List.disjoint_left]
    intro z hz hp
    change z∈(q.map e.toHom).support at hz
    rw [Walk.support_map] at hz
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    exact outside w.val w.property hp
  · change K.card≤(q.map e.toHom).support.length
    rw [Walk.support_map,List.length_map,hq.length_support]
    simp
theorem exterior_hamilton_connected_matching (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {a b}, ∀ r : G.Walk a b, r.IsPath → r.length ≤ p.length)
    (K : Finset V) (size : 1 < K.card) (outside : ∀ z∈K, z∉p.support)
    (hconn : ∀ a b : K, a≠b → ∃ q : (G.induce (K : Set V)).Walk a b, q.IsHamiltonian)
    (marks : Finset (Fin p.support.length)) (nonempty : marks.Nonempty)
    (attach : marks ↪ K) (contacts : ∀ i : marks, G.Adj p.support[i.val.val] (attach i).val) :
    (marks.card+2)*K.card + marks.card ≤ Fintype.card V := by
  classical
  obtain ⟨j,hj⟩ : ∃ j : ℕ, marks.card=j+1 := ⟨marks.card-1, by
    have := Finset.card_pos.mpr nonempty
    omega⟩
  let iso := marks.orderIsoOfFin hj
  let M := marks.orderEmbOfFin hj
  let T := fun i : Fin (j+1) => attach (iso i)
  have touching (i : Fin (j+1)) : G.Adj p.support[(M i).val] (T i).val := contacts (iso i)
  have inj : Function.Injective T := attach.injective.comp iso.injective
  have route (a b : K) (ne : a≠b) : ExteriorRoute p a.val b.val K.card := by
    obtain ⟨q,hq⟩ := hconn a b ne
    exact route_of_induced_hamilton p K outside hq
  have another (w : K) : ∃ z : K, z≠w := by
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp size
    by_cases eq : a=w.val
    · exact ⟨⟨b,hb⟩,fun h => hab (eq.trans (congrArg Subtype.val h).symm)⟩
    · exact ⟨⟨a,ha⟩,fun h => eq (congrArg Subtype.val h)⟩
  have inner (i : Fin j) : ExteriorRoute p (T i.castSucc).val (T i.succ).val K.card :=
    route _ _ (inj.ne (ne_of_lt i.castSucc_lt_succ))
  obtain ⟨a,ha⟩ := another (T 0)
  obtain ⟨b,hb⟩ := another (T (Fin.last j))
  have bound := longest_matched_route_order p hp longest M (fun i => (T i).val) touching inner
    ⟨a.val,route _ _ ha⟩ ⟨b.val,route _ _ hb.symm⟩
  have total := card_outside_add_path p hp K outside
  rw [hj]
  simp only [Nat.mul_add,Nat.mul_one,Nat.add_mul] at bound ⊢
  omega
end Graph189ExteriorGap
end
-- Source module Graph189VertexMatching
section
open SimpleGraph Finset
namespace Graph189ExteriorGap
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
omit [Fintype V] in
theorem vertex_positions_equiv (p : G.Walk x y) (M : Finset V) (onPath : ∀ z∈M, z∈p.support) :
    ∃ marks : Finset (Fin p.support.length), ∃ e : marks ≃ M,
      ∀ i : marks, p.support[i.val.val]=(e i).val := by
  classical
  let pos (u : M) : Fin p.support.length :=
    ⟨p.support.idxOf u.val,List.idxOf_lt_length_iff.mpr (onPath u.val u.property)⟩
  have eval (u : M) : p.support[(pos u).val] = u.val := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (onPath u.val u.property))
  have inj : Function.Injective pos := by
    intro a b h
    apply Subtype.ext
    calc
      a.val = p.support[(pos a).val] := (eval a).symm
      _ = p.support[(pos b).val] := by rw [h]
      _ = b.val := eval b
  let marks := M.attach.image pos
  let embed (u : M) : marks := ⟨pos u, Finset.mem_image.mpr ⟨u,Finset.mem_attach _ _,rfl⟩⟩
  have bij : Function.Bijective embed := by
    constructor
    · intro a b eq
      exact inj (congrArg Subtype.val eq)
    · intro i
      obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp i.property
      exact ⟨u,Subtype.ext eq⟩
  let e := Equiv.ofBijective embed bij
  refine ⟨marks,e.symm,?_⟩
  intro i
  have posEq : pos (e.symm i)=i.val := congrArg Subtype.val (e.apply_symm_apply i)
  have value := eval (e.symm i)
  rwa [posEq] at value
end Graph189ExteriorGap
end
-- Source module Graph189DenseExteriorOrder
section
open Finset SimpleGraph
namespace Graph189DenseExteriorOrder
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {x y : V}
theorem neighbors_on_path (p : G.Walk x y) (W : Finset V)
    (boundary : ∀ w ∈ W, ∀ v, G.Adj w v → v ∉ W → v ∈ p.support)
    {w : V} (hw : w ∈ W) :
    G.degree w+1 ≤ W.card+((univ : Finset (Fin p.support.length)).filter
      (fun i => G.Adj p.support[i.val] w)).card := by
  classical
  let R := (univ : Finset (Fin p.support.length)).filter (fun i => G.Adj p.support[i.val] w)
  let P := R.image (fun i => p.support[i.val])
  have sub : insert w (G.neighborFinset w) ⊆ W ∪ P := by
    intro v hv
    rcases mem_insert.mp hv with rfl | h
    · exact mem_union_left _ hw
    have edge := (G.mem_neighborFinset _ _).mp h
    by_cases vw : v ∈ W
    · exact mem_union_left _ vw
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp (boundary w hw v edge vw)
    exact mem_union_right _ (mem_image.mpr ⟨⟨i,hi⟩,
      mem_filter.mpr ⟨mem_univ _,by simpa only [eq] using edge.symm⟩,eq⟩)
  have h := (card_le_card sub).trans (card_union_le W P)
  rw [card_insert_of_notMem (by simp),G.card_neighborFinset_eq_degree] at h
  exact h.trans (Nat.add_le_add_left card_image_le _)
end Graph189DenseExteriorOrder
end
-- Source module Graph189ExtraPort
section
open Finset SimpleGraph
namespace Graph189ExteriorAttachment
theorem extra_port {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (p : G.Walk x y) (W : Finset V) (j : ℕ) (many : j < W.card)
    (rows : ∀ w ∈ W, j ≤ ((univ : Finset (Fin p.support.length)).filter
      (fun i => G.Adj p.support[i.val] w)).card)
    (cover : j < (W.biUnion (fun w => (univ : Finset (Fin p.support.length)).filter
      (fun i => G.Adj p.support[i.val] w))).card) :
    ∃ marks : Finset (Fin p.support.length), marks.card = j+1 ∧
      ∃ attach : marks ↪ W, ∀ i : marks, G.Adj p.support[i.val.val] (attach i).val := by
  classical
  let N (w : V) := (univ : Finset (Fin p.support.length)).filter (fun i => G.Adj p.support[i.val] w)
  let F (w : W) := N w.val
  have size : Fintype.card W = W.card := Fintype.card_coe W
  have whole : (univ.biUnion F).card = (W.biUnion N).card := by
    congr 1
    ext i
    constructor
    · intro hi
      obtain ⟨w,_,hw⟩ := mem_biUnion.mp hi
      exact mem_biUnion.mpr ⟨w.val,w.property,hw⟩
    · intro hi
      obtain ⟨w,hw,edge⟩ := mem_biUnion.mp hi
      exact mem_biUnion.mpr ⟨⟨w,hw⟩,mem_univ _,edge⟩
  have hall (T : Finset W) : T.card ≤ (T.biUnion F).card + (Fintype.card W-(j+1)) := by
    by_cases all : T=univ
    · rw [all,card_univ,whole,size]
      change j < (W.biUnion N).card at cover
      omega
    rcases T.eq_empty_or_nonempty with rfl | ⟨w,hw⟩
    · simp
    have proper : T.card < W.card := by
      by_contra! h
      exact all (Finset.eq_of_subset_of_card_le (subset_univ _) (by simpa using h))
    have incl : F w ⊆ T.biUnion F := fun i hi => mem_biUnion.mpr ⟨w,hw,hi⟩
    have lower := (rows w.val w.property).trans (card_le_card incl)
    omega
  obtain ⟨U,large,f,edge⟩ := Graph189ExteriorGap.hall_at_least F (j+1) (by omega) hall
  obtain ⟨B,sub,cardB⟩ := exists_subset_card_eq large
  let inc : B ↪ U := ⟨fun b => ⟨b.val,sub b.property⟩,
    fun _ _ e => Subtype.ext (congrArg (fun w : U => w.val) e)⟩
  let pos := inc.trans f
  let M := (univ : Finset B).image pos
  let chosen (b : B) : M := ⟨pos b,mem_image_of_mem _ (mem_univ _)⟩
  have bij : Function.Bijective chosen := by
    constructor
    · intro u v eq
      exact pos.injective (congrArg Subtype.val eq)
    · intro i
      obtain ⟨b,_,eq⟩ := mem_image.mp i.property
      exact ⟨b,Subtype.ext eq⟩
  let equiv := Equiv.ofBijective chosen bij
  let vertex : B ↪ W := ⟨Subtype.val,Subtype.val_injective⟩
  have card : M.card = B.card := by simpa using Fintype.card_congr equiv.symm
  refine ⟨M,card.trans cardB,equiv.symm.toEmbedding.trans vertex,?_⟩
  intro i
  have value : pos (equiv.symm i) = i.val := congrArg Subtype.val (equiv.apply_symm_apply i)
  have adj := (mem_filter.mp (edge (inc (equiv.symm i)))).2
  change G.Adj p.support[(pos (equiv.symm i)).val] (equiv.symm i).val.val at adj
  exact (congrArg (fun index : Fin p.support.length =>
    G.Adj (p.support.get index) (equiv.symm i).val.val) value).mp adj
end Graph189ExteriorAttachment
end
-- Source module Graph189ExteriorDegreeCycle
section
namespace Graph189ExteriorDegreeCycle
open SimpleGraph Finset
noncomputable def exactTwo {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V) : Finset V := by
  classical
  exact univ.filter (fun v => G.dist x v = 2)
end Graph189ExteriorDegreeCycle
end
-- Source module Graph189R1Metric
section
open SimpleGraph
open scoped BigOperators
namespace OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
lemma degree_pair [DecidableRel G.Adj] [Nontrivial V] (x y : V) (hne : x ≠ y) :
    secondSmallestDegree G ≤ G.degree x ∨ secondSmallestDegree G ≤ G.degree y := by
  classical
  let ds := degreeSequence G
  have hlen : 2 ≤ ds.length := by
    simpa [ds, degreeSequence] using Nat.succ_le_of_lt (Fintype.one_lt_card (α := V))
  obtain ⟨a,b,l,heq⟩ : ∃ a b l, ds = a :: b :: l := by
    cases h : ds with
    | nil => simp [h] at hlen
    | cons a tail =>
      cases hh : tail with
      | nil => simp [h, hh] at hlen
      | cons b l => exact ⟨a,b,l,rfl⟩
  have hs : ds.Pairwise (· ≤ ·) := by simp [ds, degreeSequence]
  rw [heq] at hs
  have hlow : ∀ t ∈ l, b ≤ t := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1
  have hnil : l.filter (fun t => decide (t < b)) = [] := by
    simpa [List.filter_eq_nil_iff] using hlow
  have hct : (ds.filter (fun t => decide (t < b))).length ≤ 1 := by
    rw [heq]
    by_cases h : a < b <;> simp [h,hnil]
  have hcoeds : (↑ds : Multiset ℕ) = Finset.univ.val.map (fun v : V => G.degree v) := by
    simp [ds, degreeSequence]
  let low := Finset.univ.filter (fun v : V => G.degree v < b)
  have hl : low.card ≤ 1 := by
    change (Multiset.filter (fun t => G.degree t < b) Finset.univ.val).card ≤ 1
    have hct' : (Multiset.filter (fun t => t < b) (↑ds : Multiset ℕ)).card ≤ 1 := hct
    rw [hcoeds, Multiset.filter_map, Multiset.card_map] at hct'
    exact hct'
  have hb : secondSmallestDegree G = b := by
    change ds.getD 1 0 = b
    simp [heq]
  rw [hb]
  by_contra! h
  exact hne (Finset.card_le_one.mp hl x (by simpa [low] using h.1) y (by simpa [low] using h.2))
end OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
end
-- Source module Graph189MinimumCutOrder
section
namespace Graph189CutSides
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem connected_after_smaller_deletion (T : Finset V) (ht : T.card < G.vertexConnectivity) :
    (G.induce {u : V | u ∉ T}).Connected := by
  classical
  by_contra bad
  have hn := Fintype.one_lt_card (α := V)
  have bound : G.vertexConnectivity ≤ T.card := by
    unfold vertexConnectivity
    rw [if_neg (by omega : ¬ Fintype.card V ≤ 1)]
    exact Nat.sInf_le ⟨T,rfl,Or.inl bad⟩
  omega
end Graph189CutSides
end
-- Source module Graph189ExteriorPopulation
section
namespace Graph189ExteriorDegreeCycle
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
theorem degree_induce_filter {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (S : Set V) [Fintype S] [DecidablePred (· ∈ S)] (x : S) :
    (G.induce S).degree x = ((G.neighborFinset x.val).filter (fun v => v ∈ S)).card := by
  classical
  let f : S ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have same : ((G.induce S).neighborFinset x).map f =
      (G.neighborFinset x.val).filter (fun y => y ∈ S) := by
    ext y
    constructor
    · intro hy
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hy
      exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr
        (((G.induce S).mem_neighborFinset _ _).mp hu),u.property⟩
    · intro hy
      obtain ⟨he,hs⟩ := mem_filter.mp hy
      exact mem_map.mpr ⟨⟨y,hs⟩,((G.induce S).mem_neighborFinset _ _).mpr
        ((G.mem_neighborFinset _ _).mp he),rfl⟩
  have card := congrArg Finset.card same
  rwa [card_map,(G.induce S).card_neighborFinset_eq_degree] at card
end Graph189ExteriorDegreeCycle
end
-- Source module Graph189TerminalLeafClosure
section
open SimpleGraph Finset
namespace Graph189TerminalLeafClosure
variable {V : Type*}
def terminalAdj (G : SimpleGraph V) (u v : V) : V ⊕ Bool → V ⊕ Bool → Prop
  | .inl a, .inl b => G.Adj a b
  | .inl a, .inr leaf => a = (if leaf then v else u)
  | .inr leaf, .inl a => a = (if leaf then v else u)
  | .inr _, .inr _ => False
def terminalLeaves (G : SimpleGraph V) (u v : V) : SimpleGraph (V ⊕ Bool) where
  Adj := terminalAdj G u v
  symm := by
    constructor
    intro a b h
    cases a <;> cases b
    · exact G.adj_symm h
    · exact h
    · exact h
    · exact h
  loopless := by
    constructor
    intro a
    cases a with
    | inl a => exact G.irrefl
    | inr l => exact id
instance terminalDecidable (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] (u v : V) :
    DecidableRel (terminalLeaves G u v).Adj := by
  intro a b
  cases a <;> cases b <;> simp only [terminalLeaves,terminalAdj] <;> infer_instance
theorem core_degree_le [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v z : V) : G.degree z ≤ (terminalLeaves G u v).degree (.inl z) := by
  classical
  have inc : (G.neighborFinset z).image (Sum.inl : V → V ⊕ Bool) ⊆
      (terminalLeaves G u v).neighborFinset (.inl z) := by
    intro b hb
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
    simp only [SimpleGraph.mem_neighborFinset] at hc ⊢
    exact hc
  have h := Finset.card_le_card inc
  rw [Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj h)] at h
  exact h
theorem terminalLeaves_sup_edge (G : SimpleGraph V) (u v a b : V) :
    terminalLeaves (G ⊔ edge a b) u v =
      terminalLeaves G u v ⊔ edge (.inl a) (.inl b) := by
  ext x y
  cases x <;> cases y <;> simp [terminalLeaves,terminalAdj,SimpleGraph.edge_adj]
theorem leaf_traceable_of_core_edge [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v a b : V) (hne : a≠b) (hab : ¬G.Adj a b)
    (degree : Fintype.card V + 1 ≤ G.degree a + G.degree b)
    (path : ∃ x y, ∃ p : (terminalLeaves (G ⊔ edge a b) u v).Walk x y, p.IsHamiltonian) :
    ∃ x y, ∃ p : (terminalLeaves G u v).Walk x y, p.IsHamiltonian := by
  rw [terminalLeaves_sup_edge] at path
  apply Graph189.traceable_of_sup_edge (G := terminalLeaves G u v) (x := .inl a) (y := .inl b)
  · exact fun h => hne (Sum.inl.inj h)
  · exact hab
  · have ha := core_degree_le G u v a
    have hb := core_degree_le G u v b
    simp only [Fintype.card_sum, Fintype.card_bool]
    omega
  · exact path
end Graph189TerminalLeafClosure
end
-- Source module Graph189LeafEndpoints
section
open SimpleGraph
namespace Graph189TerminalLeafClosure
variable {V : Type*} {G : SimpleGraph V} {u v : V}
theorem neighbor_of_leaf {y : V ⊕ Bool} {l : Bool}
    (h : (terminalLeaves G u v).Adj y (.inr l)) :
    y = .inl (if l then v else u) := by
  cases y with
  | inl y => exact congrArg Sum.inl h
  | inr y => exact False.elim h
theorem leaf_not_interior {a b : V ⊕ Bool} (p : (terminalLeaves G u v).Walk a b)
    (hp : p.IsPath) {i : ℕ} (hpos : 0 < i) (hbefore : i < p.length)
    {l : Bool} (atLeaf : p.getVert i = .inr l) : False := by
  have hi : i-1+1=i := by omega
  have left := p.adj_getVert_succ (i := i-1) (by omega)
  rw [hi,atLeaf] at left
  have right := (p.adj_getVert_succ hbefore).symm
  rw [atLeaf] at right
  have same : p.getVert (i-1) = p.getVert (i+1) :=
    (neighbor_of_leaf left).trans (neighbor_of_leaf right).symm
  have bad : i-1=i+1 := hp.getVert_injOn
      (show i-1 ≤ p.length by omega) (show i+1 ≤ p.length by omega) same
  omega
theorem hamiltonian_leaf_at_end [DecidableEq V] {a b : V ⊕ Bool}
    (p : (terminalLeaves G u v).Walk a b) (hp : p.IsHamiltonian) (l : Bool) :
    a = .inr l ∨ b = .inr l := by
  obtain ⟨i,hi⟩ := hp.getVert_surjective (Sum.inr l)
  by_cases hz : i=0
  · left
    simpa [hz] using hi
  by_cases small : i < p.length
  · exact False.elim (leaf_not_interior p hp.isPath (i := i) (Nat.pos_of_ne_zero hz) small hi)
  · right
    rwa [p.getVert_of_length_le (by omega)] at hi
end Graph189TerminalLeafClosure
end
-- Source module Graph189LeafStrip
section
open SimpleGraph
namespace Graph189TerminalLeafClosure
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
private theorem strip_oriented
    (p : (terminalLeaves G u v).Walk (.inr false) (.inr true)) (hp : p.IsHamiltonian) :
    ∃ q : G.Walk u v, q.IsHamiltonian := by
  have nonnil : ¬p.Nil := Walk.not_nil_of_ne (by simp)
  have first : p.snd = .inl u := neighbor_of_leaf (p.adj_snd nonnil).symm
  have qnn : ¬p.tail.Nil := Walk.not_nil_of_ne (by rw [first]; simp)
  have last : p.tail.penultimate = .inl v := neighbor_of_leaf (p.tail.adj_penultimate qnn)
  let t := p.tail.dropLast
  have parts : (.inr false) :: (t.support ++ [.inr true]) = p.support := by
    rw [show t.support ++ [.inr true] = p.tail.support from Walk.support_dropLast_concat qnn]
    exact Walk.cons_support_tail nonnil
  have nd := hp.isPath.support_nodup
  rw [←parts] at nd
  have ndf := List.nodup_cons.mp nd
  have core : ∀ z∈t.support, ∃ w : V, z = Sum.inl w := by
    intro z hz
    cases z with
    | inl w => exact ⟨w,rfl⟩
    | inr l =>
      cases l
      · exact (ndf.1 (List.mem_append_left _ hz)).elim
      · exact (List.disjoint_left.mp ndf.2.disjoint hz (by simp)).elim
  let project : V ⊕ Bool → V := Sum.elim id (fun l => if l then v else u)
  let L := t.support.map project
  have hn : L ≠ [] := by simp [L, t.support_ne_nil]
  have chain : L.IsChain G.Adj := by
    apply (List.isChain_map project).2
    apply t.isChain_adj_support.imp_of_mem_imp
    intro a b ha hb hab
    obtain ⟨i,rfl⟩ := core a ha
    obtain ⟨j,rfl⟩ := core b hb
    exact hab
  have nodup : L.Nodup := by
    apply List.Nodup.map_on _ ndf.2.of_append_left
    intro a ha b hb h
    obtain ⟨i,rfl⟩ := core a ha
    obtain ⟨j,rfl⟩ := core b hb
    exact congrArg Sum.inl h
  have all (w : V) : w ∈ L := by
    have hw := hp.mem_support (.inl w)
    rw [←parts] at hw
    have hmem : Sum.inl w ∈ t.support := by simpa using hw
    exact List.mem_map.mpr ⟨.inl w,hmem,rfl⟩
  let q := Walk.ofSupport L hn chain
  have qs : q.support = L := Walk.support_ofSupport hn chain
  have qh : q.IsHamiltonian := (Walk.IsPath.mk' (by rwa [qs])).isHamiltonian_of_mem
    (fun w => by rw [qs]; exact all w)
  have hstart : L.head hn = u := by
    simp [L,List.head_map,t,project,first]
  have hfinish : L.getLast hn = v := by
    simp [L,List.getLast_map,t,project,last]
  exact ⟨q.copy hstart hfinish, fun w => by simpa [Walk.support_copy] using qh w⟩
theorem prescribed_of_leaf_traceable
    (path : ∃ x y, ∃ p : (terminalLeaves G u v).Walk x y, p.IsHamiltonian) :
    ∃ p : G.Walk u v, p.IsHamiltonian := by
  obtain ⟨x,y,p,hp⟩ := path
  rcases hamiltonian_leaf_at_end p hp false with hx | hy
  · subst x
    rcases hamiltonian_leaf_at_end p hp true with hf | hy
    · simp at hf
    · subst y
      exact strip_oriented p hp
  · subst y
    rcases hamiltonian_leaf_at_end p hp true with hx | hf
    · subst x
      apply strip_oriented p.reverse
      intro w
      simpa using hp w
    · simp at hf
end Graph189TerminalLeafClosure
end
-- Source module Graph189PrescribedClosure
section
open SimpleGraph
namespace Graph189TerminalLeafClosure
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
def oldEmbedding (G : SimpleGraph V) (u v : V) : G →g terminalLeaves G u v where
  toFun := Sum.inl
  map_rel' := fun h => h
theorem leaf_traceable_of_prescribed {p : G.Walk u v} (hp : p.IsHamiltonian) :
    ∃ x y, ∃ q : (terminalLeaves G u v).Walk x y, q.IsHamiltonian := by
  let h₁ : (terminalLeaves G u v).Adj (.inr false) (.inl u) := rfl
  let h₂ : (terminalLeaves G u v).Adj (.inl v) (.inr true) := rfl
  let q := Walk.cons h₁ ((p.map (oldEmbedding G u v)).concat h₂)
  have qs : q.support = Sum.inr false :: (p.support.map Sum.inl ++ [Sum.inr true]) := by
    simp [q,oldEmbedding]
    intro a ha
    rfl
  have mapped : (p.support.map (Sum.inl : V → V⊕Bool)).Nodup :=
    hp.isPath.support_nodup.map (fun _ _ h => Sum.inl.inj h)
  have nd : q.support.Nodup := by
    rw [qs]
    simp [List.nodup_append',mapped]
  refine ⟨_,_,q,(Walk.IsPath.mk' nd).isHamiltonian_of_mem ?_⟩
  intro w
  rw [qs]
  cases w with
  | inl z => simp [hp.mem_support z]
  | inr l => cases l <;> simp
theorem prescribed_of_sup_edge [Fintype V] [DecidableRel G.Adj] {a b : V}
    (distinct : a≠b) (missing : ¬G.Adj a b)
    (degree : Fintype.card V+1 ≤ G.degree a+G.degree b)
    (path : ∃ p : (G⊔edge a b).Walk u v, p.IsHamiltonian) :
    ∃ p : G.Walk u v, p.IsHamiltonian := by
  obtain ⟨p,hp⟩ := path
  exact prescribed_of_leaf_traceable (leaf_traceable_of_core_edge G u v a b distinct missing degree
    (leaf_traceable_of_prescribed hp))
end Graph189TerminalLeafClosure
end
-- Source module Graph189PrescribedBatch
section
open SimpleGraph
namespace Graph189TerminalLeafClosure
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem prescribed_of_supergraph {G H : SimpleGraph V} [DecidableRel G.Adj] (incl : G ≤ H)
    (degree : ∀ a b, H.Adj a b → ¬G.Adj a b → Fintype.card V+1 ≤ G.degree a+G.degree b)
    {u v : V} (path : ∃ p : H.Walk u v, p.IsHamiltonian) :
    ∃ p : G.Walk u v, p.IsHamiltonian := by
  classical
  suffices all : ∀ J : SimpleGraph V, G ≤ J → J ≤ H → ∃ p : J.Walk u v, p.IsHamiltonian by
    exact all G le_rfl incl
  intro J
  induction J using WellFoundedGT.induction with
  | ind J ih =>
    intro lower upper
    by_cases eq : J=H
    · subst J
      exact path
    have missing : ∃ a b, H.Adj a b ∧ ¬J.Adj a b := by
      by_contra! all
      exact eq (le_antisymm upper fun a b hab => all a b hab)
    obtain ⟨a,b,hab,hnot⟩ := missing
    have hEdge : edge a b ≤ H := by
      intro i j hij
      obtain ⟨h,_⟩ := (edge_adj a b i j).mp hij
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hab
      · exact hab.symm
    have strict : J < J⊔edge a b := by
      apply lt_of_le_of_ne le_sup_left
      intro same
      have key : (J⊔edge a b).Adj a b := Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩,hab.ne⟩)
      exact hnot (same.symm ▸ key)
    apply prescribed_of_sup_edge hab.ne hnot _ (ih _ strict (lower.trans le_sup_left) (sup_le upper hEdge))
    exact (degree _ _ hab (fun h => hnot (lower h))).trans
      (Nat.add_le_add (degree_le_of_le (v := a) lower) (degree_le_of_le (v := b) lower))
theorem complete_prescribed (u v : V) (hne : u ≠ v) :
    ∃ p : (⊤ : SimpleGraph V).Walk u v, p.IsHamiltonian := by
  classical
  let M := ((Finset.univ.erase u).erase v).toList
  let L := u :: (M ++ [v])
  have nd : L.Nodup := by
    simp [L,M,List.nodup_append',Finset.nodup_toList,hne]
  have chain : L.IsChain (⊤ : SimpleGraph V).Adj := by
    apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
    intro x y A B eq
    apply (top_adj _ _).mpr
    intro same
    subst y
    rw [eq] at nd
    have tail := nd.of_append_right
    exact (List.nodup_cons.mp tail).1 (by simp)
  have hn : L ≠ [] := by simp [L]
  let p := Walk.ofSupport L hn chain
  have ps : p.support = L := Walk.support_ofSupport hn chain
  have ph : p.IsHamiltonian := (Walk.IsPath.mk' (by rwa [ps])).isHamiltonian_of_mem (by
    intro z
    rw [ps]
    by_cases hzu : z=u
    · simp [L,hzu]
    by_cases hzv : z=v <;> simp [L,M,hzu,hzv])
  have hs : L.head hn = u := by simp [L]
  have he : L.getLast hn = v := by simp [L]
  exact ⟨p.copy hs he, fun z => by simpa [Walk.support_copy] using ph z⟩
end Graph189TerminalLeafClosure
end
-- Source module Graph189ProtectedIntervals
section
open SimpleGraph
namespace Graph189ExteriorGap
variable {V : Type*} {G : SimpleGraph V} {x y a b : V}
theorem splice_support (p : G.Walk x y) (hp : p.IsPath)
    (A J B : List V) (split : p.support = A ++ J ++ B)
    (q : G.Walk a b) (hq : q.IsPath) (disjoint : List.Disjoint q.support p.support)
    (left : ∀ z∈A.getLast?, G.Adj z a) (right : ∀ z∈B.head?, G.Adj b z) :
    ∃ u v, ∃ r : G.Walk u v, r.IsPath ∧ r.support = A ++ q.support ++ B := by
  classical
  let L := (A ++ q.support) ++ B
  have pnd := hp.support_nodup
  have pc := p.isChain_adj_support
  rw [split] at pnd pc disjoint
  have ca := pc.left_of_append.left_of_append
  have cb := pc.right_of_append
  have qsHead : q.support.head? = some a := by
    rw [List.head?_eq_some_head q.support_ne_nil, q.head_support]
  have qsLast : q.support.getLast? = some b := by
    rw [List.getLast?_eq_some_getLast q.support_ne_nil, q.getLast_support]
  have first : (A++q.support).IsChain G.Adj := by
    apply ca.append q.isChain_adj_support
    intro z hz w hw
    rw [qsHead] at hw
    have same : a=w := by simpa using hw
    exact same ▸ left z hz
  have chain : L.IsChain G.Adj := by
    apply first.append cb
    intro z hz w hw
    have last : (A++q.support).getLast? = some b := by
      simp [List.getLast?_append,qsLast]
    rw [last] at hz
    have same : b=z := by simpa using hz
    exact same ▸ right w hw
  have nd : L.Nodup := by
    refine List.Nodup.append ?_ pnd.of_append_right ?_
    · apply List.Nodup.append pnd.of_append_left.of_append_left hq.support_nodup
      rw [List.disjoint_left]
      intro z hzA hzQ
      exact List.disjoint_left.mp disjoint hzQ (by simp [hzA])
    · rw [List.disjoint_left]
      intro z hz hzB
      rcases List.mem_append.mp hz with hzA | hzQ
      · exact List.disjoint_left.mp pnd.disjoint (by simp [hzA]) hzB
      · exact List.disjoint_left.mp disjoint hzQ (by simp [hzB])
  have hn : L≠[] := by simp [L,q.support_ne_nil]
  let r := Walk.ofSupport L hn chain
  have rs : r.support = L := Walk.support_ofSupport hn chain
  exact ⟨_,_,r,Walk.IsPath.mk' (by rwa [rs]),rs⟩
private theorem kept_gap (p : G.Walk x y) (hp : p.IsPath) (t : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val] ∈ r.support →
      r.length ≤ p.length)
    (A J B : List V) (split : p.support = A ++ J ++ B)
    (kept : p.support[t.val] ∈ A ∨ p.support[t.val] ∈ B)
    (q : G.Walk a b) (hq : q.IsPath) (disjoint : List.Disjoint q.support p.support)
    (left : ∀ z∈A.getLast?, G.Adj z a) (right : ∀ z∈B.head?, G.Adj b z) :
    q.support.length ≤ J.length := by
  obtain ⟨u,v,r,hr,rs⟩ := splice_support p hp A J B split q hq disjoint left right
  have member : p.support[t.val] ∈ r.support := by
    rw [rs]
    rcases kept with h | h <;> simp [h]
  have cmp := longest r hr member
  have pr := p.length_support
  have qr := r.length_support
  rw [split] at pr
  rw [rs] at qr
  simp only [List.length_append] at pr qr
  omega
private theorem mem_kept_suffix {L : List V} {t i : Fin L.length} (hi : i ≤ t) :
    L[t.val] ∈ L.drop i.val := by
  apply List.mem_drop_iff_getElem.mpr
  have le : i.val ≤ t.val := hi
  exact ⟨t.val-i.val,by have := t.isLt; omega,by simp [Nat.add_sub_of_le le]⟩
private theorem mem_kept_prefix {L : List V} {t i : Fin L.length} (hi : t ≤ i) :
    L[t.val] ∈ L.take (i.val+1) := by
  apply List.mem_take_iff_getElem.mpr
  exact ⟨t.val,lt_min (by change t.val ≤ i.val at hi; omega) t.isLt,rfl⟩
theorem protected_prefix_of_detour (p : G.Walk x y) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val] ∈ r.support → r.length ≤ p.length)
    (i : Fin p.support.length) (hi : i ≤ t) (q : G.Walk a b) (hq : q.IsPath)
    (disjoint : List.Disjoint q.support p.support)
    (contact : G.Adj b p.support[i.val]) : q.support.length ≤ i.val := by
  let L := p.support
  have head : (L.drop i.val).head? = some L[i.val] := by
    simp [List.head?_drop]
  have gap := kept_gap p hp t longest [] (L.take i.val) (L.drop i.val)
    (by simp [L]) (Or.inr (mem_kept_suffix hi)) q hq disjoint (by simp) (by
      intro z hz
      rw [head] at hz
      have eq : L[i.val] = z := by simpa using hz
      exact eq ▸ contact)
  have small := List.length_take_le i.val L
  omega
theorem protected_suffix_of_detour (p : G.Walk x y) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val] ∈ r.support → r.length ≤ p.length)
    (i : Fin p.support.length) (ht : t ≤ i) (q : G.Walk a b) (hq : q.IsPath)
    (disjoint : List.Disjoint q.support p.support)
    (contact : G.Adj p.support[i.val] a) : i.val + 1 + q.support.length ≤ p.support.length := by
  let L := p.support
  have last : (L.take (i.val+1)).getLast? = some L[i.val] := by
    exact (congrArg List.getLast? (List.take_succ_eq_append_getElem
      (l := L) (i := i.val) i.isLt)).trans List.getLast?_concat
  have gap := kept_gap p hp t longest (L.take (i.val+1)) (L.drop (i.val+1)) []
    (by simp [L]) (Or.inl (mem_kept_prefix ht)) q hq disjoint (by
      intro z hz
      rw [last] at hz
      have eq : L[i.val] = z := by simpa using hz
      exact eq ▸ contact) (by simp)
  simp only [L,List.length_drop] at gap
  have ilt := i.isLt
  omega
theorem protected_interval_of_detour (p : G.Walk x y) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val] ∈ r.support → r.length ≤ p.length)
    (i j : Fin p.support.length) (hij : i < j) (ht : j ≤ t ∨ t ≤ i) (q : G.Walk a b) (hq : q.IsPath)
    (disjoint : List.Disjoint q.support p.support)
    (left : G.Adj p.support[i.val] a) (right : G.Adj b p.support[j.val]) :
    i.val+1+q.support.length ≤ j.val := by
  let L := p.support
  let gap := j.val-(i.val+1)
  have ij : i.val+1+gap=j.val := by
    change i.val < j.val at hij
    dsimp [gap]
    omega
  have split : L = L.take (i.val+1) ++ (L.drop (i.val+1)).take gap ++ L.drop j.val := by
    rw [←List.take_add,ij,List.take_append_drop]
  have last : (L.take (i.val+1)).getLast? = some L[i.val] := by
    exact (congrArg List.getLast? (List.take_succ_eq_append_getElem
      (l := L) (i := i.val) i.isLt)).trans List.getLast?_concat
  have head : (L.drop j.val).head? = some L[j.val] := by
    simp [List.head?_drop]
  have bound := kept_gap p hp t longest _ _ _ split (ht.elim (fun h => Or.inr (mem_kept_suffix h))
    (fun h => Or.inl (mem_kept_prefix h))) q hq disjoint (by
    intro z hz
    rw [last] at hz
    have eq : L[i.val] = z := by simpa using hz
    exact eq ▸ left) (by
    intro z hz
    rw [head] at hz
    have eq : L[j.val] = z := by simpa using hz
    exact eq ▸ right)
  have small := List.length_take_le gap (L.drop (i.val+1))
  omega
end Graph189ExteriorGap
end
-- Source module Graph189ProtectedSwap
section
open SimpleGraph
namespace Graph189ExteriorGap
variable {V : Type*} {G : SimpleGraph V} {a b x y : V}
theorem protected_swap_neighbors_with_route (p : G.Walk a b) (hp : p.IsPath) (z : V)
    (A J B : List V) (split : p.support=A++J++B) (kept : z ∈ A ∨ z ∈ B)
    (q : G.Walk x y) (hq : q.IsPath) (dis : List.Disjoint q.support p.support)
    (size : q.support.length=J.length)
    (left : ∀ v∈A.getLast?, G.Adj v x) (right : ∀ v∈B.head?, G.Adj y v)
    (uniform : ∀ {i j}, ∀ r : G.Walk i j, r.IsPath → z ∈ r.support → q.support ⊆ r.support → r.length=p.length →
      ∀ c ∈ r.support, ∀ v ∉ r.support, ∀ w ∉ r.support, G.Adj c v → G.Adj c w)
    {c : V} (contact : c ∈ A ∨ c ∈ B) (neighbor : ∃ v ∈ J, G.Adj c v) :
    ∀ v ∈ J, G.Adj c v := by
  obtain ⟨i,j,r,hr,e⟩ := splice_support p hp A J B split q hq dis left right
  have nd := hp.support_nodup
  rw [split] at nd
  have separated (v : V) (hv : v ∈ J) : v ∉ r.support := by
    rw [e]
    intro h
    rcases List.mem_append.mp h with mid | last
    · rcases List.mem_append.mp mid with first | new
      · exact List.disjoint_left.mp nd.of_append_left.disjoint first hv
      · exact List.disjoint_left.mp dis new (by simp [split,hv])
    · exact List.disjoint_left.mp nd.disjoint (by simp [hv]) last
  have length : r.length=p.length := by
    have h := r.length_support
    have g := p.length_support
    rw [split] at g
    rw [e] at h
    simp only [List.length_append,size] at h g
    omega
  have keep (v : V) (h : v∈A ∨ v∈B) : v∈r.support := by
    rw [e]
    rcases h with h | h <;> simp [h]
  obtain ⟨v,hv,edge⟩ := neighbor
  exact fun w hw => uniform r hr (keep z kept) (fun v hv => by rw [e]; simp [hv]) length c (keep c contact)
    v (separated v hv) w (separated w hw) edge
end Graph189ExteriorGap
end
-- Source module Graph189GapExchange
section
open SimpleGraph Finset
namespace Graph189ExteriorGap
variable {V : Type*} {G : SimpleGraph V} {a b x y : V}
theorem interval_exchange_witnesses_with_route (p : G.Walk a b) (hp : p.IsPath) (t : Fin p.support.length)
    (M : Finset (Fin p.support.length)) (q : G.Walk x y) (hq : q.IsPath)
    (dis : List.Disjoint q.support p.support)
    (touch : ∀ i ∈ M, G.Adj p.support[i.val] x ∧ G.Adj p.support[i.val] y)
    (uniform : ∀ {i j}, ∀ r : G.Walk i j, r.IsPath → p.support[t.val] ∈ r.support → q.support ⊆ r.support → r.length=p.length →
      ∀ c ∈ r.support, ∀ v ∉ r.support, ∀ w ∉ r.support, G.Adj c v → G.Adj c w)
    {lo hi : ℕ} (nonempty : lo < hi) (bound : hi ≤ p.support.length) (size : hi-lo=q.support.length)
    (safe : t.val < lo ∨ hi ≤ t.val) (lower : lo=0 ∨ ∃ i∈M, i.val+1=lo)
    (upper : hi=p.support.length ∨ ∃ i∈M, i.val=hi) (one : 0 < lo ∨ hi < p.support.length) :
    ∀ i ∈ Ico lo hi, ∃ w, G.Adj x w ∧ G.Adj (p.getVert i) w := by
  let L := p.support
  let A := L.take lo
  let J := (L.drop lo).take (hi-lo)
  let B := L.drop hi
  have split : p.support=A++J++B := by
    change L=L.take lo++(L.drop lo).take (hi-lo)++L.drop hi
    rw [←List.take_add, Nat.add_sub_of_le nonempty.le,List.take_append_drop]
  have kept (i : Fin L.length) (s : i.val < lo ∨ hi ≤ i.val) : L[i.val]∈A ∨ L[i.val]∈B := by
    rcases s with u|v
    · exact Or.inl (List.mem_take_iff_getElem.mpr ⟨i.val,lt_min u i.isLt,rfl⟩)
    · exact Or.inr (List.mem_drop_iff_getElem.mpr
        ⟨i.val-hi,by have := i.isLt; omega,by simp [Nat.add_sub_of_le v]⟩)
  have inside (i : ℕ) (u : lo ≤ i) (v : i < hi) : p.getVert i ∈ J := by
    have ri : i < L.length := v.trans_le bound
    apply List.mem_take_iff_getElem.mpr
    refine ⟨i-lo,?_,?_⟩
    · rw [List.length_drop]
      exact lt_min (Nat.sub_lt_sub_right u v) (Nat.sub_lt_sub_right u ri)
    · simpa only [List.getElem_drop, Nat.add_sub_of_le u] using get_at p ri
  have left : ∀ v∈A.getLast?, G.Adj v x := by
    intro v hv
    rcases lower with h | ⟨i,mem,e⟩
    · simp [A,h] at hv
    · have last : A.getLast? = some L[i.val] := by
        change (L.take lo).getLast? = _
        rw [←e]
        exact (congrArg List.getLast? (List.take_succ_eq_append_getElem
          (l:=L) (i:=i.val) i.isLt)).trans List.getLast?_concat
      have same : L[i.val]=v := by simpa [last] using hv
      exact same ▸ (touch i mem).1
  have right : ∀ v∈B.head?, G.Adj y v := by
    intro v hv
    rcases upper with h | ⟨i,mem,e⟩
    · simp [B,L,h] at hv
    · have first : B.head?=some L[i.val] := by simp [B,←e,List.head?_drop]
      have same : L[i.val]=v := by simpa [first] using hv
      exact same ▸ (touch i mem).2.symm
  have length : q.support.length=J.length := by
    simp only [J,List.length_take,List.length_drop]
    rw [min_eq_left (Nat.sub_le_sub_right bound lo)]
    exact size.symm
  have witness : ∃ c, (c∈A ∨ c∈B) ∧ G.Adj x c ∧ ∃ v∈J, G.Adj c v := by
    rcases one with first|last
    · obtain zero | ⟨i,mem,e⟩ := lower
      · omega
      have edge := p.adj_getVert_succ (i:=i.val) (by have := p.length_support; omega)
      rw [e] at edge
      refine ⟨L[i.val],kept i (Or.inl (by omega)),(touch i mem).1.symm,
        p.getVert lo,inside lo le_rfl nonempty,?_⟩
      change G.Adj p.support[i.val] _
      rw [get_at p i.isLt]
      exact edge
    · obtain tail | ⟨i,mem,e⟩ := upper
      · omega
      have edge := p.adj_getVert_succ (i:=hi-1) (by have := p.length_support; omega)
      rw [show hi-1+1=hi by omega] at edge
      refine ⟨L[i.val],kept i (Or.inr e.ge),(touch i mem).1.symm,
        p.getVert (hi-1),inside _ (by omega) (by omega),?_⟩
      change G.Adj p.support[i.val] _
      rw [get_at p i.isLt,e]
      exact edge.symm
  obtain ⟨c,hc,cx,neighbor⟩ := witness
  have all := protected_swap_neighbors_with_route p hp _ A J B split (kept t safe) q hq dis length left right uniform hc neighbor
  intro i h
  exact ⟨c,cx,(all _ (inside i (mem_Ico.mp h).1 (mem_Ico.mp h).2)).symm⟩
theorem interval_exchange_witnesses (p : G.Walk a b) (hp : p.IsPath) (t : Fin p.support.length)
    (M : Finset (Fin p.support.length)) (q : G.Walk x y) (hq : q.IsPath)
    (dis : List.Disjoint q.support p.support)
    (touch : ∀ i ∈ M, G.Adj p.support[i.val] x ∧ G.Adj p.support[i.val] y)
    (uniform : ∀ {i j}, ∀ r : G.Walk i j, r.IsPath → p.support[t.val] ∈ r.support → r.length=p.length →
      ∀ c ∈ r.support, ∀ v ∉ r.support, ∀ w ∉ r.support, G.Adj c v → G.Adj c w)
    {lo hi : ℕ} (nonempty : lo < hi) (bound : hi ≤ p.support.length) (size : hi-lo=q.support.length)
    (safe : t.val < lo ∨ hi ≤ t.val) (lower : lo=0 ∨ ∃ i∈M, i.val+1=lo)
    (upper : hi=p.support.length ∨ ∃ i∈M, i.val=hi) (one : 0 < lo ∨ hi < p.support.length) :
    ∀ i ∈ Ico lo hi, ∃ w, G.Adj x w ∧ G.Adj (p.getVert i) w := by
  apply interval_exchange_witnesses_with_route p hp t M q hq dis touch _ nonempty bound size safe lower upper one
  exact fun r hr hz _ => uniform r hr hz
end Graph189ExteriorGap
end
-- Source module Graph189FourTerminalGap
section
open SimpleGraph Finset
namespace Graph189FourTerminalGap
open Graph189ExteriorGap
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a b : V}
theorem impossible_of_exact_length (p : G.Walk a b) (hp : p.IsPath) {x : V} (outside : x ∉ p.support)
    {i j lo hi m : ℕ} (left : 0 < i) (spaced : i+2 ≤ j) (right : j+1 < p.support.length)
    (marks : contactPositions p x = {i,j})
    (bound : hi ≤ p.support.length) (size : lo+m=hi)
    (unmarked : ∀ h ∈ Ico lo hi, h ≠ i ∧ h ≠ j)
    (via : ∀ h ∈ Ico lo hi, ∃ w, G.Adj x w ∧ G.Adj (p.getVert h) w)
    (quota : (univ.filter (fun y => G.dist x y=2)).card ≤ m+1) : False := by
  classical
  let J := Ico lo hi
  let W : Finset ℕ := {i-1,i+1,j-1,j+1}
  have skipI : ¬(lo ≤ i ∧ i < hi) := fun h => (unmarked i (mem_Ico.mpr h)).1 rfl
  have skipJ : ¬(lo ≤ j ∧ j < hi) := fun h => (unmarked j (mem_Ico.mpr h)).2 rfl
  have pair : ∃ u ∈ W, ∃ v ∈ W, u≠v ∧ u∉J ∧ v∉J := by
    by_cases before : hi ≤ i
    · refine ⟨j-1,by simp [W],j+1,by simp [W],by omega,?_,?_⟩ <;> simp [J] <;> omega
    by_cases after : j < lo
    · refine ⟨i-1,by simp [W],i+1,by simp [W],by omega,?_,?_⟩ <;> simp [J] <;> omega
    refine ⟨i-1,by simp [W],j+1,by simp [W],by omega,?_,?_⟩ <;> simp [J] <;> omega
  obtain ⟨u,hu,v,hv,ne,uout,vout⟩ := pair
  have mark {h : ℕ} (m : h=i ∨ h=j) : G.Adj x (p.getVert h) := by
    have hm : h ∈ contactPositions p x := by simpa [marks] using m
    exact ((mem_contactPositions p x h).mp hm).2.symm
  have charge (h : ℕ) (hh : h < p.support.length) (missing : h≠i ∧ h≠j)
      (link : ∃ w, G.Adj x w ∧ G.Adj (p.getVert h) w) : G.dist x (p.getVert h)=2 := by
    obtain ⟨w,hx,hw⟩ := link
    have different : x ≠ p.getVert h := fun eq => outside (eq ▸ p.getVert_mem_support h)
    apply two_step_metric different _ hx hw
    intro adj
    have hm := (mem_contactPositions p x h).mpr ⟨hh,adj.symm⟩
    rw [marks] at hm
    simp only [mem_insert,mem_singleton,missing.1,missing.2,or_self] at hm
  have shifts (h : ℕ) (hh : h∈W) : h < p.support.length ∧ G.dist x (p.getVert h)=2 := by
    have len := p.length_support
    have before (t : ℕ) (pos : 0 < t) (range : t < p.support.length) (hit : t=i ∨ t=j)
        (miss : t-1≠i ∧ t-1≠j) : G.dist x (p.getVert (t-1))=2 := by
      have step := p.adj_getVert_succ (i:=t-1) (by omega)
      rw [show t-1+1=t by omega] at step
      exact charge _ (by omega) miss ⟨_,mark hit,step⟩
    have after (t : ℕ) (range : t+1 < p.support.length) (hit : t=i ∨ t=j)
        (miss : t+1≠i ∧ t+1≠j) : G.dist x (p.getVert (t+1))=2 :=
      charge _ range miss ⟨_,mark hit,(p.adj_getVert_succ (i:=t) (by omega)).symm⟩
    simp only [W,mem_insert,mem_singleton] at hh
    rcases hh with rfl|rfl|rfl|rfl
    · exact ⟨by omega,before i left (by omega) (Or.inl rfl) (by omega)⟩
    · exact ⟨by omega,after i (by omega) (Or.inl rfl) (by omega)⟩
    · exact ⟨by omega,before j (by omega) (by omega) (Or.inr rfl) (by omega)⟩
    · exact ⟨right,after j right (Or.inr rfl) (by omega)⟩
  let T := insert u (insert v J)
  have good (h : ℕ) (hh : h ∈ T) : h < p.support.length ∧ G.dist x (p.getVert h)=2 := by
    rcases mem_insert.mp hh with rfl | hrest
    · exact shifts _ hu
    rcases mem_insert.mp hrest with rfl | member
    · exact shifts _ hv
    have r := (mem_Ico.mp member).2.trans_le bound
    exact ⟨r,charge _ r (unmarked _ member) (via _ member)⟩
  have count : T.card=m+2 := by
    have jcard : J.card=hi-lo := Nat.card_Ico _ _
    rw [show T=insert u (insert v J) from rfl,card_insert_of_notMem (by simpa [ne] using uout),
      card_insert_of_notMem vout,jcard]
    omega
  have inj : Set.InjOn p.getVert (T : Set ℕ) := by
    intro h hh e he eq
    have := (good _ hh).1
    have := (good _ he).1
    have := p.length_support
    exact hp.getVert_injOn (by change h ≤ p.length; omega) (by change e ≤ p.length; omega) eq
  have sub : T.image p.getVert ⊆ univ.filter (fun y => G.dist x y=2) := by
    intro w hw
    obtain ⟨e,he,rfl⟩ := mem_image.mp hw
    exact mem_filter.mpr ⟨mem_univ _,(good _ he).2⟩
  have large := (card_le_card sub).trans quota
  rw [card_image_of_injOn inj,count] at large
  omega
theorem impossible_of_length (p : G.Walk a b) (hp : p.IsPath) {x : V} (outside : x ∉ p.support)
    {i j lo hi m : ℕ} (left : 0 < i) (spaced : i+2 ≤ j) (right : j+1 < p.support.length)
    (marks : contactPositions p x = {i,j})
    (bound : hi ≤ p.support.length) (size : lo+m=hi)
    (unmarked : ∀ h ∈ Ico lo hi, h ≠ i ∧ h ≠ j)
    (via : ∀ h ∈ Ico lo hi, ∃ w, G.Adj x w ∧ G.Adj (p.getVert h) w)
    (cap : G.distEven x ≤ m+2) : False := by
  classical
  apply impossible_of_exact_length p hp outside left spaced right marks bound size unmarked via
  let T := univ.filter (fun y => G.dist x y=2)
  have missing : x ∉ T := by simp [T]
  have sub : insert x T ⊆ univ.filter (fun y => Even (G.dist x y)) := by
    intro w hw
    rcases mem_insert.mp hw with rfl|h
    · simp
    · exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp h).2]; decide⟩
  have count := card_le_card sub
  rw [card_insert_of_notMem missing] at count
  change T.card+1 ≤ G.distEven x at count
  change T.card ≤ m+1
  omega
end Graph189FourTerminalGap
end
-- Source module Graph189ThreeRegularMinimum
section
open SimpleGraph Finset Graph189ExteriorGap
namespace Graph189ThreeRegularMinimum
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem longest_path (z : V) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsPath ∧
      ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length := by
  classical
  let Good (n : ℕ) := ∃ x y : V, ∃ p : G.Walk x y, p.IsPath ∧ p.length = n
  have base : Good 0 := ⟨z,z,.nil,by simp,rfl⟩
  obtain ⟨x,y,p,hp,hlen⟩ := Nat.findGreatest_spec (Nat.zero_le (Fintype.card V)) base
  refine ⟨x,y,p,hp,?_⟩
  intro u v r hr
  rw [hlen]
  have card := hr.support_nodup.length_le_card
  have size := r.length_support
  exact Nat.le_findGreatest (by omega) (show Good r.length from ⟨u,v,r,hr,rfl⟩)
end Graph189ThreeRegularMinimum
end
-- Source module Graph189CutCore
section
section
namespace Graph189CutCore
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
noncomputable def evenCard (G : SimpleGraph V) (v : V) : ℕ :=
  (Finset.univ.filter fun y => Even (G.dist v y)).card
noncomputable def sortedDegrees (G : SimpleGraph V) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v : V => G.degree v).sort (· ≤ ·)
noncomputable def secondDegree (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (sortedDegrees G).getD 1 0
structure Side (G : SimpleGraph V) (c : V) (S : Finset V) : Prop where
  nonempty : S.Nonempty
  outside : c ∉ S
  exit_eq : ∀ {u v}, u ∈ S → G.Adj u v → v ∉ S → v = c
omit [Fintype V] [DecidableEq V] in
theorem Side.contact {c : V} {S : Finset V} (h : Side G c S) (hc : G.Connected) :
    ∃ x ∈ S, G.Adj x c := by
  obtain ⟨w,hw⟩ := h.nonempty
  obtain ⟨P⟩ := hc w c
  obtain ⟨d, _, hin, hout⟩ := P.exists_boundary_dart (S : Set V) hw h.outside
  exact ⟨d.fst,hin,h.exit_eq hin d.adj hout ▸ d.adj⟩
omit [Fintype V] in
theorem Side.dist_add {c x y : V} {S : Finset V} (h : Side G c S)
    (hc : G.Connected) (hx : x ∈ S) (hy : y ∉ S) :
    G.dist x y = G.dist x c + G.dist c y := by
  obtain ⟨P,hP⟩ := hc.exists_walk_length_eq_dist x y
  obtain ⟨d, hd, hin, hout⟩ := P.exists_boundary_dart (S : Set V) hx hy
  have hm : c ∈ P.support := h.exit_eq hin d.adj hout ▸ P.dart_snd_mem_support_of_mem_darts hd
  have hsum := congrArg Walk.length (P.take_spec hm)
  rw [Walk.length_append, hP] at hsum
  exact le_antisymm hc.dist_triangle (by
    have := G.dist_le (P.takeUntil c hm)
    have := G.dist_le (P.dropUntil c hm)
    omega)
theorem Side.parity_bound {c : V} {S : Finset V} (h : Side G c S)
    (hc : G.Connected) {k : ℕ} (hσ : ∀ v, evenCard G v ≤ 1 + k) :
    Sᶜ.card + (S.filter (fun y => Even (G.dist c y))).card + 1 ≤ 2*k+2 := by
  classical
  obtain ⟨x,hx,hxc⟩ := h.contact hc
  let E (v : V) := univ.filter (fun y => Even (G.dist v y))
  let A := S.filter (fun y => Even (G.dist c y))
  have hxA : x ∉ A := by simp [A,dist_eq_one_iff_adj.mpr hxc.symm]
  have hdis : Disjoint (insert x A) Sᶜ := by
    apply Finset.disjoint_left.mpr
    intro y hy hys
    have h' : y ∈ S := by
      rcases mem_insert.mp hy with rfl | hh
      · exact hx
      · exact (mem_filter.mp hh).1
    exact (mem_compl.mp hys) h'
  have hin : insert x A ∪ Sᶜ ⊆ E c ∪ E x := by
    intro y hy
    rcases mem_union.mp hy with hm | hm
    · rcases mem_insert.mp hm with rfl | ha
      · exact mem_union_right _ (by simp [E])
      · exact mem_union_left _ (by simpa [E] using (mem_filter.mp ha).2)
    · have hd := h.dist_add hc hx (mem_compl.mp hm)
      rw [dist_eq_one_iff_adj.mpr hxc] at hd
      simp only [E, mem_union, mem_filter, mem_univ, true_and, Nat.even_iff]
      omega
  have hu := (card_le_card hin).trans (card_union_le (E c) (E x))
  rw [card_union_of_disjoint hdis, card_insert_of_notMem hxA] at hu
  have h1 : (E c).card ≤ 1+k := hσ c
  have h2 : (E x).card ≤ 1+k := hσ x
  change Sᶜ.card + A.card + 1 ≤ 2*k+2
  omega
theorem Side.card_bounds [DecidableRel G.Adj] {c : V} {S : Finset V} (h : Side G c S)
    (hc : G.Connected) {k : ℕ} (hσ : ∀ v, evenCard G v ≤ 1+k)
    (horder : 2*k+3 ≤ Fintype.card V)
    (hpair : ∀ x y : V, x ≠ y → k ≤ G.degree x ∨ k ≤ G.degree y) :
    2 ≤ S.card ∧ k ≤ S.card ∧ Sᶜ.card ≤ 2*k+1 := by
  classical
  have hb := h.parity_bound hc hσ
  have hcs := card_add_card_compl S
  have h2 : 1 < S.card := by omega
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp h2
  have deg (v : V) (hv : v ∈ S) : G.degree v ≤ S.card := by
    have hin : G.neighborFinset v ⊆ insert c (S.erase v) := by
      intro w hw
      have he : G.Adj v w := by simpa using hw
      by_cases h' : w ∈ S
      · exact mem_insert_of_mem (mem_erase.mpr ⟨he.ne.symm,h'⟩)
      · exact mem_insert.mpr (Or.inl (h.exit_eq hv he h'))
    have hh := card_le_card hin
    rw [card_neighborFinset_eq_degree, card_insert_of_notMem (by
      exact fun hm => h.outside (mem_of_mem_erase hm)), card_erase_of_mem hv] at hh
    omega
  exact ⟨by omega, (hpair x y hne).elim (·.trans (deg x hx)) (·.trans (deg y hy)), by omega⟩
omit [Fintype V] [DecidableEq V] in
theorem Side.exists_distance_two {c : V} {S : Finset V} (h : Side G c S)
    (hc : G.Connected) {v : V} (hv : v ∈ S) (hn : ¬ G.Adj c v) :
    ∃ u ∈ S, G.dist c u = 2 := by
  classical
  obtain ⟨P⟩ := hc v c
  let far : Set V := {u | u ∈ S ∧ ¬ G.Adj c u}
  have hnot : c ∉ far := fun hm => h.outside hm.1
  obtain ⟨d,_,hin,hout⟩ := P.exists_boundary_dart far ⟨hv, hn⟩ hnot
  have hnear : G.Adj c d.snd := by
    by_contra hh
    have h' : d.snd ∉ S := fun hs => hout ⟨hs,hh⟩
    have heq := h.exit_eq hin.1 d.adj h'
    exact hin.2 (heq ▸ d.adj.symm)
  let Q : G.Walk c d.fst := .cons hnear (.cons d.adj.symm .nil)
  have hle : G.dist c d.fst ≤ 2 := G.dist_le Q
  have hlt := hc.one_lt_dist_of_ne_of_not_adj
    (show c ≠ d.fst from fun he => h.outside (he ▸ hin.1)) hin.2
  exact ⟨d.fst, hin.1, by omega⟩
theorem Side.full_contact_of_two_other_sides {c : V} {S T U : Finset V}
    (hS : Side G c S) (hT : Side G c T) (hU : Side G c U)
    (hST : Disjoint S T) (hSU : Disjoint S U) (hTU : Disjoint T U)
    (hc : G.Connected) {k : ℕ} (hσ : ∀ v, evenCard G v ≤ 1+k)
    (ht : k ≤ T.card) (hu : k ≤ U.card) :
    ∀ x ∈ S, G.Adj c x := by
  classical
  have hdis : c ∉ T ∪ U := fun hm => (mem_union.mp hm).elim hT.outside hU.outside
  have hin : insert c (T ∪ U) ⊆ Sᶜ := by
    intro v hv
    apply mem_compl.mpr
    rcases mem_insert.mp hv with rfl | hv
    · exact hS.outside
    · rcases mem_union.mp hv with ht | hu
      · exact fun hs => Finset.disjoint_left.mp hST hs ht
      · exact fun hs => Finset.disjoint_left.mp hSU hs hu
  have hcs := card_le_card hin
  rw [card_insert_of_notMem hdis,card_union_of_disjoint hTU] at hcs
  have hb := hS.parity_bound hc hσ
  intro x hx
  by_contra hn
  obtain ⟨y,hy,hy2⟩ := hS.exists_distance_two hc hx hn
  have hp : 0 < (S.filter (fun y => Even (G.dist c y))).card :=
    card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,by simp [hy2]⟩⟩
  omega
theorem no_three_sides [DecidableRel G.Adj] {c : V} {S T U : Finset V}
    (hS : Side G c S) (hT : Side G c T) (hU : Side G c U)
    (hST : Disjoint S T) (hSU : Disjoint S U) (hTU : Disjoint T U)
    (hc : G.Connected) {k : ℕ} (hσ : ∀ v, evenCard G v ≤ 1+k)
    (horder : 2*k+3 ≤ Fintype.card V)
    (hpair : ∀ x y : V, x ≠ y → k ≤ G.degree x ∨ k ≤ G.degree y) : False := by
  classical
  obtain ⟨hs,hs',_⟩ := hS.card_bounds hc hσ horder hpair
  obtain ⟨ht,ht',_⟩ := hT.card_bounds hc hσ horder hpair
  obtain ⟨hu,hu',_⟩ := hU.card_bounds hc hσ horder hpair
  obtain ⟨x,hx,hxc⟩ := hS.contact hc
  have hadjT := hT.full_contact_of_two_other_sides hS hU hST.symm hTU hSU hc hσ hs' hu'
  have hadjU := hU.full_contact_of_two_other_sides hS hT hSU.symm hTU.symm hST hc hσ hs' ht'
  have hxa : x ∉ T ∪ U := fun hm => (mem_union.mp hm).elim
    (Finset.disjoint_left.mp hST hx) (Finset.disjoint_left.mp hSU hx)
  have hsub : insert x (T ∪ U) ⊆ univ.filter (fun y => Even (G.dist x y)) := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · simp
    · rcases mem_union.mp hy with h | h
      · have hd := hS.dist_add hc hx (fun hs => Finset.disjoint_left.mp hST hs h)
        simp [hd,dist_eq_one_iff_adj.mpr hxc,dist_eq_one_iff_adj.mpr (hadjT y h)]
      · have hd := hS.dist_add hc hx (fun hs => Finset.disjoint_left.mp hSU hs h)
        simp [hd,dist_eq_one_iff_adj.mpr hxc,dist_eq_one_iff_adj.mpr (hadjU y h)]
  have hb : (insert x (T ∪ U)).card ≤ 1+k := (card_le_card hsub).trans (hσ x)
  rw [card_insert_of_notMem hxa,card_union_of_disjoint hTU] at hb
  omega
noncomputable def componentVertices (c : V)
    (C : (G.induce {v | v ≠ c}).ConnectedComponent) : Finset V := by
  classical
  exact univ.filter (fun x => ∃ h : x ≠ c, (G.induce {v | v ≠ c}).connectedComponentMk ⟨x,h⟩ = C)
private theorem mem_componentVertices {c x : V}
    {C : (G.induce {v | v ≠ c}).ConnectedComponent} :
    x ∈ componentVertices c C ↔
      ∃ h : x ≠ c, (G.induce {v | v ≠ c}).connectedComponentMk ⟨x,h⟩ = C := by
  classical
  simp [componentVertices]
private theorem componentVertices_side (c : V) (C : (G.induce {v | v ≠ c}).ConnectedComponent) :
    Side G c (componentVertices c C) := by
  classical
  constructor
  · obtain ⟨x,hx⟩ := (Quot.mk_surjective C)
    exact ⟨x.val, mem_componentVertices.mpr ⟨x.property,hx⟩⟩
  · intro h
    obtain ⟨hn,_⟩ := mem_componentVertices.mp h
    exact hn rfl
  · intro u v hu hadj hv
    by_contra hne
    obtain ⟨huc,hC⟩ := mem_componentVertices.mp hu
    have h' : (G.induce {v | v ≠ c}).Adj ⟨u,huc⟩ ⟨v,hne⟩ := hadj
    exact hv (mem_componentVertices.mpr
      ⟨hne,(ConnectedComponent.connectedComponentMk_eq_of_adj h').symm.trans hC⟩)
private theorem componentVertices_disjoint {c : V}
    {A B : (G.induce {v | v ≠ c}).ConnectedComponent} (hne : A ≠ B) :
    Disjoint (componentVertices c A) (componentVertices c B) := by
  refine Finset.disjoint_left.mpr ?_
  intro v hA hB
  obtain ⟨_,ha⟩ := mem_componentVertices.mp hA
  obtain ⟨_,hb⟩ := mem_componentVertices.mp hB
  exact hne (ha.symm.trans hb)
theorem components_after_deleting_le_two [DecidableRel G.Adj]
    (hc : G.Connected) {k : ℕ} (hσ : ∀ v, evenCard G v ≤ 1+k)
    (horder : 2*k+3 ≤ Fintype.card V)
    (hpair : ∀ x y : V, x ≠ y → k ≤ G.degree x ∨ k ≤ G.degree y) (c : V) :
    Nat.card (G.induce {v | v ≠ c}).ConnectedComponent ≤ 2 := by
  classical
  let _ := Fintype.ofFinite (G.induce {v | v ≠ c}).ConnectedComponent
  rw [Nat.card_eq_fintype_card]
  by_contra! h
  obtain ⟨A,B,C,hAB,hAC,hBC⟩ := Fintype.two_lt_card_iff.mp h
  exact no_three_sides (componentVertices_side c A) (componentVertices_side c B)
    (componentVertices_side c C) (componentVertices_disjoint hAB)
    (componentVertices_disjoint hAC) (componentVertices_disjoint hBC) hc hσ horder hpair
omit [DecidableEq V] in
private lemma degree_pair [DecidableRel G.Adj] [Nontrivial V] (x y : V) (hne : x ≠ y) :
    secondDegree G ≤ G.degree x ∨ secondDegree G ≤ G.degree y := by
  classical
  let ds := sortedDegrees G
  have hlen : 2 ≤ ds.length := by
    simpa [ds, sortedDegrees] using Nat.succ_le_of_lt (Fintype.one_lt_card (α := V))
  obtain ⟨a,b,l,heq⟩ : ∃ a b l, ds = a :: b :: l := by
    cases h : ds with
    | nil => simp [h] at hlen
    | cons a tail =>
      cases hh : tail with
      | nil => simp [h, hh] at hlen
      | cons b l => exact ⟨a,b,l,rfl⟩
  have hs : ds.Pairwise (· ≤ ·) := by simp [ds, sortedDegrees]
  rw [heq] at hs
  have hlow : ∀ t ∈ l, b ≤ t := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1
  have hnil : l.filter (fun t => decide (t < b)) = [] := by
    simpa [List.filter_eq_nil_iff] using hlow
  have hct : (ds.filter (fun t => decide (t < b))).length ≤ 1 := by
    rw [heq]
    by_cases h : a < b <;> simp [h,hnil]
  have hcoeds : (↑ds : Multiset ℕ) = Finset.univ.val.map (fun v : V => G.degree v) := by
    simp [ds, sortedDegrees]
  let low := Finset.univ.filter (fun v : V => G.degree v < b)
  have hl : low.card ≤ 1 := by
    change (Multiset.filter (fun t => G.degree t < b) Finset.univ.val).card ≤ 1
    have hct' : (Multiset.filter (fun t => t < b) (↑ds : Multiset ℕ)).card ≤ 1 := hct
    rw [hcoeds, Multiset.filter_map, Multiset.card_map] at hct'
    exact hct'
  have hb : secondDegree G = b := by
    change ds.getD 1 0 = b
    simp [heq]
  rw [hb]
  by_contra! h
  exact hne (Finset.card_le_one.mp hl x (by simpa [low] using h.1) y (by simpa [low] using h.2))
theorem components_after_cut_eq_two [DecidableRel G.Adj] [Nontrivial V]
    (hc : G.Connected) (hσ : ∀ v, evenCard G v ≤ 1 + (secondDegree G))
    (horder : 2 * (secondDegree G) + 3 ≤ Fintype.card V) {c : V}
    (hcut : ¬ (G.induce {v | v ≠ c}).Connected) :
    Nat.card (G.induce {v | v ≠ c}).ConnectedComponent = 2 := by
  classical
  have hub := components_after_deleting_le_two hc hσ horder (degree_pair (G := G)) c
  apply le_antisymm hub
  by_contra! h
  let _ := Fintype.ofFinite (G.induce {v | v ≠ c}).ConnectedComponent
  rw [Nat.card_eq_fintype_card] at h
  have _ : Subsingleton (G.induce {v | v ≠ c}).ConnectedComponent :=
    Fintype.card_le_one_iff_subsingleton.mp (by omega)
  obtain ⟨w,hw⟩ := exists_ne c
  exact hcut { preconnected := fun u v => ConnectedComponent.exact (Subsingleton.elim _ _)
               nonempty := ⟨⟨w,hw⟩⟩ }
end Graph189CutCore
end
end
-- Source module Graph189CutInterface
section
section
namespace Graph189CutInterface
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
theorem components_after_cut_eq_two (hc : G.Connected)
    (hσ : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    (horder : 2 * G.secondSmallestDegree + 3 ≤ Fintype.card V) {c : V}
    (hcut : ¬ (G.induce {v | v ≠ c}).Connected) :
    Nat.card (G.induce {v | v ≠ c}).ConnectedComponent = 2 :=
  Graph189CutCore.components_after_cut_eq_two hc hσ horder hcut
end Graph189CutInterface
end
end
-- Source module Graph189CutExtract
section
section
namespace Graph189CutExtract
open SimpleGraph Graph189CutCore
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
theorem componentVertices_connected (c : V)
    (C : (G.induce {v | v ≠ c}).ConnectedComponent) :
    (G.induce (componentVertices c C : Set V)).Connected := by
  classical
  let φ : C.toSimpleGraph →g G.induce (componentVertices c C : Set V) :=
    { toFun := fun z => ⟨z.val.val, mem_componentVertices.mpr ⟨z.val.property,z.property⟩⟩
      map_rel' := fun h => h }
  have hsurj : Function.Surjective φ := by
    intro z
    obtain ⟨hn,hC⟩ := mem_componentVertices.mp z.property
    exact ⟨⟨⟨z.val,hn⟩,hC⟩, Subtype.ext rfl⟩
  exact Connected.map φ hsurj C.connected_toSimpleGraph
theorem two_connected_sides (c : V)
    (htwo : Nat.card (G.induce {v | v ≠ c}).ConnectedComponent = 2) :
    ∃ A B : Finset V, Side G c A ∧ Side G c B ∧ Disjoint A B ∧
      (∀ x, x = c ∨ x ∈ A ∨ x ∈ B) ∧
      (G.induce (A : Set V)).Connected ∧ (G.induce (B : Set V)).Connected := by
  classical
  let H := G.induce {v | v ≠ c}
  let _ := Fintype.ofFinite H.ConnectedComponent
  have hcard : Fintype.card H.ConnectedComponent = 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact htwo
  let e : H.ConnectedComponent ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  let C := e.symm 0
  let D := e.symm 1
  have hne : C ≠ D := fun eq => (by decide : (0 : Fin 2) ≠ 1) (e.symm.injective eq)
  refine ⟨componentVertices c C, componentVertices c D,
    componentVertices_side c C, componentVertices_side c D, componentVertices_disjoint hne,
    ?_, componentVertices_connected c C, componentVertices_connected c D⟩
  intro x
  by_cases hx : x = c
  · exact Or.inl hx
  · let t := H.connectedComponentMk ⟨x,hx⟩
    have alt : e t = 0 ∨ e t = 1 := by
      have lim := (e t).isLt
      rcases (by omega : (e t).val = 0 ∨ (e t).val = 1) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases alt with h | h
    · exact Or.inr (Or.inl (mem_componentVertices.mpr ⟨hx, (e.eq_symm_apply).mpr h⟩))
    · exact Or.inr (Or.inr (mem_componentVertices.mpr ⟨hx, (e.eq_symm_apply).mpr h⟩))
end Graph189CutExtract
end
end
-- Source module Graph189CutMiddle
section
section
namespace Graph189CutMiddle
open SimpleGraph Finset Graph189CutCore
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
omit [Fintype V] [DecidableEq V] in
private theorem all_contacts_of_empty_even {c : V} {S : Finset V}
    (h : Side G c S) (hc : G.Connected)
    (ha : (S.filter (fun x => Even (G.dist c x))).card = 0) :
    ∀ x ∈ S, G.Adj c x := by
  intro x hx
  by_contra hn
  obtain ⟨y,hy,hd⟩ := h.exists_distance_two hc hx hn
  have hh : (S.filter (fun x => Even (G.dist c x))).Nonempty :=
    ⟨y,mem_filter.mpr ⟨hy,by simp [hd]⟩⟩
  have := card_pos.mpr hh
  omega
end Graph189CutMiddle
end
end
-- Source module Graph189CutExtreme
section
section
namespace Graph189CutExtreme
open SimpleGraph Finset Graph189CutCore
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
theorem alternating_chain (left right : Finset V) (z : V)
    (hcard : left.card = right.card)
    (hdisj : ∀ x ∈ left, x ∉ right)
    (hzl : z ∉ left) (hzr : z ∉ right)
    (hcross : ∀ y ∈ right, ∀ x ∈ left, G.Adj y x)
    (hstart : left.Nonempty → ∃ x ∈ left, G.Adj z x) :
    ∃ L : List V, L.head? = some z ∧ L.Nodup ∧ L.IsChain G.Adj ∧
      ∀ b, b ∈ L ↔ b = z ∨ b ∈ left ∨ b ∈ right := by
  by_cases hn : left.Nonempty
  · obtain ⟨x,hxl,hzx⟩ := hstart hn
    have hright : right.Nonempty := Finset.card_pos.mp (hcard ▸ Finset.card_pos.mpr hn)
    obtain ⟨y,hyr⟩ := hright
    have hyl : y ∉ left := fun hy => hdisj y hy hyr
    have hyx : G.Adj y x := hcross y hyr x hxl
    have hc' : (left.erase x).card = (right.erase y).card := by
      rw [Finset.card_erase_of_mem hxl, Finset.card_erase_of_mem hyr, hcard]
    obtain ⟨L,hhead,hnodup,hchain,hcover⟩ :=
      alternating_chain (left.erase x) (right.erase y) y hc'
        (fun b hb hr => hdisj b (Finset.mem_of_mem_erase hb) (Finset.mem_of_mem_erase hr))
        (fun he => hyl (Finset.mem_of_mem_erase he)) (Finset.notMem_erase _ _)
        (fun b hb a ha => hcross b (Finset.mem_of_mem_erase hb) a (Finset.mem_of_mem_erase ha))
        (fun hempty => let ⟨a,ha⟩ := hempty
                       ⟨a,ha,hcross y hyr a (Finset.mem_of_mem_erase ha)⟩)
    have hxy : x ≠ y := fun e => hyl (e ▸ hxl)
    have hxright := hdisj x hxl
    have hxnot : x ∉ L := by
      rw [hcover]
      simp [hxy, hxright]
    have hzxne : z ≠ x := fun e => hzl (e.symm ▸ hxl)
    have hzyne : z ≠ y := fun e => hzr (e.symm ▸ hyr)
    have hznot : z ∉ L := by rw [hcover]; simp [hzyne, hzl, hzr]
    have hchain' : (x :: L).IsChain G.Adj := hchain.cons (by simpa [hhead] using hyx.symm)
    refine ⟨z :: x :: L, rfl, ?_, hchain'.cons (by simpa using hzx), ?_⟩
    · simp [hzxne, hznot, hxnot, hnodup]
    · intro b
      simp only [List.mem_cons, hcover, Finset.mem_erase]
      by_cases qx : b = x <;> by_cases qy : b = y <;> simp_all
  · have el : left = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have er : right = ∅ := Finset.card_eq_zero.mp (by simpa [el] using hcard.symm)
    subst left
    subst right
    exact ⟨[z],rfl,by simp,by simp,by simp⟩
termination_by left.card
decreasing_by rw [Finset.card_erase_of_mem hxl]; have hpos := Finset.card_pos.mpr hn; omega
omit [DecidableEq V] in
private theorem dist_two_of_two_edges (hc : G.Connected) {a b x : V}
    (hab : G.Adj a b) (hbx : G.Adj b x) (hne : a ≠ x) (hn : ¬ G.Adj a x) :
    G.dist a x = 2 := by
  have hlt := hc.one_lt_dist_of_ne_of_not_adj hne hn
  have hle : G.dist a x ≤ 2 := G.dist_le (.cons hab (.cons hbx .nil))
  omega
omit [DecidableEq V] in
private theorem contact_universal (hc : G.Connected) {A : Finset V}
    (ha : (G.induce (A : Set V)).Connected) {x : V} (hx : x ∈ A)
    (hn : ∀ y ∈ A, G.dist x y ≠ 2) {v : V} (hv : v ∈ A) (hnv : x ≠ v) :
    G.Adj x v := by
  by_contra hvn
  let F : Set (A : Set V) := {w | x ≠ w.val ∧ ¬ G.Adj x w.val}
  obtain ⟨P⟩ := ha (⟨v,hv⟩ : (A : Set V)) ⟨x,hx⟩
  have notx : (⟨x,hx⟩ : (A : Set V)) ∉ F := fun h => h.1 rfl
  obtain ⟨b,_,hi,ho⟩ := P.exists_boundary_dart F ⟨hnv,hvn⟩ notx
  have he : G.Adj b.fst.val b.snd.val := b.adj
  have hnext : G.Adj x b.snd.val := by
    by_contra h
    by_cases hh : x = b.snd.val
    · exact hi.2 (hh ▸ he.symm)
    · exact ho ⟨hh,h⟩
  exact hn b.fst.val b.fst.property (dist_two_of_two_edges hc hnext he.symm hi.1 hi.2)
variable [Fintype V] [DecidableRel G.Adj]
theorem rooted_at_two_k {k : ℕ} (hc : G.Connected)
    (hσ : ∀ v, evenCard G v ≤ 1+k) {c : V} {A B : Finset V}
    (hA : Side G c A) (hB : Side G c B) (hAB : Disjoint A B)
    (hconn : (G.induce (A : Set V)).Connected) (hsize : A.card = 2*k)
    (hb : k ≤ B.card) :
    ∃ L : List V, L.head? = some c ∧ L.Nodup ∧ L.IsChain G.Adj ∧
      ∀ x, x ∈ L ↔ x = c ∨ x ∈ A := by
  classical
  have pb := hB.parity_bound hc hσ
  have hsub : insert c A ⊆ Bᶜ := by
    intro x hx
    apply mem_compl.mpr
    rcases mem_insert.mp hx with rfl | hx
    · exact hB.outside
    · exact Finset.disjoint_left.mp hAB hx
  have hcount := card_le_card hsub
  rw [card_insert_of_notMem hA.outside] at hcount
  have hBcontact : ∀ x ∈ B, G.Adj c x :=
    Graph189CutMiddle.all_contacts_of_empty_even hB hc (by omega)
  have hfull {x : V} (hx : x ∈ A) (hcx : G.Adj c x) {v : V} (hv : v ∈ A)
      (hne : x ≠ v) : G.Adj x v := by
    apply contact_universal hc hconn hx _ hv hne
    intro y hy hdy
    have hxb := Finset.disjoint_left.mp hAB hx
    have hyb := Finset.disjoint_left.mp hAB hy
    have hxy : x ≠ y := by rintro rfl; simp at hdy
    have hs : insert y (insert x B) ⊆ univ.filter (fun z => Even (G.dist x z)) := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · simp [hdy]
      rcases mem_insert.mp hz with rfl | hz
      · simp
      · have hd := hA.dist_add hc hx (fun h => Finset.disjoint_left.mp hAB h hz)
        simp [hd,dist_eq_one_iff_adj.mpr hcx.symm,dist_eq_one_iff_adj.mpr (hBcontact z hz)]
    have cap := (card_le_card hs).trans (hσ x)
    rw [card_insert_of_notMem (by simp [hxy.symm,hyb]),card_insert_of_notMem hxb] at cap
    omega
  let P := A.filter (G.Adj c ·)
  let Q := A \ P
  have hPA : P ⊆ A := filter_subset _ _
  obtain ⟨a,ha,hac⟩ := hA.contact hc
  have hQsub : insert c Q ⊆ univ.filter (fun y => Even (G.dist c y)) := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · simp
    · obtain ⟨hyA,hyP⟩ := mem_sdiff.mp hy
      have hcy : ¬ G.Adj c y := fun he => hyP (mem_filter.mpr ⟨hyA,he⟩)
      have hay : a ≠ y := fun e => hcy (e ▸ hac.symm)
      have hdy := dist_two_of_two_edges hc hac.symm (hfull ha hac.symm hyA hay)
        (fun e => hA.outside (e ▸ hyA)) hcy
      simp [hdy]
  have hq := (card_le_card hQsub).trans (hσ c)
  rw [card_insert_of_notMem (fun h => hA.outside (mem_sdiff.mp h).1)] at hq
  have hsum : Q.card + P.card = A.card := card_sdiff_add_card_eq_card hPA
  change Q.card + 1 ≤ 1+k at hq
  rw [hsize] at hsum
  obtain ⟨T,hTP,hT⟩ := exists_subset_card_eq (s := P) (n := k) (by omega)
  have hTA := hTP.trans hPA
  have hTR := card_sdiff_add_card_eq_card hTA
  rw [hT,hsize] at hTR
  obtain ⟨L,hl,hn,hch,hcov⟩ := alternating_chain (G:=G) T (A \ T) c
    (by omega) (fun x hx hy => (mem_sdiff.mp hy).2 hx)
    (fun h => hA.outside (hTA h)) (fun h => hA.outside (mem_sdiff.mp h).1)
    (fun y hy x hx => (hfull (hTA hx) (mem_filter.mp (hTP hx)).2 (mem_sdiff.mp hy).1
      (fun e => (mem_sdiff.mp hy).2 (e ▸ hx))).symm)
    (fun ⟨x,hx⟩ => ⟨x,hx,(mem_filter.mp (hTP hx)).2⟩)
  refine ⟨L,hl,hn,hch,?_⟩
  intro z
  rw [hcov]
  simp only [mem_sdiff]
  have hz : z ∈ T → z ∈ A := fun h => hTA h
  tauto
end Graph189CutExtreme
end
end
-- Source module Graph189CutBounds
section
section
namespace Graph189CutBounds
open SimpleGraph Finset Graph189CutCore
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
theorem two_le_degree [DecidableRel G.Adj] [Nontrivial V] (hc : G.Connected)
    {k : ℕ} (hσ : ∀ v, evenCard G v ≤ 1+k) (horder : 2*k+3 ≤ Fintype.card V)
    (v : V) : 2 ≤ G.degree v := by
  classical
  obtain ⟨a,hva⟩ := hc.preconnected.exists_adj_of_nontrivial v
  have hp : 0 < (G.neighborFinset v).card := card_pos.mpr ⟨a,by simpa using hva⟩
  by_contra! hn
  rw [← card_neighborFinset_eq_degree] at hn
  obtain ⟨c,hN⟩ := card_eq_one.mp (show (G.neighborFinset v).card = 1 by omega)
  have hadj (u : V) : G.Adj v u ↔ u = c := by
    rw [← mem_neighborFinset, hN, mem_singleton]
  have hvc := (hadj c).mpr rfl
  have S : Side G c ({v} : Finset V) := by
    refine ⟨singleton_nonempty _,by simpa using hvc.ne.symm,?_⟩
    intro x y hx he _
    have hx' : x = v := mem_singleton.mp hx
    exact (hadj _).mp (hx' ▸ he)
  have hh := S.parity_bound hc hσ
  have hs := card_add_card_compl ({v} : Finset V)
  rw [card_singleton] at hs
  omega
theorem side_card_le_two_k {k : ℕ} (hc : G.Connected)
    (hσ : ∀ v, evenCard G v ≤ 1+k) {c : V} {A B : Finset V}
    (hA : Side G c A) (hB : Side G c B) (hAB : Disjoint A B) : A.card ≤ 2*k := by
  have hs : insert c A ⊆ Bᶜ := by
    intro y hy
    apply mem_compl.mpr
    rcases mem_insert.mp hy with rfl | hy
    · exact hB.outside
    · exact Finset.disjoint_left.mp hAB hy
  have hh := card_le_card hs
  rw [card_insert_of_notMem hA.outside] at hh
  have := hB.parity_bound hc hσ
  omega
end Graph189CutBounds
end
end
-- Source module Graph189CutJoin
section
section
open SimpleGraph
namespace Graph189CutJoin
variable {V : Type*} {G : SimpleGraph V}
private theorem walk_of_chain {a : V} {xs : List V} (h : (a :: xs).IsChain G.Adj) :
    ∃ b, ∃ w : G.Walk a b, w.support = a :: xs := by
  induction xs generalizing a with
  | nil => exact ⟨a, .nil, rfl⟩
  | cons x xs ih =>
    obtain ⟨e, ht⟩ := List.isChain_cons_cons.mp h
    obtain ⟨b, w, hw⟩ := ih ht
    exact ⟨b, .cons e w, by simp [hw]⟩
theorem hamiltonian_of_rooted_sides [DecidableEq V] {c : V} {A B : Finset V}
    (hdis : Disjoint A B) (hcover : ∀ x, x=c ∨ x∈A ∨ x∈B)
    (rootA : ∃ L : List V, L.head? = some c ∧ L.Nodup ∧ L.IsChain G.Adj ∧
      ∀ x, x∈L ↔ x=c ∨ x∈A)
    (rootB : ∃ L : List V, L.head? = some c ∧ L.Nodup ∧ L.IsChain G.Adj ∧
      ∀ x, x∈L ↔ x=c ∨ x∈B) :
    ∃ a b, ∃ p : G.Walk a b, p.IsHamiltonian := by
  obtain ⟨left, hlhead, hln, hlc, hlm⟩ := rootA
  obtain ⟨right, hrhead, hrn, hrc, hrm⟩ := rootB
  cases left with
  | nil => simp at hlhead
  | cons l ls =>
    simp only [List.head?_cons, Option.some.injEq] at hlhead
    subst l
    cases right with
    | nil => simp at hrhead
    | cons r rs =>
      simp only [List.head?_cons, Option.some.injEq] at hrhead
      subst r
      obtain ⟨a, p, hp⟩ := walk_of_chain hlc
      obtain ⟨b, q, hq⟩ := walk_of_chain hrc
      refine ⟨a, b, p.reverse.append q, ?_⟩
      intro x
      simp only [Walk.support_append, Walk.support_reverse, hp, hq, List.tail_cons,
        List.count_append, List.count_reverse]
      by_cases hx : x ∈ c :: ls
      · have hr : x ∉ rs := by
          intro hxr
          have hne : x ≠ c := fun he => (List.nodup_cons.mp hrn).1 (he ▸ hxr)
          have ha := (hlm x).mp hx
          have hb := (hrm x).mp (List.mem_cons_of_mem _ hxr)
          exact Finset.disjoint_left.mp hdis (ha.resolve_left hne) (hb.resolve_left hne)
        simp [List.count_eq_one_of_mem hln hx, List.count_eq_zero_of_not_mem hr]
      · have hne : x ≠ c := fun he => hx (he ▸ List.mem_cons_self)
        have hb : x∈B := ((hcover x).resolve_left hne).resolve_left
          (fun ha => hx ((hlm x).mpr (.inr ha)))
        have hxr : x ∈ rs := (List.mem_cons.mp ((hrm x).mpr (.inr hb))).resolve_left hne
        simp [List.count_eq_zero_of_not_mem hx, List.count_eq_one_of_mem
          (List.nodup_cons.mp hrn).2 hxr]
end Graph189CutJoin
end
end
-- Source module Graph189CutH1Assembly
section
section
namespace Graph189CutH1Assembly
open SimpleGraph Finset Graph189CutCore
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
theorem h1_of_small_rooted (hc : G.Connected)
    (hσ : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    (horder : 2 * G.secondSmallestDegree + 3 ≤ Fintype.card V)
    (hcut : ∃ c : V, ¬ (G.induce {v | v ≠ c}).Connected)
    (small : ∀ {c : V} {A : Finset V}, Side G c A →
      A.card ≤ 2 * G.secondSmallestDegree - 1 →
      ∃ L : List V, L.head? = some c ∧ L.Nodup ∧ L.IsChain G.Adj ∧
        ∀ x, x ∈ L ↔ x = c ∨ x ∈ A) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  obtain ⟨c,cc⟩ := hcut
  have htwo := Graph189CutInterface.components_after_cut_eq_two hc hσ horder cc
  obtain ⟨A,B,hA,hB,hAB,hcover,hconnA,hconnB⟩ := Graph189CutExtract.two_connected_sides c htwo
  have roots {S T : Finset V} (hs : Side G c S) (ht : Side G c T) (hd : Disjoint S T)
      (hconn : (G.induce (S : Set V)).Connected) :
      ∃ L : List V, L.head? = some c ∧ L.Nodup ∧ L.IsChain G.Adj ∧
        ∀ x, x ∈ L ↔ x = c ∨ x ∈ S := by
    have hu := Graph189CutBounds.side_card_le_two_k hc hσ hs ht hd
    by_cases heq : S.card = 2 * G.secondSmallestDegree
    · have hlo := (ht.card_bounds hc hσ horder (Graph189CutCore.degree_pair (G := G))).2.1
      exact Graph189CutExtreme.rooted_at_two_k hc hσ hs ht hd hconn heq hlo
    · exact small hs (by omega)
  exact Graph189CutJoin.hamiltonian_of_rooted_sides hAB hcover (roots hA hB hAB hconnA)
    (roots hB hA hAB.symm hconnB)
end Graph189CutH1Assembly
end
end
-- Source module Graph189InducedSide
section
section
namespace Graph189InducedSide
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V]
abbrev sideVerts (c : V) (A : Finset V) : Set V := ↑(insert c A)
abbrev sideGraph (G : SimpleGraph V) (c : V) (A : Finset V) := G.induce (sideVerts c A)
abbrev sideRoot (c : V) (A : Finset V) : sideVerts c A := ⟨c, Finset.mem_insert_self ..⟩
theorem degree_side [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V} {A : Finset V} (hA : Graph189CutCore.Side G c A)
    (u : sideVerts c A) (hu : u ≠ sideRoot c A) :
    (sideGraph G c A).degree u = G.degree u.val := by
  have hx : u.val ≠ c := fun e => hu (Subtype.ext e)
  have ha : u.val ∈ A := (Finset.mem_insert.mp u.property).resolve_left hx
  have hsub : G.neighborSet u.val ⊆ sideVerts c A := by
    intro v hv
    by_cases hva : v ∈ A
    · exact Finset.mem_insert_of_mem hva
    · exact Finset.mem_insert.mpr (.inl (hA.exit_eq ha hv hva))
  convert SimpleGraph.degree_induce_of_neighborSet_subset (G := G) (s := sideVerts c A)
    (v := u) hsub using 1
  congr 1
  exact Subsingleton.elim _ _
theorem card_side [Fintype V] {G : SimpleGraph V} {c : V} {A : Finset V}
    (hA : Graph189CutCore.Side G c A) : Fintype.card (sideVerts c A) = A.card + 1 := by
  change Fintype.card ↥(insert c A) = _
  exact (Fintype.card_coe (insert c A)).trans (Finset.card_insert_of_notMem hA.outside)
theorem lift_rooted_list {G : SimpleGraph V} {c : V} {A : Finset V}
    (rooted : ∃ L : List (sideVerts c A), L.head? = some (sideRoot c A) ∧
      L.Nodup ∧ L.IsChain (sideGraph G c A).Adj ∧ ∀ u, u ∈ L) :
    ∃ L : List V, L.head? = some c ∧ L.Nodup ∧ L.IsChain G.Adj ∧
      ∀ x, x ∈ L ↔ x = c ∨ x ∈ A := by
  obtain ⟨L, hhead, hn, hchain, hall⟩ := rooted
  refine ⟨L.map Subtype.val, ?_, hn.map Subtype.val_injective, ?_, ?_⟩
  · simp [List.head?_map, hhead]
  · exact (List.isChain_map Subtype.val).mpr hchain
  · intro x
    constructor
    · intro hx
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
      exact Finset.mem_insert.mp u.property
    · intro hx
      let u : sideVerts c A := ⟨x, Finset.mem_insert.mpr hx⟩
      exact List.mem_map.mpr ⟨u, hall u, rfl⟩
theorem small_side_of_induced [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V} {A : Finset V} {k : ℕ} (hA : Graph189CutCore.Side G c A)
    (hconn : G.Connected) (hsize : A.card + 1 ≤ 2*k)
    (hpair : ∀ x y : V, x ≠ y → k ≤ G.degree x ∨ k ≤ G.degree y)
    (htwo : ∀ x : V, 2 ≤ G.degree x)
    (produce :
      Fintype.card (sideVerts c A) ≤ 2*k →
      (∃ u, (sideGraph G c A).Adj (sideRoot c A) u) →
      (∀ u v : sideVerts c A, u ≠ sideRoot c A → v ≠ sideRoot c A → u ≠ v →
        k ≤ (sideGraph G c A).degree u ∨ k ≤ (sideGraph G c A).degree v) →
      (∀ u : sideVerts c A, u ≠ sideRoot c A → 2 ≤ (sideGraph G c A).degree u) →
      ∃ L : List (sideVerts c A), L.head? = some (sideRoot c A) ∧ L.Nodup ∧
        L.IsChain (sideGraph G c A).Adj ∧ ∀ u, u ∈ L) :
    ∃ L : List V, L.head? = some c ∧ L.Nodup ∧ L.IsChain G.Adj ∧
      ∀ x, x ∈ L ↔ x = c ∨ x ∈ A := by
  apply lift_rooted_list
  apply produce
  · rw [card_side hA]
    exact hsize
  · obtain ⟨x, hx, hxc⟩ := hA.contact hconn
    exact ⟨⟨x, Finset.mem_insert_of_mem hx⟩, hxc.symm⟩
  · intro u v hur hvr huv
    rw [degree_side hA u hur, degree_side hA v hvr]
    exact hpair u.val v.val (fun h => huv (Subtype.ext h))
  · intro u hur
    simpa [degree_side hA u hur] using htwo u.val
end Graph189InducedSide
end
end
-- Source module Graph189Marked
section
section
namespace Graph189SmallRoot
open SimpleGraph
variable {V : Type*}
def marked (G : SimpleGraph V) (c : V) : SimpleGraph (Option V) where
  Adj
    | none, none => False
    | none, some y => y = c
    | some x, none => x = c
    | some x, some y => G.Adj x y
  symm := by
    constructor
    intro x y h
    cases x <;> cases y
    · exact h
    · exact h
    · exact h
    · exact h.symm
  loopless := by
    constructor
    intro x
    cases x
    · exact id
    · exact G.loopless.irrefl _
end Graph189SmallRoot
end
end
-- Source module Graph189SmallRoot
section
section
namespace Graph189SmallRoot
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem trace_of_clique_extension {G : SimpleGraph V} [DecidableRel G.Adj]
    (high : V → Prop) (k : ℕ) (horder : Fintype.card V ≤ 2 * k + 1)
    (hdegree : ∀ x, high x → k ≤ G.degree x)
    (finish : ∀ K : SimpleGraph V, G ≤ K →
      (∀ x y, high x → high y → x ≠ y → K.Adj x y) →
      ∃ a b, ∃ p : K.Walk a b, p.IsHamiltonian) :
    ∃ a b, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  let T (K : SimpleGraph V) := ∃ a b, ∃ p : K.Walk a b, p.IsHamiltonian
  change T G
  by_contra hn
  obtain ⟨K, hGK, hm⟩ := Finite.exists_le_maximal (p := fun K => ¬ T K) hn
  apply hm.prop
  apply finish K hGK
  intro x y hx hy hne
  have mono (v : V) : G.degree v ≤ K.degree v := by
    apply Finset.card_le_card
    intro u hu
    exact (K.mem_neighborFinset _ _).mpr (hGK ((G.mem_neighborFinset _ _).mp hu))
  have hsum : Fintype.card V ≤ K.degree x + K.degree y + 1 := by
    have := (hdegree x hx).trans (mono x)
    have := (hdegree y hy).trans (mono y)
    omega
  by_contra hxy
  have hnot : ¬ T (K ⊔ edge x y) := fun hp =>
    hm.prop (Graph189.traceable_of_sup_edge hne hxy hsum hp)
  exact hxy (hm.le_of_ge hnot le_sup_left
    (Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩,hne⟩)))
omit [Fintype V] in
private theorem prefix_marker {G : SimpleGraph V} {c : V} {K : SimpleGraph (Option V)}
    (hGK : marked G c ≤ K) (L : List V) (hhead : L.head? = some c)
    (hnodup : L.Nodup) (hchain : L.IsChain (K.comap some).Adj)
    (hcover : ∀ v : V, v ∈ L) : ∃ a b, ∃ p : K.Walk a b, p.IsHamiltonian := by
  let W : List (Option V) := none :: L.map some
  have hWn : W.Nodup := List.nodup_cons.mpr ⟨by simp, hnodup.map (Option.some_injective V)⟩
  have hc : W.IsChain K.Adj := by
    apply List.isChain_cons.mpr
    refine ⟨?_, (List.isChain_map _).mpr hchain⟩
    intro y hy
    have he : some c = y := by simpa [List.head?_map,hhead] using hy
    subst y
    exact hGK (show (marked G c).Adj none (some c) from rfl)
  have hw (v : Option V) : v ∈ W := by
    cases v with
    | none => simp [W]
    | some x => simp [W,hcover x]
  let path := SimpleGraph.Walk.ofSupport W (by simp [W]) hc
  have hs : path.support = W := Walk.support_ofSupport _ hc
  exact ⟨_, _, path, (Walk.IsPath.mk' (hs.symm ▸ hWn)).isHamiltonian_of_mem
    (fun v => hs.symm ▸ hw v)⟩
theorem marked_trace_at_small_root_of_finish
    (finishClique : ∀ {Q : SimpleGraph V} (A : Finset V) {c : V}, c ∉ A →
      (∃ u ∈ A, Q.Adj c u) →
      ((∀ {u v}, u ∈ A → v ∈ A → u ≠ v → Q.Adj u v) ∨
        ∃ z ∈ A, ∀ {u v}, u ∈ A.erase z → v ∈ A.erase z → u ≠ v → Q.Adj u v) →
      (∀ u ∈ A, ∃ x ∈ insert c A, ∃ y ∈ insert c A, x ≠ y ∧ Q.Adj u x ∧ Q.Adj u y) →
      ∃ L : List V, L.head? = some c ∧ L.Nodup ∧ L.IsChain Q.Adj ∧
        ∀ x, x ∈ L ↔ x = c ∨ x ∈ A)
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V) (k : ℕ)
    (hsize : Fintype.card V ≤ 2*k) (hc : ∃ u, G.Adj c u)
    (hpair : ∀ u v, u ≠ c → v ≠ c → u ≠ v → k ≤ G.degree u ∨ k ≤ G.degree v)
    (htwo : ∀ u, u ≠ c → 2 ≤ G.degree u) :
    ∃ a b, ∃ p : (marked G c).Walk a b, p.IsHamiltonian := by
  classical
  let H (u : Option V) := ∃ v : V, u = some v ∧ k ≤ G.degree v
  apply trace_of_clique_extension H k
  · rw [Fintype.card_option]
    omega
  · intro u hu
    obtain ⟨v,rfl,hv⟩ := hu
    apply hv.trans
    rw [← G.card_neighborSet_eq_degree v, ← (marked G c).card_neighborSet_eq_degree _]
    let f (y : G.neighborSet v) : (marked G c).neighborSet (some v) :=
      ⟨some y.val, y.property⟩
    apply Fintype.card_le_of_injective f
    intro s t eq
    exact Subtype.ext (Option.some.inj (congrArg Subtype.val eq))
  · intro K hGK hK
    let Q := K.comap (some : V → Option V)
    have hGQ : G ≤ Q := by
      intro x y h
      exact hGK (show (marked G c).Adj (some x) (some y) from h)
    let A : Finset V := univ.erase c
    have hA (u : V) : u ∈ A ↔ u ≠ c := by simp [A]
    have hi (u : V) : u ∈ insert c A := by by_cases h : u = c <;> simp [A,h]
    have hhigh {u v : V} (hu : k ≤ G.degree u) (hv : k ≤ G.degree v) (hne : u ≠ v) :
        Q.Adj u v :=
      hK (some u) (some v) ⟨u,rfl,hu⟩ ⟨v,rfl,hv⟩ (fun e => hne (Option.some.inj e))
    apply Exists.elim (finishClique (Q := Q) A (c := c) (by simp [A]) _ _ _)
    · intro L hL
      exact prefix_marker hGK L hL.1 hL.2.1 hL.2.2.1 (fun x => (hL.2.2.2 x).mpr
        (by by_cases e : x = c; exact Or.inl e; exact Or.inr ((hA x).mpr e)))
    · obtain ⟨u,hu⟩ := hc
      exact ⟨u,(hA u).mpr hu.ne.symm,hGQ hu⟩
    · by_cases hall : ∀ u ∈ A, k ≤ G.degree u
      · exact Or.inl (fun hx hy hxy => hhigh (hall _ hx) (hall _ hy) hxy)
      · push Not at hall
        obtain ⟨z,hz,hlow⟩ := hall
        have high {u : V} (hu : u ∈ A.erase z) : k ≤ G.degree u := by
          obtain ⟨hne,hin⟩ := mem_erase.mp hu
          exact (hpair u z ((hA u).mp hin) ((hA z).mp hz) hne).resolve_right
            (by omega)
        exact Or.inr ⟨z,hz,(fun hu hv hne => hhigh (high hu) (high hv) hne)⟩
    · intro u hu
      have hd : 1 < (G.neighborFinset u).card := by
        rw [G.card_neighborFinset_eq_degree]
        exact htwo u ((hA u).mp hu)
      obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp hd
      exact ⟨x,hi x,y,hi y,ne,hGQ ((G.mem_neighborFinset u x).mp hx),
        hGQ ((G.mem_neighborFinset u y).mp hy)⟩
end Graph189SmallRoot
end
end
-- Source module Graph189RootedClique
section
section
namespace Graph189
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
omit [DecidableEq V] in
private theorem chain_of_clique_list {s : V → Prop} {L : List V}
    (hn : L.Nodup) (hm : ∀ x ∈ L, s x)
    (hclique : ∀ {u v}, s u → s v → u ≠ v → G.Adj u v) :
    L.IsChain G.Adj :=
  List.Pairwise.isChain (hn.imp_of_mem (fun {_ _} ha hb hne =>
    hclique (hm _ ha) (hm _ hb) hne))
theorem rootedCliqueList (s : Finset V) {r : V} (hr : r ∈ s)
    (hclique : ∀ {u v}, u ∈ s → v ∈ s → u ≠ v → G.Adj u v) :
    ∃ L : List V, L.head? = some r ∧ L.Nodup ∧ L.IsChain G.Adj ∧
      ∀ x, x ∈ L ↔ x ∈ s := by
  let L := r :: (s.erase r).toList
  have hm (x : V) : x ∈ L ↔ x ∈ s := by
    by_cases hx : x = r <;> simp [L, hx, hr]
  have hn : L.Nodup := List.nodup_cons.mpr ⟨by simp, Finset.nodup_toList _⟩
  exact ⟨L, rfl, hn, chain_of_clique_list hn (fun x hx => (hm x).mp hx) hclique, hm⟩
theorem rootedCliqueBetweenList (s : Finset V) {r t : V}
    (hr : r ∈ s) (ht : t ∈ s) (hrt : r ≠ t)
    (hclique : ∀ {u v}, u ∈ s → v ∈ s → u ≠ v → G.Adj u v) :
    ∃ L : List V, L.head? = some r ∧ L.getLast? = some t ∧
      L.Nodup ∧ L.IsChain G.Adj ∧ ∀ x, x ∈ L ↔ x ∈ s := by
  let L := r :: (((s.erase r).erase t).toList ++ [t])
  have hm (x : V) : x ∈ L ↔ x ∈ s := by
    by_cases hxr : x = r
    · simp [L, hxr, hr]
    by_cases hxt : x = t
    · simp [L, hxt, ht]
    · simp [L, hxr, hxt]
  have hn : L.Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨by simp [hrt], List.nodup_append.mpr ⟨Finset.nodup_toList _, by simp, ?_⟩⟩
    intro x hx y hy hxy
    have hyt : y = t := by simpa using hy
    exact (Finset.mem_erase.mp (Finset.mem_toList.mp hx)).1 (hxy.trans hyt)
  have hlast : L.getLast? = some t := by simp [L, List.getLast?_cons, List.getLast?_append]
  exact ⟨L, rfl, hlast, hn, chain_of_clique_list hn (fun x hx => (hm x).mp hx) hclique, hm⟩
theorem rootedCliqueExceptList (s : Finset V) {r z : V}
    (hr : r ∈ s) (hz : z ∈ s)
    (hclique : ∀ {u v}, u ∈ s.erase z → v ∈ s.erase z → u ≠ v → G.Adj u v)
    (hcontact : ∃ u ∈ s.erase z, G.Adj z u ∧ (r = z ∨ r ≠ u)) :
    ∃ L : List V, L.head? = some r ∧ L.Nodup ∧ L.IsChain G.Adj ∧
      ∀ x, x ∈ L ↔ x ∈ s := by
  obtain ⟨u, hu, hzu, hroot⟩ := hcontact
  by_cases hrz : r = z
  · subst r
    obtain ⟨L, hhead, hn, hc, hm⟩ := rootedCliqueList (G := G) (s.erase z) hu hclique
    refine ⟨z :: L, rfl, ?_, ?_, ?_⟩
    · exact List.nodup_cons.mpr ⟨fun hmz => (Finset.mem_erase.mp ((hm z).mp hmz)).1 rfl, hn⟩
    · exact hc.cons (by simpa [hhead] using hzu)
    · intro x
      by_cases hx : x = z <;> simp [hx, hz, hm]
  · have hru : r ≠ u := hroot.resolve_left hrz
    obtain ⟨L, hhead, hlast, hn, hc, hm⟩ :=
      rootedCliqueBetweenList (G := G) (s.erase z) (Finset.mem_erase.mpr ⟨hrz,hr⟩) hu hru hclique
    refine ⟨L ++ [z], ?_, ?_, ?_, ?_⟩
    · have hne : L ≠ [] := by intro he; simp [he] at hhead
      rwa [List.head?_append_of_ne_nil _ hne]
    · apply List.nodup_append.mpr
      refine ⟨hn, by simp, ?_⟩
      intro x hx y hy hxy
      have hyz : y = z := by simpa using hy
      exact (Finset.mem_erase.mp ((hm x).mp hx)).1 (hxy.trans hyz)
    · apply hc.append (List.IsChain.singleton z)
      intro x hx y hy
      have hux : u = x := by simpa [hlast] using hx
      have hzy : z = y := by simpa using hy
      exact hux ▸ hzy ▸ hzu.symm
    · intro x
      by_cases hx : x = z <;> simp [hx, hz, hm]
theorem rootedGateCliqueList (A : Finset V) {c : V} (hc : c ∉ A)
    (hcontact : ∃ u ∈ A, G.Adj c u)
    (hshape : (∀ {u v}, u ∈ A → v ∈ A → u ≠ v → G.Adj u v) ∨
      ∃ z ∈ A, ∀ {u v}, u ∈ A.erase z → v ∈ A.erase z → u ≠ v → G.Adj u v)
    (htwo : ∀ u ∈ A, ∃ x ∈ insert c A, ∃ y ∈ insert c A,
      x ≠ y ∧ G.Adj u x ∧ G.Adj u y) :
    ∃ L : List V, L.head? = some c ∧ L.Nodup ∧ L.IsChain G.Adj ∧
      ∀ x, x ∈ L ↔ x = c ∨ x ∈ A := by
  suffices h : ∃ u, G.Adj c u ∧ ∃ L : List V, L.head? = some u ∧
      L.Nodup ∧ L.IsChain G.Adj ∧ ∀ x, x ∈ L ↔ x ∈ A by
    obtain ⟨u, hcu, L, hhead, hn, hchain, hm⟩ := h
    refine ⟨c :: L, rfl, List.nodup_cons.mpr ⟨fun h => hc ((hm c).mp h), hn⟩, ?_, ?_⟩
    · exact hchain.cons (by simpa [hhead] using hcu)
    · intro x
      simp [hm, eq_comm]
  obtain ⟨u, hu, hcu⟩ := hcontact
  rcases hshape with hclique | ⟨z, hz, hclique⟩
  · exact ⟨u, hcu, rootedCliqueList (G := G) A hu hclique⟩
  obtain ⟨x, hx, y, hy, hxy, hzx, hzy⟩ := htwo z hz
  by_cases hcz : G.Adj c z
  · refine ⟨z, hcz, rootedCliqueExceptList (G := G) A hz hz hclique ?_⟩
    by_cases hxc : x = c
    · have hyc : y ≠ c := fun he => hxy (hxc.trans he.symm)
      exact ⟨y, Finset.mem_erase.mpr ⟨hzy.ne.symm, (Finset.mem_insert.mp hy).resolve_left hyc⟩,
        hzy, Or.inl rfl⟩
    · exact ⟨x, Finset.mem_erase.mpr ⟨hzx.ne.symm, (Finset.mem_insert.mp hx).resolve_left hxc⟩,
        hzx, Or.inl rfl⟩
  · refine ⟨u, hcu, rootedCliqueExceptList (G := G) A hu hz hclique ?_⟩
    have hxc : x ≠ c := fun he => hcz (he ▸ hzx).symm
    have hyc : y ≠ c := fun he => hcz (he ▸ hzy).symm
    by_cases hxu : x = u
    · have huy : u ≠ y := fun he => hxy (hxu.trans he)
      exact ⟨y, Finset.mem_erase.mpr ⟨hzy.ne.symm, (Finset.mem_insert.mp hy).resolve_left hyc⟩,
        hzy, Or.inr huy⟩
    · exact ⟨x, Finset.mem_erase.mpr ⟨hzx.ne.symm, (Finset.mem_insert.mp hx).resolve_left hxc⟩,
        hzx, Or.inr (fun he => hxu he.symm)⟩
end Graph189
end
end
-- Source module Graph189SmallRootClosed
section
section
namespace Graph189SmallRoot
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem marked_trace_at_small_root
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V) (k : ℕ)
    (hsize : Fintype.card V ≤ 2*k) (hc : ∃ u, G.Adj c u)
    (hpair : ∀ u v, u ≠ c → v ≠ c → u ≠ v → k ≤ G.degree u ∨ k ≤ G.degree v)
    (htwo : ∀ u, u ≠ c → 2 ≤ G.degree u) :
    ∃ a b, ∃ p : (marked G c).Walk a b, p.IsHamiltonian := by
  apply marked_trace_at_small_root_of_finish _ G c k hsize hc hpair htwo
  intro Q A root out contact shape two
  exact Graph189.rootedGateCliqueList A out contact shape two
end Graph189SmallRoot
end
end
-- Source module Graph189MarkerEndpoint
section
section
namespace Graph189SmallRoot
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {c : V}
private theorem contact_eq {a : Option V} (h : (marked G c).Adj a none) :
    a = some c := by
  cases a with
  | none => exact False.elim h
  | some a => exact congrArg some h
private theorem endpoint : ∀ (l : List (Option V)), l.Nodup →
    l.IsChain (marked G c).Adj → none ∈ l →
    l.head? = some none ∨ l.getLast? = some none
  | [], _, _, hm => by simp at hm
  | [a], _, _, hm => by
    have h : none = a := by simpa using hm
    exact Or.inl (by simp [← h])
  | a :: b :: l, hn, hc, hm => by
    by_cases ha : a = none
    · exact Or.inl (by simp [ha])
    have mem : none ∈ b :: l := (List.mem_cons.mp hm).resolve_left (Ne.symm ha)
    rcases endpoint (b :: l) (List.nodup_cons.mp hn).2
        (List.isChain_cons_cons.mp hc).2 mem with first | last
    · have hb : b = none := by simpa using first
      subst b
      cases l with
      | nil => exact Or.inr (by simp)
      | cons d t =>
        have links := List.isChain_cons_cons.mp hc
        have ad : a = d := (contact_eq links.1).trans
          (contact_eq (List.isChain_cons_cons.mp links.2).1.symm).symm
        exact False.elim ((List.nodup_cons.mp hn).1 (by simp [ad]))
    · exact Or.inr (by simpa using last)
private theorem all_some : ∀ (l : List (Option V)), none ∉ l →
    ∃ s : List V, l = s.map some
  | [], _ => ⟨[], rfl⟩
  | none :: _, hn => False.elim (hn (by simp))
  | some x :: xs, hn => by
    obtain ⟨ys, hy⟩ := all_some xs (fun h => hn (List.mem_cons_of_mem _ h))
    exact ⟨x :: ys, by simp [hy]⟩
theorem rooted_of_marked_traceable [DecidableEq V]
    (h : ∃ a b, ∃ p : (marked G c).Walk a b, p.IsHamiltonian) :
    ∃ L : List V, L.head? = some c ∧ L.Nodup ∧ L.IsChain G.Adj ∧ ∀ v, v ∈ L := by
  obtain ⟨_, _, p, hp⟩ := h
  have orient : ∃ l : List (Option V), l.head? = some none ∧ l.Nodup ∧
      l.IsChain (marked G c).Adj ∧ ∀ w, w ∈ l := by
    rcases endpoint p.support hp.isPath.support_nodup p.isChain_adj_support
      (hp.mem_support none) with left | right
    · exact ⟨_, left, hp.isPath.support_nodup, p.isChain_adj_support, hp.mem_support⟩
    · refine ⟨p.support.reverse, by simpa using right, by simpa using hp.isPath.support_nodup,
        List.isChain_reverse.mpr (p.isChain_adj_support.imp fun _ _ e => e.symm), ?_⟩
      simpa using hp.mem_support
  obtain ⟨l, first, nodup, chain, full⟩ := orient
  cases l with
  | nil => simp at first
  | cons m r =>
    have hm : m = none := by simpa using first
    subst m
    obtain ⟨s, rfl⟩ := all_some r (List.nodup_cons.mp nodup).1
    have all (v : V) : v ∈ s := by simpa using full (some v)
    have sc : s.IsChain G.Adj :=
      (List.isChain_map some).mp chain.tail
    refine ⟨s, ?_, List.Nodup.of_map some (List.nodup_cons.mp nodup).2, sc, all⟩
    cases s with
    | nil => exact False.elim (by simpa using all c)
    | cons x xs =>
      have hxc : x = c := (List.isChain_cons_cons.mp chain).1
      simp [hxc]
end Graph189SmallRoot
end
end
-- Source module Graph189CutH1
section
section
namespace Graph189CutH1
open SimpleGraph Graph189CutCore Graph189InducedSide Graph189SmallRoot
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
theorem cut_vertex_case (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (hσ : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    (horder : 2 * G.secondSmallestDegree + 3 ≤ Fintype.card V)
    (hcut : ∃ c : V, ¬ (G.induce {v | v ≠ c}).Connected) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  apply Graph189CutH1Assembly.h1_of_small_rooted hc hσ horder hcut
  intro c A hA hsize
  have hp := Finset.card_pos.mpr hA.nonempty
  apply small_side_of_induced (k := G.secondSmallestDegree) hA hc (by omega)
    (Graph189CutCore.degree_pair (G := G)) (Graph189CutBounds.two_le_degree hc hσ horder)
  intro hsz hcontact hpair htwo
  apply rooted_of_marked_traceable
  exact marked_trace_at_small_root (sideGraph G c A) (sideRoot c A)
    G.secondSmallestDegree hsz hcontact hpair htwo
end Graph189CutH1
end
end
-- Source module Graph189FivePortOrder
section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189FivePortOrder
variable {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem mapped {W : Finset V} (p : G.Walk a b) (outside : ∀ z∈W, z∉p.support)
    {u v : W} (q : (G.induce (W : Set V)).Walk u v) (hq : q.IsPath) :
    ∃ r : G.Walk u.val v.val, r.IsPath ∧ List.Disjoint r.support p.support ∧ r.support.length=q.support.length := by
  let inc := (Embedding.induce (G:=G) (W : Set V)).toHom
  have ds : List.Disjoint (q.map inc).support p.support := by
    rw [Walk.support_map,List.disjoint_left]
    intro z hz
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hz
    exact outside t.val t.property
  have len : (q.map inc).support.length=q.support.length := by rw [Walk.support_map,List.length_map]
  exact ⟨q.map inc,hq.map Subtype.val_injective,ds,len⟩
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem order (p : G.Walk a b) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    (W : Finset V) (outside : ∀ z∈W, z∉p.support)
    {i j : Fin p.support.length} {u v : W}
    (ij : i < j) (left : G.Adj p.support[i.val] u.val) (right : G.Adj p.support[j.val] v.val)
    (l s d : ℕ)
    (leftTail : ∃ w, ∃ q : (G.induce (W : Set V)).Walk u w, q.IsPath ∧ l ≤ q.support.length)
    (rightTail : ∃ w, ∃ q : (G.induce (W : Set V)).Walk v w, q.IsPath ∧ s ≤ q.support.length)
    (inner : ∃ q : (G.induce (W : Set V)).Walk u v, q.IsPath ∧ d ≤ q.support.length) :
    l+s+d+2 ≤ p.support.length := by
  obtain ⟨_,q,hq,l⟩ := leftTail
  obtain ⟨r,hr,dis,len⟩ := mapped p outside q hq
  have rc : List.Disjoint r.reverse.support p.support := by simpa [Walk.support_reverse] using dis
  have f := prefix_of_detour p hp longest i r.reverse hr.reverse rc left.symm
  rw [Walk.support_reverse,List.length_reverse,len] at f
  obtain ⟨_,q',hq',l'⟩ := rightTail
  obtain ⟨r',hr',dis',len'⟩ := mapped p outside q' hq'
  have g := suffix_of_detour p hp longest j r' hr' dis' right
  rw [len'] at g
  obtain ⟨q'',hq'',l''⟩ := inner
  obtain ⟨r'',hr'',dis'',len''⟩ := mapped p outside q'' hq''
  have h := interval_of_detour p hp longest i j ij r'' hr'' dis'' left right.symm
  rw [len''] at h
  omega
end Graph189FivePortOrder
end
-- Source module Graph189LayerCover
section
open SimpleGraph Finset
namespace Graph189LayerCover
variable {V : Type*} [Fintype V]
noncomputable def layer (G : SimpleGraph V) (z : V) (n : ℕ) : Finset V := by
  classical
  exact univ.filter (fun v => G.dist z v = n)
@[simp] theorem in_layer {G : SimpleGraph V} {z y : V} {n : ℕ} :
    y ∈ layer G z n ↔ G.dist z y = n := by classical simp [layer]
private theorem minimal_cover (A B : Finset V) (R : V → V → Prop)
    (hc : ∀ b ∈ B, ∃ a ∈ A, R a b) :
    ∃ T ⊆ A, (∀ b ∈ B, ∃ a ∈ T, R a b) ∧
      ∀ a ∈ T, ∃ b ∈ B, R a b ∧ ∀ a' ∈ T, a' ≠ a → ¬ R a' b := by
  classical
  let covers (S : Finset V) := ∀ b ∈ B, ∃ a ∈ S, R a b
  let family := A.powerset.filter covers
  have ha : A ∈ family := mem_filter.mpr ⟨mem_powerset.mpr (fun _ h => h), hc⟩
  obtain ⟨T,hT,hmin⟩ := family.exists_min_image Finset.card ⟨A,ha⟩
  obtain ⟨hsub,hcovers⟩ := mem_filter.mp hT
  have hsub' := mem_powerset.mp hsub
  refine ⟨T,hsub',hcovers,?_⟩
  intro a haT
  have missing : ¬ covers (T.erase a) := by
    intro h
    have hs : T.erase a ∈ family := mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset a T).trans hsub'),h⟩
    exact (not_le_of_gt (card_erase_lt_of_mem haT)) (hmin _ hs)
  change ¬ (∀ b ∈ B, ∃ a' ∈ T.erase a, R a' b) at missing
  push Not at missing
  obtain ⟨b,hb,hprivate⟩ := missing
  obtain ⟨x,hx,hxb⟩ := hcovers b hb
  have hxa : x = a := by
    by_contra h
    exact hprivate x (mem_erase.mpr ⟨h,hx⟩) hxb
  exact ⟨b,hb,hxa ▸ hxb,fun a' ha' hdiff => hprivate a' (mem_erase.mpr ⟨hdiff,ha'⟩)⟩
omit [Fintype V] in
private theorem predecessor {G : SimpleGraph V} {z y : V} {d : ℕ}
    (h : G.dist z y = d+1) : ∃ p, G.dist z p = d ∧ G.Adj p y := by
  have hr : G.dist y z = d+1 := by rwa [dist_comm]
  have hpos : G.Reachable y z := Reachable.of_dist_ne_zero (by omega)
  obtain ⟨walk,hlen⟩ := hpos.exists_walk_length_eq_dist
  cases walk with
  | nil => simp at h
  | cons hy tail =>
    rename_i p
    have hlen' : tail.length = d := by rw [Walk.length_cons,hr] at hlen; omega
    have hle : G.dist z p ≤ d := by rw [dist_comm]; exact hlen' ▸ G.dist_le tail
    have ht := hy.diff_dist_adj (u := z)
    exact ⟨p,by omega,hy.symm⟩
omit [Fintype V] in
private theorem dist_two {G : SimpleGraph V} {x y q : V}
    (hne : x ≠ y) (hna : ¬G.Adj x y) (h1 : G.Adj x q) (h2 : G.Adj q y) :
    G.dist x y = 2 := by
  let w : G.Walk x y := .cons h1 (.cons h2 .nil)
  have hlo := w.reachable.one_lt_dist_of_ne_of_not_adj hne hna
  have hhi : G.dist x y ≤ 2 := G.dist_le w
  omega
omit [Fintype V] in
private theorem second_step {G : SimpleGraph V} (hc : G.Connected) (z y : V)
    (h : 2 ≤ G.dist z y) : ∃ b, G.dist z b = 2 ∧ G.dist z y = 2 + G.dist b y := by
  generalize hd : G.dist z y = d at h ⊢
  induction d using Nat.strong_induction_on generalizing y with
  | h d ih =>
    by_cases e : d=2
    · exact ⟨y,hd.trans e,by simp [e]⟩
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d≠0 by omega)
      obtain ⟨p,hp,hpy⟩ := predecessor hd
      obtain ⟨b,hb,split⟩ := ih m (by omega) p hp (by omega)
      have up := hc.dist_triangle (u:=b) (v:=p) (w:=y)
      rw [dist_eq_one_iff_adj.mpr hpy] at up
      have low := hc.dist_triangle (u:=z) (v:=b) (w:=y)
      exact ⟨b,hb,by omega⟩
theorem order_of_cover (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (z : V) (k : ℕ) (cap : ∀ v, G.distEven v ≤ k+1) (R : Finset V)
    (arms : ∀ a ∈ R, G.Adj z a)
    (covers : ∀ b ∈ layer G z 2, ∃ a ∈ R, G.Adj a b) :
    ∃ t ≤ R.card, t ≤ k+1 ∧ Fintype.card V ≤ 1+G.degree z+k+t*(k+1-t) := by
  classical
  obtain ⟨T,hTR,hTc,hTp⟩ := minimal_cover R (layer G z 2) G.Adj covers
  let port (a : V) : V := if h : a ∈ T then (hTp a h).choose else z
  have hp (a : V) (h : a ∈ T) : G.dist z (port a) = 2 ∧ G.Adj a (port a) ∧
      ∀ a' ∈ T, a' ≠ a → ¬ G.Adj a' (port a) := by
    simpa [port,h] using (hTp a h).choose_spec
  have hA (a : V) (h : a ∈ T) : G.dist z a = 1 := dist_eq_one_iff_adj.mpr (arms a (hTR h))
  let evenSet (a : V) := (univ.filter (fun v => Even (G.dist a v))).erase a
  have quota (a : V) : (evenSet a).card ≤ k := by
    have self : a ∈ univ.filter (fun v => Even (G.dist a v)) := by simp
    have bound := cap a
    change (univ.filter (fun v => Even (G.dist a v))).card ≤ k+1 at bound
    unfold evenSet
    rw [card_erase_of_mem self]
    omega
  have evenMem {a v : V} (n : a ≠ v) (ev : Even (G.dist a v)) : v ∈ evenSet a :=
    mem_erase.mpr ⟨Ne.symm n, mem_filter.mpr ⟨mem_univ _,ev⟩⟩
  let F := univ.filter (fun v => 3 ≤ G.dist z v ∧ ¬ Even (G.dist z v))
  let W (a : V) := F.filter (fun c => c ∈ evenSet a)
  have cov : F ⊆ T.biUnion W := by
    intro c hcF
    obtain ⟨far,odd⟩ := (mem_filter.mp hcF).2
    obtain ⟨b,hb,hsplit⟩ := second_step hc z c (by omega)
    obtain ⟨a,ha,hab⟩ := hTc b (in_layer.mpr hb)
    have upper := hc.dist_triangle (u:=a) (v:=b) (w:=c)
    rw [dist_eq_one_iff_adj.mpr hab] at upper
    have lower := hc.dist_triangle (u:=z) (v:=a) (w:=c)
    have unit := hA a ha
    have distinct : a ≠ c := by rintro rfl; omega
    have even : Even (G.dist a c) := by rw [Nat.even_iff] at odd ⊢; omega
    exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hcF,evenMem distinct even⟩⟩
  have row (a : V) (ha : a ∈ T) : (W a).card + T.card ≤ k+1 := by
    let f (j : V) := if G.Adj a j then port j else j
    have hzj (j : V) (hj : j ∈ T) : G.dist z (f j) ≤ 2 := by
      by_cases h : G.Adj a j <;> simp [f,h,(hp j hj).1,hA j hj]
    have finj : Set.InjOn f ↑(T.erase a) := by
      intro j hj l hl hEq
      obtain ⟨_,hjT⟩ := mem_erase.mp hj
      obtain ⟨_,hlT⟩ := mem_erase.mp hl
      by_cases hjA : G.Adj a j <;> by_cases hlA : G.Adj a l <;> simp [f,hjA,hlA] at hEq
      · by_contra hne
        exact (hp l hlT).2.2 j hjT hne (hEq ▸ (hp j hjT).2.1)
      · have h1 := (hp j hjT).1; have h2 := hA l hlT; rw [hEq] at h1; omega
      · have h1 := (hp l hlT).1; have h2 := hA j hjT; rw [hEq] at h2; omega
      · exact hEq
    let E := (T.erase a).image f
    have heq : E.card = (T.erase a).card := card_image_of_injOn finj
    have hdis : Disjoint (W a) E := by
      apply Finset.disjoint_left.mpr
      intro x hx hw
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
      have h1 := (mem_filter.mp (mem_filter.mp hx).1).2.1
      have h2 := hzj j (mem_erase.mp hj).2
      omega
    have incl : W a ∪ E ⊆ evenSet a := by
      intro x hx
      rcases mem_union.mp hx with hw|he
      · exact (mem_filter.mp hw).2
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp he
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        suffices hd : G.dist a (f j) = 2 by
          apply evenMem _ (by simp [hd])
          intro eq
          rw [← eq, SimpleGraph.dist_self] at hd
          omega
        by_cases haj : G.Adj a j
        · simp only [f,if_pos haj]
          have hza := hA a ha
          have hzj' := (hp j hj).1
          apply dist_two _ ((hp j hj).2.2 a ha hne.symm) haj (hp j hj).2.1
          rintro heq'; rw [heq'] at hza; omega
        · simp only [f,if_neg haj]
          exact dist_two hne.symm haj (dist_eq_one_iff_adj.mp (hA a ha)).symm
            (dist_eq_one_iff_adj.mp (hA j hj))
    have hcount := (card_le_card incl).trans (quota a)
    rw [card_union_of_disjoint hdis,heq] at hcount
    have he := card_erase_add_one ha
    omega
  have hsize : T.card ≤ k+1 := by
    rcases T.eq_empty_or_nonempty with he|⟨a,ha⟩
    · simp [he]
    · have := row a ha; omega
  have farCount : F.card ≤ T.card*(k+1-T.card) := by
    calc F.card ≤ (T.biUnion W).card := card_le_card cov
         _ ≤ ∑ a ∈ T, (W a).card := card_biUnion_le
         _ ≤ ∑ _ ∈ T, (k+1-T.card) := sum_le_sum (fun a ha => by have := row a ha; omega)
         _ = T.card*(k+1-T.card) := by simp
  have all : (univ : Finset V) ⊆ (({z} ∪ G.neighborFinset z) ∪ evenSet z) ∪ F := by
    intro v hv
    by_cases same : v = z
    · subst v; simp
    by_cases adj : G.Adj z v
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ ((G.mem_neighborFinset z v).mpr adj)))
    by_cases e : Even (G.dist z v)
    · exact mem_union_left _ (mem_union_right _ (evenMem (Ne.symm same) e))
    have pos := (hc z v).one_lt_dist_of_ne_of_not_adj (Ne.symm same) adj
    exact mem_union_right _ (mem_filter.mpr ⟨hv,by rw [Nat.even_iff] at e; omega, e⟩)
  have one := card_union_le ({z} : Finset V) (G.neighborFinset z)
  have two := card_union_le ({z} ∪ G.neighborFinset z) (evenSet z)
  have three := card_union_le (({z} ∪ G.neighborFinset z) ∪ evenSet z) F
  have hcard := card_le_card all
  rw [card_univ] at hcard
  simp only [card_singleton,G.card_neighborFinset_eq_degree] at one
  exact ⟨T.card,card_le_card hTR,hsize,by have h := quota z; omega⟩
end Graph189LayerCover
end
-- Source module Graph189LayerCutoff
section
open SimpleGraph Finset
namespace Graph189LayerCutoff
variable {V : Type*} [Fintype V]
private theorem row_mono {a t k : ℕ} (hta : t ≤ a) (ha : 2*a ≤ k+1) :
    t*(k+1-t) ≤ a*(k+1-a) := by
  have ht : t ≤ k+1 := by omega
  have hak : a ≤ k+1 := by omega
  have hsum : a+t ≤ k+1 := by omega
  have h : 0 ≤ (a-t : ℤ) * ((k:ℤ)+1-a-t) :=
    mul_nonneg (by omega) (by omega)
  zify [ht, hak]
  nlinarith
theorem order_of_small_cover (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (z : V) (k : ℕ) (cap : ∀ v, G.distEven v ≤ k+1) (R : Finset V)
    (arms : ∀ a ∈ R, G.Adj z a)
    (covers : ∀ b ∈ Graph189LayerCover.layer G z 2, ∃ a ∈ R, G.Adj a b)
    (hs : 2*R.card ≤ k+1) :
    Fintype.card V ≤ 1+G.degree z+k+R.card*(k+1-R.card) := by
  obtain ⟨t, hta, _, horder⟩ := Graph189LayerCover.order_of_cover G hc z k cap R arms covers
  exact horder.trans (Nat.add_le_add_left (row_mono hta hs) _)
theorem order_of_small_degree (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (z : V) (k : ℕ) (cap : ∀ v, G.distEven v ≤ k+1) (hs : 2*G.degree z ≤ k+1) :
    Fintype.card V ≤ 1+G.degree z+k+G.degree z*(k+1-G.degree z) := by
  classical
  have covers : ∀ b ∈ Graph189LayerCover.layer G z 2, ∃ a ∈ G.neighborFinset z, G.Adj a b := by
    intro b hb
    have two := Graph189LayerCover.in_layer.mp hb
    obtain ⟨walk, hlen⟩ := (hc b z).exists_walk_length_eq_dist
    have hdist : G.dist b z = 2 := by rwa [dist_comm]
    rw [hdist] at hlen
    cases walk with
    | nil => simp at hlen
    | cons e walk =>
      rename_i a
      have hlen' : walk.length = 1 := by rw [Walk.length_cons] at hlen; omega
      have hle : G.dist z a ≤ 1 := by rw [dist_comm]; exact hlen' ▸ G.dist_le walk
      have had := e.diff_dist_adj (u := z)
      exact ⟨a, (G.mem_neighborFinset z a).mpr (dist_eq_one_iff_adj.mp (by omega)), e.symm⟩
  simpa only [G.card_neighborFinset_eq_degree] using
    (order_of_small_cover G hc z k cap (G.neighborFinset z)
      (fun a ha => (G.mem_neighborFinset z a).mp ha) covers (by simpa using hs))
end Graph189LayerCutoff
end
-- Source module Graph189QuadraticOrder
section
open SimpleGraph Finset
namespace Graph189QuadraticOrder
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem rooted (hc : G.Connected) (z : V) (k : ℕ) (cap : ∀ v, G.distEven v ≤ k+1) :
    4*Fintype.card V ≤ 4*(1+G.degree z+k)+(k+1)^2 := by
  classical
  have covers : ∀ b ∈ Graph189LayerCover.layer G z 2, ∃ a ∈ G.neighborFinset z, G.Adj a b := by
    intro b hb
    have two := Graph189LayerCover.in_layer.mp hb
    obtain ⟨walk, hlen⟩ := (hc b z).exists_walk_length_eq_dist
    have hdist : G.dist b z = 2 := by rwa [dist_comm]
    rw [hdist] at hlen
    cases walk with
    | nil => simp at hlen
    | cons e walk =>
      rename_i a
      have hlen' : walk.length = 1 := by rw [Walk.length_cons] at hlen; omega
      have hle : G.dist z a ≤ 1 := by rw [dist_comm]; exact hlen' ▸ G.dist_le walk
      have had := e.diff_dist_adj (u := z)
      exact ⟨a, (G.mem_neighborFinset z a).mpr (dist_eq_one_iff_adj.mp (by omega)), e.symm⟩
  obtain ⟨t,_,ht,hn⟩ := Graph189LayerCover.order_of_cover G hc z k cap (G.neighborFinset z)
    (fun a ha => (G.mem_neighborFinset z a).mp ha) covers
  have hrow : 4*t*(k+1-t) ≤ (k+1)^2 := by
    zify [ht]
    nlinarith [sq_nonneg ((k:ℤ)+1-2*t)]
  nlinarith only [hrow,hn]
theorem second_attained [Nontrivial V] : ∃ z : V, G.degree z = G.secondSmallestDegree := by
  classical
  let ds := G.degreeSequence
  have len : 1 < ds.length := by simpa [ds,degreeSequence] using Fintype.one_lt_card (α := V)
  have mem : G.secondSmallestDegree ∈ ds := by
    change ds.getD 1 0 ∈ ds
    cases h : ds with
    | nil => simp [h] at len
    | cons a t =>
      cases h' : t with
      | nil => simp [h,h'] at len
      | cons b t => simp
  have hm : G.secondSmallestDegree ∈ univ.val.map (fun v : V => G.degree v) := by
    simpa [ds,degreeSequence] using mem
  obtain ⟨z,_,hz⟩ := Multiset.mem_map.mp hm
  exact ⟨z,hz⟩
end Graph189QuadraticOrder
end
-- Source module Graph189DoubleExteriorShift
section
namespace Graph189ExteriorGap
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {x y : V}
theorem double_positions_le_path_shell (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    {a : V} (ha : a ∉ p.support) (wide : ∀ i∈contactPositions p a, ∀ j∈contactPositions p a, i < j → i+3 ≤ j) :
    2 * (contactPositions p a).card ≤
      (p.support.toFinset.filter (fun v => G.dist a v = 2)).card := by
  classical
  let A := contactPositions p a
  have internal (i : ℕ) (hi : i ∈ A) : 0 < i ∧ i+1 < p.support.length := by
    obtain ⟨ri,ci⟩ := (mem_contactPositions p a i).mp hi
    exact omitted_contact_internal p hp longest ha ⟨i,ri⟩ (by simpa [get_at] using ci)
  have spaced (i j : ℕ) (hi : i ∈ A) (hj : j ∈ A) (lt : i < j) : i+2 ≤ j := by
    obtain ⟨ri,ci⟩ := (mem_contactPositions p a i).mp hi
    obtain ⟨rj,cj⟩ := (mem_contactPositions p a j).mp hj
    exact omitted_contact_spacing p hp longest ha ⟨i,ri⟩ ⟨j,rj⟩ lt
      (by simpa [get_at] using ci) (by simpa [get_at] using cj)
  let B := A.image (fun i => i-1)
  let F := A.image (fun i => i+1)
  let W := F ∪ B
  have different (i : ℕ) : a ≠ p.getVert i := fun eq => ha (eq ▸ p.getVert_mem_support i)
  have ls := p.length_support
  have via (i j : ℕ) (hi : i < p.support.length) (hj : j ∈ A) (no : i ∉ A)
      (edge : G.Adj (p.getVert i) (p.getVert j)) : G.dist a (p.getVert i) = 2 := by
    have c := ((mem_contactPositions p a j).mp hj).2
    exact two_step_metric (different _) (fun h => no ((mem_contactPositions p a i).mpr ⟨hi,h.symm⟩)) c.symm edge
  have valid (i : ℕ) (hi : i ∈ W) : i < p.support.length ∧ G.dist a (p.getVert i) = 2 := by
    rcases mem_union.mp hi with h|h
    · obtain ⟨m,hm,rfl⟩ := mem_image.mp h
      have ht := (internal m hm).2
      refine ⟨ht,via _ m ht hm (fun mem => ?_) ((p.adj_getVert_succ (i:=m) (by omega)).symm)⟩
      have := spaced m (m+1) hm mem (by omega)
      omega
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨positive,back⟩ := internal j hj
      have lim : j-1 < p.support.length := by omega
      refine ⟨lim,via _ j lim hj (fun mem => ?_) ?_⟩
      · have := spaced (j-1) j mem hj (by omega)
        omega
      · have edge := p.adj_getVert_succ (i:=j-1) (by omega)
        rwa [show j-1+1=j by omega] at edge
  have disjoint : Disjoint F B := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨i,hi,ei⟩ := mem_image.mp hv
    obtain ⟨j,hj,ej⟩ := mem_image.mp hw
    have := (internal j hj).1
    change i+1=v at ei
    change j-1=v at ej
    have := wide i hi j hj (by omega)
    omega
  have predinj : Set.InjOn (fun i : ℕ => i-1) (A : Set ℕ) := by
    intro i hi j hj eq
    have := (internal i hi).1
    have := (internal j hj).1
    change i-1=j-1 at eq
    omega
  have nodeinj : Set.InjOn p.getVert (W : Set ℕ) := by
    intro i hi j hj eq
    exact hp.getVert_injOn (by change i ≤ p.length; have := (valid i hi).1; omega)
      (by change j ≤ p.length; have := (valid j hj).1; omega) eq
  have sub : W.image p.getVert ⊆ p.support.toFinset.filter (fun v => G.dist a v = 2) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (p.getVert_mem_support _),(valid i hi).2⟩
  have count := card_le_card sub
  rw [card_image_of_injOn nodeinj,show W = F ∪ B from rfl,card_union_of_disjoint disjoint,
    show B = A.image (fun i => i-1) from rfl,card_image_of_injOn predinj,
    show F = A.image (fun i => i+1) from rfl,card_image_of_injective _ (show Function.Injective (fun i : ℕ => i+1) by
      intro i j eq; change i+1=j+1 at eq; omega)] at count
  change 2*A.card ≤ _
  omega
end Graph189ExteriorGap
end
-- Source module Graph189MidpointExchange
section
open SimpleGraph Finset
namespace Graph189ExteriorGap
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {x y : V}
private theorem replace_position (p : G.Walk x y) (hp : p.IsPath) (A B : List V)
    (mid a : V) (split : p.support=A++mid::B) (outside : a∉p.support)
    (left : ∀ z∈A.getLast?, G.Adj z a) (right : ∀ z∈B.head?, G.Adj a z) :
    ∃ u v, ∃ q : G.Walk u v, q.IsPath ∧ q.length=p.length ∧
      q.support.toFinset=insert a (p.support.toFinset.erase mid) := by
  have nd := hp.support_nodup
  have chain := p.isChain_adj_support
  rw [split] at nd chain outside
  have ndA := nd.of_append_left
  have ndMB := nd.of_append_right
  have ndB := (List.nodup_cons.mp ndMB).2
  have midB := (List.nodup_cons.mp ndMB).1
  have midA : mid∉A := fun h => List.disjoint_left.mp nd.disjoint h (by simp)
  have aA : a∉A := fun h => outside (List.mem_append_left _ h)
  have aB : a∉B := fun h => outside (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  let L := A++a::B
  have fresh : L.Nodup := by
    refine List.Nodup.append ndA (List.nodup_cons.mpr ⟨aB,ndB⟩) ?_
    rw [List.disjoint_left]
    intro z hz hz'
    rcases List.mem_cons.mp hz' with rfl | inB
    · exact aA hz
    · exact List.disjoint_left.mp nd.disjoint hz (List.mem_cons_of_mem _ inB)
  have rightChain : (a::B).IsChain G.Adj := chain.right_of_append.of_cons.cons right
  have adjacent : L.IsChain G.Adj := by
    apply chain.left_of_append.append rightChain
    intro z hz w hw
    have same : a=w := by simpa using hw
    exact same ▸ left z hz
  have hn : L≠[] := by simp [L]
  let q := Walk.ofSupport L hn adjacent
  have qs : q.support=L := Walk.support_ofSupport hn adjacent
  refine ⟨_,_,q,Walk.IsPath.mk' (by rwa [qs]),?_,?_⟩
  · have ql := q.length_support
    have pl := p.length_support
    rw [qs] at ql
    rw [split] at pl
    simp only [L,List.length_append,List.length_cons] at ql pl
    omega
  · ext z
    simp only [qs,split,L,List.mem_toFinset,Finset.mem_insert,Finset.mem_erase,List.mem_append,List.mem_cons]
    by_cases eq : z=mid
    · subst z
      simp [midA,midB]
    · simp [eq]
      tauto
theorem swap_contact_midpoint (p : G.Walk x y) (hp : p.IsPath) {a : V} (outside : a∉p.support)
    (i : ℕ) (lastValid : i+2 < p.support.length)
    (left : G.Adj (p.getVert i) a) (right : G.Adj (p.getVert (i+2)) a) :
    ∃ u v, ∃ q : G.Walk u v, q.IsPath ∧ q.length=p.length ∧
      q.support.toFinset=insert a (p.support.toFinset.erase (p.getVert (i+1))) := by
  let L := p.support
  let A := L.take (i+1)
  let B := L.drop (i+2)
  have mid : i+1 < L.length := by dsimp [L]; omega
  have first : i < L.length := by dsimp [L]; omega
  have pl : L=A++L[i+1]::B := by
    change L=L.take (i+1)++L[i+1]::L.drop (i+2)
    rw [←List.drop_eq_getElem_cons mid,List.take_append_drop]
  have lastA : A.getLast?=some L[i] :=
    (congrArg List.getLast? (List.take_succ_eq_append_getElem first)).trans List.getLast?_concat
  have firstB : B.head?=some L[i+2] := by simp [B,List.head?_drop]
  have changed := replace_position p hp A B L[i+1] a pl outside (by
    intro z hz
    rw [lastA] at hz
    have eq : L[i]=z := by simpa using hz
    exact eq ▸ (by simpa [L,get_at] using left)) (by
    intro z hz
    rw [firstB] at hz
    have eq : L[i+2]=z := by simpa using hz
    exact eq ▸ (by simpa [L,get_at] using right.symm))
  simpa [L,get_at] using changed
end Graph189ExteriorGap
end
-- Source module Graph189HighMinimumGap
section
namespace Graph189ExteriorDegreeCycle
open SimpleGraph Finset Graph189ExteriorGap
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
private theorem exact_quota {V : Type*} [Fintype V] {G : SimpleGraph V} (a : V) {k : ℕ} (cap : G.distEven a ≤ k+1) :
    (exactTwo G a).card ≤ k := by
  classical
  let T := exactTwo G a
  have missing : a ∉ T := by
    intro h
    have two : G.dist a a=2 := (mem_filter.mp h).2
    simp at two
  have cover : insert a T ⊆ univ.filter (fun z => Even (G.dist a z)) := by
    intro v hv
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hv with rfl|h
    · simp
    · rw [show G.dist a v=2 from (mem_filter.mp h).2]; decide
  have sz := card_le_card cover
  rw [card_insert_of_notMem missing] at sz
  change T.card+1 ≤ G.distEven a at sz
  change T.card ≤ k
  omega
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
private theorem no_high_off_almost_longest {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (longest : ∀ {x y}, ∀ r : G.Walk x y, r.IsPath → r.length ≤ p.length)
    (near : Fintype.card V ≤ p.support.length+3)
    (k5 : 5 ≤ G.secondSmallestDegree)
    (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1)
    (minimum : ∀ v, 3 ≤ G.degree v) {x : V} (hx : x ∉ p.support) :
    G.degree x < G.secondSmallestDegree := by
  classical
  by_contra! hi
  have uq (a b : V) (ha : G.degree a < G.secondSmallestDegree) (hb : G.degree b < G.secondSmallestDegree) :
      a=b := by
    by_contra h
    exact (degree_pair (G:=G) a b h).elim (fun h => by omega) (fun h => by omega)
  obtain ⟨_,half⟩ := high_exterior_half p hp longest hx (exact_quota x (cap x)) hi minimum uq
  let T := univ \ p.support.toFinset
  have sz : T.card + p.support.length = Fintype.card V := by
    have h := card_sdiff_add_card_inter (univ : Finset V) p.support.toFinset
    rwa [univ_inter,List.toFinset_card_of_nodup hp.support_nodup,card_univ] at h
  have xin : x ∈ T := mem_sdiff.mpr ⟨mem_univ _,fun h => hx (List.mem_toFinset.mp h)⟩
  have sub : G.neighborFinset x \ p.support.toFinset ⊆ T.erase x := by
    intro y hy
    obtain ⟨edge,off⟩ := mem_sdiff.mp hy
    exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp edge).ne.symm,mem_sdiff.mpr ⟨mem_univ _,off⟩⟩
  have bound := card_le_card sub
  have one := card_erase_add_one xin
  omega
theorem near_longest_has_hamiltonian_low_deletion {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (longest : ∀ {x y}, ∀ r : G.Walk x y, r.IsPath → r.length ≤ p.length)
    (near : Fintype.card V ≤ p.support.length+3)
    (notTrace : ¬ ∃ x y, ∃ q : G.Walk x y, q.IsHamiltonian)
    (k5 : 5 ≤ G.secondSmallestDegree) (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1)
    (minimum : ∀ v : V, 3 ≤ G.degree v) :
    ∃ z : V, G.degree z < G.secondSmallestDegree ∧
      ∃ x y, ∃ q : (G.induce {a : V | a ≠ z}).Walk x y, q.IsHamiltonian := by
  classical
  obtain ⟨a,ha⟩ : ∃ a, a ∉ p.support := by
    by_contra! covers
    exact notTrace ⟨u,v,p,hp.isHamiltonian_of_mem covers⟩
  have low := no_high_off_almost_longest p hp longest near k5 cap minimum ha
  let S := {z : V | z ≠ a}
  have sub : ∀ x ∈ p.support, x ∈ S := fun z hz eq => ha (eq ▸ hz)
  let q := p.induce S sub
  let f := (Embedding.induce (G:=G) S).toHom
  have mapped : q.map f = p := Walk.map_induce p sub
  have path : q.IsPath := (Walk.isPath_map_iff_of_injective (f:=f) Subtype.val_injective).mp
    (by rw [mapped]; exact hp)
  refine ⟨a,low,_,_,q,path.isHamiltonian_of_mem ?_⟩
  intro z
  have belongs : z.val ∈ p.support := by
    by_contra off
    have zlow := no_high_off_almost_longest p hp longest near k5 cap minimum off
    exact (degree_pair (G:=G) z.val a z.property).elim (fun h => by omega) (fun h => by omega)
  have supp : List.map Subtype.val q.support = p.support := by
    calc
      List.map Subtype.val q.support = (q.map f).support := (Walk.support_map f q).symm
      _ = p.support := congrArg (fun r : G.Walk u v => r.support) mapped
  rw [←supp] at belongs
  obtain ⟨t,ht,eq⟩ := List.mem_map.mp belongs
  exact (Subtype.ext eq : t = z) ▸ ht
theorem high_min_longest_gap {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (longest : ∀ {x y}, ∀ r : G.Walk x y, r.IsPath → r.length ≤ p.length)
    (notTrace : ¬ ∃ x y, ∃ q : G.Walk x y, q.IsHamiltonian)
    (k5 : 5 ≤ G.secondSmallestDegree)
    (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1)
    (minimum : ∀ v, G.secondSmallestDegree < 2*G.degree v) :
    p.support.length+3 < Fintype.card V := by
  classical
  by_contra! near
  have three (v : V) : 3 ≤ G.degree v := by have := minimum v; omega
  obtain ⟨a,ha⟩ : ∃ a, a ∉ p.support := by
    by_contra! covers
    exact notTrace ⟨u,v,p,hp.isHamiltonian_of_mem covers⟩
  have low := no_high_off_almost_longest p hp longest near k5 cap three ha
  have solo (b : V) (hb : b ∉ p.support) : b=a := by
    by_contra h
    have bl := no_high_off_almost_longest p hp longest near k5 cap three hb
    exact (degree_pair (G:=G) b a h).elim (fun h => by omega) (fun h => by omega)
  have wide (i : ℕ) (hi : i ∈ contactPositions p a) (j : ℕ) (hj : j ∈ contactPositions p a)
      (ord : i < j) : i+3 ≤ j := by
    obtain ⟨ir,ic⟩ := (mem_contactPositions p a i).mp hi
    obtain ⟨jr,jc⟩ := (mem_contactPositions p a j).mp hj
    have spaced := omitted_contact_spacing p hp longest ha ⟨i,ir⟩ ⟨j,jr⟩ ord
      (by simpa [get_at] using ic) (by simpa [get_at] using jc)
    by_contra! bad
    have eq : j=i+2 := by change i+2 ≤ j at spaced; omega
    obtain ⟨b,c,q,hq,len,supp⟩ := swap_contact_midpoint p hp ha i (eq ▸ jr) ic (eq ▸ jc)
    have md : p.getVert (i+1) ≠ a := fun e => ha (e ▸ p.getVert_mem_support _)
    have off : p.getVert (i+1) ∉ q.support := by
      intro h
      have on := List.mem_toFinset.mpr h
      rw [supp] at on
      exact (mem_insert.mp on).elim md (fun j => (mem_erase.mp j).1 rfl)
    have longest' : ∀ {x y}, ∀ r : G.Walk x y, r.IsPath → r.length ≤ q.length := by
      intro x y r hr
      rw [len]
      exact longest r hr
    have near' : Fintype.card V ≤ q.support.length+3 := by
      rw [q.length_support,len,←p.length_support]
      exact near
    have midlow := no_high_off_almost_longest q hq longest' near' k5 cap three off
    have different : p.getVert (i+1) ≠ a := fun e => ha (e ▸ p.getVert_mem_support _)
    exact (degree_pair (G:=G) (p.getVert (i+1)) a different).elim (fun h => by omega) (fun h => by omega)
  have costs := double_positions_le_path_shell p hp longest ha wide
  rw [contact_card_neighbors p hp a] at costs
  have sub : G.neighborFinset a ⊆ p.support.toFinset := by
    intro b hb
    apply List.mem_toFinset.mpr
    by_contra absent
    exact ((G.mem_neighborFinset a b).mp hb).ne (solo b absent).symm
  rw [inter_eq_left.mpr sub,G.card_neighborFinset_eq_degree] at costs
  have bound : p.support.toFinset.filter (fun v => G.dist a v = 2) ⊆ exactTwo G a :=
    fun z hz => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩
  have quota := (card_le_card bound).trans (exact_quota a (cap a))
  have := minimum a
  omega
end Graph189ExteriorDegreeCycle
end
-- Source module Graph189ProtectedMatching
section
open SimpleGraph Finset
namespace Graph189ExteriorGap
variable {V : Type*} {G : SimpleGraph V} {x y : V}
theorem protected_matched_route_order (p : G.Walk x y) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {a b}, ∀ r : G.Walk a b, r.IsPath → p.support[t.val] ∈ r.support →
      r.length ≤ p.length)
    {j m : ℕ} (mark : Fin (j+1) ↪o Fin p.support.length)
    (port : Fin (j+1) → V) (contacts : ∀ i, G.Adj p.support[(mark i).val] (port i))
    (inner : ∀ i : Fin j, ExteriorRoute p (port i.castSucc) (port i.succ) m)
    (before : ∃ a, ExteriorRoute p a (port 0) m)
    (after : ∃ b, ExteriorRoute p (port (Fin.last j)) b m) :
    (j+1)*(m+1) ≤ p.support.length := by
  let pos (i : Fin (j+1)) := (mark i).val + if t < mark i then m else 0
  have first : m ≤ pos 0 := by
    by_cases h : t < mark 0
    · simp [pos,h]
    obtain ⟨a,q,hq,dis,order⟩ := before
    have bound := protected_prefix_of_detour p hp t longest (mark 0) (le_of_not_gt h)
      q hq dis (contacts 0).symm
    simpa [pos,h] using order.trans bound
  have step (i : Fin j) : pos i.castSucc + (m+1) ≤ pos i.succ := by
    have lt := mark.strictMono i.castSucc_lt_succ
    by_cases left : t < mark i.castSucc
    · obtain ⟨q,hq,dis,order⟩ := inner i
      have bound := protected_interval_of_detour p hp t longest _ _ lt (Or.inr left.le)
        q hq dis (contacts _) (contacts _).symm
      simp only [pos,if_pos left,if_pos (left.trans lt)]
      omega
    by_cases right : t < mark i.succ
    · simp only [pos,if_neg left,if_pos right]
      change (mark i.castSucc).val < (mark i.succ).val at lt
      omega
    obtain ⟨q,hq,dis,order⟩ := inner i
    have bound := protected_interval_of_detour p hp t longest _ _ lt (Or.inl (le_of_not_gt right))
      q hq dis (contacts _) (contacts _).symm
    simp only [pos,if_neg left,if_neg right]
    omega
  have positions (i : Fin (j+1)) : m+i.val*(m+1) ≤ pos i := by
    induction i using Fin.induction with
    | zero => simpa using first
    | succ i ih =>
      have hs := step i
      simp only [Fin.val_succ,Fin.val_castSucc,Nat.succ_mul] at ih ⊢
      omega
  have finish : pos (Fin.last j)+1 ≤ p.support.length := by
    by_cases h : t < mark (Fin.last j)
    · obtain ⟨b,q,hq,dis,order⟩ := after
      have bound := protected_suffix_of_detour p hp t longest _ h.le q hq dis (contacts _)
      simp only [pos,if_pos h]
      omega
    · simpa [pos,h] using (mark (Fin.last j)).isLt
  have last := positions (Fin.last j)
  simp only [Fin.val_last,Nat.succ_mul] at last ⊢
  omega
theorem protected_hamilton_connected_matching [Fintype V] [DecidableEq V] (p : G.Walk x y) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {a b}, ∀ r : G.Walk a b, r.IsPath → p.support[t.val] ∈ r.support → r.length ≤ p.length)
    (K : Finset V) (size : 1 < K.card) (outside : ∀ z∈K, z∉p.support)
    (hconn : ∀ a b : K, a≠b → ∃ q : (G.induce (K : Set V)).Walk a b, q.IsHamiltonian)
    (marks : Finset (Fin p.support.length)) (nonempty : marks.Nonempty)
    (attach : marks ↪ K) (contacts : ∀ i : marks, G.Adj p.support[i.val.val] (attach i).val) :
    (marks.card+1)*K.card + marks.card ≤ Fintype.card V := by
  classical
  obtain ⟨j,hj⟩ : ∃ j : ℕ, marks.card=j+1 := ⟨marks.card-1, by
    have := Finset.card_pos.mpr nonempty
    omega⟩
  let iso := marks.orderIsoOfFin hj
  let M := marks.orderEmbOfFin hj
  let T := fun i : Fin (j+1) => attach (iso i)
  have touching (i : Fin (j+1)) : G.Adj p.support[(M i).val] (T i).val := contacts (iso i)
  have inj : Function.Injective T := attach.injective.comp iso.injective
  have route (a b : K) (ne : a≠b) : ExteriorRoute p a.val b.val K.card := by
    obtain ⟨q,hq⟩ := hconn a b ne
    exact route_of_induced_hamilton p K outside hq
  have another (w : K) : ∃ z : K, z≠w := by
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp size
    by_cases eq : a=w.val
    · exact ⟨⟨b,hb⟩,fun h => hab (eq.trans (congrArg Subtype.val h).symm)⟩
    · exact ⟨⟨a,ha⟩,fun h => eq (congrArg Subtype.val h)⟩
  have inner (i : Fin j) : ExteriorRoute p (T i.castSucc).val (T i.succ).val K.card :=
    route _ _ (inj.ne (ne_of_lt i.castSucc_lt_succ))
  obtain ⟨a,ha⟩ := another (T 0)
  obtain ⟨b,hb⟩ := another (T (Fin.last j))
  have bound := protected_matched_route_order p hp t longest M (fun i => (T i).val) touching inner
    ⟨a.val,route _ _ ha⟩ ⟨b.val,route _ _ hb.symm⟩
  have total := card_outside_add_path p hp K outside
  rw [hj]
  simp only [Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.one_mul] at bound ⊢
  omega
end Graph189ExteriorGap
end
-- Source module Graph189ProtectedExteriorDegree
section
open SimpleGraph Finset
namespace Graph189ExteriorGap
variable {V : Type*} {G : SimpleGraph V} {x y : V}
theorem protected_contact_internal (p : G.Walk x y) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val] ∈ r.support → r.length ≤ p.length)
    {a : V} (outside : a∉p.support) (i : Fin p.support.length) (contact : G.Adj p.support[i.val] a) :
    0 < i.val ∧ i.val + 1 < p.support.length := by
  let q : G.Walk a a := Walk.nil
  have hq : q.IsPath := by simp [q]
  have hd : List.Disjoint q.support p.support := by simpa [q,List.disjoint_left] using outside
  constructor
  · by_contra! zero
    have le : i ≤ t := by change i.val ≤ t.val; omega
    have bound := protected_prefix_of_detour p hp t longest i le q hq hd contact.symm
    simp only [q,Walk.support_nil,List.length_singleton] at bound
    omega
  · by_contra! last
    have le : t ≤ i := by change t.val ≤ i.val; have := t.isLt; omega
    have bound := protected_suffix_of_detour p hp t longest i le q hq hd contact
    simp only [q,Walk.support_nil,List.length_singleton] at bound
    omega
theorem protected_contact_spacing (p : G.Walk x y) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val] ∈ r.support → r.length ≤ p.length)
    {a : V} (outside : a∉p.support) (i j : Fin p.support.length) (ordered : i < j)
    (first : G.Adj p.support[i.val] a) (second : G.Adj p.support[j.val] a) :
    i.val+2 ≤ j.val := by
  let q : G.Walk a a := Walk.nil
  have hq : q.IsPath := by simp [q]
  have hd : List.Disjoint q.support p.support := by simpa [q,List.disjoint_left] using outside
  by_contra! close
  have le : j ≤ t ∨ t ≤ i := by
    change j.val ≤ t.val ∨ t.val ≤ i.val
    change i.val < j.val at ordered
    omega
  have h := protected_interval_of_detour p hp t longest i j ordered le q hq hd first second.symm
  simp only [q,Walk.support_nil,List.length_singleton] at h
  omega
theorem protected_cross_spacing (p : G.Walk x y) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val] ∈ r.support → r.length ≤ p.length)
    {a b : V} (ha : a∉p.support) (hb : b∉p.support) (ab : G.Adj a b)
    (i j : Fin p.support.length) (ordered : i < j)
    (first : G.Adj p.support[i.val] a) (second : G.Adj p.support[j.val] b) :
    i.val+3 ≤ j.val ∨ i.val+1=t.val ∧ t.val+1=j.val := by
  let q : G.Walk a b := Walk.cons ab Walk.nil
  have hq : q.IsPath := Walk.IsPath.mk' (by simp [q,ab.ne])
  have hd : List.Disjoint q.support p.support := by
    rw [List.disjoint_left]
    intro z hz h
    rcases (show z=a ∨ z=b by simpa [q] using hz) with rfl | rfl
    · exact ha h
    · exact hb h
  by_cases le : j ≤ t ∨ t ≤ i
  · left
    exact protected_interval_of_detour p hp t longest i j ordered le q hq hd first second.symm
  · change ¬(j.val ≤ t.val ∨ t.val ≤ i.val) at le
    omega
private theorem card_protected_cross (A B : Finset ℕ) (t : ℕ) (positive : ∀ i∈A, 0 < i)
    (separated : ∀ i∈A, ∀ j∈B, i=j ∨ i+3 ≤ j ∨ j+3 ≤ i ∨ (i+1=t ∧ t+1=j) ∨ (j+1=t ∧ t+1=i)) :
    A.card+B.card ≤ (crossIndices A B).card+1 := by
  have overlap : ((A.image (fun i => i-1)) ∩ ((A∩B).image (fun i => i+1))) ⊆ {t} := by
    intro v hv
    obtain ⟨i,hi,ei⟩ := mem_image.mp (mem_inter.mp hv).1
    obtain ⟨j,hj,ej⟩ := mem_image.mp (mem_inter.mp hv).2
    have := positive i hi
    have := separated i hi j (mem_inter.mp hj).2
    apply mem_singleton.mpr
    omega
  have loss := Finset.card_le_card overlap
  rw [card_singleton] at loss
  have dis₂ : Disjoint (A.image (fun i => i-1) ∪ (A∩B).image (fun i => i+1)) (B \ A) := by
    rw [Finset.disjoint_left]
    intro t ht hw
    have hb := (Finset.mem_sdiff.mp hw).1
    rcases Finset.mem_union.mp ht with h | h
    · obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp h
      have := positive i hi
      have := separated i hi t hb
      omega
    · obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp h
      have := separated i (Finset.mem_inter.mp hi).1 t hb
      omega
  have inj : Set.InjOn (fun i : ℕ => i-1) (A : Set ℕ) := by
    intro i hi j hj heq
    change i-1=j-1 at heq
    have := positive i hi
    have := positive j hj
    omega
  have cover : (B \ A) ∪ (A∩B) = B := by ext t; simp; tauto
  have dis : Disjoint (B \ A) (A∩B) := Finset.disjoint_left.mpr
    (fun _ h₁ h₂ => (Finset.mem_sdiff.mp h₁).2 (Finset.mem_inter.mp h₂).1)
  have hc := Finset.card_union_of_disjoint dis
  rw [cover] at hc
  have total := card_union_add_card_inter (A.image (fun i => i-1)) ((A∩B).image (fun i => i+1))
  rw [card_image_of_injOn inj,card_image_of_injective _
    (show Function.Injective (fun i : ℕ => i+1) by intro i j h; change i+1=j+1 at h; omega)] at total
  rw [crossIndices,card_union_of_disjoint dis₂]
  omega
theorem protected_cross_indices [DecidableEq V] (p : G.Walk x y) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val] ∈ r.support → r.length ≤ p.length)
    {a b : V} (ha : a∉p.support) (hb : b∉p.support) (ab : G.Adj a b) :
    ((contactPositions p a).card + (contactPositions p b).card ≤
      (crossIndices (contactPositions p a) (contactPositions p b)).card+1) ∧
      ∀ i ∈ crossIndices (contactPositions p a) (contactPositions p b),
        i < p.support.length ∧ G.dist a (p.getVert i)=2 := by
  classical
  let A := contactPositions p a
  let B := contactPositions p b
  have inside (i : ℕ) (h : i∈A) : 0 < i ∧ i+1 < p.support.length := by
    obtain ⟨hi,hc⟩ := (mem_contactPositions p a i).mp h
    exact protected_contact_internal p hp t longest ha ⟨i,hi⟩ (by simpa [get_at] using hc)
  have own (i j : ℕ) (hi : i∈A) (hj : j∈A) (lt : i < j) : i+2 ≤ j := by
    obtain ⟨ri,ci⟩ := (mem_contactPositions p a i).mp hi
    obtain ⟨rj,cj⟩ := (mem_contactPositions p a j).mp hj
    exact protected_contact_spacing p hp t longest ha ⟨i,ri⟩ ⟨j,rj⟩ lt
      (by simpa [get_at] using ci) (by simpa [get_at] using cj)
  have separate (i : ℕ) (hi : i∈A) (j : ℕ) (hj : j∈B) :
      i=j ∨ i+3 ≤ j ∨ j+3 ≤ i ∨ (i+1=t.val ∧ t.val+1=j) ∨ (j+1=t.val ∧ t.val+1=i) := by
    obtain ⟨ri,ci⟩ := (mem_contactPositions p a i).mp hi
    obtain ⟨rj,cj⟩ := (mem_contactPositions p b j).mp hj
    rcases lt_trichotomy i j with lt | same | gt
    · have h := protected_cross_spacing p hp t longest ha hb ab ⟨i,ri⟩ ⟨j,rj⟩ lt
        (by simpa [get_at] using ci) (by simpa [get_at] using cj)
      change i+3 ≤ j ∨ i+1=t.val ∧ t.val+1=j at h
      tauto
    · exact Or.inl same
    · have h := protected_cross_spacing p hp t longest hb ha ab.symm ⟨j,rj⟩ ⟨i,ri⟩ gt
        (by simpa [get_at] using cj) (by simpa [get_at] using ci)
      change j+3 ≤ i ∨ j+1=t.val ∧ t.val+1=i at h
      tauto
  have shell (i : ℕ) (hi : i∈crossIndices A B) : i < p.support.length ∧ G.dist a (p.getVert i)=2 := by
    have different (j : ℕ) : a≠p.getVert j := fun eq => ha (eq ▸ p.getVert_mem_support j)
    have ls := p.length_support
    have via (i j : ℕ) (hpi : i < p.support.length) (hj : j∈A) (no : i∉A)
        (ij : G.Adj (p.getVert i) (p.getVert j)) : G.dist a (p.getVert i)=2 := by
      have hc := ((mem_contactPositions p a j).mp hj).2
      exact two_step_metric (different _) (fun h => no ((mem_contactPositions p a i).mpr ⟨hpi,h.symm⟩)) hc.symm ij
    rcases Finset.mem_union.mp hi with h | h
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨pos,back⟩ := inside j hj
        have inrange : j-1 < p.support.length := by omega
        refine ⟨inrange,via (j-1) j inrange hj (fun hi => ?_) ?_⟩
        · have aux := own (j-1) j hi hj (by omega)
          omega
        · have edge := p.adj_getVert_succ (i := j-1) (by omega)
          rwa [show j-1+1=j by omega] at edge
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
        have jA := (Finset.mem_inter.mp hj).1
        obtain ⟨_,back⟩ := inside j jA
        refine ⟨back,via (j+1) j back jA (fun hi => ?_) ?_⟩
        · have aux := own j (j+1) jA hi (by omega)
          omega
        · exact (p.adj_getVert_succ (i := j) (by omega)).symm
    · obtain ⟨hB,hA⟩ := Finset.mem_sdiff.mp h
      obtain ⟨ri,ci⟩ := (mem_contactPositions p b i).mp hB
      exact ⟨ri,two_step_metric (different _) (fun h => hA ((mem_contactPositions p a i).mpr ⟨ri,h.symm⟩)) ab ci⟩
  exact ⟨card_protected_cross A B t.val (fun i h => (inside i h).1) separate,shell⟩
theorem protected_cross_positions [DecidableEq V] (p : G.Walk x y) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val] ∈ r.support → r.length ≤ p.length)
    {a b : V} (ha : a∉p.support) (hb : b∉p.support) (ab : G.Adj a b) :
    (contactPositions p a).card + (contactPositions p b).card ≤
      (p.support.toFinset.filter (fun z => G.dist a z=2)).card+1 := by
  classical
  let A := contactPositions p a
  let B := contactPositions p b
  obtain ⟨count,shell⟩ := protected_cross_indices p hp t longest ha hb ab
  have inj : Set.InjOn p.getVert ((crossIndices A B : Finset ℕ) : Set ℕ) := by
    intro i hi j hj same
    exact hp.getVert_injOn (by change i ≤ p.length; have := (shell i hi).1; have := p.length_support; omega)
      (by change j ≤ p.length; have := (shell j hj).1; have := p.length_support; omega) same
  have incl : (crossIndices A B).image p.getVert ⊆ p.support.toFinset.filter (fun z => G.dist a z=2) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (p.getVert_mem_support i),(shell i hi).2⟩
  have bound := Finset.card_le_card incl
  rw [Finset.card_image_of_injOn inj] at bound
  exact count.trans (Nat.add_le_add_right bound 1)
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
theorem protected_exterior_contact_degree (p : G.Walk x y) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val] ∈ r.support → r.length ≤ p.length)
    {a b : V} (ha : a∉p.support) (hb : b∉p.support) (ab : G.Adj a b)
    {k : ℕ} (quota : (Finset.univ.filter (fun z => G.dist a z=2)).card ≤ k) :
    (G.neighborFinset a ∩ p.support.toFinset).card + G.degree b ≤
      k+2+((G.neighborFinset b \ p.support.toFinset) ∩ G.neighborFinset a).card := by
  classical
  let P := p.support.toFinset
  let A := G.neighborFinset a
  let B := G.neighborFinset b
  let D := B \ P
  let C := D ∩ A
  let X := (D.erase a) \ A
  let Q := P.filter (fun z => G.dist a z=2)
  have acol := protected_cross_positions p hp t longest ha hb ab
  rw [contact_card_neighbors p hp a,contact_card_neighbors p hp b] at acol
  change (A∩P).card+(B∩P).card ≤ Q.card+1 at acol
  have ain : a∈D := Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr ab.symm,
    fun h => ha (List.mem_toFinset.mp h)⟩
  have inter : (D.erase a) ∩ A = C := by
    ext z
    simp only [C,Finset.mem_inter,Finset.mem_erase]
    constructor
    · rintro ⟨⟨_,hd⟩,hA⟩
      exact ⟨hd,hA⟩
    · rintro ⟨hd,hA⟩
      exact ⟨⟨fun eq => G.irrefl (eq ▸ (G.mem_neighborFinset a z).mp hA),hd⟩,hA⟩
  have part₁ := Finset.card_sdiff_add_card_inter B P
  have part₂ := Finset.card_erase_add_one ain
  have part₃ := Finset.card_sdiff_add_card_inter (D.erase a) A
  rw [inter] at part₃
  change X.card+C.card=(D.erase a).card at part₃
  have shell (z : V) (hz : z∈X) : G.dist a z=2 := by
    obtain ⟨hD,hA⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨ne,hd⟩ := Finset.mem_erase.mp hD
    have hzB := (Finset.mem_sdiff.mp hd).1
    exact two_step_metric ne.symm (fun hadj => hA ((G.mem_neighborFinset a z).mpr hadj)) ab
      ((G.mem_neighborFinset b z).mp hzB).symm
  have dis : Disjoint Q X := Finset.disjoint_left.mpr (by
    intro z hQ hX
    have dm := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hX).1).2
    exact (Finset.mem_sdiff.mp dm).2 (Finset.mem_filter.mp hQ).1)
  have incl : Q ∪ X ⊆ Finset.univ.filter (fun z => G.dist a z=2) := by
    intro z hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_union.mp hz with h | h
    · exact (Finset.mem_filter.mp h).2
    · exact shell z h
  have total := (Finset.card_le_card incl).trans quota
  rw [Finset.card_union_of_disjoint dis] at total
  change D.card+(B∩P).card=B.card at part₁
  change (A∩P).card+B.card ≤ k+2+C.card
  omega
theorem protected_cross_contact_degree (p : G.Walk x y) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val] ∈ r.support → r.length ≤ p.length)
    {a b : V} (ha : a∉p.support) (hb : b∉p.support) (ab : G.Adj a b)
    {k : ℕ} (quota : (Finset.univ.filter (fun z => G.dist a z=2)).card ≤ k) :
    (G.neighborFinset a ∩ p.support.toFinset).card + G.degree b ≤
      k+1+(G.neighborFinset a \ p.support.toFinset).card := by
  classical
  let P := p.support.toFinset
  let A := G.neighborFinset a
  let B := G.neighborFinset b
  let C := (B \ P) ∩ A
  have bound := protected_exterior_contact_degree p hp t longest ha hb ab quota
  change (A∩P).card+G.degree b ≤ k+2+C.card at bound
  have absent : b∉C := by
    intro h
    have nb := (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).1).1
    exact G.irrefl ((G.mem_neighborFinset _ _).mp nb)
  have share : insert b C ⊆ A \ P := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | h
    · exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr ab,
        fun h => hb (List.mem_toFinset.mp h)⟩
    · obtain ⟨hD,hA⟩ := Finset.mem_inter.mp h
      exact Finset.mem_sdiff.mpr ⟨hA,(Finset.mem_sdiff.mp hD).2⟩
  have count := Finset.card_le_card share
  rw [Finset.card_insert_of_notMem absent] at count
  change (A∩P).card+G.degree b ≤ k+1+(A \ P).card
  omega
theorem protected_half_degree (p : G.Walk x y) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val] ∈ r.support → r.length ≤ p.length)
    {a b : V} (ha : a∉p.support) (hb : b∉p.support) (ab : G.Adj a b)
    {k : ℕ} (quota : (Finset.univ.filter (fun z => G.dist a z=2)).card ≤ k)
    (high : k ≤ G.degree b) :
    G.degree a ≤ 2*(G.neighborFinset a \ p.support.toFinset).card+1 := by
  have cross := protected_cross_contact_degree p hp t longest ha hb ab quota
  have parts := Finset.card_sdiff_add_card_inter (G.neighborFinset a) p.support.toFinset
  change (G.neighborFinset a).card ≤ 2*(G.neighborFinset a \ p.support.toFinset).card+1
  omega
omit [Fintype V] [DecidableRel G.Adj] in
theorem protected_single_shell (p : G.Walk x y) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val] ∈ r.support → r.length ≤ p.length)
    {a : V} (ha : a ∉ p.support) (touch : (contactPositions p a).Nonempty) :
    (contactPositions p a).card + 1 ≤
      (p.support.toFinset.filter (fun v => G.dist a v = 2)).card := by
  classical
  let A := contactPositions p a
  let m := A.max' touch
  have hm : m ∈ A := Finset.max'_mem _ _
  have internal (i : ℕ) (hi : i ∈ A) : 0 < i ∧ i+1 < p.support.length := by
    obtain ⟨ri,ci⟩ := (mem_contactPositions p a i).mp hi
    exact protected_contact_internal p hp t longest ha ⟨i,ri⟩ (by simpa [get_at] using ci)
  have spaced (i j : ℕ) (hi : i ∈ A) (hj : j ∈ A) (lt : i < j) : i+2 ≤ j := by
    obtain ⟨ri,ci⟩ := (mem_contactPositions p a i).mp hi
    obtain ⟨rj,cj⟩ := (mem_contactPositions p a j).mp hj
    exact protected_contact_spacing p hp t longest ha ⟨i,ri⟩ ⟨j,rj⟩ lt
      (by simpa [get_at] using ci) (by simpa [get_at] using cj)
  let B := A.image (fun i => i-1)
  let W := insert (m+1) B
  have different (i : ℕ) : a ≠ p.getVert i := fun eq => ha (eq ▸ p.getVert_mem_support i)
  have ls := p.length_support
  have via (i j : ℕ) (hi : i < p.support.length) (hj : j ∈ A) (no : i ∉ A)
      (edge : G.Adj (p.getVert i) (p.getVert j)) : G.dist a (p.getVert i) = 2 := by
    have c := ((mem_contactPositions p a j).mp hj).2
    exact two_step_metric (different _) (fun h => no ((mem_contactPositions p a i).mpr ⟨hi,h.symm⟩)) c.symm edge
  have valid (i : ℕ) (hi : i ∈ W) : i < p.support.length ∧ G.dist a (p.getVert i) = 2 := by
    rcases mem_insert.mp hi with rfl|h
    · have ht := (internal m hm).2
      refine ⟨ht,via _ m ht hm (fun mem => ?_) ((p.adj_getVert_succ (i:=m) (by omega)).symm)⟩
      have := spaced m (m+1) hm mem (by omega)
      omega
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨positive,back⟩ := internal j hj
      have lim : j-1 < p.support.length := by omega
      refine ⟨lim,via _ j lim hj (fun mem => ?_) ?_⟩
      · have := spaced (j-1) j mem hj (by omega)
        omega
      · have edge := p.adj_getVert_succ (i:=j-1) (by omega)
        rwa [show j-1+1=j by omega] at edge
  have maxoutside : m+1 ∉ B := by
    intro h
    obtain ⟨i,hi,eq⟩ := mem_image.mp h
    have lim : i ≤ m := Finset.le_max' _ _ hi
    omega
  have predinj : Set.InjOn (fun i : ℕ => i-1) (A : Set ℕ) := by
    intro i hi j hj eq
    have := (internal i hi).1
    have := (internal j hj).1
    change i-1=j-1 at eq
    omega
  have nodeinj : Set.InjOn p.getVert (W : Set ℕ) := by
    intro i hi j hj eq
    exact hp.getVert_injOn (by change i ≤ p.length; have := (valid i hi).1; omega)
      (by change j ≤ p.length; have := (valid j hj).1; omega) eq
  have sub : W.image p.getVert ⊆ p.support.toFinset.filter (fun v => G.dist a v = 2) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (p.getVert_mem_support _),(valid i hi).2⟩
  have count := card_le_card sub
  rw [card_image_of_injOn nodeinj,show W = insert (m+1) B from rfl,card_insert_of_notMem maxoutside,
    show B = A.image (fun i => i-1) from rfl,card_image_of_injOn predinj] at count
  exact count
end Graph189ExteriorGap
end
-- Source module Graph189TightProtectedGap
section
namespace Graph189ExteriorGap
theorem exists_tight_protected_gap {L j m : ℕ} (t : Fin L)
    (a : Fin (j+1) ↪o Fin L)
    (prefix_pos : 0 < (a 0).val)
    (suffix_pos : (a (Fin.last j)).val+1 < L)
    (gap_pos : ∀ i : Fin j, (a i.castSucc).val+2 ≤ (a i.succ).val)
    (prefix_min : a 0 ≤ t → m ≤ (a 0).val)
    (suffix_min : t ≤ a (Fin.last j) → (a (Fin.last j)).val+1+m ≤ L)
    (gap_min : ∀ i : Fin j, a i.succ ≤ t ∨ t ≤ a i.castSucc →
      (a i.castSucc).val+1+m ≤ (a i.succ).val)
    (cap : L ≤ (j+1)*m+2*(j+1)) :
    (a 0 ≤ t ∧ (a 0).val=m) ∨
    (t ≤ a (Fin.last j) ∧ (a (Fin.last j)).val+1+m=L) ∨
    ∃ i : Fin j, (a i.succ ≤ t ∨ t ≤ a i.castSucc) ∧
      (a i.castSucc).val+1+m=(a i.succ).val := by
  by_contra! fail
  obtain ⟨first,last,inside⟩ := fail
  let pos (i : Fin (j+1)) := (a i).val + if t < a i then m else 0
  have base : m+1 ≤ pos 0 := by
    by_cases h : t < a 0
    · simp only [pos,if_pos h]; omega
    have le := le_of_not_gt h
    have := first le
    have := prefix_min le
    simp only [pos,if_neg h]; omega
  have step (i : Fin j) : pos i.castSucc+(m+2) ≤ pos i.succ := by
    have ordered := a.strictMono i.castSucc_lt_succ
    by_cases l : t < a i.castSucc
    · have h : a i.succ ≤ t ∨ t ≤ a i.castSucc := Or.inr l.le
      have := gap_min i h
      have := inside i h
      simp only [pos,if_pos l,if_pos (l.trans ordered)]; omega
    by_cases r : t < a i.succ
    · have := gap_pos i
      simp only [pos,if_neg l,if_pos r]; omega
    have h : a i.succ ≤ t ∨ t ≤ a i.castSucc := Or.inl (le_of_not_gt r)
    have := gap_min i h
    have := inside i h
    simp only [pos,if_neg l,if_neg r]; omega
  have acc (i : Fin (j+1)) : m+1+i.val*(m+2) ≤ pos i := by
    induction i using Fin.induction with
    | zero => simpa using base
    | succ i ih =>
      have h := step i
      simp only [Fin.val_succ,Fin.val_castSucc,Nat.succ_mul] at ih ⊢
      omega
  have finish : pos (Fin.last j)+2 ≤ L := by
    by_cases h : t < a (Fin.last j)
    · have := suffix_min h.le
      have := last h.le
      simp only [pos,if_pos h]; omega
    · simp only [pos,if_neg h]; omega
  have lower := acc (Fin.last j)
  simp only [Fin.val_last,Nat.mul_add,Nat.succ_mul] at lower cap
  omega
end Graph189ExteriorGap
end
-- Source module Graph189GapLocation
section
namespace Graph189ExteriorGap
open Finset
theorem locate_tight_protected_gap {L j m : ℕ} (t : Fin L)
    (M : Finset (Fin L)) (count : M.card=j+1) (positive : 0 < m)
    (prefix_pos : 0 < (M.orderEmbOfFin count 0).val)
    (suffix_pos : (M.orderEmbOfFin count (Fin.last j)).val+1 < L)
    (gap_pos : ∀ i : Fin j, (M.orderEmbOfFin count i.castSucc).val+2 ≤ (M.orderEmbOfFin count i.succ).val)
    (prefix_min : M.orderEmbOfFin count 0 ≤ t → m ≤ (M.orderEmbOfFin count 0).val)
    (suffix_min : t ≤ M.orderEmbOfFin count (Fin.last j) →
      (M.orderEmbOfFin count (Fin.last j)).val+1+m ≤ L)
    (gap_min : ∀ i : Fin j, M.orderEmbOfFin count i.succ ≤ t ∨ t ≤ M.orderEmbOfFin count i.castSucc →
      (M.orderEmbOfFin count i.castSucc).val+1+m ≤ (M.orderEmbOfFin count i.succ).val)
    (cap : L ≤ (j+1)*m+2*(j+1)) :
    ∃ lo hi, lo < hi ∧ hi ≤ L ∧ hi-lo=m ∧ (t.val < lo ∨ hi ≤ t.val) ∧
      (lo=0 ∨ ∃ i∈M, i.val+1=lo) ∧ (hi=L ∨ ∃ i∈M, i.val=hi) ∧
      (0 < lo ∨ hi < L) ∧ ∀ i∈M, i.val < lo ∨ hi ≤ i.val := by
  let a := M.orderEmbOfFin count
  have marked (i : Fin (j+1)) : a i ∈ M := M.orderEmbOfFin_mem count i
  have preimage (i : Fin L) (hi : i∈M) : ∃ h, a h=i := by
    change i ∈ Set.range (M.orderEmbOfFin count)
    rwa [M.range_orderEmbOfFin]
  rcases exists_tight_protected_gap t a prefix_pos suffix_pos gap_pos prefix_min suffix_min gap_min cap
      with ⟨safe,size⟩ | ⟨safe,size⟩ | ⟨d,safe,size⟩
  · refine ⟨0,(a 0).val,by omega,(a 0).isLt.le,by omega,Or.inr safe,Or.inl rfl,
      Or.inr ⟨_,marked 0,rfl⟩,Or.inr (a 0).isLt,?_⟩
    intro i hi
    obtain ⟨d,rfl⟩ := preimage i hi
    exact Or.inr (a.monotone (Fin.zero_le d))
  · refine ⟨(a (Fin.last j)).val+1,L,by omega,le_rfl,by omega,Or.inl ?_,
      Or.inr ⟨_,marked _,rfl⟩,Or.inl rfl,Or.inl (by omega),?_⟩
    · change t.val ≤ (a (Fin.last j)).val at safe
      omega
    · intro i hi
      obtain ⟨d,rfl⟩ := preimage i hi
      exact Or.inl (Nat.lt_succ_of_le (show (a d).val ≤ (a (Fin.last j)).val from a.monotone (Fin.le_last d)))
  · refine ⟨(a d.castSucc).val+1,(a d.succ).val,by omega,(a d.succ).isLt.le,by omega,?_,
      Or.inr ⟨_,marked _,rfl⟩,Or.inr ⟨_,marked _,rfl⟩,Or.inl (by omega),?_⟩
    · rcases safe with left|right
      · exact Or.inr left
      · exact Or.inl (Nat.lt_succ_of_le right)
    · intro i hi
      obtain ⟨h,rfl⟩ := preimage i hi
      by_cases small : h ≤ d.castSucc
      · exact Or.inl (Nat.lt_succ_of_le (show (a h).val ≤ (a d.castSucc).val from a.monotone small))
      · exact Or.inr (a.monotone (show d.succ ≤ h by
          change ¬ h.val ≤ d.val at small
          change d.val+1 ≤ h.val
          omega))
end Graph189ExteriorGap
end
-- Source module Graph189ProtectedExteriorSize
section
open SimpleGraph Finset
namespace Graph189ExteriorGap
variable {V : Type*} {G : SimpleGraph V} {x y : V}
private theorem singleton_gap (p : G.Walk x y) (hp : p.IsPath) {z : V}
    (outside : z ∉ p.support) {m : ℕ}
    (maximal : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → z ∈ r.support →
      r.support.length+m ≤ p.support.length+1)
    (A J B : List V) (split : p.support=A++J++B)
    (left : ∀ v∈A.getLast?, G.Adj v z) (right : ∀ v∈B.head?, G.Adj z v) :
    m ≤ J.length := by
  let q : G.Walk z z := Walk.nil
  have dis : List.Disjoint q.support p.support := by simpa [q,List.disjoint_left] using outside
  obtain ⟨a,b,r,hr,rs⟩ := splice_support p hp A J B split q (by simp [q]) dis left right
  have count := maximal r hr (by simp [rs,q])
  rw [rs,split] at count
  simp only [q,Walk.support_nil,List.length_append,List.length_singleton] at count
  omega
private theorem first_tail (p : G.Walk x y) (hp : p.IsPath)
    {m : ℕ} {z : V} (outside : z ∉ p.support)
    (maximal : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → z ∈ r.support →
      r.support.length + m ≤ p.support.length+1)
    (i : Fin p.support.length)
    (contact : G.Adj z p.support[i.val]) : m ≤ i.val := by
  let L := p.support
  have head : (L.drop i.val).head? = some L[i.val] := by
    simp [List.head?_drop]
  have gap := singleton_gap p hp outside maximal [] (L.take i.val) (L.drop i.val)
    (by simp [L]) (by simp) (by
      intro z hz
      rw [head] at hz
      have eq : L[i.val] = z := by simpa using hz
      exact eq ▸ contact)
  have small := List.length_take_le i.val L
  omega
private theorem last_tail (p : G.Walk x y) (hp : p.IsPath)
    {m : ℕ} {z : V} (outside : z ∉ p.support)
    (maximal : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → z ∈ r.support →
      r.support.length + m ≤ p.support.length+1)
    (i : Fin p.support.length)
    (contact : G.Adj p.support[i.val] z) : i.val + 1 + m ≤ p.support.length := by
  let L := p.support
  have last : (L.take (i.val+1)).getLast? = some L[i.val] := by
    exact (congrArg List.getLast? (List.take_succ_eq_append_getElem
      (l := L) (i := i.val) i.isLt)).trans List.getLast?_concat
  have gap := singleton_gap p hp outside maximal (L.take (i.val+1)) (L.drop (i.val+1)) []
    (by simp [L]) (by
      intro z hz
      rw [last] at hz
      have eq : L[i.val] = z := by simpa using hz
      exact eq ▸ contact) (by simp)
  simp only [L,List.length_drop] at gap
  have hi := i.isLt
  omega
private theorem inner_gap (p : G.Walk x y) (hp : p.IsPath)
    {m : ℕ} {z : V} (outside : z ∉ p.support)
    (maximal : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → z ∈ r.support →
      r.support.length + m ≤ p.support.length+1)
    (i j : Fin p.support.length) (hij : i < j)
    (left : G.Adj p.support[i.val] z) (right : G.Adj z p.support[j.val]) :
    i.val+1+m ≤ j.val := by
  let L := p.support
  let gap := j.val-(i.val+1)
  have ij : i.val+1+gap=j.val := by
    change i.val < j.val at hij
    dsimp [gap]
    omega
  have split : L = L.take (i.val+1) ++ (L.drop (i.val+1)).take gap ++ L.drop j.val := by
    rw [←List.take_add,ij,List.take_append_drop]
  have last : (L.take (i.val+1)).getLast? = some L[i.val] := by
    exact (congrArg List.getLast? (List.take_succ_eq_append_getElem
      (l := L) (i := i.val) i.isLt)).trans List.getLast?_concat
  have head : (L.drop j.val).head? = some L[j.val] := by
    simp [List.head?_drop]
  have bound := singleton_gap p hp outside maximal _ _ _ split (by
    intro z hz
    rw [last] at hz
    have eq : L[i.val] = z := by simpa using hz
    exact eq ▸ left) (by
    intro z hz
    rw [head] at hz
    have eq : L[j.val] = z := by simpa using hz
    exact eq ▸ right)
  have small := List.length_take_le gap (L.drop (i.val+1))
  omega
variable [DecidableEq V] [Fintype V] [DecidableRel G.Adj]
theorem protected_exterior_size_upper (p : G.Walk x y) (hp : p.IsPath) {z : V}
    (outside : z ∉ p.support) (all : ∀ v, v ≠ z → v ∈ p.support)
    (pos : 0 < G.degree z) {a b : V} (Q : G.Walk a b) (hQ : Q.IsPath)
    (maximal : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → z ∈ r.support → r.length ≤ Q.length) :
    1+G.degree z+(G.degree z+1)*(Q.support.toFinsetᶜ : Finset V).card ≤ Fintype.card V := by
  classical
  let m := (Q.support.toFinsetᶜ : Finset V).card
  have size : p.support.length+1=Fintype.card V := by
    have h : insert z p.support.toFinset=univ := by
      ext v
      by_cases e : v=z
      · simp [e]
      · simp [all v e]
    have eq := congrArg Finset.card h
    rwa [card_insert_of_notMem (by simpa using outside),
      List.toFinset_card_of_nodup hp.support_nodup,card_univ] at eq
  have mx {u v} (r : G.Walk u v) (hr : r.IsPath) (contains : z∈r.support) :
      r.support.length + m ≤ p.support.length+1 := by
    have bound := maximal r hr contains
    have total := card_add_card_compl Q.support.toFinset
    rw [List.toFinset_card_of_nodup hQ.support_nodup] at total
    change Q.support.length+m=Fintype.card V at total
    have := Q.length_support
    have := r.length_support
    omega
  let N := G.neighborFinset z
  have onPath (v : V) (hv : v∈N) : v∈p.support :=
    all v ((G.mem_neighborFinset _ _).mp hv).ne.symm
  obtain ⟨marks,e,values⟩ := vertex_positions_equiv p N onPath
  have card : marks.card = G.degree z := by
    have eq : marks.card = N.card := by
      simpa only [Fintype.card_coe] using Fintype.card_congr e
    exact eq.trans (G.card_neighborFinset_eq_degree z)
  let j := marks.card-1
  have hj : marks.card = j+1 := by dsimp [j]; omega
  let iso := marks.orderIsoOfFin hj
  let M := marks.orderEmbOfFin hj
  have adj (i : Fin (j+1)) : G.Adj z p.support[(M i).val] := by
    change G.Adj z p.support[(iso i).val.val]
    rw [values (iso i)]
    exact (G.mem_neighborFinset _ _).mp (e (iso i)).property
  have fst := first_tail p hp outside mx (M 0) (adj _)
  have lst := last_tail p hp outside mx (M (Fin.last j)) (adj _).symm
  have spread (i : Fin j) : (M i.castSucc).val+1+m ≤ (M i.succ).val :=
    inner_gap p hp outside mx (M i.castSucc) (M i.succ) (M.strictMono i.castSucc_lt_succ)
      (adj _).symm (adj _)
  have lower (i : Fin (j+1)) : (i.val+1)*m+i.val ≤ (M i).val := by
    induction i using Fin.induction with
    | zero => simpa using fst
    | succ i ih =>
      have step := spread i
      simp only [Fin.val_castSucc,Fin.val_succ,Nat.succ_mul] at ih step ⊢
      omega
  have final := lower (Fin.last j)
  simp only [Fin.val_last] at final
  change 1+G.degree z+(G.degree z+1)*m ≤ _
  rw [←card,hj]
  rw [Nat.succ_mul]
  omega
omit [DecidableRel G.Adj] [DecidableEq V] in
theorem exists_longest_through (G : SimpleGraph V) (z : V) :
    ∃ a b, ∃ Q : G.Walk a b, Q.IsPath ∧ ∃ t : Fin Q.support.length,
      Q.support[t.val] = z ∧
        ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → z ∈ r.support → r.length ≤ Q.length := by
  classical
  let Good (n : ℕ) := ∃ a b, ∃ Q : G.Walk a b, Q.IsPath ∧ z ∈ Q.support ∧ Q.length=n
  have base : Good 0 := ⟨z,z,.nil,by simp,by simp,rfl⟩
  obtain ⟨a,b,Q,hQ,mem,sz⟩ := Nat.findGreatest_spec (Nat.zero_le (Fintype.card V)) base
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp mem
  refine ⟨a,b,Q,hQ,⟨i,hi⟩,eq,?_⟩
  intro u v r hr member
  rw [sz]
  have len := r.length_support
  have bound := hr.support_nodup.length_le_card
  exact Nat.le_findGreatest (by omega) (show Good r.length from ⟨u,v,r,hr,member,rfl⟩)
theorem protected_size_of_traceable_deletion (z : V) (pos : 0 < G.degree z)
    {x y : {v : V | v ≠ z}} (p : (G.induce {v : V | v ≠ z}).Walk x y) (hp : p.IsHamiltonian)
    {a b : V} (Q : G.Walk a b) (hQ : Q.IsPath)
    (maximal : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → z ∈ r.support → r.length ≤ Q.length) :
    1+G.degree z+(G.degree z+1)*(Q.support.toFinsetᶜ : Finset V).card ≤ Fintype.card V := by
  let e := Embedding.induce (G:=G) {v : V | v ≠ z}
  apply protected_exterior_size_upper (p.map e.toHom) (hp.isPath.map e.injective) _ _ pos Q hQ maximal
  · rw [Walk.support_map]
    intro h
    obtain ⟨v,_,eq⟩ := List.mem_map.mp h
    exact v.property eq
  · intro v ne
    rw [Walk.support_map]
    exact List.mem_map.mpr ⟨⟨v,ne⟩,hp.mem_support _,rfl⟩
end Graph189ExteriorGap
end
-- Source module Graph189ProtectedUniform
section
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189ExteriorGap
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {a b : V}
theorem uniform_contacts_of_order (Q : G.Walk a b) (hQ : Q.IsPath)
    (t : Fin Q.support.length)
    (maximal : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → Q.support[t.val] ∈ r.support → r.length ≤ Q.length)
    (E : Finset V) (outside : ∀ w ∈ E, w ∉ Q.support) (many : 1 < E.card)
    (routes : ∀ x y : E, x ≠ y → ∃ q : (G.induce (E : Set V)).Walk x y, q.IsHamiltonian)
    (s : ℕ) (small : s < E.card) (upper : Fintype.card V < (s+2)*E.card+(s+1))
    (rows : ∀ v ∈ E, s ≤ ((univ : Finset (Fin Q.support.length)).filter
      (fun i => G.Adj Q.support[i.val] v)).card) :
    ∃ marks : Finset (Fin Q.support.length), marks.card = s ∧
      ∀ w ∈ E, ∀ i : Fin Q.support.length, G.Adj Q.support[i.val] w ↔ i ∈ marks := by
  classical
  let N (w : V) := (univ : Finset (Fin Q.support.length)).filter (fun i => G.Adj Q.support[i.val] w)
  let A := E.biUnion N
  have bound : A.card ≤ s := by
    by_contra! extra
    obtain ⟨marks,number,f,edge⟩ := Graph189ExteriorAttachment.extra_port Q E s small rows extra
    have order := protected_hamilton_connected_matching Q hQ t maximal E many outside routes marks
      (card_pos.mp (by omega)) f edge
    rw [number] at order
    exact (not_lt_of_ge order) upper
  have incl {w : V} (hw : w ∈ E) : N w ⊆ A := fun _ hi => mem_biUnion.mpr ⟨w,hw,hi⟩
  have same {w : V} (hw : w ∈ E) : N w = A :=
    eq_of_subset_of_card_le (incl hw) (bound.trans (rows w hw))
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < E.card by omega)
  exact ⟨A,le_antisymm bound ((rows w hw).trans (card_le_card (incl hw))),fun v hv i => by
    rw [← same hv]
    simp [N]⟩
theorem exterior_clique_of_common_contacts (Q : G.Walk a b)
    (marks : Finset (Fin Q.support.length)) (k : ℕ)
    (fits : (Q.support.toFinsetᶜ : Finset V).card+marks.card ≤ k+1)
    (high : ∀ w ∈ (Q.support.toFinsetᶜ : Finset V), k ≤ G.degree w)
    (contacts : ∀ w ∈ (Q.support.toFinsetᶜ : Finset V), ∀ i : Fin Q.support.length,
      G.Adj Q.support[i.val] w → i ∈ marks) :
    G.IsClique ((Q.support.toFinsetᶜ : Finset V) : Set V) := by
  classical
  let E := (Q.support.toFinsetᶜ : Finset V)
  let A := marks.image (fun i => Q.support[i.val])
  have small : A.card ≤ marks.card := card_image_le
  intro w hw v hv ne
  change w ∈ E at hw
  change v ∈ E at hv
  let candidates := E.erase w ∪ A
  have included : G.neighborFinset w ⊆ candidates := by
    intro x hx
    have edge := (G.mem_neighborFinset _ _).mp hx
    by_cases h : x ∈ E
    · exact mem_union_left _ (mem_erase.mpr ⟨edge.ne.symm,h⟩)
    have member : x ∈ Q.support := by simpa [E] using h
    obtain ⟨i,hi,value⟩ := List.mem_iff_getElem.mp member
    let pos : Fin Q.support.length := ⟨i,hi⟩
    have marked := contacts w hw pos (by simpa [pos,value] using edge.symm)
    exact mem_union_right _ (mem_image.mpr ⟨pos,marked,value⟩)
  have cap := card_union_le (E.erase w) A
  have erased := card_erase_add_one hw
  have large := high w hw
  rw [←G.card_neighborFinset_eq_degree] at large
  change E.card+marks.card ≤ k+1 at fits
  have all : G.neighborFinset w = candidates :=
    eq_of_subset_of_card_le included (by change candidates.card ≤ _ at cap; omega)
  apply (G.mem_neighborFinset _ _).mp
  rw [all]
  exact mem_union_left _ (mem_erase.mpr ⟨ne.symm,hv⟩)
variable [Nontrivial V]
end Graph189ExteriorGap
end
-- Source module Graph189UpstreamBondy
section
namespace OMA.BondyK
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
lemma chain_sub {R : V → V → Prop} {l l₁ : List V} (h : l.IsChain R) (hs : l₁ <:+: l) :
    l₁.IsChain R := by
  obtain ⟨s, t, rfl⟩ := hs
  exact (List.isChain_append.mp (List.isChain_append.mp h).1).2.1
lemma chain_pre {R : V → V → Prop} {l l₁ : List V} (h : l.IsChain R) (hs : l₁ <+: l) :
    l₁.IsChain R := by
  obtain ⟨t, rfl⟩ := hs
  exact (List.isChain_append.mp h).1
def ABP (G : SimpleGraph V) (A B : Finset V) (l : List V) : Prop :=
  l.Nodup ∧ l.IsChain G.Adj ∧ (∃ a ∈ A, l.head? = some a) ∧ (∃ b ∈ B, l.getLast? = some b)
def Sep (G : SimpleGraph V) (A B S : Finset V) : Prop :=
  ∀ l, ABP G A B l → ∃ x ∈ l, x ∈ S
lemma getLast?_app_cons (p q : List V) (y : V) :
    (p ++ y :: q).getLast? = (y :: q).getLast? := by
  rw [List.getLast?_append, List.getLast?_cons]; rfl
lemma erase_loops {R : V → V → Prop} : ∀ l : List V, l.IsChain R →
    ∃ l' : List V, l'.Nodup ∧ l'.IsChain R ∧ l'.head? = l.head? ∧
      l'.getLast? = l.getLast? ∧ ∀ z ∈ l', z ∈ l
  | [], _ => ⟨[], List.nodup_nil, List.isChain_nil, rfl, rfl, fun _ h => h⟩
  | z :: t, h => by
    obtain ⟨t', hnd, hch, hhd, hlast, hsub⟩ := erase_loops t (List.isChain_cons.mp h).2
    by_cases hz : z ∈ t'
    · obtain ⟨u, w, rfl⟩ := List.append_of_mem hz
      have ht : t ≠ [] := by
        rintro rfl; exact absurd (hsub z (by simp)) (by simp)
      obtain ⟨c, hc⟩ : ∃ c, t.getLast? = some c := by
        cases h' : t.getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp h') ht
        | some c => exact ⟨c, rfl⟩
      refine ⟨z :: w, hnd.sublist (List.sublist_append_right u _), hch.right_of_append, rfl,
        ?_, ?_⟩
      · rw [getLast?_app_cons] at hlast
        rw [hlast, hc, List.getLast?_cons, hc]; rfl
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub a (by simp [ha]))
    · refine ⟨z :: t', List.nodup_cons.mpr ⟨hz, hnd⟩,
        hch.cons (fun y hy => (List.isChain_cons.mp h).1 y (by rw [← hhd]; exact hy)), rfl,
        by rw [List.getLast?_cons, List.getLast?_cons, hlast], ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hsub a ha)
lemma sep_chain {A B S : Finset V} (hS : Sep G A B S) {l : List V}
    (hch : l.IsChain G.Adj) (hA : ∃ a ∈ A, l.head? = some a)
    (hB : ∃ b ∈ B, l.getLast? = some b) : ∃ z ∈ l, z ∈ S := by
  obtain ⟨l', hnd, hch', hhd, hlast, hsub⟩ := erase_loops l hch
  obtain ⟨z, hz, hzS⟩ := hS l' ⟨hnd, hch', by rw [hhd]; exact hA, by rw [hlast]; exact hB⟩
  exact ⟨z, hsub z hz, hzS⟩
lemma abp_mono {H : SimpleGraph V} (hle : H ≤ G) {A B : Finset V} {l : List V}
    (h : ABP H A B l) : ABP G A B l :=
  ⟨h.1, h.2.1.imp (fun _ _ h => hle h), h.2.2⟩
lemma abp_reverse {A B : Finset V} {l : List V} (h : ABP G A B l) : ABP G B A l.reverse := by
  obtain ⟨hnd, hch, ⟨a, ha, hha⟩, ⟨b, hb, hlb⟩⟩ := h
  exact ⟨List.nodup_reverse.mpr hnd, List.isChain_reverse.mpr (hch.imp fun _ _ h => h.symm),
    ⟨b, hb, by simpa using hlb⟩, ⟨a, ha, by simpa using hha⟩⟩
lemma sep_reverse {A B S : Finset V} (h : Sep G A B S) : Sep G B A S := fun l hl => by
  obtain ⟨z, hz, hzS⟩ := h l.reverse (abp_reverse hl)
  exact ⟨z, List.mem_reverse.mp hz, hzS⟩
lemma exists_bad {R R' : V → V → Prop} : ∀ l : List V, l.IsChain R → ¬ l.IsChain R' →
    ∃ p u v q, l = p ++ u :: v :: q ∧ R u v ∧ ¬ R' u v
  | [], _, h' => absurd List.isChain_nil h'
  | [a], _, h' => absurd (List.isChain_singleton a) h'
  | a :: b :: t, h, h' => by
    rw [List.isChain_cons_cons] at h
    by_cases hab : R' a b
    · have : ¬ (b :: t).IsChain R' := fun hc => h' (List.isChain_cons_cons.mpr ⟨hab, hc⟩)
      obtain ⟨p, u, v, q, hl, h1, h2⟩ := exists_bad (b :: t) h.2 this
      exact ⟨a :: p, u, v, q, by rw [hl]; rfl, h1, h2⟩
    · exact ⟨[], a, b, t, rfl, h.1, hab⟩
lemma chain_del {H : SimpleGraph V} {x y : V}
    (hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(x, y))
    {l : List V} (hl : l.IsChain G.Adj) (hy : y ∉ l ∨ x ∉ l) : l.IsChain H.Adj :=
  hl.imp_of_mem_imp fun u v hu hv huv => (hH u v).mpr ⟨huv, fun he => by
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 h2 <;> tauto⟩
lemma nodup_aux {p q : List V} {a b : V} (h : (p ++ a :: b :: q).Nodup) : b ∉ p ++ [a] := by
  intro hb
  rw [List.nodup_append] at h
  rcases List.mem_append.mp hb with hb | hb
  · exact h.2.2 b hb b (by simp) rfl
  · have := List.nodup_cons.mp h.2.1
    simp at hb; subst hb; exact this.1 (by simp)
lemma nodup_aux2 {p q : List V} {a b : V} (h : (p ++ a :: b :: q).Nodup) : a ∉ b :: q :=
  (List.nodup_cons.mp (List.nodup_append.mp h).2.1).1
lemma abp_of_prefix {A B : Finset V} {m l : List V} (hp : m <+: l) (hnd : l.Nodup)
    (hA : ∃ a ∈ A, l.head? = some a) (hch : m.IsChain G.Adj)
    (hB : ∃ b ∈ B, m.getLast? = some b) : ABP G A B m := by
  refine ⟨hnd.sublist hp.sublist, hch, ?_, hB⟩
  obtain ⟨t, rfl⟩ := hp
  obtain ⟨b, -, hb⟩ := hB
  obtain ⟨a, ha, hha⟩ := hA
  cases m with
  | nil => simp at hb
  | cons c m => exact ⟨a, ha, by simpa using hha⟩
lemma sep_last {A X : Finset V} : Sep G A X X := fun l hl => by
  obtain ⟨b, hb, hlb⟩ := hl.2.2.2
  exact ⟨b, List.mem_of_getLast? hlb, hb⟩
lemma sep_of_pre {H : SimpleGraph V} {A B X T : Finset V}
    (hpre : ∀ l, ABP G A B l → ∃ m, m <+: l ∧ ABP H A X m) (hT : Sep H A X T) :
    Sep G A B T := fun l hl => by
  obtain ⟨m, hm, hmX⟩ := hpre l hl
  obtain ⟨z, hz, hzT⟩ := hT m hmX
  exact ⟨z, hm.subset hz, hzT⟩
lemma sep_of_suf {H : SimpleGraph V} {A B Y T : Finset V}
    (hsuf : ∀ l, ABP G A B l → ∃ m, m <:+ l ∧ ABP H Y B m) (hT : Sep H Y B T) :
    Sep G A B T := fun l hl => by
  obtain ⟨m, hm, hmX⟩ := hsuf l hl
  obtain ⟨z, hz, hzT⟩ := hT m hmX
  exact ⟨z, hm.subset hz, hzT⟩
lemma exists_first (P : V → Prop) : ∀ l : List V, (∃ z ∈ l, P z) →
    ∃ l1 z l2, l = l1 ++ z :: l2 ∧ P z ∧ ∀ w ∈ l1, ¬ P w
  | [], h => by simp at h
  | a :: t, h => by
    by_cases ha : P a
    · exact ⟨[], a, t, rfl, ha, by simp⟩
    · obtain ⟨z, hz, hPz⟩ := h
      have : ∃ z ∈ t, P z := by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact absurd hPz ha
        · exact ⟨z, hz, hPz⟩
      obtain ⟨l1, z', l2, rfl, h1, h2⟩ := exists_first P t this
      exact ⟨a :: l1, z', l2, rfl, h1, by simp [ha]; exact h2⟩
lemma exists_last (P : V → Prop) (l : List V) (h : ∃ z ∈ l, P z) :
    ∃ l1 z l2, l = l1 ++ z :: l2 ∧ P z ∧ ∀ w ∈ l2, ¬ P w := by
  obtain ⟨l1, z, l2, hl, h1, h2⟩ := exists_first P l.reverse (by simpa using h)
  refine ⟨l2.reverse, z, l1.reverse, ?_, h1, by simpa using h2⟩
  rw [← List.reverse_reverse l, hl]; simp
lemma trim {A B : Finset V} {l : List V} (hl : ABP G A B l) :
    ∃ l', ABP G A B l' ∧ (∀ x ∈ l'.tail, x ∉ A) ∧ (∀ x ∈ l'.dropLast, x ∉ B) ∧
      ∀ x ∈ l', x ∈ l := by
  obtain ⟨hnd, hch, ⟨a, ha, hha⟩, ⟨b, hb, hlb⟩⟩ := hl
  obtain ⟨l1, b', l2, rfl, hb', hl1⟩ :=
    exists_first (· ∈ B) l ⟨b, List.mem_of_getLast? hlb, hb⟩
  have hmA : ∃ z ∈ l1 ++ [b'], z ∈ A := by
    refine ⟨a, ?_, ha⟩
    rcases l1 with _ | ⟨c, l1'⟩
    · simp at hha; simp [hha]
    · simp at hha; simp [hha]
  obtain ⟨m1, a', m2, hm, ha', hm2⟩ := exists_last (· ∈ A) (l1 ++ [b']) hmA
  have hL : l1 ++ b' :: l2 = m1 ++ (a' :: m2) ++ l2 := by
    rw [← hm]; simp
  have hinf : a' :: m2 <:+: l1 ++ b' :: l2 := ⟨m1, l2, hL.symm⟩
  refine ⟨a' :: m2, ⟨hnd.sublist hinf.sublist, chain_sub hch hinf, ⟨a', ha', rfl⟩,
    ⟨b', hb', ?_⟩⟩, hm2, ?_, fun z hz => hinf.subset hz⟩
  · rw [← getLast?_app_cons m1, ← hm]; simp
  · have : l1 = m1 ++ (a' :: m2).dropLast := by
      rw [← List.dropLast_append_cons, ← hm, List.dropLast_concat]
    intro z hz
    exact hl1 z (by rw [this]; exact List.mem_append_right _ hz)
lemma trim_family {A B : Finset V} {k : ℕ} {P : Fin k → List V} (hP : ∀ i, ABP G A B (P i))
    (hd : ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j) :
    ∃ P' : Fin k → List V, (∀ i, ABP G A B (P' i) ∧ (∀ x ∈ (P' i).tail, x ∉ A) ∧
        (∀ x ∈ (P' i).dropLast, x ∉ B)) ∧ ∀ i j, i ≠ j → ∀ x ∈ P' i, x ∉ P' j := by
  choose P' h1 h2 h3 h4 using fun i => trim (hP i)
  exact ⟨P', fun i => ⟨h1 i, h2 i, h3 i⟩,
    fun i j hij x hx hx' => hd i j hij x (h4 i x hx) (h4 j x hx')⟩
lemma base {A B : Finset V} {k : ℕ} (hE : ∀ u v, ¬ G.Adj u v)
    (hsep : ∀ S, Sep G A B S → k ≤ S.card) :
    ∃ P : Fin k → List V, (∀ i, ABP G A B (P i)) ∧ ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j := by
  have hk : k ≤ (A ∩ B).card := hsep _ (fun l hl => by
    obtain ⟨hnd, hch, ⟨a, ha, hha⟩, ⟨b, hb, hlb⟩⟩ := hl
    obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hha
    cases t with
    | nil =>
      simp at hlb
      exact ⟨a, by simp, Finset.mem_inter.mpr ⟨ha, by rw [hlb]; exact hb⟩⟩
    | cons c t => exact absurd (List.isChain_cons_cons.mp hch).1 (hE a c))
  let e := (A ∩ B).equivFin.symm
  refine ⟨fun i => [(e (Fin.castLE hk i)).1], fun i => ⟨List.nodup_singleton _,
    List.isChain_singleton _, ⟨_, (Finset.mem_inter.mp (e _).2).1, rfl⟩,
    ⟨_, (Finset.mem_inter.mp (e _).2).2, rfl⟩⟩, ?_⟩
  intro i j hij x hx hx'
  simp only [List.mem_singleton] at hx hx'
  exact hij (Fin.castLE_injective hk (e.injective (Subtype.ext (hx.symm.trans hx'))))
lemma pre {H : SimpleGraph V} {x y : V}
    (hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(x, y))
    {A B S : Finset V} (hSH : Sep H A B S) {q : List V} (hq : (y :: q).IsChain H.Adj)
    (hqB : ∃ b ∈ B, (y :: q).getLast? = some b) (hqS : ∀ z ∈ y :: q, z ∉ S)
    {l : List V} (hl : ABP G A B l) : ∃ m, m <+: l ∧ ABP H A (insert x S) m := by
  obtain ⟨hnd, hch, hA, hB⟩ := hl
  have key : ∀ l1, l1 <+: l → l1.IsChain H.Adj → (∃ z ∈ l1, z ∈ S) →
      ∃ m, m <+: l ∧ ABP H A (insert x S) m := by
    rintro l1 hp hc ⟨z, hz, hzS⟩
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hz
    have hp' : s ++ [z] <+: s ++ z :: t := ⟨t, by simp⟩
    exact ⟨s ++ [z], hp'.trans hp, abp_of_prefix (hp'.trans hp) hnd hA (chain_pre hc hp')
      ⟨z, Finset.mem_insert_of_mem hzS, by simp⟩⟩
  by_cases hl : l.IsChain H.Adj
  · exact key l (List.prefix_refl l) hl (sep_chain hSH hl hA hB)
  · obtain ⟨p, u, v, q', rfl, huv, hnuv⟩ := exists_bad l hch hl
    have he : s(u, v) = s(x, y) := by
      by_contra hne; exact hnuv ((hH u v).mpr ⟨huv, hne⟩)
    have hp : p ++ [u] <+: p ++ u :: v :: q' := ⟨v :: q', by simp⟩
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1 h2
      exact ⟨p ++ [u], hp, abp_of_prefix hp hnd hA
        (chain_del hH (chain_pre hch hp) (Or.inl (nodup_aux hnd)))
        ⟨u, Finset.mem_insert_self _ _, by simp⟩⟩
    · subst h1 h2
      have hc : (p ++ [u]).IsChain H.Adj :=
        chain_del hH (chain_pre hch hp) (Or.inr (nodup_aux hnd))
      by_cases hm : ∃ z ∈ p ++ [u], z ∈ S
      · exact key _ hp hc hm
      · exfalso
        push_neg at hm
        obtain ⟨z, hz, hzS⟩ := sep_chain hSH (l := p ++ u :: q)
          (List.isChain_split.mpr ⟨hc, hq⟩) (by simpa using hA)
          (by rw [getLast?_app_cons]; exact hqB)
        rcases List.mem_append.mp hz with hz | hz
        · exact hm z (List.mem_append_left _ hz) hzS
        · exact hqS z hz hzS
lemma suf {H : SimpleGraph V} {x y : V}
    (hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(x, y))
    {A B S : Finset V} (hSH : Sep H A B S) {p : List V} (hp : (p ++ [x]).IsChain H.Adj)
    (hpA : ∃ a ∈ A, (p ++ [x]).head? = some a) (hpS : ∀ z ∈ p ++ [x], z ∉ S)
    {l : List V} (hl : ABP G A B l) : ∃ m, m <:+ l ∧ ABP H (insert y S) B m := by
  have hH' : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(y, x) := by
    intro u v; rw [Sym2.eq_swap (a := y)]; exact hH u v
  have e : x :: p.reverse = (p ++ [x]).reverse := by simp
  obtain ⟨m, hm, hmA⟩ := pre (x := y) (y := x) (q := p.reverse) hH' (sep_reverse hSH)
    (by rw [e]; exact List.isChain_reverse.mpr (hp.imp fun _ _ h => h.symm))
    (by rw [e, List.getLast?_reverse]; exact hpA)
    (fun z hz => hpS z (by rw [e] at hz; simp at hz ⊢; tauto)) (abp_reverse hl)
  exact ⟨m.reverse, List.reverse_prefix.mp (by simpa using hm), by simpa using abp_reverse hmA⟩
lemma mem_tail_of {c d : List V} {v z : V} (hz : z ∈ d) : z ∈ (c ++ v :: d).tail := by
  cases c <;> simp [hz]
lemma glue {H : SimpleGraph V} (hle : H ≤ G) {x y : V} (hxy : G.Adj x y) {A B S : Finset V}
    (hx : x ∉ S) (hy : y ∉ S) (hSH : Sep H A B S) {k : ℕ} (hk : S.card + 1 = k)
    {P Q : Fin k → List V}
    (hP : ∀ i, ABP H A (insert x S) (P i) ∧ ∀ z ∈ (P i).dropLast, z ∉ insert x S)
    (hPd : ∀ i j, i ≠ j → ∀ z ∈ P i, z ∉ P j)
    (hQ : ∀ j, ABP H (insert y S) B (Q j) ∧ ∀ z ∈ (Q j).tail, z ∉ insert y S)
    (hQd : ∀ i j, i ≠ j → ∀ z ∈ Q i, z ∉ Q j) :
    ∃ R : Fin k → List V, (∀ i, ABP G A B (R i)) ∧ ∀ i j, i ≠ j → ∀ z ∈ R i, z ∉ R j := by
  have hxy' : x ≠ y := G.ne_of_adj hxy
  choose lt hltX hlt using fun i => (hP i).1.2.2.2
  choose hd hhdY hhd using fun j => (hQ j).1.2.2.1
  have hPdec : ∀ i, ∃ a, P i = a ++ [lt i] := fun i => List.getLast?_eq_some_iff.mp (hlt i)
  have hQdec : ∀ j, ∃ d, Q j = hd j :: d := fun j => List.head?_eq_some_iff.mp (hhd j)
  have hltmem : ∀ i, lt i ∈ P i := fun i => List.mem_of_getLast? (hlt i)
  have hhdmem : ∀ j, hd j ∈ Q j := fun j => List.mem_of_head? (hhd j)
  have hPS : ∀ i, ∀ z ∈ P i, z ∈ S → z = lt i := by
    intro i z hz hzS
    obtain ⟨a, ha⟩ := hPdec i
    rw [ha] at hz
    rcases List.mem_append.mp hz with h | h
    · exact absurd (Finset.mem_insert_of_mem hzS)
        ((hP i).2 z (by rw [ha, List.dropLast_concat]; exact h))
    · simpa using h
  have hQS : ∀ j, ∀ z ∈ Q j, z ∈ S → z = hd j := by
    intro j z hz hzS
    obtain ⟨d, hd'⟩ := hQdec j
    rw [hd'] at hz
    rcases List.mem_cons.mp hz with h | h
    · exact h
    · exact absurd (Finset.mem_insert_of_mem hzS) ((hQ j).2 z (by rw [hd']; exact h))
  have meet : ∀ i j, ∀ v ∈ P i, v ∈ Q j → v ∈ S := by
    intro i j v hvP hvQ
    by_contra hvS
    obtain ⟨a, b, hab⟩ := List.append_of_mem hvP
    obtain ⟨c, d, hcd⟩ := List.append_of_mem hvQ
    have h1 : (a ++ [v]).IsChain H.Adj := chain_pre (hP i).1.2.1 ⟨b, by rw [hab]; simp⟩
    have h2 : (v :: d).IsChain H.Adj := (hQ j).1.2.1.suffix ⟨c, hcd.symm⟩
    obtain ⟨a0, ha0, hha0⟩ := (hP i).1.2.2.1
    obtain ⟨b0, hb0, hlb0⟩ := (hQ j).1.2.2.2
    obtain ⟨z, hz, hzS⟩ := sep_chain hSH (List.isChain_split.mpr ⟨h1, h2⟩)
      ⟨a0, ha0, by rw [hab] at hha0; simpa using hha0⟩
      ⟨b0, hb0, by rw [hcd, getLast?_app_cons] at hlb0; rw [getLast?_app_cons]; exact hlb0⟩
    rcases List.mem_append.mp hz with hz | hz
    · exact (hP i).2 z (by rw [hab, List.dropLast_append_cons]; exact List.mem_append_left _ hz)
        (Finset.mem_insert_of_mem hzS)
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact hvS hzS
      · exact (hQ j).2 z (by rw [hcd]; exact mem_tail_of hz) (Finset.mem_insert_of_mem hzS)
  have hdinj : Function.Injective hd := by
    intro j j' h
    by_contra hne
    exact hQd j j' hne (hd j) (hhdmem j) (h ▸ hhdmem j')
  have hY : (insert y S).card = k := by rw [Finset.card_insert_of_notMem hy, hk]
  have hsurj : ∀ w ∈ insert y S, ∃ j, hd j = w := by
    have himg : Finset.univ.image hd = insert y S := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw
        exact hhdY j
      · rw [Finset.card_image_of_injective _ hdinj, Finset.card_univ, Fintype.card_fin, hY]
    intro w hw
    rw [← himg] at hw
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hw
    exact ⟨j, hj⟩
  obtain ⟨f, hf⟩ : ∃ f : V → V, f = fun v => if v = x then y else v := ⟨_, rfl⟩
  have hfx : f x = y := by simp [hf]
  have hfS : ∀ v, v ≠ x → f v = v := by intro v hv; simp [hf, hv]
  have hltS : ∀ i, lt i ≠ x → lt i ∈ S := fun i h =>
    (Finset.mem_insert.mp (hltX i)).resolve_left h
  have hfY : ∀ i, f (lt i) ∈ insert y S := by
    intro i
    by_cases h : lt i = x
    · rw [h, hfx]; exact Finset.mem_insert_self _ _
    · rw [hfS _ h]; exact Finset.mem_insert_of_mem (hltS i h)
  choose σ hσ using fun i => hsurj _ (hfY i)
  have hσinj : Function.Injective σ := by
    intro i i' h
    have h1 : f (lt i) = f (lt i') := by rw [← hσ i, ← hσ i', h]
    have h2 : lt i = lt i' := by
      by_cases ha : lt i = x <;> by_cases hb : lt i' = x
      · rw [ha, hb]
      · rw [ha, hfx, hfS _ hb] at h1; exact absurd (h1 ▸ hltS i' hb) hy
      · rw [hb, hfx, hfS _ ha] at h1; exact absurd (h1.symm ▸ hltS i ha) hy
      · rwa [hfS _ ha, hfS _ hb] at h1
    by_contra hne
    exact hPd i i' hne _ (hltmem i) (h2 ▸ hltmem i')
  obtain ⟨R, hR⟩ : ∃ R : Fin k → List V, R = fun i =>
      if lt i = x then P i ++ Q (σ i) else P i ++ (Q (σ i)).tail := ⟨_, rfl⟩
  have memR : ∀ i z, z ∈ R i → z ∈ P i ∨ z ∈ Q (σ i) := by
    intro i z hz
    rw [hR] at hz
    simp only at hz
    split_ifs at hz
    · exact List.mem_append.mp hz
    · rcases List.mem_append.mp hz with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_of_mem_tail h)
  have hRabp : ∀ i, ABP G A B (R i) := by
    intro i
    obtain ⟨a, ha⟩ := hPdec i
    obtain ⟨d, hd'⟩ := hQdec (σ i)
    have hPch : (P i).IsChain G.Adj := (hP i).1.2.1.imp fun _ _ h => hle h
    have hQch : (Q (σ i)).IsChain G.Adj := (hQ (σ i)).1.2.1.imp fun _ _ h => hle h
    have hPnd := (hP i).1.1
    have hQnd := (hQ (σ i)).1.1
    obtain ⟨a0, ha0, hha0⟩ := (hP i).1.2.2.1
    obtain ⟨b0, hb0, hlb0⟩ := (hQ (σ i)).1.2.2.2
    rw [ha] at hPch hPnd hha0
    rw [hd'] at hQch hQnd hlb0
    by_cases hx' : lt i = x
    · have hdy : hd (σ i) = y := by rw [hσ i, hx', hfx]
      have hRi : R i = a ++ [lt i] ++ hd (σ i) :: d := by
        rw [hR]; simp only [if_pos hx']; rw [ha, hd']
      rw [hRi]
      refine ⟨?_, ?_, ⟨a0, ha0, by simpa using hha0⟩,
        ⟨b0, hb0, by rw [getLast?_app_cons]; exact hlb0⟩⟩
      · rw [List.nodup_append]
        refine ⟨hPnd, hQnd, ?_⟩
        rintro z hz z' hz' rfl
        have hzS := meet i (σ i) z (by rw [ha]; exact hz) (by rw [hd']; exact hz')
        have := hPS i z (by rw [ha]; exact hz) hzS
        exact hx (by rw [← hx', ← this]; exact hzS)
      · refine hPch.append hQch ?_
        intro u hu w hw
        simp at hu hw
        rw [← hu, ← hw, hx', hdy]; exact hxy
    · have hdl : hd (σ i) = lt i := by rw [hσ i, hfS _ hx']
      have hRi : R i = a ++ lt i :: d := by
        rw [hR]; simp only [if_neg hx']; rw [ha, hd', hdl]; simp
      rw [hdl] at hQch hQnd hlb0
      rw [hRi]
      refine ⟨?_, List.isChain_split.mpr ⟨hPch, hQch⟩, ⟨a0, ha0, by simpa using hha0⟩,
        ⟨b0, hb0, by rw [getLast?_app_cons]; exact hlb0⟩⟩
      have e : a ++ lt i :: d = (a ++ [lt i]) ++ d := by simp
      rw [e, List.nodup_append]
      refine ⟨hPnd, (List.nodup_cons.mp hQnd).2, ?_⟩
      rintro z hz z' hz' rfl
      have hzQ : z ∈ Q (σ i) := by rw [hd', hdl]; exact List.mem_cons_of_mem _ hz'
      have hzS := meet i (σ i) z (by rw [ha]; exact hz) hzQ
      have := hQS (σ i) z hzQ hzS
      rw [hdl] at this
      exact (List.nodup_cons.mp hQnd).1 (this ▸ hz')
  refine ⟨R, hRabp, ?_⟩
  have cross : ∀ i i', i ≠ i' → ∀ z ∈ P i, z ∉ Q (σ i') := by
    intro i i' hii' z h1 h2
    have hzS := meet i (σ i') z h1 h2
    have e1 := hPS i z h1 hzS
    have e2 := hQS (σ i') z h2 hzS
    have hne : lt i ≠ x := fun h => hx (by rw [← h, ← e1]; exact hzS)
    have : hd (σ i) = hd (σ i') := by rw [hσ i, hfS _ hne, ← e1, e2]
    exact hii' (hσinj (hdinj this))
  intro i i' hii' z hz hz'
  rcases memR i z hz with h1 | h1 <;> rcases memR i' z hz' with h2 | h2
  · exact hPd i i' hii' z h1 h2
  · exact cross i i' hii' z h1 h2
  · exact cross i' i (Ne.symm hii') z h2 h1
  · exact hQd (σ i) (σ i') (fun h => hii' (hσinj h)) z h1 h2
lemma step {H : SimpleGraph V} {x y : V} (hle : H ≤ G) (hxy : G.Adj x y)
    (hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(x, y))
    (ih : ∀ (A B : Finset V) (k : ℕ), (∀ S, Sep H A B S → k ≤ S.card) →
      ∃ P : Fin k → List V, (∀ i, ABP H A B (P i)) ∧ ∀ i j, i ≠ j → ∀ z ∈ P i, z ∉ P j)
    {A B : Finset V} {k : ℕ} (hsep : ∀ S, Sep G A B S → k ≤ S.card)
    {S : Finset V} (hSH : Sep H A B S) (hSk : S.card < k)
    {p q : List V} (hl0 : ABP G A B (p ++ x :: y :: q)) (hav : ∀ z ∈ p ++ x :: y :: q, z ∉ S) :
    ∃ P : Fin k → List V, (∀ i, ABP G A B (P i)) ∧ ∀ i j, i ≠ j → ∀ z ∈ P i, z ∉ P j := by
  obtain ⟨hnd, hch, hA, hB⟩ := hl0
  have hx : x ∉ S := hav x (by simp)
  have hy : y ∉ S := hav y (by simp)
  have hp : p ++ [x] <+: p ++ x :: y :: q := ⟨y :: q, by simp⟩
  have hs : y :: q <:+ p ++ x :: y :: q := ⟨p ++ [x], by simp⟩
  have hpch : (p ++ [x]).IsChain H.Adj :=
    chain_del hH (chain_pre hch hp) (Or.inl (nodup_aux hnd))
  have hqch : (y :: q).IsChain H.Adj :=
    chain_del hH (hch.suffix hs) (Or.inr (nodup_aux2 hnd))
  have hpre : ∀ l, ABP G A B l → ∃ m, m <+: l ∧ ABP H A (insert x S) m := fun l hl =>
    pre hH hSH hqch (by rw [← getLast?_app_cons p]; simpa using hB)
      (fun z hz => hav z (by simp at hz ⊢; tauto)) hl
  have hsuf : ∀ l, ABP G A B l → ∃ m, m <:+ l ∧ ABP H (insert y S) B m := fun l hl =>
    suf hH hSH hpch (by simpa using hA) (fun z hz => hav z (by simp at hz ⊢; tauto)) hl
  have hXk : k ≤ (insert x S).card := hsep _ (sep_of_pre hpre sep_last)
  have hk : S.card + 1 = k := by rw [Finset.card_insert_of_notMem hx] at hXk; omega
  obtain ⟨P, hP, hPd⟩ := ih A (insert x S) k (fun T hT => hsep T (sep_of_pre hpre hT))
  obtain ⟨Q, hQ, hQd⟩ := ih (insert y S) B k (fun T hT => hsep T (sep_of_suf hsuf hT))
  obtain ⟨P', hP', hP'd⟩ := trim_family hP hPd
  obtain ⟨Q', hQ', hQ'd⟩ := trim_family hQ hQd
  exact glue hle hxy hx hy hSH hk (fun i => ⟨(hP' i).1, (hP' i).2.2⟩) hP'd
    (fun j => ⟨(hQ' j).1, (hQ' j).2.1⟩) hQ'd
theorem menger_aux (G : SimpleGraph V) : ∀ (A B : Finset V) (k : ℕ),
    (∀ S, Sep G A B S → k ≤ S.card) →
    ∃ P : Fin k → List V, (∀ i, ABP G A B (P i)) ∧ ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j := by
  induction G using WellFoundedLT.induction with
  | _ G ih =>
  intro A B k hsep
  by_cases hE : ∃ x y, G.Adj x y
  swap
  · push_neg at hE; exact base hE hsep
  obtain ⟨x, y, hxy⟩ := hE
  obtain ⟨H, hHdef⟩ : ∃ H, H = G.deleteEdges {s(x, y)} := ⟨_, rfl⟩
  have hH : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(x, y) := by
    intro u v; rw [hHdef, deleteEdges_adj]; simp
  have hle : H ≤ G := hHdef ▸ deleteEdges_le _
  have hlt : H < G := lt_of_le_of_ne hle (fun h => ((hH x y).mp (by rw [h]; exact hxy)).2 rfl)
  by_cases hc : ∀ S, Sep H A B S → k ≤ S.card
  · obtain ⟨P, hP, hPd⟩ := ih H hlt A B k hc
    exact ⟨P, fun i => abp_mono hle (hP i), hPd⟩
  · push_neg at hc
    obtain ⟨S, hSH, hSk⟩ := hc
    have hnG : ¬ Sep G A B S := fun h => absurd (hsep S h) (by omega)
    simp only [Sep, not_forall, not_exists, not_and] at hnG
    obtain ⟨l0, hl0, hav⟩ := hnG
    have hnH : ¬ l0.IsChain H.Adj := fun hc => by
      obtain ⟨z, hz, hzS⟩ := hSH l0 ⟨hl0.1, hc, hl0.2.2⟩; exact hav z hz hzS
    obtain ⟨p, u, v, q, rfl, huv, hnuv⟩ := exists_bad l0 hl0.2.1 hnH
    have he : s(u, v) = s(x, y) := by
      by_contra hne; exact hnuv ((hH u v).mpr ⟨huv, hne⟩)
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hl0 hav
    · exact step hle hxy hH (ih H hlt) hsep hSH hSk hl0 hav
    · exact step hle hxy.symm (fun a b => by rw [hH a b, Sym2.eq_swap (a := x) (b := y)])
        (ih H hlt) hsep hSH hSk hl0 hav
theorem menger [DecidableRel G.Adj] (A B : Finset V) (k : ℕ)
    (hsep : ∀ S : Finset V, (∀ l, ABP G A B l → ∃ x ∈ l, x ∈ S) → k ≤ S.card) :
    ∃ P : Fin k → List V, (∀ i, ABP G A B (P i)) ∧
      ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j := by
  exact menger_aux G A B k hsep
theorem menger_trim [DecidableRel G.Adj] (A B : Finset V) (k : ℕ)
    (hsep : ∀ S : Finset V, (∀ l, ABP G A B l → ∃ x ∈ l, x ∈ S) → k ≤ S.card) :
    ∃ P : Fin k → List V, (∀ i, ABP G A B (P i) ∧ (∀ x ∈ (P i).tail, x ∉ A) ∧
        (∀ x ∈ (P i).dropLast, x ∉ B)) ∧
      ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j := by
  obtain ⟨P, hP, hPd⟩ := menger A B k hsep
  exact trim_family hP hPd
variable {c : ℕ} {f : ℕ → V}
variable {H : Finset V}
end OMA.BondyK
end
-- Source module Graph189ConnectivityDegree
section
open SimpleGraph Finset
namespace Graph189CutSides
variable {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem connectivity_le_degree (z : V) : G.vertexConnectivity ≤ G.degree z := by
  classical
  let S := G.neighborFinset z
  have sz : S.card=G.degree z := G.card_neighborFinset_eq_degree z
  have convention : G.vertexConnectivity ≤ Fintype.card V-1 := by
    unfold vertexConnectivity
    rw [if_neg (not_le.mpr (Fintype.one_lt_card (α:=V)))]
    exact Nat.sInf_le ⟨univ.erase z,by simp,Or.inr (by simp)⟩
  by_contra! fail
  have conn := connected_after_smaller_deletion (G:=G) S (sz ▸ fail)
  let W := {v : V | v ∉ S}
  let z' : W := ⟨z, show z ∉ G.neighborFinset z by simp⟩
  have card : 1 < Fintype.card W := by
    have same : W = ((Sᶜ : Finset V) : Set V) := by ext v; simp [W]
    rw [Fintype.card_congr (Equiv.setCongr same)]
    change 1 < Fintype.card (Sᶜ : Finset V)
    rw [Fintype.card_coe,Finset.card_compl]
    omega
  let _ : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp card
  obtain ⟨w,edge⟩ := conn.preconnected.exists_adj_of_nontrivial z'
  exact w.property ((G.mem_neighborFinset z w.val).mpr edge)
end Graph189CutSides
end
-- Source module Graph189ParentConnectivity
section
open SimpleGraph Finset
namespace Graph189ParentConnectivity
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem two_of_deletions (hc : G.Connected) (order : 3 ≤ Fintype.card V)
    (deletion : ∀ z : V, (G.induce {v : V | v≠z}).Connected) : 2 ≤ G.vertexConnectivity := by
  classical
  let M : Set ℕ := {j | ∃ S : Finset V, S.card=j ∧
    (¬(G.induce ((S : Set V)ᶜ)).Connected ∨ S.card=Fintype.card V-1)}
  have h : G.vertexConnectivity=sInf M := by
    unfold vertexConnectivity
    rw [if_neg (by omega : ¬Fintype.card V≤1)]
  obtain ⟨z⟩ := hc.nonempty
  have ex : M.Nonempty := ⟨_,univ.erase z,rfl,Or.inr (by simp)⟩
  rw [h]
  obtain ⟨T,sz,bad|full⟩ := Nat.sInf_mem ex
  · by_contra! small
    apply bad
    change (G.induce {v : V | v∉T}).Connected
    by_cases empty : T=∅
    · subst T
      rw [show {v : V | v∉(∅ : Finset V)}=Set.univ by ext; simp]
      exact hc.map G.induceUnivIso.symm.toHom G.induceUnivIso.symm.surjective
    obtain ⟨v,rfl⟩ := card_eq_one.mp (show T.card=1 by
      have := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
      omega)
    rw [show {w : V | w∉({v} : Finset V)}={w : V | w≠v} by ext; simp]
    exact deletion v
  · omega
end Graph189ParentConnectivity
end
-- Source module Graph189TwoExteriorLinks
section
open SimpleGraph Finset Graph189ExteriorGap
namespace Graph189TwoExteriorLinks
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {x y : V}
structure Arm (p : G.Walk x y) (W : Finset V) where
  mark : Fin p.support.length
  root : V
  inside : root∈W
  port : V
  contact : G.Adj port p.support[mark.val]
  route : G.Walk root port
  simple : route.IsPath
  off : ∀ v∈route.support, v∉p.support
  away : ∀ v∈route.support.tail, v∉W
theorem arm_of_list (p : G.Walk x y) {W : Finset V}
    (apart : ∀ v∈W, v∉p.support) {l : List V}
    (h : OMA.BondyK.ABP G W p.support.toFinset l ∧
      (∀ v∈l.tail, v∉W) ∧ (∀ v∈l.dropLast,v∉p.support.toFinset)) :
    ∃ a : Arm p W, (∀ v∈a.route.support, v∈l) ∧ p.support[a.mark.val]∈l := by
  obtain ⟨⟨nd,ch,⟨r,hr,first⟩,⟨b,hb,last⟩⟩,tail,lastOff⟩ := h
  have ne : l≠[] := by intro e; simp [e] at first
  have split : l=l.dropLast++[b] := by
    rw [List.getLast?_eq_getLast_of_ne_nil ne,Option.some.injEq] at last
    rw [←last,List.dropLast_append_getLast]
  let M := l.dropLast
  have mne : M≠[] := by
    intro eq
    change l.dropLast=[] at eq
    rw [split,eq] at first
    simp only [List.nil_append,List.head?_cons,Option.some.injEq] at first
    exact apart r hr (first ▸ List.mem_toFinset.mp hb)
  have hd : M.head mne=r := by
    have e : l=M++[b] := split
    rw [e,List.head?_append,List.head?_eq_some_head mne] at first
    simpa using first
  have dc := nd
  have cc := ch
  change l=M++[b] at split
  rw [split] at dc cc
  have subch := (List.isChain_append.mp cc).1
  let q := Walk.ofSupport M mne subch
  have supp : q.support=M := Walk.support_ofSupport mne subch
  let j : Fin p.support.length := ⟨p.support.idxOf b,List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp hb)⟩
  have mark : p.support[j.val]=b := List.getElem_idxOf j.isLt
  have touch : G.Adj (M.getLast mne) p.support[j.val] := by
    rw [mark]
    exact (List.isChain_append.mp cc).2.2 _ (List.getLast?_eq_getLast_of_ne_nil mne) _ rfl
  let a : Arm p W := {
    mark := j
    root := M.head mne
    inside := hd ▸ hr
    port := M.getLast mne
    contact := touch
    route := q
    simple := Walk.IsPath.mk' (by rw [supp]; exact dc.of_append_left)
    off := by
      intro v hv hit
      rw [supp] at hv
      exact lastOff v hv (List.mem_toFinset.mpr hit)
    away := by
      intro v hv
      rw [supp] at hv
      apply tail
      rw [split,List.tail_append_of_ne_nil mne]
      exact List.mem_append_left _ hv }
  refine ⟨a,?_,?_⟩
  · intro v hv
    change v∈q.support at hv
    rw [supp] at hv
    rw [split]
    exact List.mem_append_left _ hv
  · change p.support[j.val]∈l
    rw [mark]
    exact List.mem_of_getLast? last
omit [DecidableEq V] in
private theorem Arm.start {p : G.Walk x y} {W : Finset V} (a : Arm p W)
    (outside : ∀ v∈W, v∉p.support) {b : V} (q : G.Walk a.root b) (hq : q.IsPath)
    (uses : ∀ v∈q.support, v∈W) :
    (a.route.reverse.append q).IsPath ∧
      ∀ v∈(a.route.reverse.append q).support, v∉p.support := by
  constructor
  · apply Walk.IsPath.mk'
    rw [Walk.support_append_eq_support_dropLast_append,Walk.support_reverse,List.dropLast_reverse]
    apply List.Nodup.append (by simpa using a.simple.support_nodup.tail) hq.support_nodup
    intro u hu hv
    exact a.away u (List.mem_reverse.mp hu) (uses u hv)
  · intro v hv
    rcases (Walk.mem_support_append_iff _ _).mp hv with ha|hb
    · exact a.off v (by simpa using ha)
    · exact outside v (uses v hb)
omit [DecidableEq V] in
theorem ordered_positions {p : G.Walk x y} (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    {W : Finset V} (outside : ∀ v∈W, v∉p.support)
    (a b : Arm p W) (before : a.mark < b.mark)
    (distinct : ∀ v∈a.route.support, v∉b.route.support) {m t : ℕ}
    (start : ∀ r∈W, ∃ u, ∃ q : G.Walk r u, q.IsPath ∧ m ≤ q.support.length ∧ ∀ v∈q.support,v∈W)
    (join : ∀ r∈W, ∀ s∈W, r≠s → ∃ q : G.Walk r s, q.IsPath ∧ t ≤ q.support.length ∧ ∀ v∈q.support,v∈W) :
    m ≤ a.mark.val ∧ a.mark.val+1+t ≤ b.mark.val ∧ b.mark.val+1+m ≤ p.support.length := by
  obtain ⟨_,q1,h1,len1,W1⟩ := start a.root a.inside
  obtain ⟨h1',off1⟩ := a.start outside q1 h1 W1
  obtain ⟨_,q2,h2,len2,W2⟩ := start b.root b.inside
  obtain ⟨h2',off2⟩ := b.start outside q2 h2 W2
  have localDis {i j} (q : G.Walk i j) (h : ∀ v∈q.support,v∉p.support) :
      List.Disjoint q.support p.support := List.disjoint_left.mpr h
  have l := prefix_of_detour p hp longest a.mark (a.route.reverse.append q1).reverse h1'.reverse
    (by
      apply List.disjoint_left.mpr
      intro v hv
      rw [Walk.support_reverse,List.mem_reverse] at hv
      exact off1 v hv) a.contact
  have r := suffix_of_detour p hp longest b.mark _ h2' (localDis _ off2) b.contact.symm
  have diff : a.root≠b.root := by
    intro eq
    apply distinct _ a.route.start_mem_support
    rw [eq]
    exact b.route.start_mem_support
  obtain ⟨q,hq,len,mem⟩ := join a.root a.inside b.root b.inside diff
  obtain ⟨path,dis⟩ := a.start outside q hq mem
  let T := (a.route.reverse.append q).append b.route
  have pathT : T.IsPath := by
    apply Walk.IsPath.mk'
    rw [show T=(a.route.reverse.append q).append b.route from rfl,Walk.support_append]
    apply List.Nodup.append path.support_nodup b.simple.support_nodup.tail
    intro u hu hv
    rcases (Walk.mem_support_append_iff _ _).mp hu with ha|hh
    · exact distinct u (by simpa using ha) (List.mem_of_mem_tail hv)
    · exact b.away u hv (mem u hh)
  have disT : List.Disjoint T.support p.support := by
    apply List.disjoint_left.mpr
    intro v hv
    rcases (Walk.mem_support_append_iff _ _).mp hv with h|h
    · exact dis v h
    · exact b.off v h
  have inner := interval_of_detour p hp longest a.mark b.mark before T pathT disT a.contact.symm b.contact
  have plen := p.length_support
  simp only [T,Walk.length_support,Walk.length_append,Walk.length_reverse] at l r inner len1 len2 len
  exact ⟨by omega,by omega,by omega⟩
theorem arms [Fintype V] [Nontrivial V] [DecidableRel G.Adj]
    (p : G.Walk x y) (hp : p.IsPath) (W : Finset V) (outside : ∀ v∈W,v∉p.support)
    (count : ℕ) (conn : count ≤ G.vertexConnectivity) (wide : count ≤ W.card) (longP : count ≤ p.support.length) :
    ∃ A : Fin count→Arm p W, Function.Injective (fun i => (A i).mark) ∧
      ∀ i j, i≠j → ∀ v∈(A i).route.support,v∉(A j).route.support := by
  classical
  let P := p.support.toFinset
  have szP : count ≤ P.card := by
    rw [show P=p.support.toFinset from rfl,List.toFinset_card_of_nodup hp.support_nodup]
    exact longP
  obtain ⟨L,hL,separate⟩ := OMA.BondyK.menger_trim (G:=G) W P count (by
    intro S separates
    by_contra! small
    have leftover (T : Finset V) (big : count ≤ T.card) : ∃ v∈T,v∉S := by
      by_contra! inc
      have := card_le_card (show T⊆S from inc)
      omega
    obtain ⟨r,hr,rS⟩ := leftover W wide
    obtain ⟨b,hb,bS⟩ := leftover P szP
    obtain ⟨q,hq⟩ := (Graph189CutSides.connected_after_smaller_deletion (G:=G) S (small.trans_le conn)).exists_isPath
      (⟨r,rS⟩ : {v : V | v∉S}) ⟨b,bS⟩
    obtain ⟨v,hv,vs⟩ := separates (q.support.map Subtype.val) ⟨hq.support_nodup.map Subtype.val_injective,
      (List.isChain_map Subtype.val).mpr q.isChain_adj_support,
      ⟨r,hr,by rw [←q.cons_tail_support,List.map_cons,List.head?_cons]⟩,
      ⟨b,hb,by rw [List.getLast?_map,List.getLast?_eq_getLast_of_ne_nil q.support_ne_nil,q.getLast_support]; rfl⟩⟩
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hv
    exact v.property vs)
  choose A included ends using fun i => arm_of_list p outside (hL i)
  refine ⟨A,?_,fun i j ne v hi hj => separate i j ne v (included i v hi) (included j v hj)⟩
  intro i j eq
  by_contra ne
  apply separate i j ne _ (ends i)
  change (A i).mark=(A j).mark at eq
  simpa only [eq] using ends j
theorem path_of_routes [Fintype V] [Nontrivial V] [DecidableRel G.Adj]
    (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (conn : 2 ≤ G.vertexConnectivity) (W : Finset V) (outside : ∀ v∈W,v∉p.support)
    (wide : 2 ≤ W.card) (longP : 2 ≤ p.support.length) {m t : ℕ}
    (start : ∀ r∈W, ∃ u, ∃ q : G.Walk r u, q.IsPath ∧ m ≤ q.support.length ∧ ∀ v∈q.support,v∈W)
    (join : ∀ r∈W, ∀ s∈W, r≠s → ∃ q : G.Walk r s, q.IsPath ∧ t ≤ q.support.length ∧ ∀ v∈q.support,v∈W) :
    2*m+t+2 ≤ p.support.length := by
  classical
  obtain ⟨A,inj,separate⟩ := arms p hp W outside 2 conn wide longP
  let a := A 0
  let b := A 1
  have dis := separate 0 1 (by decide)
  have diff : a.mark≠b.mark := fun eq => (show (0:Fin 2)≠1 by decide) (inj eq)
  rcases lt_or_gt_of_ne diff with ab|ba
  · obtain ⟨l,mid,r⟩ := ordered_positions hp longest outside a b ab dis start join
    omega
  · obtain ⟨l,mid,r⟩ := ordered_positions hp longest outside b a ba (fun v hb ha => dis v ha hb) start join
    omega
theorem cycle_routes {r : V} (C : G.Walk r r) (hc : C.IsCycle) :
    let W := C.support.toFinset
    C.length ≤ W.card ∧
    (∀ a∈W, ∃ u, ∃ q : G.Walk a u, q.IsPath ∧ C.length ≤ q.support.length ∧ ∀ v∈q.support,v∈W) ∧
    (∀ a∈W, ∀ b∈W, a≠b → ∃ q : G.Walk a b, q.IsPath ∧ (C.length+1)/2+1 ≤ q.support.length ∧ ∀ v∈q.support,v∈W) := by
  classical
  let W := C.support.toFinset
  have width : C.length ≤ W.card := by
    have sub : C.support.tail.toFinset⊆W := by
      intro v hv
      exact List.mem_toFinset.mpr (List.mem_of_mem_tail (List.mem_toFinset.mp hv))
    have h := card_le_card sub
    rw [List.toFinset_card_of_nodup hc.support_nodup,List.length_tail,C.length_support] at h
    omega
  have contains (a : V) (ha : a∈W) (v : V) (hv : v∈(C.rotate a (List.mem_toFinset.mp ha)).support) :
      v∈W := List.mem_toFinset.mpr ((C.mem_support_rotate_iff a _).mp hv)
  have start (a : V) (ha : a∈W) :
      ∃ u, ∃ q : G.Walk a u, q.IsPath ∧ C.length ≤ q.support.length ∧ ∀ v∈q.support, v∈W := by
    let R := C.rotate a (List.mem_toFinset.mp ha)
    have rc : R.IsCycle := hc.rotate _
    have l : R.length=C.length := C.length_rotate _ _
    have h := R.length_dropLast_add_one rc.not_nil
    refine ⟨_,R.dropLast,rc.isPath_dropLast,by rw [Walk.length_support]; omega,?_⟩
    intro v hv
    apply contains a ha
    rw [Walk.support_dropLast rc.not_nil] at hv
    exact List.dropLast_subset _ hv
  have pair (a : V) (ha : a∈W) (b : V) (hb : b∈W) (diff : a≠b) :
      ∃ q : G.Walk a b, q.IsPath ∧ (C.length+1)/2+1 ≤ q.support.length ∧ ∀ v∈q.support,v∈W := by
    let R := C.rotate a (List.mem_toFinset.mp ha)
    have rc : R.IsCycle := hc.rotate _
    have on : b∈R.support := (C.mem_support_rotate_iff a _).mpr (List.mem_toFinset.mp hb)
    let L := R.takeUntil b on
    let T := R.dropUntil b on
    have split : L.append T=R := R.take_spec on
    have cycle : (L.append T).IsCycle := split ▸ rc
    have lp : L.IsPath := rc.isPath_takeUntil on
    have tp : T.IsPath := cycle.isPath_of_append_right (L.not_nil_of_ne diff)
    have lengths : L.length+T.length=C.length := by
      rw [←Walk.length_append,split]
      exact C.length_rotate _ _
    by_cases large : (C.length+1)/2 ≤ L.length
    · exact ⟨L,lp,by rw [L.length_support]; omega,fun v hv =>
        contains a ha v (R.support_takeUntil_subset_support on hv)⟩
    · exact ⟨T.reverse,tp.reverse,by rw [Walk.length_support,Walk.length_reverse]; omega,fun v hv =>
        contains a ha v (R.support_dropUntil_subset_support on (by simpa using hv))⟩
  exact ⟨width,start,pair⟩
theorem path_of_cycle [Fintype V] [Nontrivial V] [DecidableRel G.Adj]
    (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (conn : 2 ≤ G.vertexConnectivity) {r : V} (C : G.Walk r r) (hc : C.IsCycle)
    (outside : ∀ v∈C.support,v∉p.support) :
    2*C.length+(C.length+1)/2+3 ≤ p.support.length := by
  classical
  let W := C.support.toFinset
  obtain ⟨width,start,pair⟩ := cycle_routes C hc
  change C.length ≤ W.card at width
  obtain ⟨_,q,hq,ql,_⟩ := start r (List.mem_toFinset.mpr C.start_mem_support)
  have mx := longest q hq
  have hq' := q.length_support
  have hp' := p.length_support
  have three := hc.three_le_length
  have ord := path_of_routes p hp longest conn W (fun v hv => outside v (List.mem_toFinset.mp hv))
    (by omega) (by omega) start pair
  omega
theorem order_of_cycle [Fintype V] [Nontrivial V] [DecidableRel G.Adj]
    (p : G.Walk x y) (hp : p.IsPath)
    (longest : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (conn : 2 ≤ G.vertexConnectivity) {r : V} (C : G.Walk r r) (hc : C.IsCycle)
    (outside : ∀ v∈C.support,v∉p.support) :
    3*C.length+(C.length+1)/2+3 ≤ Fintype.card V := by
  classical
  have n := card_outside_add_path p hp C.support.toFinset (fun v hv => outside v (List.mem_toFinset.mp hv))
  have width := (cycle_routes C hc).1
  have l := path_of_cycle p hp longest conn C hc outside
  omega
end Graph189TwoExteriorLinks
end
-- Source module Graph189TwoCutSingleton
section
open SimpleGraph Finset Graph189ExteriorGap
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189TwoCutSingleton
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem joined {a b c d : V} (p : G.Walk a b) (hp : p.IsPath)
    (q : G.Walk c d) (hq : q.IsPath) (edge : G.Adj b c)
    (apart : List.Disjoint p.support q.support) :
    ∃ r : G.Walk a d, r.IsPath ∧ r.support=p.support++q.support := by
  let r := p.append (.cons edge q)
  have eq : r.support=p.support++q.support := by simp [r,Walk.support_append]
  exact ⟨r,Walk.IsPath.mk' (eq ▸ hp.support_nodup.append hq.support_nodup apart),eq⟩
end Graph189TwoCutSingleton
end
-- Source module Graph189EndpointPivotCount
section
open SimpleGraph Finset Graph189ExteriorGap
namespace Graph189EndpointPivotCount
variable {V : Type*} {G : SimpleGraph V} {a b : V}
theorem gap [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj] (p : G.Walk a b) (hp : p.IsPath)
    (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (i j : ℕ) (ij : i < j) (valid : j ≤ p.length) (chord : G.Adj a (p.getVert j))
    {r s : V} (q : G.Walk r s) (hq : q.IsPath) (outside : List.Disjoint q.support p.support)
    (contact : G.Adj (p.getVert i) r) : i+1+q.support.length ≤ j := by
  let l := (p.take i).reverse
  let t := p.drop j
  have left {v : V} (h : v∈l.support) : v∈p.support.take (i+1) := by
    simpa [l,Walk.support_take] using h
  have right {v : V} (h : v∈t.support) : v∈p.support.drop j := by
    simpa [t,Walk.drop_support_eq_support_drop_min,Nat.min_eq_left valid] using h
  have dis : List.Disjoint l.support t.support := by
    have nd : (p.support.take (i+1)++p.support.drop (i+1)).Nodup := by simpa using hp.support_nodup
    apply List.disjoint_left.mpr
    intro v hv ht
    exact List.disjoint_left.mp nd.disjoint (left hv) ((List.drop_sublist_drop_left _ ij).subset (right ht))
  obtain ⟨core,pc,sc⟩ := Graph189TwoCutSingleton.joined l (hp.take i).reverse t (hp.drop j) chord dis
  have apart : List.Disjoint q.reverse.support core.support := by
    rw [Walk.support_reverse,sc,List.disjoint_left]
    intro v hv hc
    apply List.disjoint_left.mp outside (List.mem_reverse.mp hv)
    exact (List.mem_append.mp hc).elim (fun h => (List.take_subset _ _) (left h))
      (fun h => (List.drop_subset _ _) (right h))
  obtain ⟨full,pf,sf⟩ := Graph189TwoCutSingleton.joined q.reverse hq.reverse core pc contact.symm apart
  have bound := mx full pf
  have n := full.length_support
  rw [sf,sc,List.length_append,List.length_append,Walk.support_reverse,List.length_reverse] at n
  have ll : l.support.length=i+1 := by
    simp [l,Walk.length_support,Walk.take_length,Nat.min_eq_left (show i ≤ p.length by omega)]
  have rr : t.support.length=p.length-j+1 := by
    simp [t,Walk.length_support,Nat.min_eq_left valid]
    omega
  omega
theorem degree [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj] (p : G.Walk a b) (hp : p.IsPath)
    (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (i j k : ℕ) (ipos : 0 < i) (mid : i+5 ≤ j) (jk : j+5 ≤ k)
    (room : k+5 ≤ p.support.length) (short : p.support.length≤21)
    (miss : ∀ t, t∈({i,j,k} : Finset ℕ) → ¬G.Adj a (p.getVert t))
    (tail : ∀ t, t∈({i,j,k} : Finset ℕ) →
      ∃ u v, ∃ q : G.Walk u v, q.IsPath ∧ List.Disjoint q.support p.support ∧
        G.Adj (p.getVert t) u ∧ 4 ≤ q.support.length) :
    G.degree a≤5 := by
  classical
  let A := Ico i (i+5)
  let B := Ico j (j+5)
  let C := Ico k (k+5)
  let D := insert 0 (A∪B∪C)
  let N := (range p.support.length).filter (fun t => G.Adj a (p.getVert t))
  have avoid (t : ℕ) (ht : t∈({i,j,k} : Finset ℕ)) (z : ℕ) (hz : z∈Ico t (t+5)) (zr : z∈N) : False := by
    have edge := (mem_filter.mp zr).2
    have pos := mem_Ico.mp hz
    by_cases eq : t=z
    · exact miss t ht (eq ▸ edge)
    obtain ⟨u,v,q,hq,out,contact,len⟩ := tail t ht
    have valid := mem_range.mp (mem_filter.mp zr).1
    have pl := p.length_support
    have h := gap p hp mx t z (by omega) (by omega) edge q hq out contact
    omega
  have dis : Disjoint D N := by
    apply Finset.disjoint_left.mpr
    intro z dz nz
    rcases mem_insert.mp dz with rfl|d
    · simpa using (mem_filter.mp nz).2
    rcases mem_union.mp d with ab|c
    · rcases mem_union.mp ab with a|b
      · exact avoid i (by simp) z a nz
      · exact avoid j (by simp) z b nz
    · exact avoid k (by simp) z c nz
  have distinct (u v : ℕ) (uv : u+5 ≤ v) : Disjoint (Ico u (u+5)) (Ico v (v+5)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have l := mem_Ico.mp hx
    have r := mem_Ico.mp hy
    omega
  have sz : D.card=16 := by
    have ab : Disjoint A B := distinct i j mid
    have ac : Disjoint A C := distinct i k (by omega)
    have bc : Disjoint B C := distinct j k jk
    have zero : 0∉A∪B∪C := by simp [A,B,C,show i≠0 by omega,show j≠0 by omega,show k≠0 by omega]
    rw [show D=insert 0 (A∪B∪C) from rfl,card_insert_of_notMem zero,
      card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨ac,bc⟩),card_union_of_disjoint ab]
    simp [A,B,C]
  have cover : D∪N⊆range p.support.length := by
    intro v hv
    rcases mem_union.mp hv with d|n
    · apply mem_range.mpr
      rcases mem_insert.mp d with rfl|e
      · omega
      rcases mem_union.mp e with ab|c
      · rcases mem_union.mp ab with a|b
        · have := (mem_Ico.mp a).2; omega
        · have := (mem_Ico.mp b).2; omega
      · have := (mem_Ico.mp c).2; omega
    · exact (mem_filter.mp n).1
  have count := card_le_card cover
  rw [card_union_of_disjoint dis,sz,card_range] at count
  have all : G.neighborFinset a⊆N.image p.getVert := by
    intro v hv
    have e := (G.mem_neighborFinset _ _).mp hv
    have on : v∈p.support := by
      by_contra absent
      have h := mx (p.cons e.symm) (Walk.IsPath.mk' (by simp [absent,hp.support_nodup]))
      simp at h
    obtain ⟨t,ht,eq⟩ := List.mem_iff_getElem.mp on
    have eq' : p.getVert t=v := (get_at p ht).symm.trans eq
    exact mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_range.mpr ht,by rwa [eq']⟩,eq'⟩
  have upper := (card_le_card all).trans (card_image_le (f:=p.getVert))
  rw [G.card_neighborFinset_eq_degree] at upper
  omega
end Graph189EndpointPivotCount
end
-- Source module Graph189EndpointShell
section
open SimpleGraph Finset Graph189ExteriorGap
namespace Graph189EndpointShell
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a b : V}
theorem no_mark (p : G.Walk a b) (hp : p.IsPath)
    (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    {u v : V} (uo : u∉p.support) (vo : v∉p.support) (edge : G.Adj u v)
    (quota : (univ.filter (fun x => G.dist u x=2)).card≤
        (contactPositions p u).card+(contactPositions p v).card)
    (early : ∀ t, t∈contactPositions p u ∨ t∈contactPositions p v → 2 ≤ t)
    {i : ℕ} (mi : i∈contactPositions p u) : ¬G.Adj a (p.getVert i) := by
  classical
  let A := contactPositions p u
  let B := contactPositions p v
  let T := crossIndices A B
  obtain ⟨count,shell⟩ := cross_position_witnesses p hp mx uo vo edge
  change T.card=A.card+B.card at count
  have positive (i : ℕ) (hi : i∈T) : 0 < i := by
    rcases mem_union.mp hi with h|h
    · rcases mem_union.mp h with h|h
      · obtain ⟨s,hs,rfl⟩ := mem_image.mp h
        have := early s (Or.inl hs)
        omega
      · obtain ⟨s,_,rfl⟩ := mem_image.mp h
        omega
    · have := early i (Or.inr (mem_sdiff.mp h).1)
      omega
  have inj : Set.InjOn p.getVert (T : Set ℕ) := by
    intro i hi j hj e
    have left := (shell i hi).1
    have right := (shell j hj).1
    have len := p.length_support
    exact hp.getVert_injOn (by change i ≤ p.length; omega) (by change j ≤ p.length; omega) e
  have no : a∉T.image p.getVert := by
    intro h
    obtain ⟨i,hi,e⟩ := mem_image.mp h
    have pos := positive i hi
    have valid := (shell i hi).1
    have len := p.length_support
    have eq : p.getVert i=p.getVert 0 := by simpa using e
    have zero := hp.getVert_injOn (by change i ≤ p.length; omega) (by change 0 ≤ p.length; omega) eq
    omega
  intro hit
  have du : u≠a := fun eq => uo (eq ▸ p.start_mem_support)
  have missing : ¬G.Adj u a := by
    intro adj
    have h := mx (p.cons adj) (Walk.IsPath.mk' (by simp [uo,hp.support_nodup]))
    simp at h
  have dist := two_step_metric du missing ((mem_contactPositions p u i).mp mi).2.symm hit
  have subset : insert a (T.image p.getVert)⊆univ.filter (fun x => G.dist u x=2) := by
    intro x hx
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hx with rfl|t
    · exact dist
    obtain ⟨i,hi,rfl⟩ := mem_image.mp t
    exact (shell i hi).2
  have bound := (card_le_card subset).trans quota
  rw [card_insert_of_notMem no,card_image_of_injOn inj,count] at bound
  change A.card+B.card+1 ≤ A.card+B.card at bound
  omega
end Graph189EndpointShell
end
-- Source module Graph189RotationExterior
section
open Finset SimpleGraph
namespace Graph189RotationExterior
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
private theorem neighbors_in_prefix {x y : V} (p : G.Walk x y) (hp : p.IsPath)
    (maximal : ∀ {a b}, ∀ r : G.Walk a b, r.IsPath → r.length ≤ p.length)
    {L : ℕ} (two : 2 ≤ L) (short : ∀ v (q : G.Walk v v), q.IsCycle → q.length ≤ L) :
    G.neighborFinset x ⊆ (p.support.take L).toFinset := by
  intro v hv
  have edge := (G.mem_neighborFinset _ _).mp hv
  have mem : v ∈ p.support := by
    by_contra miss
    have bound := maximal (p.cons edge.symm) (Walk.IsPath.mk' (by simp [miss,hp.support_nodup]))
    simp at bound
  apply List.mem_toFinset.mpr
  apply (List.mem_take_iff_idxOf_lt mem).mpr
  by_contra! far
  let T := p.takeUntil v mem
  have len : L ≤ T.length := by rwa [p.length_takeUntil mem]
  have cycle : (T.cons edge.symm).IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_,by simp only [Walk.length_cons]; omega⟩
    rw [Walk.tail_cons]
    exact (Walk.isPath_copy _ _ _).mpr (hp.takeUntil mem)
  have bound := short v _ cycle
  simp only [Walk.length_cons] at bound
  omega
omit [Fintype V] [DecidableRel G.Adj] in
private theorem rotate {x y : V} (p : G.Walk x y) (hp : p.IsPath) {i L : ℕ}
    (inside : i+1 < p.support.length) (near : i+1 ≤ L)
    (pivot : G.Adj x (p.getVert (i+1))) :
    ∃ b, ∃ r : G.Walk (p.getVert i) b, r.IsPath ∧ r.length=p.length ∧
      (r.support.take L).toFinset=(p.support.take L).toFinset := by
  let A := p.support.take (i+1)
  let B := p.support.drop (i+1)
  have split : p.support=A++B := (List.take_append_drop _ _).symm
  have size : A.length=i+1 := by
    change (p.support.take (i+1)).length=i+1
    exact List.length_take_of_le (by omega)
  have last : A.getLast?=some (p.getVert i) := by
    have nearI : i < p.support.length := by omega
    rw [←Graph189ExteriorGap.get_at p nearI]
    exact (congrArg List.getLast? (List.take_succ_eq_append_getElem (l:=p.support) (i:=i) nearI)).trans
      List.getLast?_concat
  have first : A.head?=some x := by
    simp only [A,List.head?_take,show i+1≠0 by omega,if_false]
    rw [List.head?_eq_some_head p.support_ne_nil,p.head_support]
  have startB : B.head?=some (p.getVert (i+1)) := by
    simp only [B,List.head?_drop,List.getElem?_eq_getElem inside,Graph189ExteriorGap.get_at]
  let S := A.reverse++B
  have chain := p.isChain_adj_support
  have nd := hp.support_nodup
  rw [split] at chain nd
  have chainR : A.reverse.IsChain G.Adj := List.isChain_reverse.mpr
    (chain.left_of_append.imp (fun _ _ edge => edge.symm))
  have chainS : S.IsChain G.Adj := by
    apply chainR.append chain.right_of_append
    intro v hv w hw
    rw [List.getLast?_reverse, first] at hv
    rw [startB] at hw
    exact (Option.mem_some_iff.mp hv) ▸ (Option.mem_some_iff.mp hw) ▸ pivot
  have ndS : S.Nodup := List.Nodup.append (by simpa using nd.of_append_left) nd.of_append_right
    (by simpa using nd.disjoint)
  have headS : S.head?=some (p.getVert i) := by simp [S,List.head?_append,last]
  have sNe : S≠[] := by intro empty; simp [empty] at headS
  let r := Walk.ofSupport S sNe chainS
  have supp : r.support=S := Walk.support_ofSupport sNe chainS
  have start : S.head sNe=p.getVert i := by rw [List.head?_eq_some_head sNe] at headS; simpa using headS
  have path : r.IsPath := Walk.IsPath.mk' (by rwa [supp])
  have len : r.length=p.length := by
    have lhs := r.length_support
    have rhs := p.length_support
    rw [supp] at lhs
    rw [split] at rhs
    simp only [S,List.length_append,List.length_reverse] at lhs rhs
    omega
  have sets : (S.take L).toFinset=(p.support.take L).toFinset := by
    have le : A.length ≤ L := size.trans_le near
    have rev : A.reverse.length ≤ L := by simpa using le
    rw [split]
    simp only [S,List.take_append,List.take_of_length_le le,List.take_of_length_le rev,List.length_reverse]
    simp
  exact ⟨_,r.copy start rfl,(Walk.isPath_copy _ _ _).mpr path,by simpa using len,by simpa [supp] using sets⟩
theorem degree_window_at {x y : V} (p : G.Walk x y) (hp : p.IsPath)
    (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    {d L : ℕ} (two : 2 ≤ L) (degree : d ≤ G.degree x)
    (short : ∀ v (q : G.Walk v v), q.IsCycle → q.length ≤ L) :
    ∃ B E : Finset V, d ≤ E.card ∧ E⊆B ∧ B.card ≤ L ∧
      ∀ v∈E, G.neighborFinset v⊆B := by
  classical
  let B := (p.support.take L).toFinset
  let N := G.neighborFinset x
  let idx (v : V) := p.support.idxOf v
  let prev (v : V) := p.getVert (idx v-1)
  let E := N.image prev
  have initial : N ⊆ B := neighbors_in_prefix p hp mx two short
  have mem {v : V} (hv : v ∈ N) : v ∈ p.support := List.mem_of_mem_take (List.mem_toFinset.mp (initial hv))
  have range {v : V} (hv : v ∈ N) : idx v < p.support.length := List.idxOf_lt_length_iff.mpr (mem hv)
  have value {v : V} (hv : v ∈ N) : p.getVert (idx v)=v :=
    (Graph189ExteriorGap.get_at p (range hv)).symm.trans (List.getElem_idxOf (range hv))
  have pos {v : V} (hv : v ∈ N) : 0 < idx v := by
    by_contra! zero
    have eq := value hv
    rw [show idx v=0 by omega,Walk.getVert_zero] at eq
    exact ((G.mem_neighborFinset _ _).mp hv).ne eq
  have near {v : V} (hv : v ∈ N) : idx v < L :=
    (List.mem_take_iff_idxOf_lt (mem hv)).mp (List.mem_toFinset.mp (initial hv))
  have inj : Set.InjOn prev (N : Set V) := by
    intro a ha b hb eq
    have pa := pos ha
    have pb := pos hb
    have ra := range ha
    have rb := range hb
    have := p.length_support
    have same : idx a-1=idx b-1 := hp.getVert_injOn
      (by change idx a-1 ≤ p.length; omega) (by change idx b-1 ≤ p.length; omega) eq
    have index : idx a=idx b := by omega
    exact (value ha).symm.trans ((congrArg p.getVert index).trans (value hb))
  have enough : d ≤ E.card := by
    change d ≤ (N.image prev).card
    rw [card_image_of_injOn inj]
    exact degree.trans_eq (G.card_neighborFinset_eq_degree x).symm
  have sub : E ⊆ B := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    let j := idx w-1
    have jw : j < p.support.length := by have := range hw; dsimp [j]; omega
    have jl : j < L := by have := near hw; dsimp [j]; omega
    apply List.mem_toFinset.mpr
    apply List.mem_take_iff_getElem.mpr
    exact ⟨j,lt_min jl jw, Graph189ExteriorGap.get_at p jw⟩
  have constrained (v : V) (hv : v ∈ E) : G.neighborFinset v ⊆ B := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    have pp := pos hw
    have len := range hw
    have small := near hw
    have step : idx w-1+1=idx w := by omega
    obtain ⟨b,r,hr,eq,same⟩ := rotate p hp (i:=idx w-1) (L:=L) (by omega) (by omega)
      (by rw [step,value hw]; exact (G.mem_neighborFinset _ _).mp hw)
    have mx' {a b} (s : G.Walk a b) (hs : s.IsPath) : s.length ≤ r.length := (mx s hs).trans_eq eq.symm
    have bound := neighbors_in_prefix r hr mx' two short
    rw [same] at bound
    exact bound
  have lengthB : B.card ≤ L := (List.toFinset_card_le _).trans (List.length_take_le _ _)
  exact ⟨B,E,enough,sub,lengthB,constrained⟩
end Graph189RotationExterior
end
-- Source module Graph189OrdinaryRotationWindow
section
open Finset SimpleGraph Graph189ExteriorGap Graph189ExteriorDegreeCycle
namespace Graph189OrdinaryRotationWindow
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem of_cycle_cap {x y : V} (p : G.Walk x y) (hp : p.IsPath)
    (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    {k d L : ℕ} (original : G.secondSmallestDegree=k)
    (positive : 0 < d) (rounding : 2*d ≤ k+1) (two : 2 ≤ L)
    (bounded : ∀ {r}, ∀ C : G.Walk r r, C.IsCycle → (∀ v∈C.support,v∉p.support) → C.length ≤ L)
    (minimum : ∀ v, 3 ≤ G.degree v) (quota : ∀ v, (univ.filter (fun w => G.dist v w=2)).card ≤ k)
    {highVertex : V} (omitted : highVertex∉p.support) (large : k ≤ G.degree highVertex) :
    let E := p.support.toFinsetᶜ
    let J := G.induce (E : Set V)
    (∀ a : E, k ≤ G.degree a.val → d ≤ J.degree a) ∧
    ∃ B R : Finset E, d ≤ R.card ∧ R⊆B ∧ B.card ≤ L ∧ ∀ v∈R,J.neighborFinset v⊆B := by
  classical
  let E := p.support.toFinsetᶜ
  let J := G.induce (E : Set V)
  let emb := Embedding.induce (G:=G) (E : Set V)
  have off (a : E) : a.val∉p.support := fun hit => (mem_compl.mp a.property) (List.mem_toFinset.mpr hit)
  have unique (a b : V) (aLow : G.degree a < k) (bLow : G.degree b < k) : a=b := by
    by_contra ne
    have pair := OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) a b ne
    omega
  have degree (a : E) (hi : k ≤ G.degree a.val) : d ≤ J.degree a := by
    have lower := (high_exterior_half p hp mx (off a) (quota _) hi minimum unique).2
    have eq : J.degree a=(G.neighborFinset a.val \ p.support.toFinset).card := by
      rw [degree_induce_filter]
      congr 1
      ext v
      simp [E]
    omega
  have short (a : E) (c : J.Walk a a) (hc : c.IsCycle) : c.length ≤ L := by
    have bound := bounded (c.map emb.toHom) (hc.map emb.injective) (fun v hv => by
      rw [Walk.support_map] at hv
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
      exact off w)
    simpa only [Walk.length_map] using bound
  let h : E := ⟨highVertex,mem_compl.mpr fun mem => omitted (List.mem_toFinset.mp mem)⟩
  obtain ⟨a,b,q,hq,maxQ⟩ := Graph189ThreeRegularMinimum.longest_path (G:=J) h
  have positive : 0 < q.length := by
    have dh := degree h large
    obtain ⟨w,e⟩ := card_pos.mp (show 0<(J.neighborFinset h).card by
      rw [J.card_neighborFinset_eq_degree]
      omega)
    have edge := (J.mem_neighborFinset _ _).mp e
    have length := maxQ edge.toWalk edge.isPath_toWalk
    rw [edge.length_toWalk] at length
    omega
  have ab : a≠b := by
    intro eq
    subst b
    have zero := (Walk.isPath_iff_nil.mp hq).length_eq_zero
    omega
  have endpoints := OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) a.val b.val
    (fun e => ab (Subtype.ext e))
  have win : ∃ B R : Finset E, d ≤ R.card ∧ R⊆B ∧ B.card ≤ L ∧ ∀ v∈R,J.neighborFinset v⊆B := by
    rcases endpoints with ha|hb
    · exact Graph189RotationExterior.degree_window_at q hq maxQ two (degree a (by omega)) short
    · apply Graph189RotationExterior.degree_window_at q.reverse hq.reverse _ two (degree b (by omega)) short
      intro u v r hr
      simpa using maxQ r hr
  exact ⟨degree,win⟩
end Graph189OrdinaryRotationWindow
end
-- Source module Graph189SixFullPorts
section
open SimpleGraph Finset Graph189ExteriorGap
namespace Graph189SixFullPorts
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem initial {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (W D : Finset V) (size : W.card=4) (rank : 3 ≤ D.card) (sub : D⊆W)
    (off : ∀ w∈W,w∉p.support) (clique : G.IsClique (W : Set V))
    (bound : ∀ u∈D, ∀ v, G.Adj u v → v∉W → v∈p.support)
    (high : ∀ u∈D, 6 ≤ G.degree u) (quota : ∀ v, (univ.filter (fun z => G.dist v z=2)).card≤6)
    (order : Fintype.card V≤25) : G.degree a≤5 := by
  classical
  let H := G.induce (W : Set V)
  have top : H=⊤ := by
    ext u v
    constructor
    · intro e
      exact e.ne
    · intro e
      exact clique u.property v.property (fun eq => e (Subtype.ext eq))
  have path {u v : V} (uw : u∈W) (vw : v∈W) (ne : u≠v) : ExteriorRoute p u v 4 := by
    let X : W := ⟨u,uw⟩
    let Y : W := ⟨v,vw⟩
    obtain ⟨q,hq⟩ : ∃ q : H.Walk X Y, q.IsHamiltonian := by
      rw [top]
      exact Graph189TerminalLeafClosure.complete_prescribed _ _ (fun h => ne (congrArg Subtype.val h))
    simpa only [size] using route_of_induced_hamilton p W off hq
  have tail {u : V} (uw : u∈W) : ∃ v, ExteriorRoute p u v 4 := by
    obtain ⟨v,vw,ne⟩ := exists_mem_ne (show 1 < W.card by omega) u
    exact ⟨v,path uw vw ne.symm⟩
  let row (u : V) := (univ : Finset (Fin p.support.length)).filter (fun i => G.Adj p.support[i.val] u)
  have rows (u : V) (du : u∈D) : 3≤(row u).card := by
    let P := (row u).image (fun i => p.support[i.val])
    have inc : insert u (G.neighborFinset u)⊆W∪P := by
      intro v hv
      rcases mem_insert.mp hv with rfl|h
      · exact mem_union_left _ (sub du)
      by_cases vw : v∈W
      · exact mem_union_left _ vw
      have e := (G.mem_neighborFinset _ _).mp h
      obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp (bound u du v e vw)
      exact mem_union_right _ (mem_image.mpr ⟨⟨i,hi⟩,mem_filter.mpr ⟨mem_univ _,by simpa only [eq] using e.symm⟩,eq⟩)
    have h := (card_le_card inc).trans (card_union_le W P)
    rw [card_insert_of_notMem (by simp),G.card_neighborFinset_eq_degree,size] at h
    have pc : P.card≤(row u).card := card_image_le
    have d := high u du
    omega
  have counts (u : V) (hu : u∈D) : 3≤(contactPositions p u).card := by
    have inc : (row u).image Fin.val⊆contactPositions p u := by
      intro i hi
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
      exact (mem_contactPositions p u _).mpr ⟨t.isLt,by simpa only [get_at] using (mem_filter.mp ht).2⟩
    have n := card_le_card inc
    rw [card_image_of_injective _ Fin.val_injective] at n
    exact (rows u hu).trans n
  have margins {u : V} (uw : u∈W) {i : ℕ} (iu : i∈contactPositions p u) :
      4≤ i ∧ i+5 ≤ p.support.length := by
    obtain ⟨ir,edge⟩ := (mem_contactPositions p u i).mp iu
    obtain ⟨v,q,hq,out,len⟩ := tail uw
    have e : G.Adj p.support[i] u := by simpa only [get_at] using edge
    have l := prefix_of_detour p hp mx ⟨i,ir⟩ q.reverse hq.reverse
      (by simpa [Walk.support_reverse] using out) e.symm
    have r := suffix_of_detour p hp mx ⟨i,ir⟩ q hq out e
    rw [Walk.support_reverse,List.length_reverse] at l
    change q.support.length≤ i at l
    change i+1+q.support.length ≤ p.support.length at r
    omega
  have miss {u : V} (ud : u∈D) {i : ℕ} (iu : i∈contactPositions p u) : ¬G.Adj a (p.getVert i) := by
    obtain ⟨v,vd,ne⟩ := exists_mem_ne (show 1 < D.card by omega) u
    apply Graph189EndpointShell.no_mark p hp mx (off u (sub ud)) (off v (sub vd))
      (clique (sub ud) (sub vd) ne.symm) _ _ iu
    · have h := quota u
      have := counts u ud
      have := counts v vd
      omega
    · intro j mem
      rcases mem with h|h
      · have m := (margins (sub ud) h).1; omega
      · have m := (margins (sub vd) h).1; omega
  obtain ⟨M,sz,f,edges⟩ := Graph189ExteriorAttachment.marks_of_many_neighbors p D 3 rank rows
  let pos := M.orderEmbOfFin sz
  let mem (i : Fin 3) : M := ⟨pos i,M.orderEmbOfFin_mem sz i⟩
  let leaf (i : Fin 3) := (f (mem i)).val
  have hd (i : Fin 3) : leaf i∈D := (f (mem i)).property
  have contact (i : Fin 3) : G.Adj p.support[(pos i).val] (leaf i) := edges (mem i)
  have mark (i : Fin 3) : (pos i).val∈contactPositions p (leaf i) :=
    (mem_contactPositions _ _ _).mpr ⟨(pos i).isLt,by simpa only [get_at] using contact i⟩
  have spread (i j : Fin 3) (ij : i < j) : (pos i).val+5≤(pos j).val := by
    have diff : leaf i≠leaf j := by
      intro e
      have eq : f (mem i)=f (mem j) := Subtype.ext e
      exact ij.ne (pos.injective (congrArg Subtype.val (f.injective eq)))
    obtain ⟨q,hq,out,len⟩ := path (sub (hd i)) (sub (hd j)) diff
    have w := interval_of_detour p hp mx _ _ (pos.strictMono ij) q hq out (contact i) (contact j).symm
    omega
  have total := card_outside_add_path p hp W off
  have resolve {t : ℕ} (h : t∈({(pos 0).val,(pos 1).val,(pos 2).val} : Finset ℕ)) :
      ∃ i : Fin 3, (pos i).val=t := by
    simp only [mem_insert,mem_singleton] at h
    rcases h with h|h|h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩
  apply Graph189EndpointPivotCount.degree p hp mx (pos 0).val (pos 1).val (pos 2).val
    (by have := (margins (sub (hd 0)) (mark 0)).1; omega)
    (spread 0 1 (by decide)) (spread 1 2 (by decide)) (margins (sub (hd 2)) (mark 2)).2 (by omega)
  · intro t h
    obtain ⟨i,rfl⟩ := resolve h
    exact miss (hd i) (mark i)
  · intro t h
    obtain ⟨i,rfl⟩ := resolve h
    obtain ⟨v,q,hq,out,len⟩ := tail (sub (hd i))
    exact ⟨leaf i,v,q,hq,out,by simpa only [get_at] using contact i,len⟩
end Graph189SixFullPorts
end
-- Source module Graph189SixWideRotation
section
open SimpleGraph Finset Graph189ExteriorGap Graph189ExteriorDegreeCycle
namespace Graph189SixWideRotation
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem no_high_of_cycle_cap {x y : V} (p : G.Walk x y) (hp : p.IsPath)
    (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (limit : ∀ {r : V}, ∀ C : G.Walk r r, C.IsCycle → (∀ v∈C.support,v∉p.support) → C.length≤4) (order : Fintype.card V≤25)
    (six : G.secondSmallestDegree=6) (minimum : ∀ v, 3 ≤ G.degree v)
    (quota : ∀ v, (univ.filter (fun w => G.dist v w=2)).card≤6)
    {highVertex : V} (omitted : highVertex∉p.support) (large : 6 ≤ G.degree highVertex) : False := by
  classical
  let E := p.support.toFinsetᶜ
  let J := G.induce (E : Set V)
  let f : E ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have off (a : E) : a.val∉p.support := fun hit => (mem_compl.mp a.property) (List.mem_toFinset.mpr hit)
  have unique {a b : E} (la : G.degree a.val<6) (lb : G.degree b.val<6) : a=b := by
    apply Subtype.ext
    by_contra ne
    have pair := OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) _ _ ne
    omega
  obtain ⟨degree,B,R,rank,sub,width,trapped⟩ := Graph189OrdinaryRotationWindow.of_cycle_cap p hp mx
    (d:=3) (L:=4) six (by decide) (by decide) (by decide) (fun C hc out => limit C hc out) minimum quota omitted large
  let H := fun a : E => 6 ≤ G.degree a.val
  let D := B.filter (fun a => H a ∧ J.neighborFinset a⊆B)
  have good {a : E} (ar : a∈R) (hi : H a) : a∈D := mem_filter.mpr ⟨sub ar,hi,trapped a ar⟩
  have few : (R\D).card≤1 := by
    apply card_le_one.mpr
    intro a ha b hb
    apply unique
    · by_contra! hi
      exact (mem_sdiff.mp ha).2 (good (mem_sdiff.mp ha).1 hi)
    · by_contra! hi
      exact (mem_sdiff.mp hb).2 (good (mem_sdiff.mp hb).1 hi)
  have split := card_sdiff_add_card_inter R D
  have common : (R∩D).card ≤ D.card := card_le_card inter_subset_right
  have two : 2 ≤ D.card := by omega
  have full {a : E} (ha : a∈D) : J.neighborFinset a=B.erase a ∧ B.card=4 := by
    obtain ⟨ab,hi,trap⟩ := mem_filter.mp ha
    have deg : 3 ≤ J.degree a := degree a hi
    have inc : J.neighborFinset a⊆B.erase a := by
      intro v hv
      exact mem_erase.mpr ⟨((J.mem_neighborFinset _ _).mp hv).ne.symm,trap hv⟩
    have h := card_le_card inc
    rw [J.card_neighborFinset_eq_degree,card_erase_of_mem ab] at h
    exact ⟨eq_of_subset_of_card_le inc (by
      rw [J.card_neighborFinset_eq_degree,card_erase_of_mem ab]
      omega),by omega⟩
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < D.card by omega)
  have size := (full ha).2
  have edge {u v : E} (hu : u∈D) (hv : v∈B) (diff : u≠v) : J.Adj u v := by
    apply (J.mem_neighborFinset _ _).mp
    rw [(full hu).1]
    exact mem_erase.mpr ⟨diff.symm,hv⟩
  by_cases three : 3 ≤ D.card
  · have incl : D.map f⊆B.map f := map_subset_map.mpr (filter_subset _ _)
    have outside (v : V) (hv : v∈B.map f) : v∉p.support := by
      obtain ⟨u,_,rfl⟩ := mem_map.mp hv
      exact off u
    have boundary (v : V) (hv : v∈D.map f) (w : V) (vw : G.Adj v w) (no : w∉B.map f) : w∈p.support := by
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hv
      by_contra miss
      let j : E := ⟨w,mem_compl.mpr fun h => miss (List.mem_toFinset.mp h)⟩
      have step : J.Adj u j := vw
      exact no (mem_map.mpr ⟨j,(mem_filter.mp hu).2.2 ((J.mem_neighborFinset _ _).mpr step),rfl⟩)
    have high (v : V) (hv : v∈D.map f) : 6 ≤ G.degree v := by
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hv
      exact (mem_filter.mp hu).2.1
    have clique : G.IsClique ((B.map f) : Set V) := by
      intro v hv w hw ne
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hv
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hw
      have distinct : u≠v := fun e => ne (congrArg f e)
      by_cases ud : u∈D
      · exact edge ud hv distinct
      by_cases vd : v∈D
      · exact (edge vd hu distinct.symm).symm
      have count := card_sdiff_add_card_eq_card (show D⊆B from filter_subset _ _)
      have one : (B\D).card≤1 := by omega
      exact False.elim (distinct (card_le_one.mp one u (mem_sdiff.mpr ⟨hu,ud⟩) v (mem_sdiff.mpr ⟨hv,vd⟩)))
    have l := Graph189SixFullPorts.initial p hp mx (B.map f) (D.map f) (by rwa [card_map])
      (by rwa [card_map]) incl outside clique boundary high quota order
    have r := Graph189SixFullPorts.initial p.reverse hp.reverse (fun q hq => by simpa using mx q hq)
      (B.map f) (D.map f) (by rwa [card_map]) (by rwa [card_map]) incl
      (fun v hv => by simpa using outside v hv) clique
      (fun u hu v e skip => by simpa using boundary u hu v e skip) high quota order
    have xy : x≠y := by
      intro eq
      subst y
      have zero := (Walk.isPath_iff_nil.mp hp).length_eq_zero
      have adj : G.Adj a.val b.val := edge ha (mem_filter.mp hb).1 ab
      have atLeast := mx adj.toWalk adj.isPath_toWalk
      rw [adj.length_toWalk] at atLeast
      omega
    have pair := OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) x y xy
    omega
  obtain ⟨z,zr,low⟩ : ∃ z∈R, ¬H z := by
    by_contra! all
    have inc : R⊆D := fun u hu => good hu (all u hu)
    have := card_le_card inc
    omega
  have wc : ∃ c∈B, c∉R := by
    by_contra! inc
    have same : B=R := Subset.antisymm inc sub
    have bad : (B\D).card≤1 := by simpa only [same] using few
    have h := card_sdiff_add_card_eq_card (show D⊆B from filter_subset _ _)
    omega
  obtain ⟨c,cb,cr⟩ := wc
  have rest : B.erase c=R := by
    apply (eq_of_subset_of_card_le (show R⊆B.erase c from fun v vr =>
      mem_erase.mpr ⟨fun eq => cr (eq ▸ vr),sub vr⟩) ?_).symm
    rw [card_erase_of_mem cb,size]
    omega
  have others {u : E} (ub : u∈B) (diff : u≠c) : u∈R := by
    rw [←rest]
    exact mem_erase.mpr ⟨diff,ub⟩
  have cz : c≠z := fun h => cr (h ▸ zr)
  have hi_c : H c := by
    by_contra lo
    exact cz (unique (Nat.lt_of_not_ge lo) (Nat.lt_of_not_ge low))
  have cd : c∉D := by
    intro hc
    have inc : insert c (R∩D)⊆D := insert_subset hc inter_subset_right
    have h := card_le_card inc
    rw [card_insert_of_notMem (fun e => cr (mem_inter.mp e).1)] at h
    omega
  obtain ⟨w,neighbor,wb⟩ : ∃ w∈J.neighborFinset c,w∉B := by
    by_contra! confined
    exact cd (mem_filter.mpr ⟨cb,hi_c,confined⟩)
  have cw := (J.mem_neighborFinset _ _).mp neighbor
  have hi_w : H w := by
    by_contra lo
    have wz := unique (Nat.lt_of_not_ge lo) (Nat.lt_of_not_ge low)
    exact wb (wz ▸ sub zr)
  have outside : insert w ((J.neighborFinset w).erase c)⊆Bᶜ := by
    intro v hv
    apply mem_compl.mpr
    rcases mem_insert.mp hv with rfl|h
    · exact wb
    intro vb
    obtain ⟨ne,nv⟩ := mem_erase.mp h
    have vr := others vb ne
    exact wb (trapped v vr ((J.mem_neighborFinset _ _).mpr ((J.mem_neighborFinset _ _).mp nv).symm))
  have lower := card_le_card outside
  have self : w∉(J.neighborFinset w).erase c := fun e => ((J.mem_neighborFinset _ _).mp (mem_erase.mp e).2).ne rfl
  rw [card_insert_of_notMem self,card_erase_of_mem ((J.mem_neighborFinset _ _).mpr cw.symm),
    J.card_neighborFinset_eq_degree] at lower
  have grow : 3 ≤ J.degree w := degree w hi_w
  have totalB := card_add_card_compl B
  have ambient := card_add_card_compl p.support.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup] at ambient
  change p.support.length+E.card=Fintype.card V at ambient
  change B.card+Bᶜ.card=Fintype.card E at totalB
  rw [Fintype.card_coe] at totalB
  have short : p.support.length≤18 := by omega
  have degreeBeyond {x : E} (xb : x∉B) : 3 ≤ J.degree x := by
    apply degree
    by_contra! lo
    have eq := unique lo (Nat.lt_of_not_ge low)
    exact xb (eq ▸ sub zr)
  have other {x : E} (xb : x∉B) : 2≤((J.neighborFinset x).erase c).card := by
    have de := degreeBeyond xb
    by_cases e : c∈J.neighborFinset x
    · rw [card_erase_of_mem e,J.card_neighborFinset_eq_degree]
      omega
    · rw [erase_eq_of_notMem e,J.card_neighborFinset_eq_degree]
      omega
  have away {x u : E} (xb : x∉B) (hu : u∈(J.neighborFinset x).erase c) : u∉B := by
    intro ub
    obtain ⟨uc,edge⟩ := mem_erase.mp hu
    exact xb (trapped u (others ub uc) ((J.mem_neighborFinset _ _).mpr ((J.mem_neighborFinset _ _).mp edge).symm))
  obtain ⟨u,hu⟩ := card_pos.mp (show 0<((J.neighborFinset w).erase c).card by have := other wb; omega)
  have ub := away wb hu
  obtain ⟨v,hv,vw⟩ := exists_mem_ne (show 1<((J.neighborFinset u).erase c).card by have := other ub; omega) w
  have vb := away ub hv
  have wu := (J.mem_neighborFinset _ _).mp (mem_erase.mp hu).2
  have uv := (J.mem_neighborFinset _ _).mp (mem_erase.mp hv).2
  have au : a≠u := fun e => ub (e ▸ (mem_filter.mp ha).1)
  have bu : b≠u := fun e => ub (e ▸ (mem_filter.mp hb).1)
  have av : a≠v := fun e => vb (e ▸ (mem_filter.mp ha).1)
  have bv : b≠v := fun e => vb (e ▸ (mem_filter.mp hb).1)
  have zu : z≠u := fun e => ub (e ▸ sub zr)
  have zv : z≠v := fun e => vb (e ▸ sub zr)
  have cu : c≠u := fun e => ub (e ▸ cb)
  have cv : c≠v := fun e => vb (e ▸ cb)
  have mark {u : E} (hu : u∈D) : 3≤(contactPositions p u.val).card := by
    have de := (full hu).1
    have int : J.degree u=3 := by
      rw [←J.card_neighborFinset_eq_degree,de,card_erase_of_mem (mem_filter.mp hu).1,size]
    have eq : J.degree u=(G.neighborFinset u.val\p.support.toFinset).card := by
      rw [degree_induce_filter]
      congr 1
      ext v
      simp [E]
    rw [contact_card_neighbors p hp]
    have cnt := card_sdiff_add_card_inter (G.neighborFinset u.val) p.support.toFinset
    have hi := (mem_filter.mp hu).2.1
    change 6 ≤ G.degree u.val at hi
    rw [G.card_neighborFinset_eq_degree] at cnt
    omega
  obtain ⟨i,mi⟩ := card_pos.mp (show 0<(contactPositions p a.val).card by have := mark ha; omega)
  obtain ⟨j,mj,ji⟩ := exists_mem_ne (show 1<(contactPositions p b.val).card by have := mark hb; omega) i
  have ti := (mem_contactPositions p a.val i).mp mi
  have tj := (mem_contactPositions p b.val j).mp mj
  let I : Fin p.support.length := ⟨i,ti.1⟩
  let K : Fin p.support.length := ⟨j,tj.1⟩
  have ia : G.Adj p.support[I.val] a.val := by simpa only [I,get_at] using ti.2
  have jb : G.Adj p.support[K.val] b.val := by simpa only [K,get_at] using tj.2
  have distinct {u : E} (hu : u∈D) : u≠z ∧ u≠c ∧ u≠w := by
    exact ⟨fun e => low (e ▸ (mem_filter.mp hu).2.1),fun e => cd (e ▸ hu),
      fun e => wb (e ▸ (mem_filter.mp hu).1)⟩
  have az := distinct ha
  have bz := distinct hb
  have zw : z≠w := fun e => wb (e ▸ sub zr)
  have eaz := edge ha (sub zr) az.1
  have ebz := edge hb (sub zr) bz.1
  have eac := edge ha cb az.2.1
  have ebc := edge hb cb bz.2.1
  let ta := Walk.cons eaz (Walk.cons ebz.symm (Walk.cons ebc (Walk.cons cw (Walk.cons wu (Walk.cons uv .nil)))))
  let tb := Walk.cons ebz (Walk.cons eaz.symm (Walk.cons eac (Walk.cons cw (Walk.cons wu (Walk.cons uv .nil)))))
  let middle := Walk.cons eaz (Walk.cons ebz.symm .nil)
  have pa : ta.IsPath := Walk.IsPath.mk' (by
    simp [ta,az.1,ab,az.2.1,az.2.2,bz.1.symm,cz.symm,zw,bz.2.1,bz.2.2,cw.ne,au,bu,av,bv,zu,zv,cu,cv,wu.ne,vw.symm,uv.ne])
  have pb : tb.IsPath := Walk.IsPath.mk' (by
    simp [tb,bz.1,ab.symm,bz.2.1,bz.2.2,az.1.symm,cz.symm,zw,az.2.1,az.2.2,cw.ne,au,bu,av,bv,zu,zv,cu,cv,wu.ne,vw.symm,uv.ne])
  have pm : middle.IsPath := Walk.IsPath.mk' (by simp [middle,az.1,ab,bz.1.symm])
  have out (v : V) (hv : v∈E) : v∉p.support := off ⟨v,hv⟩
  have diff : I≠K := fun e => ji (congrArg Fin.val e).symm
  rcases lt_or_gt_of_ne diff with forward|backward
  · have n := Graph189FivePortOrder.order p hp mx E out forward ia jb 7 7 3
      ⟨v,ta,pa,by simp [ta]⟩ ⟨v,tb,pb,by simp [tb]⟩ ⟨middle,pm,by simp [middle]⟩
    omega
  · have n := Graph189FivePortOrder.order p hp mx E out backward jb ia 7 7 3
      ⟨v,tb,pb,by simp [tb]⟩ ⟨v,ta,pa,by simp [ta]⟩ ⟨middle.reverse,pm.reverse,by simp [middle]⟩
    omega
end Graph189SixWideRotation
end
-- Source module Graph189AllHighExterior
section
open SimpleGraph Finset Graph189ExteriorDegreeCycle
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189AllHighExterior
open Graph189ExteriorGap
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}
theorem minimum (p : G.Walk a b) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val] ∈ r.support → r.length ≤ p.length)
    (positive : 0 < G.secondSmallestDegree)
    (high : ∀ {v : V}, v∉p.support → G.secondSmallestDegree ≤ G.degree v)
    (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1) (x : (p.support.toFinsetᶜ : Finset V)) :
    G.secondSmallestDegree / 2 ≤ (G.induce ((p.support.toFinsetᶜ : Finset V) : Set V)).degree x := by
  classical
  let P := p.support.toFinset
  let E := Pᶜ
  let k := G.secondSmallestDegree
  have quota (v : V) : (univ.filter (fun y => G.dist v y = 2)).card ≤ k := by
    let T := univ.filter (fun y => G.dist v y = 2)
    have miss : v ∉ T := by simp [T]
    have sub : insert v T ⊆ univ.filter (fun y => Even (G.dist v y)) := by
      intro y hy
      rcases mem_insert.mp hy with rfl | h
      · simp
      · exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp h).2]; decide⟩
    have h := card_le_card sub
    rw [card_insert_of_notMem miss] at h
    change T.card+1 ≤ G.distEven v at h
    have capv := cap v
    change G.distEven v ≤ k+1 at capv
    change T.card ≤ k
    omega
  have outside : x.val ∉ p.support := fun h => (mem_compl.mp x.property) (List.mem_toFinset.mpr h)
  have gram : ((G.neighborFinset x.val).filter (fun u => u ∈ (E : Set V))) = G.neighborFinset x.val \ P := by
    ext v
    simp [E]
  change k/2 ≤ (G.induce (E : Set V)).degree x
  rw [degree_induce_filter,gram]
  obtain ⟨y,hy⟩ : (G.neighborFinset x.val \ P).Nonempty := by
    apply Classical.byContradiction
    intro empty
    have sub : G.neighborFinset x.val ⊆ P := by
      intro v hv
      by_contra out
      exact empty ⟨v,mem_sdiff.mpr ⟨hv,out⟩⟩
    have eq : (contactPositions p x.val).card = G.degree x.val := by
      rw [contact_card_neighbors p hp]
      change (G.neighborFinset x.val ∩ P).card = G.degree x.val
      rw [inter_eq_left.mpr sub, G.card_neighborFinset_eq_degree]
    have hx := high outside
    have pos : (contactPositions p x.val).Nonempty := card_pos.mp (by change 0 < k at positive; omega)
    have shift := protected_single_shell p hp t longest outside pos
    have shell : P.filter (fun y => G.dist x.val y=2) ⊆ univ.filter (fun y => G.dist x.val y=2) :=
      filter_subset_filter _ (subset_univ _)
    have count := (card_le_card shell).trans (quota _)
    change (contactPositions p x.val).card + 1 ≤ (P.filter _).card at shift
    omega
  have outy : y ∉ p.support := fun h => (mem_sdiff.mp hy).2 (List.mem_toFinset.mpr h)
  have bound := protected_half_degree p hp t longest outside outy
    ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hy).1) (quota _) (high outy)
  have := high outside
  change G.degree x.val ≤ 2*(G.neighborFinset x.val \ P).card+1 at bound
  omega
end Graph189AllHighExterior
end
-- Source module Graph189ProtectedExchange
section
open Finset SimpleGraph
namespace Graph189ProtectedExchange
open Graph189ExteriorGap
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a b : V}
private theorem overlap (A : Finset ℕ) (lo hi : ℕ)
    (unmarked : ∀ i ∈ Ico lo hi, i ∉ A)
    (internal : ∀ i ∈ A, 0 < i) :
    ((crossIndices A A) ∩ Ico lo hi).card ≤ 2 := by
  have subset : (crossIndices A A) ∩ Ico lo hi ⊆ {lo,hi-1} := by
    intro v hv
    obtain ⟨w,hv⟩ := mem_inter.mp hv
    obtain ⟨vlow,vhigh⟩ := mem_Ico.mp hv
    have shifts : v ∈ A.image (fun i => i-1) ∪ A.image (fun i => i+1) := by
      rcases mem_union.mp w with h | h
      · simpa only [inter_self] using h
      · exact False.elim ((mem_sdiff.mp h).2 (mem_sdiff.mp h).1)
    apply mem_insert.mpr
    rcases mem_union.mp shifts with left | right
    · obtain ⟨i,hiA,eq⟩ := mem_image.mp left
      have := internal i hiA
      have notInside : ¬(lo ≤ i ∧ i < hi) := fun h => unmarked i (mem_Ico.mpr h) hiA
      exact Or.inr (mem_singleton.mpr (by omega))
    · obtain ⟨i,hiA,eq⟩ := mem_image.mp right
      have notInside : ¬(lo ≤ i ∧ i < hi) := fun h => unmarked i (mem_Ico.mpr h) hiA
      exact Or.inl (by omega)
  exact (card_le_card subset).trans card_le_two
theorem terminal_contradiction (p : G.Walk a b) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val] ∈ r.support → r.length ≤ p.length)
    {x y : V} (outx : x ∉ p.support) (outy : y ∉ p.support) (edge : G.Adj x y)
    (shared : contactPositions p y = contactPositions p x)
    {lo hi k : ℕ} (bound : hi ≤ p.support.length)
    (unmarked : ∀ i ∈ Ico lo hi, i ∉ contactPositions p x)
    (via : ∀ i ∈ Ico lo hi, ∃ w, G.Adj x w ∧ G.Adj (p.getVert i) w)
    (tight : hi-lo+(contactPositions p x).card = k+1)
    (three : 3 ≤ (contactPositions p x).card)
    (cap : G.distEven x ≤ k+1) : False := by
  classical
  let A := contactPositions p x
  let W := crossIndices A A
  let J := Ico lo hi
  obtain ⟨count,witness⟩ := protected_cross_indices p hp t longest outx outy edge
  rw [shared] at count witness
  change A.card+A.card ≤ W.card+1 at count
  have internal (i : ℕ) (h : i ∈ A) : 0 < i := by
    obtain ⟨hi,adj⟩ := (mem_contactPositions p x i).mp h
    exact (protected_contact_internal p hp t longest outx ⟨i,hi⟩ (by simpa [get_at] using adj)).1
  have lose : (W ∩ J).card ≤ 2 := overlap A lo hi unmarked internal
  have good (i : ℕ) (mem : i ∈ W ∪ J) : i < p.support.length ∧ G.dist x (p.getVert i)=2 := by
    rcases mem_union.mp mem with h|h
    · exact witness i h
    · obtain ⟨_,lt⟩ := mem_Ico.mp h
      have ri := lt.trans_le bound
      obtain ⟨w,hx,hw⟩ := via i h
      have different : x ≠ p.getVert i := fun e => outx (e ▸ p.getVert_mem_support i)
      have missing : ¬G.Adj x (p.getVert i) := fun adj =>
        unmarked i h ((mem_contactPositions p x i).mpr ⟨ri,adj.symm⟩)
      exact ⟨ri,two_step_metric different missing hx hw⟩
  let T := (W ∪ J).image p.getVert
  have inj : Set.InjOn p.getVert ((W ∪ J : Finset ℕ) : Set ℕ) := by
    intro i hi j hj eq
    have := (good _ hi).1
    have := (good _ hj).1
    have := p.length_support
    exact hp.getVert_injOn (by change i ≤ p.length; omega) (by change j ≤ p.length; omega) eq
  have absent : x ∉ T := by
    intro h
    obtain ⟨i,_,eq⟩ := mem_image.mp h
    exact outx (eq ▸ p.getVert_mem_support i)
  have sub : insert x T ⊆ univ.filter (fun v => Even (G.dist x v)) := by
    intro v h
    rcases mem_insert.mp h with rfl|mem
    · simp
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp mem
      exact mem_filter.mpr ⟨mem_univ _,by rw [(good _ hi).2]; decide⟩
  have total := card_le_card sub
  change (insert x T).card ≤ G.distEven x at total
  rw [card_insert_of_notMem absent,show T.card=(W∪J).card from card_image_of_injOn inj] at total
  have union := card_union_add_card_inter W J
  have size : J.card=hi-lo := Nat.card_Ico _ _
  change hi-lo+A.card=k+1 at tight
  change 3 ≤ A.card at three
  omega
theorem contradiction_of_uniform_marks (p : G.Walk a b) (hp : p.IsPath)
    (t : Fin p.support.length)
    (longest : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val] ∈ r.support → r.length ≤ p.length)
    {x y : V} (outx : x ∉ p.support) (outy : y ∉ p.support) (edge : G.Adj x y)
    (marks : Finset (Fin p.support.length))
    (mx : ∀ i : Fin p.support.length, G.Adj p.support[i.val] x ↔ i ∈ marks)
    (my : ∀ i : Fin p.support.length, G.Adj p.support[i.val] y ↔ i ∈ marks)
    {lo hi k : ℕ} (bound : hi ≤ p.support.length)
    (unmarked : ∀ i : Fin p.support.length, lo ≤ i.val → i.val < hi → i ∉ marks)
    (via : ∀ i : Fin p.support.length, lo ≤ i.val → i.val < hi →
      ∃ w, G.Adj x w ∧ G.Adj p.support[i.val] w)
    (tight : hi-lo+marks.card = k+1) (three : 3 ≤ marks.card)
    (cap : G.distEven x ≤ k+1) : False := by
  classical
  have eq {v : V} (mark : ∀ i : Fin p.support.length, G.Adj p.support[i.val] v ↔ i ∈ marks) :
      contactPositions p v=marks.image Fin.val := by
    ext i
    constructor
    · intro h
      obtain ⟨ri,edge⟩ := (mem_contactPositions p v i).mp h
      exact mem_image.mpr ⟨⟨i,ri⟩,(mark ⟨i,ri⟩).mp (by simpa [get_at] using edge),rfl⟩
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact (mem_contactPositions p v j.val).mpr ⟨j.isLt,by simpa [get_at] using (mark j).mpr hj⟩
  have size : (contactPositions p x).card=marks.card := by
    rw [eq mx,card_image_of_injective _ Fin.val_injective]
  apply terminal_contradiction (lo:=lo) (hi:=hi) (k:=k) p hp t longest outx outy edge ((eq my).trans (eq mx).symm) bound _ _
    (by simpa [size] using tight) (by simpa [size] using three) cap
  · intro i hiA h
    obtain ⟨ri,edge⟩ := (mem_contactPositions p x i).mp h
    obtain ⟨left,right⟩ := mem_Ico.mp hiA
    exact (unmarked ⟨i,ri⟩ left right) ((mx ⟨i,ri⟩).mp (by simpa [get_at] using edge))
  · intro i hiA
    obtain ⟨left,right⟩ := mem_Ico.mp hiA
    let j : Fin p.support.length := ⟨i,right.trans_le bound⟩
    obtain ⟨w,hx,edge⟩ := via j left right
    exact ⟨w,hx,by simpa only [get_at] using edge⟩
end Graph189ProtectedExchange
end
-- Source module Graph189SaturatedExterior
section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189SaturatedExterior
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
private theorem data {a b : V} (p : G.Walk a b) (hp : p.IsPath) (t : Fin p.support.length)
    (mx : ∀ {i j}, ∀ q : G.Walk i j, q.IsPath → p.support[t.val]∈q.support → q.length ≤ p.length)
    (high : ∀ {v : V}, v∉p.support → G.secondSmallestDegree ≤ G.degree v)
    (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1)
    (m s : ℕ) (size : (p.support.toFinsetᶜ : Finset V).card=m)
    (sum : m+s=G.secondSmallestDegree+1) (three : 3 ≤ s) (less : s < m)
    (order : Fintype.card V<(s+2)*m+(s+1)) :
    let E := (p.support.toFinsetᶜ : Finset V)
    (∀ x y : E, x≠y → ∃ q : (G.induce (E : Set V)).Walk x y, q.IsHamiltonian) ∧
    ∃ M : Finset (Fin p.support.length), M.card=s ∧
      (∀ w∈E, ∀ i : Fin p.support.length, G.Adj p.support[i.val] w ↔ i∈M) ∧ G.IsClique (E : Set V) := by
  classical
  let E := (p.support.toFinsetᶜ : Finset V)
  let H := G.induce (E : Set V)
  change E.card=m at size
  have out (w : V) (hw : w∈E) : w∉p.support := by simpa [E] using hw
  have routes (x y : E) (ne : x≠y) : ∃ q : H.Walk x y, q.IsHamiltonian := by
    apply Graph189TerminalLeafClosure.prescribed_of_supergraph (G:=H) le_top _
      (Graph189TerminalLeafClosure.complete_prescribed x y ne)
    intro i j _ _
    have deg (w : E) : G.secondSmallestDegree/2 ≤ H.degree w :=
      Graph189AllHighExterior.minimum p hp t mx (by omega) high cap w
    have := deg i
    have := deg j
    change Fintype.card E+1 ≤ H.degree i+H.degree j
    rw [Fintype.card_coe,size]
    omega
  obtain ⟨M,sz,links⟩ := uniform_contacts_of_order p hp t mx E out (by omega) routes s
    (by omega) (by rwa [size]) (by
      intro w hw
      have reach := Graph189DenseExteriorOrder.neighbors_on_path p E
        (fun _ _ x _ nx => by simpa [E] using nx) hw
      have := high (out w hw)
      omega)
  exact ⟨routes,M,sz,links,exterior_clique_of_common_contacts p M G.secondSmallestDegree
    (by change E.card+M.card ≤ _; omega) (fun w hw => high (out w hw))
    (fun w hw i => (links w hw i).mp)⟩
theorem exclude {a b : V} (p : G.Walk a b) (path : p.IsPath) (t : Fin p.support.length)
    (mx : ∀ {i j}, ∀ q : G.Walk i j, q.IsPath → p.support[t.val]∈q.support → q.length ≤ p.length)
    (high : ∀ v, v≠p.support[t.val] → G.secondSmallestDegree ≤ G.degree v)
    (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1)
    (m s : ℕ) (size : (p.support.toFinsetᶜ : Finset V).card=m)
    (sum : m+s=G.secondSmallestDegree+1) (three : 3 ≤ s) (less : s < m)
    (order : Fintype.card V<(s+2)*m+(s+1)) (room : p.support.length ≤ s*m+2*s) : False := by
  classical
  let E := (p.support.toFinsetᶜ : Finset V)
  let k := G.secondSmallestDegree
  change E.card=m at size
  have rootmem : p.support[t.val]∈p.support := List.getElem_mem _
  have outside : ∀ {w : V}, w∉p.support → G.secondSmallestDegree ≤ G.degree w :=
    fun {w} h => high w (fun eq => h (by simpa only [eq] using rootmem))
  obtain ⟨paths,M,sz,contacts,clique⟩ := data p path t mx outside cap m s size sum three less order
  have uniform {i j} (r : G.Walk i j) (hr : r.IsPath) (retain : p.support[t.val]∈r.support)
      (same : r.length=p.length) (w : V) (hw : w∈r.support) (u : V) (hu : u∉r.support)
      (v : V) (hv : v∉r.support) (wu : G.Adj w u) : G.Adj w v := by
    obtain ⟨l,hl,atZ⟩ := List.mem_iff_getElem.mp retain
    let T : Fin r.support.length := ⟨l,hl⟩
    have eq : r.support[T.val]=p.support[t.val] := atZ
    have mx' : ∀ {i j}, ∀ q : G.Walk i j, q.IsPath → r.support[T.val]∈q.support → q.length ≤ r.length :=
      fun q hq seen => by rw [same]; exact mx q hq (eq ▸ seen)
    have total := card_add_card_compl r.support.toFinset
    have orig := card_add_card_compl p.support.toFinset
    rw [List.toFinset_card_of_nodup hr.support_nodup,r.length_support,same,←p.length_support] at total
    rw [List.toFinset_card_of_nodup path.support_nodup] at orig
    change p.support.length+E.card=Fintype.card V at orig
    obtain ⟨_,_,_,links,_⟩ := data r hr T mx'
      (fun {v} h => high v (fun e => h (by simpa only [e] using retain))) cap m s (by omega) sum three less order
    obtain ⟨j,hj,atW⟩ := List.mem_iff_getElem.mp hw
    rw [←atW] at wu ⊢
    exact (links v (by simpa using hv) ⟨j,hj⟩).mpr ((links u (by simpa using hu) ⟨j,hj⟩).mp wu)
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < E.card by omega)
  let X : E := ⟨x,hx⟩
  let Y : E := ⟨y,hy⟩
  have out {v : V} (h : v∈E) : v∉p.support := by simpa [E] using h
  obtain ⟨w,hw⟩ := paths X Y (fun h => ne (congrArg Subtype.val h))
  let inc := (Embedding.induce (G:=G) (E : Set V)).toHom
  let q := w.map inc
  have hq : q.IsPath := hw.isPath.map Subtype.val_injective
  have dis : List.Disjoint q.support p.support := by
    apply List.disjoint_left.mpr
    intro v hv
    rw [show q.support=w.support.map inc from Walk.support_map _ _] at hv
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
    exact out u.property
  have qlen : q.support.length=m := by
    change (w.map inc).support.length=m
    rw [Walk.support_map,List.length_map,hw.length_support]
    change Fintype.card E=m
    exact (Fintype.card_coe E).trans size
  have touch (i : Fin p.support.length) (hi : i∈M) : G.Adj p.support[i.val] x ∧ G.Adj p.support[i.val] y :=
    ⟨(contacts x hx i).mpr hi,(contacts y hy i).mpr hi⟩
  obtain ⟨j,hj⟩ : ∃ j, M.card=j+1 := ⟨s-1,by omega⟩
  let A := M.orderEmbOfFin hj
  have adj (i : Fin (j+1)) := touch (A i) (M.orderEmbOfFin_mem hj i)
  have close : p.support.length≤(j+1)*m+2*(j+1) := by rwa [←hj,sz]
  obtain ⟨lo,hi,nonempty,le,size,safe,left,right,one,unmarked⟩ :=
    locate_tight_protected_gap t M hj (by omega : 0 < m)
      (protected_contact_internal p path t mx (out hx) _ (adj 0).1).1
      (protected_contact_internal p path t mx (out hx) _ (adj (Fin.last j)).1).2
      (fun i => protected_contact_spacing p path t mx (out hx) _ _ (A.strictMono i.castSucc_lt_succ)
        (adj i.castSucc).1 (adj i.succ).1)
      (fun h => qlen ▸ protected_prefix_of_detour p path t mx _ h q hq dis (adj 0).2.symm)
      (fun h => qlen ▸ protected_suffix_of_detour p path t mx _ h q hq dis (adj _).1)
      (fun i h => qlen ▸ protected_interval_of_detour p path t mx _ _ (A.strictMono i.castSucc_lt_succ)
        h q hq dis (adj i.castSucc).1 (adj i.succ).2.symm) close
  have via := interval_exchange_witnesses p path t M q hq dis touch uniform nonempty le
    (size.trans qlen.symm) safe left right one
  apply Graph189ProtectedExchange.contradiction_of_uniform_marks (lo:=lo) (hi:=hi) (k:=k) p path t mx (out hx) (out hy)
    (clique hx hy ne) M (contacts _ hx) (contacts _ hy) le _ _
    (by rw [size,sz]; exact sum) (by simpa only [sz] using three) (cap x)
  · intro i lo' hi' mem
    exact (unmarked i mem).elim (Nat.not_lt.mpr lo') (Nat.not_le.mpr hi')
  · intro i lo' hi'
    obtain ⟨c,xc,ic⟩ := via i.val (mem_Ico.mpr ⟨lo',hi'⟩)
    exact ⟨c,xc,(get_at p i.isLt).symm ▸ ic⟩
end Graph189SaturatedExterior
end
-- Source module Graph189SixProtected
section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189SixProtected
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem traceable (z : V) (three : 3 ≤ G.degree z) (six : G.secondSmallestDegree=6)
    (high : ∀ w, w≠z → G.secondSmallestDegree ≤ G.degree w)
    (cap : ∀ w, G.distEven w ≤ G.secondSmallestDegree+1) (order : Fintype.card V≤22)
    {a b : {w : V | w≠z}} (P : (G.induce {w : V | w≠z}).Walk a b) (hP : P.IsHamiltonian) :
    ∃ u v : V, ∃ p : G.Walk u v, p.IsHamiltonian := by
  classical
  obtain ⟨u,v,p,hp,t,atZ,longest⟩ := exists_longest_through G z
  let E := (p.support.toFinsetᶜ : Finset V)
  by_cases present : E.Nonempty
  swap
  · refine ⟨u,v,p,hp.isHamiltonian_of_mem (fun w => ?_)⟩
    by_contra absent
    exact present ⟨w,by simpa [E] using absent⟩
  exfalso
  have mx : ∀ {i j}, ∀ r : G.Walk i j, r.IsPath → p.support[t.val]∈r.support → r.length ≤ p.length :=
    fun r hr h => longest r hr (atZ ▸ h)
  have exc (w : V) (diff : w≠p.support[t.val]) : G.secondSmallestDegree ≤ G.degree w :=
    high w (by simpa only [atZ] using diff)
  obtain ⟨x,hx⟩ := present
  let X : E := ⟨x,hx⟩
  let H := G.induce (E : Set V)
  have kernel := Graph189AllHighExterior.minimum p hp t mx (by omega)
    (fun {w} off => exc w (fun eq => off (by rw [eq]; exact List.getElem_mem _))) cap X
  change G.secondSmallestDegree/2 ≤ H.degree X at kernel
  have vertices := H.degree_lt_card_verts X
  change H.degree X < Fintype.card E at vertices
  rw [Fintype.card_coe] at vertices
  have gaps := protected_size_of_traceable_deletion z (by omega) P hP p hp longest
  change 1+G.degree z+(G.degree z+1)*E.card ≤ Fintype.card V at gaps
  have scale := Nat.mul_le_mul_right E.card (show 4 ≤ G.degree z+1 by omega)
  have size : E.card=4 := by omega
  have count := card_add_card_compl p.support.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup] at count
  change p.support.length+E.card=Fintype.card V at count
  exact Graph189SaturatedExterior.exclude p hp t mx exc cap 4 3 size (by omega) (by decide) (by decide) (by omega) (by omega)
end Graph189SixProtected
end
-- Source module Graph189SixThreeConnected
section
open SimpleGraph Finset
namespace Graph189SixThreeConnected
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem traceable_of_four (hc : G.Connected)
    (cap : (univ.image (distEven G)).max' (by simp)≤1+G.secondSmallestDegree)
    (six : G.secondSmallestDegree=6) (min : ∀ v, 3 ≤ G.degree v)
    {u v : V} (r : G.Walk u v) (hr : r.IsPath) (near : Fintype.card V ≤ r.support.length+4) :
    ∃ a b, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  have point (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by
    have bound := (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
    omega
  obtain ⟨z,sz⟩ := Graph189QuadraticOrder.second_attained (G:=G)
  have quad := Graph189QuadraticOrder.rooted hc z 6 (fun v => by simpa only [six] using point v)
  rw [sz,six] at quad
  have order : Fintype.card V≤25 := by omega
  obtain ⟨a,b,p,hp,mx⟩ := Graph189ThreeRegularMinimum.longest_path (G:=G) z
  let E := (p.support.toFinsetᶜ : Finset V)
  have pop := card_add_card_compl p.support.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup] at pop
  change p.support.length+E.card=Fintype.card V at pop
  have lr := mx r hr
  have pl := p.length_support
  have rl := r.length_support
  have close : E.card≤4 := by omega
  have quota (v : V) : (univ.filter (fun w => G.dist v w=2)).card≤6 := by
    let T := univ.filter (fun w => G.dist v w=2)
    have inc : insert v T⊆univ.filter (fun w => Even (G.dist v w)) := by
      intro w hw
      rcases mem_insert.mp hw with rfl|h
      · simp
      · exact mem_filter.mpr ⟨mem_univ _,by simp [(mem_filter.mp h).2]⟩
    have bound := card_le_card inc
    rw [card_insert_of_notMem (by simp [T])] at bound
    change T.card+1 ≤ G.distEven v at bound
    change T.card≤6
    have := point v
    omega
  by_cases size : E.card=4
  · let D := E.filter (fun v => 6 ≤ G.degree v)
    have sub : D⊆E := filter_subset _ _
    have many : 3 ≤ D.card := by
      have one : (E\D).card≤1 := by
        apply card_le_one.mpr
        intro u hu v hv
        by_contra ne
        have pair := OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) u v ne
        rcases pair with lo|lo
        · exact (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,by omega⟩)
        · exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,by omega⟩)
      have cnt := card_sdiff_add_card_eq_card sub
      omega
    have off (v : V) (hv : v∈E) : v∉p.support := by simpa [E] using hv
    have hi (v : V) (hv : v∈D) : 6 ≤ G.degree v := (mem_filter.mp hv).2
    have all {u : V} (hu : u∈D) : (G.neighborFinset u\p.support.toFinset)=E.erase u := by
      have inc : (G.neighborFinset u\p.support.toFinset)⊆E.erase u := by
        intro w hw
        exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hw).1).ne.symm,
          mem_compl.mpr (mem_sdiff.mp hw).2⟩
      have d := (Graph189ExteriorGap.high_exterior_half p hp mx (off u (sub hu)) (quota u) (hi u hu)
        min (fun x y lx ly => by
          by_contra ne
          have pair := OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) x y ne
          omega)).2
      apply eq_of_subset_of_card_le inc
      rw [card_erase_of_mem (sub hu),size]
      have := hi u hu
      omega
    have joined {u v : V} (hu : u∈D) (hv : v∈E) (ne : u≠v) : G.Adj u v := by
      have h : v∈G.neighborFinset u\p.support.toFinset := (all hu).symm ▸ mem_erase.mpr ⟨ne.symm,hv⟩
      exact (G.mem_neighborFinset _ _).mp (mem_sdiff.mp h).1
    have clique : G.IsClique (E : Set V) := by
      intro u hu v hv ne
      by_cases ud : u∈D
      · exact joined ud hv ne
      by_cases vd : v∈D
      · exact (joined vd hu ne.symm).symm
      have n := card_sdiff_add_card_eq_card sub
      have one : (E\D).card≤1 := by omega
      exact False.elim (ne (card_le_one.mp one u (mem_sdiff.mpr ⟨hu,ud⟩) v (mem_sdiff.mpr ⟨hv,vd⟩)))
    have bound (u : V) (_ : u∈D) (v : V) (_ : G.Adj u v) (no : v∉E) : v∈p.support := by simpa [E] using no
    have left := Graph189SixFullPorts.initial p hp mx E D size many sub off clique bound hi quota order
    have right := Graph189SixFullPorts.initial p.reverse hp.reverse (fun q hq => by simpa using mx q hq)
      E D size many sub (fun v hv => by simpa using off v hv) clique
      (fun u hu v e skip => by simpa using bound u hu v e skip) hi quota order
    have ab : a≠b := by
      intro e
      subst b
      have zero := (Walk.isPath_iff_nil.mp hp).length_eq_zero
      obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (show 1 < D.card by omega)
      have edge := joined hu (sub hv) ne
      have len := mx edge.toWalk edge.isPath_toWalk
      rw [edge.length_toWalk] at len
      omega
    have pair := OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) a b ab
    exfalso
    omega
  by_contra fail
  by_cases short : Fintype.card V≤22
  · obtain ⟨w,lw,_,_,r,hr⟩ := Graph189ExteriorDegreeCycle.near_longest_has_hamiltonian_low_deletion
      p hp mx (by omega) fail (by omega) point min
    have high (x : V) (ne : x≠w) : G.secondSmallestDegree ≤ G.degree x :=
      (OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) x w ne).resolve_right (not_le.mpr lw)
    exact fail (Graph189SixProtected.traceable w (min w) six high point short r hr)
  have high (v : V) : G.secondSmallestDegree<2*G.degree v := by
    have q := Graph189QuadraticOrder.rooted hc v 6 (fun u => by simpa only [six] using point u)
    omega
  have gap := Graph189ExteriorDegreeCycle.high_min_longest_gap p hp mx fail (by omega) point high
  omega
end Graph189SixThreeConnected
end
-- Source module Graph189CycleEdgeMarks
section
open SimpleGraph Finset Graph189ExteriorGap
namespace Graph189CycleEdgeMarks
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
theorem complementary {r a b : V} (C : G.Walk r r) (hc : C.IsCycle)
    (edge : s(a,b)∈C.edges) : ∃ q : G.Walk a b, q.IsPath ∧ q.support.length=C.length ∧
      ∀ v∈q.support,v∈C.support := by
  have ha := C.fst_mem_support_of_mem_edges edge
  have hb := C.snd_mem_support_of_mem_edges edge
  have diff := (C.adj_of_mem_edges edge).ne
  let R := C.rotate a ha
  have rc : R.IsCycle := hc.rotate _
  have bR : b∈R.support := (C.mem_support_rotate_iff a ha).mpr hb
  let L := R.takeUntil b bR
  let T := R.dropUntil b bR
  have split : L.append T=R := R.take_spec bR
  have lp : L.IsPath := rc.isPath_takeUntil bR
  have tp : T.IsPath := (show (L.append T).IsCycle from split ▸ rc).isPath_of_append_right
    (L.not_nil_of_ne diff)
  have lengths : L.length+T.length=C.length := by
    rw [← Walk.length_append,split]
    exact C.length_rotate a ha
  have edgeR : s(a,b)∈R.edges := (C.rotate_edges a ha).mem_iff.mpr edge
  rw [←split,Walk.edges_append,List.mem_append] at edgeR
  rcases edgeR with left|right
  · have one := lp.length_eq_one_of_mem_edges left
    refine ⟨T.reverse,tp.reverse,by rw [Walk.length_support,Walk.length_reverse]; omega,?_⟩
    intro v hv
    apply (C.mem_support_rotate_iff a ha).mp
    exact R.support_dropUntil_subset_support bR (by simpa using hv)
  · have e : s(b,a)∈T.edges := Sym2.eq_swap ▸ right
    have one := tp.length_eq_one_of_mem_edges e
    exact ⟨L,lp,by rw [Walk.length_support]; omega,fun v hv =>
      (C.mem_support_rotate_iff a ha).mp (R.support_takeUntil_subset_support bR hv)⟩
theorem positions {x y r a b : V} (p : G.Walk x y) (hp : p.IsPath)
    (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (C : G.Walk r r) (hc : C.IsCycle) (off : ∀ v∈C.support,v∉p.support)
    (edge : s(a,b)∈C.edges) {i j : Fin p.support.length} (before : i < j)
    (left : G.Adj p.support[i.val] a) (right : G.Adj p.support[j.val] b) :
    C.length≤ i.val ∧ i.val+1+C.length ≤ j.val ∧ j.val+1+C.length ≤ p.support.length := by
  obtain ⟨q,hq,len,sub⟩ := complementary C hc edge
  have dis : List.Disjoint q.support p.support := List.disjoint_left.mpr
    (fun v hv => off v (sub v hv))
  have rev : List.Disjoint q.reverse.support p.support := by simpa [Walk.support_reverse] using dis
  have lo := prefix_of_detour p hp mx i q.reverse hq.reverse rev left.symm
  have mid := interval_of_detour p hp mx i j before q hq dis left right.symm
  have hi := suffix_of_detour p hp mx j q.reverse hq.reverse rev right
  rw [Walk.support_reverse,List.length_reverse,len] at lo hi
  rw [len] at mid
  exact ⟨lo,mid,hi⟩
end Graph189CycleEdgeMarks
end
-- Source module Graph189SixCycleSpanning
section
open SimpleGraph Finset Graph189ExteriorGap
namespace Graph189SixCycleSpanning
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
omit [DecidableEq V] in
theorem constant {z : V} (C : G.Walk z z) (hc : C.IsCycle) {I : Type*} (marks : V→I→Prop)
    (many : ∀ v∈C.support, v≠z → ∃ i, marks v i)
    (succ : ∀ a b, s(a,b)∈C.edges → ∀ i j, marks a i → marks b j → i=j) :
    ∃ t, ∀ v∈C.support, ∀ i, marks v i → i=t := by
  have three := hc.three_le_length
  have yes (i : ℕ) (nz : 0 < i) (hi : i < C.length) : ∃ t, marks (C.getVert i) t := by
    apply many _ (C.getVert_mem_support i)
    intro e
    rcases (hc.getVert_endpoint_iff (by omega)).mp e with h|h <;> omega
  have edge (i : ℕ) (hi : i < C.length) : s(C.getVert i,C.getVert (i+1))∈C.edges :=
    C.mk_mem_edges_iff_exists.mpr ⟨i,hi,rfl⟩
  obtain ⟨t,ht⟩ := yes 1 (by decide) (by omega)
  obtain ⟨s,hs⟩ := yes 2 (by decide) (by omega)
  have ts := succ _ _ (edge 1 (by omega)) t s ht hs
  have chain (j : ℕ) (inside : j+1 < C.length) :
      marks (C.getVert (j+1)) t ∧ ∀ i, marks (C.getVert (j+1)) i → i=t := by
    induction j with
    | zero =>
      exact ⟨ht,fun i hi => (succ _ _ (edge 1 (by omega)) i s hi hs).trans ts.symm⟩
    | succ j ih =>
      obtain ⟨prev,_⟩ := ih (by omega)
      obtain ⟨w,hw⟩ := yes (j+1+1) (by omega) inside
      have tw := succ _ _ (edge (j+1) (by omega)) t w prev hw
      exact ⟨tw.symm ▸ hw,fun i hi => (succ _ _ (edge (j+1) (by omega)) t i prev hi).symm⟩
  have root (i : I) (hi : marks z i) : i=t := by
    have origin : marks (C.getVert 0) i := by simpa using hi
    exact succ _ _ (edge 0 (by omega)) i t origin ht
  refine ⟨t,?_⟩
  intro v hv i hi
  classical
  let n := C.support.idxOf v
  have idn : C.getVert n=v := C.getVert_support_idxOf hv
  have hn : n < C.support.length := List.idxOf_lt_length_iff.mpr hv
  have plen := C.length_support
  by_cases h0 : n=0
  · rw [h0,Walk.getVert_zero] at idn
    exact root i (idn.symm ▸ hi)
  by_cases hL : n=C.length
  · rw [hL,Walk.getVert_length] at idn
    exact root i (idn.symm ▸ hi)
  have add : n-1+1=n := by omega
  have atn := (chain (n-1) (by omega)).2
  rw [add,idn] at atn
  exact atn i hi
theorem path_lower [Fintype V] [Nontrivial V] [DecidableRel G.Adj]
    {x y z : V} (p : G.Walk x y) (hp : p.IsPath)
    (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (conn : 2 ≤ G.vertexConnectivity) (C : G.Walk z z) (hc : C.IsCycle)
    (part : ∀ v, v∈C.support ↔ v∉p.support) (size : C.support.toFinset.card=C.length)
    (high : ∀ v∈C.support, v≠z → C.length ≤ G.degree v) :
    3*C.length+2 ≤ p.support.length := by
  classical
  by_contra! short
  let W := C.support.toFinset
  let marks (v : V) (i : Fin p.support.length) := G.Adj p.support[i.val] v
  have off (v : V) (hv : v∈C.support) : v∉p.support := (part v).mp hv
  have apart (v : V) (hv : v∈W) : v∉p.support := off v (List.mem_toFinset.mp hv)
  have ys (v : V) (hv : v∈C.support) (nz : v≠z) : ∃ i, marks v i := by
    by_contra! none
    have inc : G.neighborFinset v⊆W.erase v := by
      intro u h
      have e := (G.mem_neighborFinset _ _).mp h
      apply mem_erase.mpr
      refine ⟨e.ne.symm,List.mem_toFinset.mpr ((part u).mpr ?_)⟩
      intro up
      obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp up
      exact none ⟨j,hj⟩ (by change G.Adj p.support[j] v; rw [eq]; exact e.symm)
    have q := card_le_card inc
    rw [G.card_neighborFinset_eq_degree,card_erase_of_mem (List.mem_toFinset.mpr hv),size] at q
    have dg := high v hv nz
    have pos := hc.three_le_length
    omega
  have same (u v : V) (e : s(u,v)∈C.edges) (i j : Fin p.support.length)
      (ui : marks u i) (vj : marks v j) : i=j := by
    rcases lt_trichotomy i j with ij|eq|ji
    · obtain ⟨l,m,r⟩ := Graph189CycleEdgeMarks.positions p hp mx C hc off e ij ui vj
      omega
    · exact eq
    · have rev : s(v,u)∈C.edges := Sym2.eq_swap ▸ e
      obtain ⟨l,m,r⟩ := Graph189CycleEdgeMarks.positions p hp mx C hc off rev ji vj ui
      omega
  obtain ⟨t,uniform⟩ := constant C hc marks ys same
  obtain ⟨width,paths,_⟩ := Graph189TwoExteriorLinks.cycle_routes C hc
  obtain ⟨_,q,hq,len,_⟩ := paths z (List.mem_toFinset.mpr C.start_mem_support)
  have n := mx q hq
  have l := q.length_support
  have l' := p.length_support
  have three := hc.three_le_length
  obtain ⟨A,inj,_⟩ := Graph189TwoExteriorLinks.arms p hp W apart 2 conn (by change 2 ≤ C.support.toFinset.card; omega) (by omega)
  have endMark (i : Fin 2) : (A i).mark=t := by
    have ext := (A i).off _ (A i).route.end_mem_support
    exact uniform _ ((part _).mpr ext) _ (A i).contact.symm
  exact (show (0 : Fin 2)≠1 by decide) (inj ((endMark 0).trans (endMark 1).symm))
theorem excluded [Fintype V] [Nontrivial V] [DecidableRel G.Adj]
    {x y r : V} (p : G.Walk x y) (hp : p.IsPath)
    (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (conn : 2 ≤ G.vertexConnectivity) (C : G.Walk r r) (hc : C.IsCycle) (six : C.length=6)
    (off : ∀ v∈C.support,v∉p.support) (small : p.support.toFinsetᶜ.card≤6)
    (degree : G.secondSmallestDegree=6) (order : Fintype.card V≤25) : False := by
  classical
  let E := p.support.toFinsetᶜ
  let W := C.support.toFinset
  have inside : W⊆E := fun v hv => mem_compl.mpr (fun h => off v (List.mem_toFinset.mp hv) (List.mem_toFinset.mp h))
  have lower := (Graph189TwoExteriorLinks.cycle_routes C hc).1
  change C.length ≤ W.card at lower
  change E.card≤6 at small
  have eq : W=E := eq_of_subset_of_card_le inside (by omega)
  have sz : W.card=6 := by
    have n := card_le_card inside
    omega
  obtain ⟨z,zW,higher⟩ : ∃ z∈W, ∀ v∈W, v≠z → 6 ≤ G.degree v := by
    by_cases all : ∀ v∈W, 6 ≤ G.degree v
    · exact ⟨r,List.mem_toFinset.mpr C.start_mem_support,fun v hv _ => all v hv⟩
    push Not at all
    obtain ⟨z,hz,lo⟩ := all
    refine ⟨z,hz,?_⟩
    intro v _ ne
    have h := OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) v z ne
    omega
  let R := C.rotate z (List.mem_toFinset.mp zW)
  have rc : R.IsCycle := hc.rotate _
  have rotate (v : V) : v∈R.support ↔ v∈W := by
    simpa only [W,List.mem_toFinset] using (C.mem_support_rotate_iff z (List.mem_toFinset.mp zW) (w:=v))
  have support : R.support.toFinset=W := by ext v; exact List.mem_toFinset.trans (rotate v)
  have rl : R.length=6 := (C.length_rotate z _).trans six
  have part (v : V) : v∈R.support ↔ v∉p.support := by
    rw [rotate,eq]
    simp [E]
  have forced := path_lower p hp mx conn R rc part (by rw [support,rl,sz])
    (fun v hv ne => by rw [rl]; exact higher v ((rotate v).mp hv) ne)
  have n := card_outside_add_path p hp W (fun v hv => off v (List.mem_toFinset.mp hv))
  omega
end Graph189SixCycleSpanning
end
-- Source module Graph189SixCycleExtra
section
open SimpleGraph Finset Graph189ExteriorGap
namespace Graph189SixCycleExtra
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
theorem cycle_card {r : V} (C : G.Walk r r) (hc : C.IsCycle) : C.support.toFinset.card=C.length := by
  have endmem : r∈C.support.tail := by
    rw [←C.support_tail_of_not_nil hc.not_nil]
    exact C.tail.end_mem_support
  have same : C.support.toFinset=C.support.tail.toFinset := by
    ext v
    simp only [List.mem_toFinset]
    constructor
    · intro h
      rw [←C.cons_tail_support] at h
      exact (List.mem_cons.mp h).elim (fun e => e ▸ endmem) id
    · exact List.mem_of_mem_tail
  rw [same,List.toFinset_card_of_nodup hc.support_nodup,List.length_tail,C.length_support]
  omega
theorem insert_on_edge {r a b w : V} (C : G.Walk r r) (hc : C.IsCycle) (edge : s(a,b)∈C.edges)
    (outside : w∉C.support) (wa : G.Adj w a) (wb : G.Adj w b) :
    ∃ T : G.Walk w w, T.IsCycle ∧ T.length=C.length+1 ∧ ∀ v∈T.support, v=w ∨ v∈C.support := by
  obtain ⟨q,hq,len,sub⟩ := Graph189CycleEdgeMarks.complementary C hc edge
  let T := Walk.cons wa (q.concat wb.symm)
  have notOn : w∉q.support := fun h => outside (sub _ h)
  have Q := hq.concat notOn wb.symm
  have csize := hc.three_le_length
  have qlen := q.length_support
  have lengthT : T.length=C.length+1 := by simp [T]; omega
  refine ⟨T,Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_,by omega⟩,lengthT,?_⟩
  · rw [show T=Walk.cons wa (q.concat wb.symm) from rfl, Walk.tail_cons]
    exact (Walk.isPath_copy _ _ _).mpr Q
  · intro v hv
    simp only [T,Walk.support_cons,Walk.support_concat,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hv
    exact hv.elim Or.inl (fun h => h.elim (fun hq => Or.inr (sub _ hq)) Or.inl)
variable [Fintype V] [Nontrivial V] [DecidableRel G.Adj]
theorem seven {a b r : V} (p : G.Walk a b) (hp : p.IsPath)
    (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (conn : 2 ≤ G.vertexConnectivity) (C : G.Walk r r) (hc : C.IsCycle) (six : C.length=6)
    (off : ∀ v∈C.support,v∉p.support) (size : p.support.toFinsetᶜ.card=7)
    (high : ∀ v, 6 ≤ G.degree v) (order : Fintype.card V≤25)
    (has : ∀ w, w∉p.support → ∃ v, v∉p.support ∧ G.Adj w v) : False := by
  classical
  let E := p.support.toFinsetᶜ
  let W := C.support.toFinset
  have inside : W⊆E := fun v hv => mem_compl.mpr fun h => off v (List.mem_toFinset.mp hv) (List.mem_toFinset.mp h)
  have wc : W.card=6 := (cycle_card C hc).trans six
  change E.card=7 at size
  obtain ⟨w,hw⟩ := card_pos.mp (show 0<(E\W).card by rw [card_sdiff_of_subset inside,size,wc]; decide)
  obtain ⟨wE,wW⟩ := mem_sdiff.mp hw
  have outsideW : w∉C.support := fun h => wW (List.mem_toFinset.mpr h)
  have wp : w∉p.support := fun h => (mem_compl.mp wE) (List.mem_toFinset.mpr h)
  have covers : insert w W=E := eq_of_subset_of_card_le (insert_subset wE inside)
    (by rw [card_insert_of_notMem wW,size,wc])
  obtain ⟨u,uo,wu⟩ := has w wp
  have uE : u∈E := mem_compl.mpr fun h => uo (List.mem_toFinset.mp h)
  have uW : u∈C.support := by
    rw [←covers,mem_insert] at uE
    exact List.mem_toFinset.mp (uE.resolve_left wu.ne.symm)
  let R := C.rotate u uW
  have rc : R.IsCycle := hc.rotate _
  have rl : R.length=6 := (C.length_rotate u _).trans six
  have inR (v : V) : v∈R.support ↔ v∈C.support := C.mem_support_rotate_iff u _
  have es : s(u,R.snd)∈R.edges := R.mk_start_snd_mem_edges rc.not_nil
  have ep : s(u,R.penultimate)∈R.edges := Sym2.eq_swap ▸ R.mk_penultimate_end_mem_edges rc.not_nil
  have absent {v : V} (uv : s(u,v)∈R.edges) : ¬G.Adj w v := by
    intro wv
    obtain ⟨T,hT,len,vertices⟩ := insert_on_edge R rc uv (fun h => outsideW ((inR _).mp h)) wu wv
    have lower := Graph189TwoExteriorLinks.order_of_cycle p hp mx conn T hT (by
      intro z hz
      rcases vertices z hz with rfl|h
      · exact wp
      · exact off z ((inR _).mp h))
    omega
  have noS := absent es
  have noT := absent ep
  have sW := List.mem_toFinset.mpr ((inR _).mp (R.snd_mem_support_of_mem_edges es))
  have tW := List.mem_toFinset.mpr ((inR _).mp (R.snd_mem_support_of_mem_edges ep))
  have sE := inside sW
  have tE := inside tW
  have sw : R.snd≠w := fun e => wW (e ▸ sW)
  have tw : R.penultimate≠w := fun e => wW (e ▸ tW)
  have st := rc.snd_ne_penultimate
  have nbor {v u : V} (h : u∈G.neighborFinset v\p.support.toFinset) : u∈E :=
    mem_compl.mpr (mem_sdiff.mp h).2
  have wx : G.neighborFinset w\p.support.toFinset ⊆ ((E.erase w).erase R.snd).erase R.penultimate := by
    intro x hx
    have e := (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hx).1
    exact mem_erase.mpr ⟨fun eq => noT (eq ▸ e),mem_erase.mpr ⟨fun eq => noS (eq ▸ e),
      mem_erase.mpr ⟨e.ne.symm,nbor hx⟩⟩⟩
  have sx : G.neighborFinset R.snd\p.support.toFinset ⊆ (E.erase w).erase R.snd := by
    intro x hx
    have e := (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hx).1
    exact mem_erase.mpr ⟨e.ne.symm,mem_erase.mpr ⟨fun eq => noS (eq ▸ e).symm,nbor hx⟩⟩
  have wbound := card_le_card wx
  have sbound := card_le_card sx
  rw [card_erase_of_mem (mem_erase.mpr ⟨st.symm,mem_erase.mpr ⟨tw,tE⟩⟩),
    card_erase_of_mem (mem_erase.mpr ⟨sw,sE⟩),card_erase_of_mem wE,size] at wbound
  rw [card_erase_of_mem (mem_erase.mpr ⟨sw,sE⟩),card_erase_of_mem wE,size] at sbound
  have marks (v : V) : (G.neighborFinset v\p.support.toFinset).card+(contactPositions p v).card=G.degree v := by
    rw [contact_card_neighbors p hp,←G.card_neighborFinset_eq_degree]
    exact card_sdiff_add_card_inter _ _
  have swide := marks R.snd
  have wwide := marks w
  have ds := high R.snd
  have dw := high w
  obtain ⟨j,jm⟩ := card_pos.mp (show 0<(contactPositions p R.snd).card by omega)
  obtain ⟨i,im,diff⟩ := exists_mem_ne (show 1<(contactPositions p w).card by omega) j
  obtain ⟨li,ci⟩ := (mem_contactPositions _ _ _).mp im
  obtain ⟨lj,cj⟩ := (mem_contactPositions _ _ _).mp jm
  let I : Fin p.support.length := ⟨i,li⟩
  let K : Fin p.support.length := ⟨j,lj⟩
  have l : G.Adj p.support[I.val] w := by simpa only [I,get_at] using ci
  have r : G.Adj p.support[K.val] R.snd := by simpa only [K,get_at] using cj
  obtain ⟨q,hq,len,sub⟩ := Graph189CycleEdgeMarks.complementary R rc es
  let T := Walk.cons wu q
  have tp : T.IsPath := (Walk.cons_isPath_iff _ _).mpr ⟨hq,fun h => outsideW ((inR _).mp (sub _ h))⟩
  have dis : List.Disjoint T.support p.support := by
    apply List.disjoint_left.mpr
    intro v hv
    rcases List.mem_cons.mp hv with rfl|h
    · exact wp
    · exact off v ((inR _).mp (sub v h))
  have rev : List.Disjoint T.reverse.support p.support := by simpa [Walk.support_reverse] using dis
  have large : T.support.length=7 := by simp only [T,Walk.support_cons,List.length_cons,len,rl]
  have long {u v : V} (q : G.Walk u v) (hq : q.IsPath) (dis : List.Disjoint q.support p.support)
      (n : q.support.length=7) {f g : Fin p.support.length} (prior : f < g)
      (start : G.Adj p.support[f.val] u) (finish : G.Adj p.support[g.val] v) : 23 ≤ p.support.length := by
    have backwards : List.Disjoint q.reverse.support p.support := by simpa [Walk.support_reverse] using dis
    have left := prefix_of_detour p hp mx f q.reverse hq.reverse backwards start.symm
    have mid := interval_of_detour p hp mx f g prior q hq dis start finish.symm
    have right := suffix_of_detour p hp mx g q.reverse hq.reverse backwards finish
    rw [Walk.support_reverse,List.length_reverse,n] at left right
    rw [n] at mid
    omega
  have ij : I≠K := fun eq => diff (congrArg Fin.val eq)
  have lower : 23 ≤ p.support.length := by
    rcases lt_or_gt_of_ne ij with ik|ki
    · exact long T tp dis large ik l r
    · exact long T.reverse tp.reverse rev (by simpa using large) ki r l
  have pop := card_add_card_compl p.support.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup] at pop
  change p.support.length+E.card=Fintype.card V at pop
  omega
theorem five_bound (hcG : G.Connected)
    (cap : (univ.image (distEven G)).max' (by simp)≤1+G.secondSmallestDegree)
    (degree : G.secondSmallestDegree=6) (conn : 2 ≤ G.vertexConnectivity)
    {a b r : V} (p : G.Walk a b) (hp : p.IsPath)
    (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (C : G.Walk r r) (hc : C.IsCycle) (off : ∀ v∈C.support,v∉p.support) : C.length≤5 := by
  classical
  have point (v : V) : G.distEven v≤6+1 := by
    have h := (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
    omega
  obtain ⟨z,sz⟩ := Graph189QuadraticOrder.second_attained (G:=G)
  have quad := Graph189QuadraticOrder.rooted hcG z 6 point
  rw [sz,degree] at quad
  have order : Fintype.card V≤25 := by omega
  have pbound := Graph189TwoExteriorLinks.path_of_cycle p hp mx conn C hc off
  have nbound := Graph189TwoExteriorLinks.order_of_cycle p hp mx conn C hc off
  by_contra! more
  have six : C.length=6 := by omega
  let E := p.support.toFinsetᶜ
  by_cases small : E.card≤6
  · exact Graph189SixCycleSpanning.excluded p hp mx conn C hc six off small degree order
  have pop := card_add_card_compl p.support.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup] at pop
  change p.support.length+E.card=Fintype.card V at pop
  have szE : E.card=7 := by omega
  have high (v : V) : 6 ≤ G.degree v := by
    have q := Graph189QuadraticOrder.rooted hcG v 6 point
    omega
  have quota (v : V) : (univ.filter (fun w => G.dist v w=2)).card≤6 := by
    let D := univ.filter (fun w => G.dist v w=2)
    have inc : insert v D⊆univ.filter (fun w => Even (G.dist v w)) := by
      intro w hw
      rcases mem_insert.mp hw with rfl|h
      · simp
      · exact mem_filter.mpr ⟨mem_univ _,by simp [(mem_filter.mp h).2]⟩
    have bound := card_le_card inc
    rw [card_insert_of_notMem (by simp [D])] at bound
    change D.card+1 ≤ G.distEven v at bound
    exact Nat.le_of_succ_le_succ (bound.trans (point v))
  apply seven p hp mx conn C hc six off szE high order
  intro w wh
  obtain ⟨v,hv,edge,_⟩ := (high_exterior_half p hp mx wh (quota w) (high w)
    (fun u => by have := high u; omega) (fun u _ lo _ => False.elim (Nat.not_lt_of_ge (high u) lo))).1
  exact ⟨v,hv,edge⟩
end Graph189SixCycleExtra
end
-- Source module Graph189FiveCycleRing
section
open SimpleGraph Finset Graph189ExteriorGap
namespace Graph189FiveCycleRing
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
theorem independent : ∀ S : Finset (Fin 5), (∀ i∈S, i+1∉S) →
    S.card≤2 ∧ ∃ i : Fin 5, i∉S ∧ i+1∉S := by decide
omit [DecidableEq V] in
def seq {r : V} (C : G.Walk r r) (hc : C.IsCycle) (five : C.length=5) : Fin 5↪V where
  toFun := fun i => C.getVert i.val
  inj' := by
    intro i j eq
    apply Fin.ext
    exact hc.getVert_injOn' (by change i.val ≤ C.length-1; omega)
      (by change j.val ≤ C.length-1; omega) eq
omit [DecidableEq V] in
theorem edge {r : V} (C : G.Walk r r) (hc : C.IsCycle) (five : C.length=5) (i : Fin 5) :
    s(seq C hc five i, seq C hc five (i+1))∈C.edges := by
  apply C.mk_mem_edges_iff_exists.mpr
  refine ⟨i.val,by omega,?_⟩
  have mod : (i+1).val=(i.val+1)%5 := rfl
  change s(C.getVert i.val,C.getVert (i.val+1))=s(C.getVert i.val,C.getVert (i+1).val)
  rw [mod]
  by_cases h : i.val+1<5
  · rw [Nat.mod_eq_of_lt h]
  · have eq : i.val+1=5 := by omega
    have last : C.getVert 5=r := five ▸ C.getVert_length
    rw [eq,Nat.mod_self,Walk.getVert_zero,last]
theorem covers {r : V} (C : G.Walk r r) (hc : C.IsCycle) (five : C.length=5) :
    (univ : Finset (Fin 5)).map (seq C hc five)=C.support.toFinset := by
  apply eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨i,_,rfl⟩ := mem_map.mp hv
    exact List.mem_toFinset.mpr (C.getVert_mem_support i.val)
  · rw [card_map,card_univ,Fintype.card_fin,Graph189SixCycleExtra.cycle_card C hc,five]
variable [Fintype V] [Nontrivial V] [DecidableRel G.Adj]
theorem outside_neighbors (hcG : G.Connected)
    (cap : (univ.image (distEven G)).max' (by simp)≤1+G.secondSmallestDegree)
    (degree : G.secondSmallestDegree=6) (conn : 2 ≤ G.vertexConnectivity)
    {a b r : V} (p : G.Walk a b) (hp : p.IsPath)
    (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (C : G.Walk r r) (hc : C.IsCycle) (five : C.length=5) (off : ∀ v∈C.support,v∉p.support)
    {w : V} (wp : w∉p.support) (wc : w∉C.support) :
    (G.neighborFinset w∩C.support.toFinset).card≤2 ∧
    ∃ u v, s(u,v)∈C.edges ∧ ¬G.Adj w u ∧ ¬G.Adj w v := by
  classical
  let f := seq C hc five
  let S := (univ : Finset (Fin 5)).filter (fun i => G.Adj w (f i))
  have safe (i : Fin 5) (hi : i∈S) : i+1∉S := by
    intro hj
    obtain ⟨T,hT,sz,inc⟩ := Graph189SixCycleExtra.insert_on_edge C hc (edge C hc five i) wc
      (mem_filter.mp hi).2 (mem_filter.mp hj).2
    have lim := Graph189SixCycleExtra.five_bound hcG cap degree conn p hp mx T hT (by
      intro v hv
      rcases inc _ hv with rfl|h
      · exact wp
      · exact off _ h)
    omega
  obtain ⟨two,i,lo,hi⟩ := independent S safe
  have inside : G.neighborFinset w∩C.support.toFinset⊆S.map f := by
    intro v hv
    obtain ⟨dv,vc⟩ := mem_inter.mp hv
    rw [←covers C hc five] at vc
    obtain ⟨j,_,rfl⟩ := mem_map.mp vc
    exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset _ _).mp dv⟩,rfl⟩
  have bound := card_le_card inside
  rw [card_map] at bound
  exact ⟨bound.trans two,f i,f (i+1),edge C hc five i,
    fun h => lo (mem_filter.mpr ⟨mem_univ _,h⟩),fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
end Graph189FiveCycleRing
end
-- Source module Graph189FiveCycleContacts
section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189FiveCycleContacts
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}
omit [DecidableRel G.Adj] in
theorem triple {r : V} (p : G.Walk a b) (hp : p.IsPath)
    (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (C : G.Walk r r) (hc : C.IsCycle) (five : C.length=5) (off : ∀ v∈C.support,v∉p.support)
    (M : Finset (Fin p.support.length)) (sz : M.card=3) (f : M↪C.support.toFinset)
    (contact : ∀ i : M, G.Adj p.support[i.val.val] (f i).val) : 26 ≤ Fintype.card V := by
  classical
  let W := C.support.toFinset
  obtain ⟨_,start,join⟩ := Graph189TwoExteriorLinks.cycle_routes C hc
  let A := M.orderEmbOfFin sz
  let mark (i : Fin 3) : M := ⟨A i,M.orderEmbOfFin_mem sz i⟩
  let v (i : Fin 3) := (f (mark i)).val
  have has (i : Fin 3) : v i∈W := (f (mark i)).property
  have away {u v : V} {q : G.Walk u v} (stays : ∀ x∈q.support,x∈W) : List.Disjoint q.support p.support :=
    List.disjoint_left.mpr fun x hx => off x (List.mem_toFinset.mp (stays x hx))
  have tail (i : Fin 3) : ∃ z, ExteriorRoute p (v i) z (4+1) := by
    obtain ⟨w,q,hq,len,inc⟩ := start (v i) (has i)
    exact ⟨w,q,hq,away inc,by omega⟩
  have mid (i : Fin 2) : ExteriorRoute p (v i.castSucc) (v i.succ) 4 := by
    have ne : v i.castSucc≠v i.succ := by
      intro eq
      exact i.castSucc_lt_succ.ne (A.injective (congrArg Subtype.val (f.injective (Subtype.ext eq))))
    obtain ⟨q,hq,len,inc⟩ := join _ (has _) _ (has _) ne
    exact ⟨q,hq,away inc,by omega⟩
  obtain ⟨w,q,hq,dis,len⟩ := tail 0
  have pre : ∃ z, ExteriorRoute p z (v 0) (4+1) :=
    ⟨w,q.reverse,hq.reverse,by simpa [Walk.support_reverse] using dis,by simpa using len⟩
  have upper := exterior_order_with_tails p hp mx W (fun z hz => off z (List.mem_toFinset.mp hz))
    (j:=2) (N:=4) (A:=1) A v (fun i => contact (mark i)) mid pre (tail _)
  have size : W.card=5 := (Graph189SixCycleExtra.cycle_card C hc).trans five
  omega
omit [Fintype V] [DecidableEq V] in
theorem pair (p : G.Walk a b) (W D : Finset V) (sub : D⊆W) (many : 3 ≤ D.card)
    (rows : ∀ v∈D, 2≤((univ : Finset (Fin p.support.length)).filter (fun i => G.Adj p.support[i.val] v)).card)
    (bound : ∀ M : Finset (Fin p.support.length), M.card=3 → ∀ f : M↪W,
      (∀ i : M, G.Adj p.support[i.val.val] (f i).val) → False) :
    ∃ M : Finset (Fin p.support.length), M.card=2 ∧
      (∀ v∈D, ∀ i : Fin p.support.length, G.Adj p.support[i.val] v ↔ i∈M) ∧
      ∀ v∈W, ∀ i : Fin p.support.length, G.Adj p.support[i.val] v → i∈M := by
  classical
  let N (v : V) := (univ : Finset (Fin p.support.length)).filter (fun i => G.Adj p.support[i.val] v)
  let M := D.biUnion N
  have inc {v : V} (vd : v∈D) : N v⊆M := fun i hi => mem_biUnion.mpr ⟨v,vd,hi⟩
  have max : M.card≤2 := by
    by_contra! more
    obtain ⟨T,hT,f,edge⟩ := Graph189ExteriorAttachment.extra_port p D 2 (by omega) rows more
    let incl : D↪W := ⟨fun u => ⟨u.val,sub u.property⟩,fun _ _ e => Subtype.ext (congrArg (fun t : W => t.val) e)⟩
    exact bound T hT (f.trans incl) edge
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp (show 1 < D.card by omega)
  have same (z : V) (zd : z∈D) : N z=M := eq_of_subset_of_card_le (inc zd) (max.trans (rows z zd))
  have two : M.card=2 := le_antisymm max ((rows u hu).trans (card_le_card (inc hu)))
  have covers (z : V) (zd : z∈D) (i : Fin p.support.length) : G.Adj p.support[i.val] z ↔ i∈M := by
    rw [←same z zd]
    simp [N]
  refine ⟨M,two,covers,?_⟩
  intro z zw i iz
  by_contra out
  have zd : z∉D := fun h => out ((covers z h i).mp iz)
  obtain ⟨j,jM,k,kM,jk⟩ := one_lt_card.mp (show 1 < M.card by omega)
  have pair : M={j,k} := by
    symm
    apply eq_of_subset_of_card_le (by simpa [insert_subset_iff] using And.intro jM kM)
    rw [two,card_pair jk]
  let T := insert i M
  have count : T.card=3 := by rw [show T=insert i M by rfl,card_insert_of_notMem out,two]
  let port (h : T) : W := if h.val=i then ⟨z,zw⟩ else if h.val=j then ⟨u,sub hu⟩ else ⟨v,sub hv⟩
  have casesT (h : T) : h.val=i ∨ h.val=j ∨ h.val=k := by
    have mem := h.property
    change h.val∈insert i M at mem
    simpa only [pair,mem_insert,mem_singleton] using mem
  have ij : i≠j := fun e => out (e ▸ jM)
  have ik : i≠k := fun e => out (e ▸ kM)
  have zu : z≠u := fun e => zd (e ▸ hu)
  have zv : z≠v := fun e => zd (e ▸ hv)
  have inject : Function.Injective port := by
    intro h g eq
    apply Subtype.ext
    have values := congrArg Subtype.val eq
    rcases casesT h with hi|hi|hi <;> rcases casesT g with gi|gi|gi <;>
      simp only [port,hi,gi,if_neg ij.symm,if_neg ik.symm,if_neg jk.symm,Subtype.coe_mk] at values ⊢ <;>
      first | rfl | exact (zu values).elim | exact (zu.symm values).elim | exact (zv values).elim |
        exact (zv.symm values).elim | exact (uv values).elim | exact (uv.symm values).elim
  apply bound T count ⟨port,inject⟩
  intro h
  rcases casesT h with hi|hj|hk
  · simpa [port,hi] using iz
  · simpa [port,hj,ij.symm] using (covers u hu j).mpr jM
  · simpa [port,hk,ik.symm,jk.symm] using (covers v hv k).mpr kM
end Graph189FiveCycleContacts
end
-- Source module Graph189FiveExteriorData
section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189FiveExteriorData
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {a b : V}
theorem window (p : G.Walk a b) (E : Finset V)
    (boundary : ∀ u∈E, ∀ v, G.Adj u v → v∉E → v∈p.support) (hc : G.Connected) (six : G.secondSmallestDegree=6)
    (cap : ∀ v, G.distEven v≤7) (five : E.card=5)
    (limit : ∀ M : Finset (Fin p.support.length), M.card=3 → ∀ f : M↪E,
      (∀ i : M, G.Adj p.support[i.val.val] (f i).val) → False) :
    ∃ M : Finset (Fin p.support.length), M.card=2 ∧
      (∀ v∈E, 6 ≤ G.degree v → ∀ i : Fin p.support.length, G.Adj p.support[i.val] v ↔ i∈M) ∧
      (∀ v∈E, ∀ i : Fin p.support.length, G.Adj p.support[i.val] v → i∈M) ∧
      G.IsClique (E : Set V) ∧ Fintype.card V≤23 := by
  classical
  let D := E.filter (fun v => 6 ≤ G.degree v)
  have sub : D⊆E := filter_subset _ _
  change E.card=5 at five
  have one : (E\D).card≤1 := by
    apply card_le_one.mpr
    intro u hu v hv
    by_contra ne
    have h := OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) u v ne
    rcases h with h|h
    · exact (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,by omega⟩)
    · exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,by omega⟩)
  have many : 3 ≤ D.card := by have n := card_sdiff_add_card_eq_card sub; omega
  let row (v : V) := (univ : Finset (Fin p.support.length)).filter (fun i => G.Adj p.support[i.val] v)
  have supported (v : V) (vd : v∈D) :
      insert v (G.neighborFinset v)⊆E∪(row v).image (fun i => p.support[i.val]) := by
    intro u hu
    rcases mem_insert.mp hu with rfl|eu
    · exact mem_union_left _ (sub vd)
    by_cases ue : u∈E
    · exact mem_union_left _ ue
    have on : u∈p.support := boundary v (sub vd) u ((G.mem_neighborFinset _ _).mp eu) ue
    obtain ⟨i,hi,value⟩ := List.mem_iff_getElem.mp on
    exact mem_union_right _ (mem_image.mpr ⟨⟨i,hi⟩,mem_filter.mpr ⟨mem_univ _,by
      change G.Adj p.support[i] v
      rw [value]
      exact ((G.mem_neighborFinset _ _).mp eu).symm⟩,value⟩)
  have rows (v : V) (vd : v∈D) : 2≤(row v).card := by
    have h := (card_le_card (supported v vd)).trans (card_union_le _ _)
    rw [card_insert_of_notMem (by simp),G.card_neighborFinset_eq_degree,five] at h
    have bound : ((row v).image (fun i => p.support[i.val])).card≤(row v).card := card_image_le
    have hi := (mem_filter.mp vd).2
    omega
  obtain ⟨M,two,full,all⟩ := Graph189FiveCycleContacts.pair p E D sub many rows limit
  let P := M.image (fun i => p.support[i.val])
  have small : P.card≤2 := card_image_le.trans two.le
  have marked {u v : V} (ue : u∈E) (touch : G.Adj u v) (vp : v∈p.support) : v∈P := by
    obtain ⟨i,hi,value⟩ := List.mem_iff_getElem.mp vp
    exact mem_image.mpr ⟨⟨i,hi⟩,all u ue ⟨i,hi⟩ (by change G.Adj p.support[i] u; rw [value]; exact touch.symm),value⟩
  have exactN {u : V} (ud : u∈D) : G.neighborFinset u=E.erase u∪P := by
    have inc : G.neighborFinset u⊆E.erase u∪P := by
      intro v hv
      have e := (G.mem_neighborFinset _ _).mp hv
      by_cases ve : v∈E
      · exact mem_union_left _ (mem_erase.mpr ⟨e.ne.symm,ve⟩)
      exact mem_union_right _ (marked (sub ud) e (boundary u (sub ud) v e ve))
    apply eq_of_subset_of_card_le inc
    have h := card_union_le (E.erase u) P
    rw [card_erase_of_mem (sub ud),five] at h
    rw [G.card_neighborFinset_eq_degree]
    have high := (mem_filter.mp ud).2
    omega
  have sees {u v : V} (ud : u∈D) (ve : v∈E) (uv : u≠v) : G.Adj u v := by
    apply (G.mem_neighborFinset _ _).mp
    rw [exactN ud]
    exact mem_union_left _ (mem_erase.mpr ⟨uv.symm,ve⟩)
  have clique : G.IsClique (E : Set V) := by
    intro u ue v ve ne
    by_cases ud : u∈D
    · exact sees ud ve ne
    by_cases vd : v∈D
    · exact (sees vd ue ne.symm).symm
    exact False.elim (ne (card_le_one.mp one u (mem_sdiff.mpr ⟨ue,ud⟩) v (mem_sdiff.mpr ⟨ve,vd⟩)))
  obtain ⟨x,xd⟩ := card_pos.mp (show 0 < D.card by omega)
  have arms (v : V) (vp : v∈P) : G.Adj x v := by
    apply (G.mem_neighborFinset _ _).mp
    rw [exactN xd]
    exact mem_union_right _ vp
  have cover (v : V) (layer : v∈Graph189LayerCover.layer G x 2) : ∃ u∈P,G.Adj u v := by
    have d := Graph189LayerCover.in_layer.mp layer
    have ed : G.edist x v=2 := by rw [←(hc x v).coe_dist_eq_edist,d]; rfl
    obtain ⟨different,missing,u,adj⟩ := edist_eq_two_iff.mp ed
    obtain ⟨xu,vu⟩ := G.mem_commonNeighbors.mp adj
    have pos := (G.mem_neighborFinset _ _).mpr xu
    rw [exactN xd] at pos
    rcases mem_union.mp pos with ue|up
    · have ve : v∉E := fun h => missing (sees xd h different)
      have vp : v∈p.support := boundary u (mem_erase.mp ue).2 v vu.symm ve
      obtain ⟨i,hi,value⟩ := List.mem_iff_getElem.mp vp
      have im := all u (mem_erase.mp ue).2 ⟨i,hi⟩ (by change G.Adj p.support[i] u; rw [value]; exact vu)
      exact False.elim (missing (arms v (mem_image.mpr ⟨⟨i,hi⟩,im,value⟩)))
    · exact ⟨u,up,vu.symm⟩
  have dx : G.degree x≤6 := by
    rw [←G.card_neighborFinset_eq_degree,exactN xd]
    have h := card_union_le (E.erase x) P
    rw [card_erase_of_mem (sub xd),five] at h
    omega
  obtain ⟨n,smallN,_,bd⟩ := Graph189LayerCover.order_of_cover G hc x 6 cap P arms cover
  have result : Fintype.card V≤23 := by
    have cases : n=0 ∨ n=1 ∨ n=2 := by omega
    rcases cases with rfl|rfl|rfl <;> omega
  exact ⟨M,two,fun v ve high => full v (mem_filter.mpr ⟨ve,high⟩),all,clique,result⟩
theorem data (p : G.Walk a b) (hc : G.Connected) (six : G.secondSmallestDegree=6)
    (cap : ∀ v, G.distEven v≤7) (five : p.support.toFinsetᶜ.card=5)
    (limit : ∀ M : Finset (Fin p.support.length), M.card=3 → ∀ f : M↪(p.support.toFinsetᶜ : Finset V),
      (∀ i : M, G.Adj p.support[i.val.val] (f i).val) → False) :
    let E := p.support.toFinsetᶜ
    ∃ M : Finset (Fin p.support.length), M.card=2 ∧
      (∀ v∈E, 6 ≤ G.degree v → ∀ i : Fin p.support.length, G.Adj p.support[i.val] v ↔ i∈M) ∧
      (∀ v∈E, ∀ i : Fin p.support.length, G.Adj p.support[i.val] v → i∈M) ∧
      G.IsClique (E : Set V) ∧ Fintype.card V≤23 := by
  exact window p p.support.toFinsetᶜ (fun _ _ _ _ outside => by simpa using outside) hc six cap five limit
end Graph189FiveExteriorData
end
-- Source module Graph189FiveCycleExchange
section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189FiveCycleExchange
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a b x y : V}
theorem impossible (p : G.Walk a b) (hp : p.IsPath) (t : Fin p.support.length)
    (mx : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → r.length ≤ p.length)
    (q : G.Walk x y) (hq : q.IsPath) (outside : List.Disjoint q.support p.support)
    (length : q.support.length=5) (room : p.support.length≤18)
    (M : Finset (Fin p.support.length)) (two : M.card=2)
    (first : ∀ i : Fin p.support.length, G.Adj p.support[i.val] x ↔ i∈M)
    (last : ∀ i∈M, G.Adj p.support[i.val] y)
    (common : ∀ {u v}, ∀ r : G.Walk u v, r.IsPath → p.support[t.val]∈r.support →
      q.support⊆r.support → r.length=p.length →
      ∀ c∈r.support, ∀ u∉r.support, ∀ w∉r.support, G.Adj c u → G.Adj c w)
    (cap : G.distEven x≤7) : False := by
  classical
  let A := M.orderEmbOfFin two
  let I := A 0
  let J := A 1
  have im : I∈M := M.orderEmbOfFin_mem two 0
  have jm : J∈M := M.orderEmbOfFin_mem two 1
  have lt : I < J := A.strictMono (show (0:Fin 2)<1 by decide)
  have pair : M={I,J} := by
    symm
    apply eq_of_subset_of_card_le (by simpa [insert_subset_iff] using And.intro im jm)
    rw [two,card_pair lt.ne]
  have backwards : List.Disjoint q.reverse.support p.support := by simpa [Walk.support_reverse] using outside
  have left := prefix_of_detour p hp mx I q.reverse hq.reverse backwards ((first I).mpr im).symm
  have middle := interval_of_detour p hp mx I J lt q hq outside ((first I).mpr im) (last J jm).symm
  have right := suffix_of_detour p hp mx J q.reverse hq.reverse backwards (last J jm)
  rw [Walk.support_reverse,List.length_reverse,length] at left right
  rw [length] at middle
  have choose : (I.val=5 ∧ I.val ≤ t.val) ∨
      (J.val=I.val+6 ∧ (t.val ≤ I.val ∨ J.val ≤ t.val)) ∨
      (p.support.length=J.val+6 ∧ t.val ≤ J.val) := by omega
  have gap : ∃ lo hi, lo < hi ∧ hi ≤ p.support.length ∧ hi-lo=5 ∧ (t.val < lo ∨ hi ≤ t.val) ∧
      (lo=0 ∨ ∃ i∈M,i.val+1=lo) ∧ (hi=p.support.length ∨ ∃ i∈M,i.val=hi) ∧
      (0 < lo ∨ hi < p.support.length) ∧ ∀ j∈Ico lo hi, j≠I.val ∧ j≠J.val := by
    rcases choose with ⟨e,keep⟩|⟨e,keep⟩|⟨e,keep⟩
    · refine ⟨0,I.val,by omega,I.isLt.le,by omega,Or.inr keep,Or.inl rfl,Or.inr ⟨I,im,rfl⟩,Or.inr I.isLt,?_⟩
      intro j hj
      have := mem_Ico.mp hj
      omega
    · refine ⟨I.val+1,J.val,by omega,J.isLt.le,by omega,by omega,Or.inr ⟨I,im,rfl⟩,
        Or.inr ⟨J,jm,rfl⟩,Or.inl (by omega),?_⟩
      intro j hj
      have := mem_Ico.mp hj
      omega
    · refine ⟨J.val+1,p.support.length,by omega,le_rfl,by omega,Or.inl (by omega),
        Or.inr ⟨J,jm,rfl⟩,Or.inl rfl,Or.inl (by omega),?_⟩
      intro j hj
      have := mem_Ico.mp hj
      omega
  obtain ⟨lo,hi,ne,top,sz,safe,lb,ub,one,empty⟩ := gap
  have witnesses := interval_exchange_witnesses_with_route p hp t M q hq outside
    (fun i h => ⟨(first i).mpr h,last i h⟩) common ne top (sz.trans length.symm) safe lb ub one
  have marks : contactPositions p x={I.val,J.val} := by
    ext n
    constructor
    · intro h
      obtain ⟨hn,edge⟩ := (mem_contactPositions _ _ _).mp h
      have m := (first ⟨n,hn⟩).mp (by simpa only [get_at] using edge)
      simpa only [pair,mem_insert,mem_singleton,Fin.ext_iff] using m
    · intro h
      rcases mem_insert.mp h with e|e
      · subst n
        exact (mem_contactPositions _ _ _).mpr ⟨I.isLt,by simpa only [get_at] using (first I).mpr im⟩
      · obtain rfl := mem_singleton.mp e
        exact (mem_contactPositions _ _ _).mpr ⟨J.isLt,by simpa only [get_at] using (first J).mpr jm⟩
  exact Graph189FourTerminalGap.impossible_of_length p hp
    (List.disjoint_left.mp outside q.start_mem_support) (i:=I.val) (j:=J.val) (lo:=lo) (hi:=hi) (m:=5)
    (by omega) (by omega) (by omega)
    marks top (by rw [←sz,Nat.add_sub_of_le ne.le]) empty witnesses cap
end Graph189FiveCycleExchange
end
-- Source module Graph189FiveCycleSpanning
section
open Finset SimpleGraph Graph189ExteriorGap Graph189ExteriorDegreeCycle
namespace Graph189FiveCycleSpanning
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem excluded (hcG : G.Connected) (degree : G.secondSmallestDegree=6)
    (cap : ∀ v, G.distEven v≤7) (minimum : ∀ v, 3 ≤ G.degree v)
    {a b r : V} (p : G.Walk a b) (hp : p.IsPath)
    (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (C : G.Walk r r) (hc : C.IsCycle) (five : C.length=5) (off : ∀ v∈C.support,v∉p.support)
    (size : p.support.toFinsetᶜ.card=5) : False := by
  classical
  let E := p.support.toFinsetᶜ
  let W := C.support.toFinset
  have we : W=E := eq_of_subset_of_card_le (fun v hv => mem_compl.mpr fun h =>
    off v (List.mem_toFinset.mp hv) (List.mem_toFinset.mp h)) (by
      have n : W.card=5 := (Graph189SixCycleExtra.cycle_card C hc).trans five
      change E.card=5 at size
      omega)
  have order : Fintype.card V≤25 := by
    obtain ⟨z,sz⟩ := Graph189QuadraticOrder.second_attained (G:=G)
    have quad := Graph189QuadraticOrder.rooted hcG z 6 cap
    rw [sz,degree] at quad
    omega
  have limit (M : Finset (Fin p.support.length)) (three : M.card=3) (f : M↪E)
      (contact : ∀ i : M, G.Adj p.support[i.val.val] (f i).val) : False := by
    let incl : E↪W := ⟨fun u => ⟨u.val,we.symm ▸ u.property⟩,fun _ _ e => Subtype.ext (congrArg (fun t : W => t.val) e)⟩
    have lower := Graph189FiveCycleContacts.triple p hp mx C hc five off M three (f.trans incl) contact
    omega
  obtain ⟨M,two,full,_,clique,short⟩ := Graph189FiveExteriorData.data p hcG degree cap size limit
  obtain ⟨z,high⟩ : ∃ z, ∀ u, u≠z → 6 ≤ G.degree u := by
    by_cases high : ∀ u, 6 ≤ G.degree u
    · exact ⟨a,fun u _ => high u⟩
    push Not at high
    obtain ⟨z,lo⟩ := high
    exact ⟨z,fun u ne => by
      have h := OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) u z ne
      omega⟩
  have many : 2≤(E.erase z).card := by
    change E.card=5 at size
    by_cases inE : z∈E
    · rw [card_erase_of_mem inE,size]; decide
    · rw [erase_eq_of_notMem inE,size]; decide
  obtain ⟨x,xx,y,yy,xy⟩ := one_lt_card.mp (show 1<(E.erase z).card by omega)
  obtain ⟨xz,xe⟩ := mem_erase.mp xx
  obtain ⟨yz,ye⟩ := mem_erase.mp yy
  let X : E := ⟨x,xe⟩
  let Y : E := ⟨y,ye⟩
  let H := G.induce (E : Set V)
  have all : H=⊤ := by
    ext u v
    constructor
    · exact fun h => h.ne
    · exact fun h => clique u.property v.property (fun eq => h (Subtype.ext eq))
  obtain ⟨s,hs⟩ : ∃ s : H.Walk X Y, s.IsHamiltonian := by
    rw [all]
    exact Graph189TerminalLeafClosure.complete_prescribed _ _ (fun e => xy (congrArg Subtype.val e))
  let inc := (Embedding.induce (G:=G) (E : Set V)).toHom
  let q := s.map inc
  have qp : q.IsPath := hs.isPath.map Subtype.val_injective
  have qlen : q.support.length=5 := by
    change (s.map inc).support.length=5
    rw [Walk.support_map,List.length_map,hs.length_support]
    change Fintype.card E=5
    rw [Fintype.card_coe]; exact size
  have onQ {v : V} (ve : v∈E) : v∈q.support := by
    change v∈(s.map inc).support
    rw [Walk.support_map]
    exact List.mem_map.mpr ⟨⟨v,ve⟩,hs.mem_support ⟨v,ve⟩,rfl⟩
  have dis : List.Disjoint q.support p.support := by
    apply List.disjoint_left.mpr
    intro v hv
    change v∈(s.map inc).support at hv
    rw [Walk.support_map] at hv
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
    exact fun hit => (mem_compl.mp u.property) (List.mem_toFinset.mpr hit)
  have pop := card_add_card_compl p.support.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup] at pop
  change p.support.length+E.card=Fintype.card V at pop
  let t : Fin p.support.length := if on : z∈p.support then
    ⟨p.support.idxOf z,List.idxOf_lt_length_iff.mpr on⟩ else ⟨0,by have := p.length_support; omega⟩
  have keep {L : List V} (old : p.support[t.val]∈L) (new : q.support⊆L) : z∈L := by
    by_cases on : z∈p.support
    · simpa [t,on,List.getElem_idxOf] using old
    · exact new (onQ (mem_compl.mpr (fun h => on (List.mem_toFinset.mp h))))
  apply Graph189FiveCycleExchange.impossible p hp t mx q qp dis qlen (by change E.card=5 at size; omega)
    M two (full x xe (high x xz)) (fun i mi => (full y ye (high y yz) i).mpr mi) _ (cap x)
  intro a' b' s' path old new eq c seen u un w wn cu
  have sz := s'.length_support
  have pp := p.length_support
  let F := s'.support.toFinsetᶜ
  have pop' := card_add_card_compl s'.support.toFinset
  rw [List.toFinset_card_of_nodup path.support_nodup] at pop'
  change s'.support.length+F.card=Fintype.card V at pop'
  change E.card=5 at size
  have sf : F.card=5 := by omega
  have max' : ∀ {u v}, ∀ t : G.Walk u v, t.IsPath → t.length ≤ s'.length := fun t ht => eq ▸ mx t ht
  have away (v : V) (vf : v∈F) : v∉s'.support := fun h => (mem_compl.mp vf) (List.mem_toFinset.mpr h)
  have large (v : V) (vf : v∈F) : 6 ≤ G.degree v := high v (fun e => away _ vf (e ▸ keep old new))
  have quota (v : V) : (univ.filter (fun w => G.dist v w=2)).card≤6 := by
    let D := univ.filter (fun w => G.dist v w=2)
    have inc : insert v D⊆univ.filter (fun w => Even (G.dist v w)) := by
      intro w hw
      rcases mem_insert.mp hw with rfl|h
      · simp
      · exact mem_filter.mpr ⟨mem_univ _,by simp [(mem_filter.mp h).2]⟩
    have bound := card_le_card inc
    rw [card_insert_of_notMem (by simp [D])] at bound
    change D.card+1 ≤ G.distEven v at bound
    exact Nat.le_of_succ_le_succ (bound.trans (cap v))
  let J := G.induce (F : Set V)
  have dense (v : F) : Fintype.card F+1≤2*J.degree v := by
    have half := (high_exterior_half s' path max' (away v.val v.property) (quota v.val) (large _ v.property)
      minimum (fun a b la lb => by
        by_contra ne
        have h := OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) a b ne
        omega)).2
    have int : J.degree v=(G.neighborFinset v.val\s'.support.toFinset).card := by
      rw [degree_induce_filter]
      congr 1
      ext w
      simp [F]
    rw [Fintype.card_coe,sf,int]
    have := large _ v.property
    omega
  have bounds (N : Finset (Fin s'.support.length)) (three : N.card=3) (f : N↪F)
      (edges : ∀ i : N, G.Adj s'.support[i.val.val] (f i).val) : False := by
    have n := exterior_hamilton_connected_matching s' path max' F (by omega) away
      (fun i j ne => by
        apply Graph189TerminalLeafClosure.prescribed_of_supergraph (G:=J) le_top _
          (Graph189TerminalLeafClosure.complete_prescribed i j ne)
        intro u v _ _
        have h := dense u
        have h' := dense v
        change Fintype.card F+1 ≤ J.degree u+J.degree v
        omega) N
      (card_pos.mp (by omega)) f edges
    rw [three,sf] at n
    omega
  obtain ⟨M',_,full',_⟩ := Graph189FiveExteriorData.data s' hcG degree cap sf bounds
  obtain ⟨i,hi,val⟩ := List.mem_iff_getElem.mp seen
  let I : Fin s'.support.length := ⟨i,hi⟩
  have eu : u∈F := mem_compl.mpr (fun h => un (List.mem_toFinset.mp h))
  have ew : w∈F := mem_compl.mpr (fun h => wn (List.mem_toFinset.mp h))
  have im := (full' u eu (large u eu) I).mp (by change G.Adj s'.support[i] u; rwa [val])
  have want := (full' w ew (large w ew) I).mpr im
  simpa only [I,val] using want
end Graph189FiveCycleSpanning
end
-- Source module Graph189FiveCycleSixData
section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189FiveCycleSixData
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {a b r : V}
omit [Fintype V] [Nontrivial V] [DecidableRel G.Adj] in
theorem two_marks (p : G.Walk a b) (hp : p.IsPath)
    (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (C : G.Walk r r) (hc : C.IsCycle) (off : ∀ v∈C.support,v∉p.support)
    {u v : V} (uv : s(u,v)∈C.edges) {i j : ℕ}
    (im : i∈contactPositions p u) (jm : j∈contactPositions p v) (ne : i≠j) :
    (C.length≤ i ∧ i+1+C.length ≤ j ∧ j+1+C.length ≤ p.support.length) ∨
    (C.length ≤ j ∧ j+1+C.length≤ i ∧ i+1+C.length ≤ p.support.length) := by
  obtain ⟨li,ci⟩ := (mem_contactPositions _ _ _).mp im
  obtain ⟨lj,cj⟩ := (mem_contactPositions _ _ _).mp jm
  let I : Fin p.support.length := ⟨i,li⟩
  let K : Fin p.support.length := ⟨j,lj⟩
  have l : G.Adj p.support[I.val] u := by simpa only [I,get_at] using ci
  have h : G.Adj p.support[K.val] v := by simpa only [K,get_at] using cj
  rcases lt_or_gt_of_ne ne with before|after
  · exact Or.inl (Graph189CycleEdgeMarks.positions p hp mx C hc off uv (show I < K from before) l h)
  · exact Or.inr (Graph189CycleEdgeMarks.positions p hp mx C hc off (Sym2.eq_swap ▸ uv) (show K < I from after) h l)
theorem data (hcG : G.Connected)
    (cap : (univ.image (distEven G)).max' (by simp)≤1+G.secondSmallestDegree)
    (degree : G.secondSmallestDegree=6) (conn : 2 ≤ G.vertexConnectivity) (minimum : ∀ v, 3 ≤ G.degree v)
    (p : G.Walk a b) (hp : p.IsPath) (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (C : G.Walk r r) (hc : C.IsCycle) (five : C.length=5) (off : ∀ v∈C.support,v∉p.support)
    (size : p.support.toFinsetᶜ.card=6) :
    ∃ w, w∉p.support ∧ w∉C.support ∧ insert w C.support.toFinset=p.support.toFinsetᶜ ∧
      G.degree w<6 ∧ (∀ v∈C.support, 6 ≤ G.degree v) ∧
      (G.neighborFinset w\p.support.toFinset)=(G.neighborFinset w∩C.support.toFinset) ∧
      (G.neighborFinset w\p.support.toFinset).card≤2 ∧
      (∀ v∈C.support, 1≤(contactPositions p v).card) ∧
      (∀ v∈C.support, ¬G.Adj w v → 2≤(contactPositions p v).card) ∧
      17 ≤ p.support.length ∧ 23 ≤ Fintype.card V ∧ 4 ≤ G.degree w ∧
      (univ.filter (fun v => G.dist w v=2)).card≤6 := by
  classical
  let E := p.support.toFinsetᶜ
  let W := C.support.toFinset
  have inc : W⊆E := fun v hv => mem_compl.mpr fun h => off v (List.mem_toFinset.mp hv) (List.mem_toFinset.mp h)
  have wc : W.card=5 := (Graph189SixCycleExtra.cycle_card C hc).trans five
  change E.card=6 at size
  obtain ⟨w,hw⟩ := card_pos.mp (show 0<(E\W).card by rw [card_sdiff_of_subset inc,size,wc]; decide)
  obtain ⟨we,wc'⟩ := mem_sdiff.mp hw
  have wp : w∉p.support := fun h => (mem_compl.mp we) (List.mem_toFinset.mpr h)
  have wC : w∉C.support := fun h => wc' (List.mem_toFinset.mpr h)
  have cover : insert w W=E := eq_of_subset_of_card_le (insert_subset we inc)
    (by rw [card_insert_of_notMem wc',wc,size])
  have our : G.neighborFinset w\p.support.toFinset=G.neighborFinset w∩W := by
    ext v
    constructor
    · intro hv
      obtain ⟨nb,np⟩ := mem_sdiff.mp hv
      have ve : v∈E := mem_compl.mpr np
      rw [←cover] at ve
      exact mem_inter.mpr ⟨nb,(mem_insert.mp ve).resolve_left ((G.mem_neighborFinset _ _).mp nb).ne.symm⟩
    · intro hv
      obtain ⟨nb,vc⟩ := mem_inter.mp hv
      exact mem_sdiff.mpr ⟨nb,mem_compl.mp (inc vc)⟩
  obtain ⟨two,u,v,uv,wu,wv⟩ := Graph189FiveCycleRing.outside_neighbors hcG cap degree conn p hp mx C hc five off wp wC
  have tw : (G.neighborFinset w\p.support.toFinset).card≤2 := by rw [our]; exact two
  have point (v : V) : G.distEven v≤7 := by
    have n := (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
    omega
  have quota : (univ.filter (fun v => G.dist w v=2)).card≤6 := by
    let S := univ.filter (fun v => G.dist w v=2)
    have inc : insert w S⊆univ.filter (fun v => Even (G.dist w v)) := by
      intro v h
      rcases mem_insert.mp h with rfl|h
      · simp
      · exact mem_filter.mpr ⟨mem_univ _,by simp [(mem_filter.mp h).2]⟩
    have n := card_le_card inc
    rw [card_insert_of_notMem (by simp [S])] at n
    change S.card+1 ≤ G.distEven w at n
    exact Nat.le_of_succ_le_succ (n.trans (point w))
  have low : G.degree w<6 := by
    by_contra! high
    have half := (high_exterior_half p hp mx wp quota high minimum
      (fun a b la lb => by
        by_contra ne
        have pair := OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) a b ne
        omega)).2
    omega
  have high (v : V) (cv : v∈C.support) : 6 ≤ G.degree v := by
    have ne : v≠w := fun e => wC (e ▸ cv)
    have pair := OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) v w ne
    omega
  have count (v : V) : (G.neighborFinset v\p.support.toFinset).card+(contactPositions p v).card=G.degree v := by
    rw [contact_card_neighbors p hp,←G.card_neighborFinset_eq_degree]
    exact card_sdiff_add_card_inter _ _
  have neighborhood (v : V) (cv : v∈C.support) : G.neighborFinset v\p.support.toFinset⊆E.erase v := by
    intro x hx
    obtain ⟨vx,np⟩ := mem_sdiff.mp hx
    exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp vx).ne.symm,mem_compl.mpr np⟩
  have positive (v : V) (cv : v∈C.support) : 1≤(contactPositions p v).card := by
    have n := card_le_card (neighborhood v cv)
    rw [card_erase_of_mem (inc (List.mem_toFinset.mpr cv)),size] at n
    have := high v cv
    have := count v
    omega
  have rich (v : V) (cv : v∈C.support) (notw : ¬G.Adj w v) : 2≤(contactPositions p v).card := by
    have sub : G.neighborFinset v\p.support.toFinset⊆(E.erase v).erase w := by
      intro y hy
      have e := (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hy).1
      exact mem_erase.mpr ⟨fun eq => notw (eq ▸ e).symm,neighborhood v cv hy⟩
    have dif : w≠v := fun e => wC (e ▸ cv)
    have n := card_le_card sub
    rw [card_erase_of_mem (mem_erase.mpr ⟨dif,we⟩),card_erase_of_mem (inc (List.mem_toFinset.mpr cv)),size] at n
    have := high v cv
    have := count v
    omega
  have ru := rich u (C.fst_mem_support_of_mem_edges uv) wu
  have rv := rich v (C.snd_mem_support_of_mem_edges uv) wv
  obtain ⟨i,im⟩ := card_pos.mp (show 0<(contactPositions p u).card by omega)
  obtain ⟨j,jm,ne⟩ := exists_mem_ne (show 1<(contactPositions p v).card by omega) i
  have spread := two_marks p hp mx C hc off uv im jm ne.symm
  have pop := card_add_card_compl p.support.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup] at pop
  change p.support.length+E.card=Fintype.card V at pop
  have n := Graph189QuadraticOrder.rooted hcG w 6 point
  exact ⟨w,wp,wC,cover,low,high,our,tw,positive,rich,by omega,by omega,by omega,quota⟩
end Graph189FiveCycleSixData
end
-- Source module Graph189FiveCycleIsolated
section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189FiveCycleIsolated
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem excluded (hcG : G.Connected)
    (cap : (univ.image (distEven G)).max' (by simp)≤1+G.secondSmallestDegree)
    (degree : G.secondSmallestDegree=6) (conn : 2 ≤ G.vertexConnectivity) (minimum : ∀ v, 3 ≤ G.degree v)
    {a b r : V} (p : G.Walk a b) (hp : p.IsPath) (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (C : G.Walk r r) (hc : C.IsCycle) (five : C.length=5) (off : ∀ v∈C.support,v∉p.support)
    (size : p.support.toFinsetᶜ.card=6) {w : V} (wp : w∉p.support) (wc : w∉C.support)
    (high : 4 ≤ G.degree w) (low : G.degree w<6) (isolated : G.neighborFinset w\p.support.toFinset=∅)
    (quota : (univ.filter (fun v => G.dist w v=2)).card≤6) : False := by
  classical
  have count := card_sdiff_add_card_inter (G.neighborFinset w) p.support.toFinset
  rw [isolated,card_empty,zero_add,G.card_neighborFinset_eq_degree,←contact_card_neighbors p hp] at count
  have pair : ∃ i, i∈contactPositions p w ∧ i+2∈contactPositions p w := by
    by_contra! none
    have disjoint (i : ℕ) (im : i∈contactPositions p w) (j : ℕ) (jm : j∈contactPositions p w)
        (lt : i < j) : i+3 ≤ j := by
      obtain ⟨ii,ci⟩ := (mem_contactPositions p w i).mp im
      obtain ⟨jj,cj⟩ := (mem_contactPositions p w j).mp jm
      have step := omitted_contact_spacing p hp mx wp ⟨i,ii⟩ ⟨j,jj⟩ (show (⟨i,ii⟩:Fin p.support.length)<⟨j,jj⟩ from lt)
        (by simpa only [get_at] using ci) (by simpa only [get_at] using cj)
      change i+2 ≤ j at step
      have ne : i+2≠j := fun eq => none i im (eq ▸ jm)
      omega
    have bound := double_positions_le_path_shell p hp mx wp disjoint
    have inc : p.support.toFinset.filter (fun v => G.dist w v=2)⊆univ.filter (fun v => G.dist w v=2) := by
      intro v hv
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
    have n := (card_le_card inc).trans quota
    omega
  obtain ⟨i,im,jm⟩ := pair
  obtain ⟨_,ci⟩ := (mem_contactPositions p w i).mp im
  obtain ⟨jj,cj⟩ := (mem_contactPositions p w (i+2)).mp jm
  obtain ⟨u,v,q,hq,eq,supp⟩ := swap_contact_midpoint p hp wp i jj ci cj
  have contains : w∈q.support := List.mem_toFinset.mp (supp ▸ mem_insert_self _ _)
  have outside (v : V) (cv : v∈C.support) : v∉q.support := by
    intro h
    have mem := List.mem_toFinset.mpr h
    rw [supp] at mem
    rcases mem_insert.mp mem with rfl|e
    · exact wc cv
    · exact off _ cv (List.mem_toFinset.mp (mem_erase.mp e).2)
  have pn := card_add_card_compl p.support.toFinset
  have qn := card_add_card_compl q.support.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup] at pn
  rw [List.toFinset_card_of_nodup hq.support_nodup] at qn
  have ps := p.length_support
  have qs := q.length_support
  obtain ⟨v,vq,_,_,small,_⟩ := Graph189FiveCycleSixData.data hcG cap degree conn minimum q hq
    (fun t ht => eq ▸ mx t ht) C hc five outside (by omega)
  have distinct : v≠w := fun e => vq (e ▸ contains)
  have high := OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) v w distinct
  omega
end Graph189FiveCycleIsolated
end
-- Source module Graph189FiveCycleAttached
section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189FiveCycleAttached
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b : V}
omit [DecidableEq V] in
theorem finite_rows [DecidableRel G.Adj] (p : G.Walk a b) (u : V) :
    ((univ : Finset (Fin p.support.length)).filter (fun i => G.Adj p.support[i.val] u)).card =
      (contactPositions p u).card := by
  classical
  let F := (univ : Finset (Fin p.support.length)).filter (fun i => G.Adj p.support[i.val] u)
  have eq : F.image Fin.val=contactPositions p u := by
    ext i
    constructor
    · intro h
      obtain ⟨j,jF,rfl⟩ := mem_image.mp h
      exact (mem_contactPositions _ _ _).mpr ⟨j.isLt,by simpa only [get_at] using (mem_filter.mp jF).2⟩
    · intro h
      obtain ⟨valid,ed⟩ := (mem_contactPositions _ _ _).mp h
      exact mem_image.mpr ⟨⟨i,valid⟩,mem_filter.mpr ⟨mem_univ _,by change G.Adj p.support[i] u; rwa [get_at]⟩,rfl⟩
  rw [←eq,card_image_of_injective _ Fin.val_injective]
variable [Fintype V] [Nontrivial V] [DecidableRel G.Adj]
theorem excluded (hcG : G.Connected)
    (cap : (univ.image (distEven G)).max' (by simp)≤1+G.secondSmallestDegree)
    (degree : G.secondSmallestDegree=6) (conn : 2 ≤ G.vertexConnectivity) (minimum : ∀ v, 3 ≤ G.degree v)
    {r : V} (p : G.Walk a b) (hp : p.IsPath) (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (C : G.Walk r r) (hc : C.IsCycle) (five : C.length=5) (off : ∀ v∈C.support,v∉p.support)
    (size : p.support.toFinsetᶜ.card=6) : False := by
  classical
  obtain ⟨w,wp,wc,_,low,high,ext,tw,positive,rich,pl,nl,wd,quota⟩ :=
    Graph189FiveCycleSixData.data hcG cap degree conn minimum p hp mx C hc five off size
  let W := C.support.toFinset
  let S := G.neighborFinset w∩W
  by_cases empty : S=∅
  · exact Graph189FiveCycleIsolated.excluded hcG cap degree conn minimum p hp mx C hc five off size
      wp wc wd low (ext.trans empty) quota
  obtain ⟨u,us⟩ := nonempty_iff_ne_empty.mpr empty
  have wu := (G.mem_neighborFinset _ _).mp (mem_inter.mp us).1
  have uc := List.mem_toFinset.mp (mem_inter.mp us).2
  have half := half_degree_outside_longest p hp mx wp (off u uc) wu quota (high u uc)
  have two : S.card=2 := by
    change G.neighborFinset w\p.support.toFinset=S at ext
    rw [ext] at tw half
    omega
  have dw : G.degree w=4 := by omega
  have point (v : V) : G.distEven v≤7 := by
    have h := (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
    omega
  have n := Graph189QuadraticOrder.rooted hcG w 6 point
  have pop := card_add_card_compl p.support.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup] at pop
  have order : Fintype.card V=23 := by omega
  have len : p.support.length=17 := by omega
  let D := W\G.neighborFinset w
  have sub : D⊆W := sdiff_subset
  have many : 3 ≤ D.card := by
    have n := card_sdiff_add_card_inter W (G.neighborFinset w)
    rw [inter_comm] at n
    change D.card+S.card=W.card at n
    have five' : W.card=5 := (Graph189SixCycleExtra.cycle_card C hc).trans five
    omega
  have rows (v : V) (vd : v∈D) : 2≤((univ : Finset (Fin p.support.length)).filter
      (fun i => G.Adj p.support[i.val] v)).card := by
    rw [finite_rows]
    exact rich v (List.mem_toFinset.mp (sub vd)) (fun h => (mem_sdiff.mp vd).2 ((G.mem_neighborFinset _ _).mpr h))
  obtain ⟨M,count,all,cover⟩ := Graph189FiveCycleContacts.pair p W D sub many rows (by
    intro M three f edges
    have n := Graph189FiveCycleContacts.triple p hp mx C hc five off M three f edges
    omega)
  obtain ⟨_,d,e,de,noD,noE⟩ := Graph189FiveCycleRing.outside_neighbors hcG cap degree conn p hp mx C hc five off wp wc
  have dd : d∈D := mem_sdiff.mpr ⟨List.mem_toFinset.mpr (C.fst_mem_support_of_mem_edges de),
    fun h => noD ((G.mem_neighborFinset _ _).mp h)⟩
  have ed : e∈D := mem_sdiff.mpr ⟨List.mem_toFinset.mpr (C.snd_mem_support_of_mem_edges de),
    fun h => noE ((G.mem_neighborFinset _ _).mp h)⟩
  have extreme (i : Fin p.support.length) (im : i∈M) : i.val=5 ∨ i.val=11 := by
    obtain ⟨j,jm,ji⟩ := exists_mem_ne (show 1 < M.card by omega) i
    have vi := (all d dd i).mpr im
    have vj := (all e ed j).mpr jm
    have m := Graph189FiveCycleSixData.two_marks p hp mx C hc off de
      ((mem_contactPositions _ _ _).mpr ⟨i.isLt,by simpa only [get_at] using vi⟩)
      ((mem_contactPositions _ _ _).mpr ⟨j.isLt,by simpa only [get_at] using vj⟩)
      (fun eq => ji (Fin.ext eq.symm))
    omega
  obtain ⟨v,vs,vu⟩ := exists_mem_ne (show 1 < S.card by omega) u
  have wv := (G.mem_neighborFinset _ _).mp (mem_inter.mp vs).1
  have vc := List.mem_toFinset.mp (mem_inter.mp vs).2
  have parts := card_sdiff_add_card_inter (G.neighborFinset w) p.support.toFinset
  rw [ext,G.card_neighborFinset_eq_degree,←contact_card_neighbors p hp] at parts
  change S.card+(contactPositions p w).card=G.degree w at parts
  obtain ⟨i,im⟩ := card_pos.mp (show 0<(contactPositions p w).card by omega)
  obtain ⟨j,jm⟩ := card_pos.mp (show 0<(contactPositions p u).card by have := positive u uc; omega)
  obtain ⟨ii,ci⟩ := (mem_contactPositions _ _ _).mp im
  obtain ⟨jj,cj⟩ := (mem_contactPositions _ _ _).mp jm
  let I : Fin p.support.length := ⟨i,ii⟩
  let J : Fin p.support.length := ⟨j,jj⟩
  have cI : G.Adj p.support[I.val] w := by simpa only [I,get_at] using ci
  have cJ : G.Adj p.support[J.val] u := by simpa only [J,get_at] using cj
  have ex := extreme J (cover u (List.mem_toFinset.mpr uc) J cJ)
  change j=5 ∨ j=11 at ex
  obtain ⟨_,start,join⟩ := Graph189TwoExteriorLinks.cycle_routes C hc
  have extra {x y : V} (wx : G.Adj w x) {q : G.Walk x y} (hq : q.IsPath) (inc : ∀ v∈q.support,v∈C.support.toFinset) :
      (q.cons wx).IsPath ∧ List.Disjoint (q.cons wx).support p.support := by
    exact ⟨(Walk.cons_isPath_iff _ _).mpr ⟨hq,fun h => wc (List.mem_toFinset.mp (inc _ h))⟩,
      List.disjoint_left.mpr (fun t h => (List.mem_cons.mp h).elim (fun e => e ▸ wp)
        (fun hq => off t (List.mem_toFinset.mp (inc t hq))))⟩
  obtain ⟨_,l,lp,long,inside⟩ := start u (List.mem_toFinset.mpr uc)
  obtain ⟨path,away⟩ := extra wu lp inside
  have first := prefix_of_detour p hp mx I (l.cons wu).reverse path.reverse
    (by rw [Walk.support_reverse]; exact List.disjoint_left.mpr fun t ht => List.disjoint_left.mp away (List.mem_reverse.mp ht)) cI.symm
  have last := suffix_of_detour p hp mx I (l.cons wu) path away cI
  rw [Walk.support_reverse,List.length_reverse,Walk.support_cons,List.length_cons] at first
  rw [Walk.support_cons,List.length_cons] at last
  change l.support.length+1≤ i at first
  change i+1+(l.support.length+1) ≤ p.support.length at last
  obtain ⟨q,hq,ql,inc⟩ := join v (List.mem_toFinset.mpr vc) u (List.mem_toFinset.mpr uc) vu
  obtain ⟨simple,dis⟩ := extra wv hq inc
  by_cases forward : i < j
  · have m := interval_of_detour p hp mx I J (show I < J from forward) (q.cons wv) simple dis cI cJ.symm
    rw [Walk.support_cons,List.length_cons] at m
    change i+1+(q.support.length+1) ≤ j at m
    omega
  · have back : j < i := by omega
    have m := interval_of_detour p hp mx J I (show J < I from back) (q.cons wv).reverse simple.reverse
      (by rw [Walk.support_reverse]; exact List.disjoint_left.mpr fun t ht => List.disjoint_left.mp dis (List.mem_reverse.mp ht)) cJ cI.symm
    rw [Walk.support_reverse,List.length_reverse,Walk.support_cons,List.length_cons] at m
    change j+1+(q.support.length+1)≤ i at m
    omega
end Graph189FiveCycleAttached
end
-- Source module Graph189FiveCycleLinks
section
open SimpleGraph Finset Graph189ExteriorGap
namespace Graph189FiveCycleLinks
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Fintype V] [DecidableRel G.Adj] in
theorem same_anchor {a b r : V} (p : G.Walk a b) (C : G.Walk r r) (hc : C.IsCycle)
    (five : C.length=5) (off : ∀v∈C.support,v∉p.support)
    (bound : ∀ {v}, ∀ T : G.Walk v v, T.IsCycle → (∀ w∈T.support,w∉p.support) → T.length≤5)
    (F : Finset V) (away : ∀ v∈F, v∉p.support ∧ v∉C.support)
    {x y : F} (xy : x≠y) (reach : (G.induce (F : Set V)).Reachable x y)
    {u v : V} (uc : u∈C.support) (vc : v∈C.support) (ux : G.Adj u x.val) (yv : G.Adj y.val v) : u=v := by
  classical
  by_contra different
  obtain ⟨s,hs⟩ := reach.exists_isPath
  let emb := (Embedding.induce (G:=G) (F : Set V)).toHom
  let q : G.Walk x.val y.val := s.map emb
  have qp : q.IsPath := hs.map Subtype.val_injective
  have inF {z : V} (h : z∈q.support) : z∈F := by
    rw [show q.support=s.support.map emb from Walk.support_map _ _] at h
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp h
    exact w.property
  have absent (z : V) (zc : z∈C.support) : z∉q.support := fun h => (away z (inF h)).2 zc
  let l := Walk.cons ux (q.concat yv)
  have lp : l.IsPath := (Walk.cons_isPath_iff _ _).mpr ⟨qp.concat (absent v vc) yv,by
    rw [Walk.support_concat,List.mem_append]
    exact not_or.mpr ⟨absent u uc,by simpa using different⟩⟩
  obtain ⟨_,_,join⟩ := Graph189TwoExteriorLinks.cycle_routes C hc
  obtain ⟨h,hp,len,inside⟩ := join v (List.mem_toFinset.mpr vc) u (List.mem_toFinset.mpr uc) (Ne.symm different)
  have beg : v∉h.support.tail := by
    have nd := hp.support_nodup
    rw [←h.cons_tail_support] at nd
    exact (List.nodup_cons.mp nd).1
  have dis : l.support.tail.Disjoint h.support.tail := by
    rw [show l.support.tail=(q.concat yv).support by rfl,Walk.support_concat,List.disjoint_left]
    intro z hz ht
    rcases List.mem_append.mp hz with on|last
    · exact (away z (inF on)).2 (List.mem_toFinset.mp (inside z (List.mem_of_mem_tail ht)))
    · have e := List.mem_singleton.mp last
      exact beg (e ▸ ht)
  have enough : 1 ≤ q.length := by
    have n := s.not_nil_of_ne xy
    have h := Walk.not_nil_iff_lt_length.mp n
    change 1≤(s.map emb).length
    rw [Walk.length_map]
    omega
  have hlen := h.length_support
  have cycle := lp.isCycle_append hp dis (Or.inr (by omega))
  have low := bound (l.append h) cycle (by
    intro z hz
    rcases (Walk.mem_support_append_iff _ _).mp hz with head|tail
    · change z∈(Walk.cons ux (q.concat yv)).support at head
      simp only [Walk.support_cons,Walk.support_concat,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at head
      rcases head with e|mid|e
      · exact e ▸ off u uc
      · exact (away z (inF mid)).1
      · exact e ▸ off v vc
    · exact off z (List.mem_toFinset.mp (inside z tail)))
  simp only [l,Walk.length_append,Walk.length_cons,Walk.length_concat] at low
  omega
theorem component_three (W F : Finset V)
    (two : ∀ v∈F, (G.neighborFinset v∩W).card≤2)
    (min : ∀ v∈F, ∀ w∈F, G.Adj v w → 2≤(G.neighborFinset v∩W).card+(G.neighborFinset v∩F).card)
    (unique : ∀ (x y : F), x≠y → (G.induce (F : Set V)).Reachable x y →
      ∀ u∈W, ∀ v∈W, G.Adj u x.val → G.Adj y.val v → u=v)
    (x : F) (many : 3≤(G.neighborFinset x.val∩W).card+(G.neighborFinset x.val∩F).card) :
    3≤(F.filter (fun v => ∃ h : v∈F, (G.induce (F : Set V)).Reachable x ⟨v,h⟩)).card := by
  classical
  let J := G.induce (F : Set V)
  let T := F.filter (fun v => ∃ h : v∈F, J.Reachable x ⟨v,h⟩)
  by_contra! small
  change T.card<3 at small
  have neighbors {v : F} (tv : J.Reachable x v) : (G.neighborFinset v.val∩F)⊆T.erase v.val := by
    intro u hu
    obtain ⟨vu,uf⟩ := mem_inter.mp hu
    have e := (G.mem_neighborFinset _ _).mp vu
    have step : J.Adj v (⟨u,uf⟩ : F) := e
    exact mem_erase.mpr ⟨e.ne.symm,mem_filter.mpr ⟨uf,uf,tv.trans step.reachable⟩⟩
  have upper {v : F} (tv : J.Reachable x v) : (G.neighborFinset v.val∩F).card≤1 := by
    have h := card_le_card (neighbors tv)
    rw [card_erase_of_mem (mem_filter.mpr ⟨v.property,v.property,tv⟩ : v.val∈T)] at h
    change (G.neighborFinset v.val∩F).card ≤ T.card-1 at h
    omega
  have a := upper (v:=x) Reachable.rfl
  have ap := two x.val x.property
  obtain ⟨y,yn⟩ := card_pos.mp (show 0<(G.neighborFinset x.val∩F).card by omega)
  obtain ⟨xy,yF⟩ := mem_inter.mp yn
  let Y : F := ⟨y,yF⟩
  have step : J.Adj x Y := (G.mem_neighborFinset _ _).mp xy
  have smallY := upper step.reachable
  change (G.neighborFinset y∩F).card≤1 at smallY
  have needY := min y yF x.val x.property step.symm
  obtain ⟨v,vn⟩ := card_pos.mp (show 0<(G.neighborFinset y∩W).card by omega)
  obtain ⟨u,un,uv⟩ := exists_mem_ne (show 1<(G.neighborFinset x.val∩W).card by omega) v
  exact uv (unique x Y step.ne step.reachable u (mem_inter.mp un).2 v (mem_inter.mp vn).2
    ((G.mem_neighborFinset _ _).mp (mem_inter.mp un).1).symm ((G.mem_neighborFinset _ _).mp (mem_inter.mp vn).1))
end Graph189FiveCycleLinks
end
-- Source module Graph189FiveCycleComponent
section
open Finset SimpleGraph
namespace Graph189FiveCycleComponent
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem layout (W F : Finset V) (small : F.card≤4)
    (two : ∀v∈F,(G.neighborFinset v∩W).card≤2)
    (min : ∀ v∈F, ∀ w∈F, G.Adj v w → 2≤(G.neighborFinset v∩W).card+(G.neighborFinset v∩F).card)
    (strong : ∀ v∈F, (∃ u∈W,G.Adj u v) → 3≤(G.neighborFinset v∩W).card+(G.neighborFinset v∩F).card)
    (unique : ∀ (x y : F), x≠y → (G.induce (F : Set V)).Reachable x y →
      ∀ u∈W, ∀ v∈W, G.Adj u x.val → G.Adj y.val v → u=v) :
    let A := W.filter (fun u => ∃ x∈F, G.Adj u x)
    A.card≤2 ∧ ∀ a∈A, ∃ x∈F, ∃ y∈F, G.Adj a x ∧ G.Adj x y := by
  classical
  let J := G.induce (F : Set V)
  let T (x : F) := F.filter (fun v => ∃ h : v∈F, J.Reachable x ⟨v,h⟩)
  let A := W.filter (fun u => ∃ x∈F, G.Adj u x)
  have linked {x y : F} (xt : ∃ u∈W, G.Adj u x.val) (yt : ∃ u∈W, G.Adj u y.val) : J.Reachable x y := by
    have sx := Graph189FiveCycleLinks.component_three W F two min unique x (strong _ x.property xt)
    have sy := Graph189FiveCycleLinks.component_three W F two min unique y (strong _ y.property yt)
    change 3≤(T x).card at sx
    change 3≤(T y).card at sy
    by_contra no
    have d : Disjoint (T x) (T y) := disjoint_left.mpr (by
      intro v vx vy
      obtain ⟨h,xv⟩ := (mem_filter.mp vx).2
      obtain ⟨_,yv⟩ := (mem_filter.mp vy).2
      exact no (xv.trans yv.symm))
    have bound := card_le_card (show T x∪T y⊆F from union_subset (filter_subset _ _) (filter_subset _ _))
    rw [card_union_of_disjoint d] at bound
    omega
  have card : A.card≤2 := by
    rcases A.eq_empty_or_nonempty with emp|⟨a,ha⟩
    · simp [emp]
    obtain ⟨aw,x,xf,ax⟩ := mem_filter.mp ha
    let X : F := ⟨x,xf⟩
    by_cases other : ∃ y∈F, y≠x ∧ ∃ b∈W,G.Adj b y
    · obtain ⟨y,yf,yx,b,bw,yb⟩ := other
      let Y : F := ⟨y,yf⟩
      have ne : X≠Y := fun h => yx (congrArg Subtype.val h).symm
      have link := linked (x:=X) (y:=Y) ⟨a,aw,ax⟩ ⟨b,bw,yb⟩
      have same : a=b := unique X Y ne link a aw b bw ax yb.symm
      have singleton : A⊆{a} := by
        intro c cm
        obtain ⟨cw,z,zf,cz⟩ := mem_filter.mp cm
        let Z : F := ⟨z,zf⟩
        apply mem_singleton.mpr
        by_cases zx : z=x
        · subst z
          exact (unique X Y ne link _ cw b bw cz yb.symm).trans same.symm
        have zn : Z≠X := fun e => zx (congrArg Subtype.val e)
        exact unique Z X zn (linked ⟨c,cw,cz⟩ ⟨a,aw,ax⟩) c cw a aw cz ax.symm
      have n := card_le_card singleton
      rw [card_singleton] at n
      omega
    · have inc : A⊆G.neighborFinset x∩W := by
        intro c cm
        obtain ⟨cw,y,yf,cy⟩ := mem_filter.mp cm
        have same : y=x := by
          by_contra ne
          exact other ⟨y,yf,ne,c,cw,cy⟩
        exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (same ▸ cy.symm),cw⟩
      exact (card_le_card inc).trans (two x xf)
  refine ⟨card,?_⟩
  intro a am
  obtain ⟨aw,x,xf,ax⟩ := mem_filter.mp am
  have n := strong x xf ⟨a,aw,ax⟩
  have l := two x xf
  obtain ⟨y,yn⟩ := card_pos.mp (show 0<(G.neighborFinset x∩F).card by omega)
  exact ⟨x,xf,y,(mem_inter.mp yn).2,ax,(G.mem_neighborFinset _ _).mp (mem_inter.mp yn).1⟩
end Graph189FiveCycleComponent
end
-- Source module Graph189FiveCycleTails
section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189FiveCycleTails
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b r : V}
theorem order (p : G.Walk a b) (hp : p.IsPath) (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (C : G.Walk r r) (hc : C.IsCycle) (five : C.length=5) (off : ∀ v∈C.support,v∉p.support)
    {c x y u v : V} (cc : c∈C.support) (uc : u∈C.support) (vc : v∈C.support)
    (un : u≠c) (vn : v≠c) (uv : u≠v) (cx : G.Adj c x) (xy : G.Adj x y)
    (xp : x∉p.support) (yp : y∉p.support) (xc : x∉C.support) (yc : y∉C.support)
    (rowU : 2≤(contactPositions p u).card) (rowV : 2≤(contactPositions p v).card) :
    18 ≤ p.support.length := by
  classical
  obtain ⟨_,_,join⟩ := Graph189TwoExteriorLinks.cycle_routes C hc
  have tail {z : V} (zc : z∈C.support) (ne : z≠c) : ExteriorRoute p z y 6 := by
    obtain ⟨q,hq,len,inc⟩ := join _ (List.mem_toFinset.mpr zc) _ (List.mem_toFinset.mpr cc) ne
    have noX : x∉q.support := fun h => xc (List.mem_toFinset.mp (inc _ h))
    have noY : y∉(q.concat cx).support := by
      rw [Walk.support_concat,List.mem_append]
      exact not_or.mpr ⟨fun h => yc (List.mem_toFinset.mp (inc _ h)),by simpa using xy.ne.symm⟩
    refine ⟨(q.concat cx).concat xy,(hq.concat noX cx).concat noY xy,?_,?_⟩
    · apply List.disjoint_left.mpr
      intro w hw
      simp only [Walk.support_concat,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with (h|e)|e
      · exact off _ (List.mem_toFinset.mp (inc _ h))
      · exact e ▸ xp
      · exact e ▸ yp
    · simp only [Walk.support_concat,List.length_append,List.length_cons,List.length_nil]
      omega
  have middle {s t : V} (sc : s∈C.support) (tc : t∈C.support) (ne : s≠t) : ExteriorRoute p s t 4 := by
    obtain ⟨q,hq,len,inc⟩ := join _ (List.mem_toFinset.mpr sc) _ (List.mem_toFinset.mpr tc) ne
    exact ⟨q,hq,List.disjoint_left.mpr (fun z hz => off z (List.mem_toFinset.mp (inc z hz))),by omega⟩
  obtain ⟨i,im⟩ := card_pos.mp (show 0<(contactPositions p u).card by omega)
  obtain ⟨j,jm,ji⟩ := exists_mem_ne (show 1<(contactPositions p v).card by omega) i
  obtain ⟨ir,ie⟩ := (mem_contactPositions _ _ _).mp im
  obtain ⟨jr,je⟩ := (mem_contactPositions _ _ _).mp jm
  let I : Fin p.support.length := ⟨i,ir⟩
  let J : Fin p.support.length := ⟨j,jr⟩
  have ix : G.Adj p.support[I.val] u := by simpa only [I,get_at] using ie
  have jx : G.Adj p.support[J.val] v := by simpa only [J,get_at] using je
  have apply_three {s t : V} {i j : Fin p.support.length} (before : i < j) (si : G.Adj p.support[i.val] s)
      (tj : G.Adj p.support[j.val] t) (l : ExteriorRoute p s y 6) (r : ExteriorRoute p t y 6)
      (m : ExteriorRoute p s t 4) : 18 ≤ p.support.length := by
    obtain ⟨q,hq,dq,n⟩ := l
    have h := prefix_of_detour p hp mx i q.reverse hq.reverse
      (by rw [Walk.support_reverse]; exact List.disjoint_reverse_left.mpr dq) si.symm
    rw [Walk.support_reverse,List.length_reverse] at h
    obtain ⟨q,hq,dq,n'⟩ := r
    have h' := suffix_of_detour p hp mx j q hq dq tj
    obtain ⟨q,hq,dq,n''⟩ := m
    have h'' := interval_of_detour p hp mx i j before q hq dq si tj.symm
    omega
  rcases lt_or_gt_of_ne (show I≠J from fun e => ji (congrArg Fin.val e).symm) with ij|ji
  · exact apply_three ij ix jx (tail uc un) (tail vc vn) (middle uc vc uv)
  · exact apply_three ji jx ix (tail vc vn) (tail uc un) (middle vc uc uv.symm)
end Graph189FiveCycleTails
end
-- Source module Graph189FiveCycleLarge
section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189FiveCycleLarge
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem excluded (hcG : G.Connected)
    (cap : (univ.image (distEven G)).max' (by simp)≤1+G.secondSmallestDegree)
    (degree : G.secondSmallestDegree=6) (conn : 2 ≤ G.vertexConnectivity) (minimum : ∀ v, 3 ≤ G.degree v)
    {a b r : V} (p : G.Walk a b) (hp : p.IsPath) (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (C : G.Walk r r) (hc : C.IsCycle) (five : C.length=5) (off : ∀ v∈C.support,v∉p.support)
    (size : 7 ≤ p.support.toFinsetᶜ.card) : False := by
  classical
  let W := C.support.toFinset
  let E := p.support.toFinsetᶜ
  let F := E\W
  have wc : W.card=5 := (Graph189SixCycleExtra.cycle_card C hc).trans five
  have inc : W⊆E := fun v hv => mem_compl.mpr fun h => off v (List.mem_toFinset.mp hv) (List.mem_toFinset.mp h)
  have fsize := card_sdiff_add_card_eq_card inc
  change F.card+W.card=E.card at fsize
  change 7 ≤ E.card at size
  have pop := card_add_card_compl p.support.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup] at pop
  change p.support.length+E.card=Fintype.card V at pop
  have path := Graph189TwoExteriorLinks.path_of_cycle p hp mx conn C hc off
  have point (v : V) : G.distEven v≤7 := by
    have bound := (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
    omega
  obtain ⟨z,sz⟩ := Graph189QuadraticOrder.second_attained (G:=G)
  have quad := Graph189QuadraticOrder.rooted hcG z 6 point
  rw [sz,degree] at quad
  have order : Fintype.card V≤25 := by omega
  have outside {v : V} (vf : v∈F) : v∉p.support ∧ v∉C.support :=
    ⟨fun h => (mem_compl.mp (mem_sdiff.mp vf).1) (List.mem_toFinset.mpr h),
      fun h => (mem_sdiff.mp vf).2 (List.mem_toFinset.mpr h)⟩
  have parts (v : V) : (G.neighborFinset v∩W).card+(G.neighborFinset v∩F).card=
      (G.neighborFinset v\p.support.toFinset).card := by
    rw [←card_union_of_disjoint (show Disjoint (G.neighborFinset v∩W) (G.neighborFinset v∩F) from
      disjoint_left.mpr (fun w hw hf => (mem_sdiff.mp (mem_inter.mp hf).2).2 (mem_inter.mp hw).2))]
    congr 1
    ext w
    simp only [F,mem_union,mem_inter,mem_sdiff]
    constructor
    · rintro (⟨ng,hW⟩|⟨ng,hE,hW⟩)
      · exact ⟨ng,mem_compl.mp (inc hW)⟩
      · exact ⟨ng,mem_compl.mp hE⟩
    · rintro ⟨ng,np⟩
      by_cases hW : w∈W
      · exact Or.inl ⟨ng,hW⟩
      · exact Or.inr ⟨ng,mem_compl.mpr np,hW⟩
  have quota (v : V) : (univ.filter (fun u => G.dist v u=2)).card≤6 := by
    let D := univ.filter (fun u => G.dist v u=2)
    have inc : insert v D⊆univ.filter (fun u => Even (G.dist v u)) := by
      intro u hu
      rcases mem_insert.mp hu with rfl|hu
      · simp
      · exact mem_filter.mpr ⟨mem_univ _,by simp [(mem_filter.mp hu).2]⟩
    have n := card_le_card inc
    rw [card_insert_of_notMem (by simp [D])] at n
    change D.card+1 ≤ G.distEven v at n
    exact Nat.le_of_succ_le_succ (n.trans (point v))
  have unique {u v : V} (lu : G.degree u<6) (lv : G.degree v<6) : u=v := by
    by_contra ne
    have pair := OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) u v ne
    omega
  have half {v u : V} (out : v∉p.support) (offU : u∉p.support) (edge : G.Adj v u) :
      G.degree v≤2*(G.neighborFinset v\p.support.toFinset).card := by
    by_cases hi : 6 ≤ G.degree v
    · exact (high_exterior_half p hp mx out (quota v) hi minimum (fun _ _ => unique)).2
    have high : 6 ≤ G.degree u := by by_contra! lo; exact edge.ne (unique (Nat.lt_of_not_ge hi) lo)
    exact half_degree_outside_longest p hp mx out offU edge (quota v) high
  have two (v : V) (vf : v∈F) : (G.neighborFinset v∩W).card≤2 :=
    (Graph189FiveCycleRing.outside_neighbors hcG cap degree conn p hp mx C hc five off (outside vf).1 (outside vf).2).1
  have minF (v : V) (vf : v∈F) (u : V) (uf : u∈F) (vu : G.Adj v u) :
      2≤(G.neighborFinset v∩W).card+(G.neighborFinset v∩F).card := by
    rw [parts]
    have h := half (outside vf).1 (outside uf).1 vu
    have := minimum v
    omega
  have anchors (x y : F) (ne : x≠y) (reach : (G.induce (F : Set V)).Reachable x y)
      (u : V) (uw : u∈W) (v : V) (vw : v∈W) (ux : G.Adj u x.val) (yv : G.Adj y.val v) : u=v :=
    Graph189FiveCycleLinks.same_anchor p C hc five off (fun T hT away =>
      Graph189SixCycleExtra.five_bound hcG cap degree conn p hp mx T hT away) F (fun _ h => outside h)
      ne reach (List.mem_toFinset.mp uw) (List.mem_toFinset.mp vw) ux yv
  obtain ⟨u,uf,v,vf,uv⟩ := one_lt_card.mp (show 1 < F.card by omega)
  obtain ⟨w,wf,high⟩ : ∃w∈F, 6 ≤ G.degree w := by
    have pair := OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) u v uv
    rcases pair with h|h
    · exact ⟨u,uf,by omega⟩
    · exact ⟨v,vf,by omega⟩
  have three := Graph189FiveCycleLinks.component_three W F two minF anchors ⟨w,wf⟩ (by
    change 3≤(G.neighborFinset w∩W).card+(G.neighborFinset w∩F).card
    rw [parts]
    have h := (high_exterior_half p hp mx (outside wf).1 (quota _) high minimum (fun _ _ => unique)).2
    omega)
  have nF : 3 ≤ F.card := three.trans (card_le_card (filter_subset _ _))
  have min5 (v : V) : 5 ≤ G.degree v := by have q := Graph189QuadraticOrder.rooted hcG v 6 point; omega
  have strong (v : V) (vf : v∈F) (touch : ∃ u∈W,G.Adj u v) :
      3≤(G.neighborFinset v∩W).card+(G.neighborFinset v∩F).card := by
    obtain ⟨u,uw,uv⟩ := touch
    rw [parts]
    have h := half (outside vf).1 (off u (List.mem_toFinset.mp uw)) uv.symm
    have := min5 v
    omega
  let A := W.filter (fun c => ∃ v∈F,G.Adj c v)
  obtain ⟨few,tails⟩ := Graph189FiveCycleComponent.layout W F (by omega) two minF strong anchors
  change A.card≤2 at few
  change ∀ c∈A, ∃ x∈F, ∃ y∈F, G.Adj c x ∧ G.Adj x y at tails
  rcases A.eq_empty_or_nonempty with empty|⟨c,cA⟩
  · have close (u : V) (uw : u∈W) (v : V) (uv : G.Adj u v) (vw : v∉W) : v∈p.support := by
      by_contra missing
      have vf : v∈F := mem_sdiff.mpr ⟨mem_compl.mpr (fun h => missing (List.mem_toFinset.mp h)),vw⟩
      have hit : u∈A := mem_filter.mpr ⟨uw,v,vf,uv⟩
      rw [empty] at hit
      exact notMem_empty _ hit
    obtain ⟨_,_,_,_,_,small⟩ := Graph189FiveExteriorData.window p W close hcG degree point wc (by
      intro M n f edges
      have large := Graph189FiveCycleContacts.triple p hp mx C hc five off M n f edges
      omega)
    omega
  let D := (W\A).filter (fun v => 6 ≤ G.degree v)
  have rich : 2 ≤ D.card := by
    have h1 := card_sdiff_add_card_eq_card (show A⊆W from filter_subset _ _)
    have h2 := card_sdiff_add_card_eq_card (show D⊆W\A from filter_subset _ _)
    have one : ((W\A)\D).card≤1 := by
      apply card_le_one.mpr
      intro u hu v hv
      apply unique
      · by_contra! high
        exact (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,high⟩)
      · by_contra! high
        exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,high⟩)
    omega
  have row (v : V) (vd : v∈D) : 2≤(contactPositions p v).card := by
    obtain ⟨va,hi⟩ := mem_filter.mp vd
    obtain ⟨vw,vA⟩ := mem_sdiff.mp va
    have none : G.neighborFinset v∩F=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      exact vA (mem_filter.mpr ⟨vw,u,(mem_inter.mp hu).2,(G.mem_neighborFinset _ _).mp (mem_inter.mp hu).1⟩)
    have h := parts v
    rw [none,card_empty,add_zero] at h
    have ub := card_le_card (show G.neighborFinset v∩W⊆W.erase v from fun u hu => mem_erase.mpr
      ⟨((G.mem_neighborFinset _ _).mp (mem_inter.mp hu).1).ne.symm,(mem_inter.mp hu).2⟩)
    rw [card_erase_of_mem vw,wc] at ub
    have eq := card_sdiff_add_card_inter (G.neighborFinset v) p.support.toFinset
    rw [G.card_neighborFinset_eq_degree,←contact_card_neighbors p hp] at eq
    omega
  obtain ⟨d,dD,e,eD,de⟩ := one_lt_card.mp rich
  obtain ⟨x,xf,y,yf,cx,xy⟩ := tails c cA
  have Dloc {v} (vd : v∈D) : v∈C.support ∧ v≠c := by
    obtain ⟨vw,va⟩ := mem_sdiff.mp (mem_filter.mp vd).1
    exact ⟨List.mem_toFinset.mp vw,fun zl => va (zl ▸ cA)⟩
  have long := Graph189FiveCycleTails.order p hp mx C hc five off (List.mem_toFinset.mp (mem_filter.mp cA).1)
    (Dloc dD).1 (Dloc eD).1 (Dloc dD).2 (Dloc eD).2 de cx xy
    (outside xf).1 (outside yf).1 (outside xf).2 (outside yf).2 (row d dD) (row e eD)
  omega
end Graph189FiveCycleLarge
end
-- Source module Graph189SixAllConnected
section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189SixAllConnected
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem exterior_four (hcG : G.Connected)
    (cap : (univ.image (distEven G)).max' (by simp)≤1+G.secondSmallestDegree)
    (degree : G.secondSmallestDegree=6) (conn : 2 ≤ G.vertexConnectivity) (minimum : ∀ v, 3 ≤ G.degree v)
    {a b r : V} (p : G.Walk a b) (hp : p.IsPath) (mx : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → q.length ≤ p.length)
    (C : G.Walk r r) (hc : C.IsCycle) (off : ∀ v∈C.support,v∉p.support) : C.length≤4 := by
  classical
  have lim := Graph189SixCycleExtra.five_bound hcG cap degree conn p hp mx C hc off
  by_contra! more
  have five : C.length=5 := by omega
  have point (v : V) : G.distEven v≤7 := by
    have h := (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
    omega
  let E := p.support.toFinsetᶜ
  have inc : C.support.toFinset⊆E := fun v hv => mem_compl.mpr fun h =>
    off v (List.mem_toFinset.mp hv) (List.mem_toFinset.mp h)
  have lower := card_le_card inc
  have wc := Graph189SixCycleExtra.cycle_card C hc
  by_cases large : 7 ≤ E.card
  · exact Graph189FiveCycleLarge.excluded hcG cap degree conn minimum p hp mx C hc five off large
  by_cases six : E.card=6
  · exact Graph189FiveCycleAttached.excluded hcG cap degree conn minimum p hp mx C hc five off six
  exact Graph189FiveCycleSpanning.excluded hcG degree point minimum p hp mx C hc five off (by change E.card=5; omega)
theorem traceable (hcG : G.Connected)
    (cap : (univ.image (distEven G)).max' (by simp)≤1+G.secondSmallestDegree)
    (degree : G.secondSmallestDegree=6) (conn : 2 ≤ G.vertexConnectivity) (minimum : ∀ v, 3 ≤ G.degree v) :
    ∃ a b, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  have point (v : V) : G.distEven v≤7 := by
    have h := (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
    omega
  obtain ⟨z,sz⟩ := Graph189QuadraticOrder.second_attained (G:=G)
  have quad := Graph189QuadraticOrder.rooted hcG z 6 point
  rw [sz,degree] at quad
  have order : Fintype.card V≤25 := by omega
  obtain ⟨a,b,p,hp,mx⟩ := Graph189ThreeRegularMinimum.longest_path (G:=G) z
  have quota (v : V) : (univ.filter (fun w => G.dist v w=2)).card≤6 := by
    let T := univ.filter (fun w => G.dist v w=2)
    have inc : insert v T⊆univ.filter (fun w => Even (G.dist v w)) := by
      intro w hw
      rcases mem_insert.mp hw with rfl|h
      · simp
      · exact mem_filter.mpr ⟨mem_univ _,by simp [(mem_filter.mp h).2]⟩
    have n := card_le_card inc
    rw [card_insert_of_notMem (by simp [T])] at n
    change T.card+1 ≤ G.distEven v at n
    exact Nat.le_of_succ_le_succ (n.trans (point v))
  let E := p.support.toFinsetᶜ
  have low (v : V) (hv : v∈E) : G.degree v<6 := by
    by_contra! high
    exact Graph189SixWideRotation.no_high_of_cycle_cap p hp mx
      (fun C hc off => exterior_four hcG cap degree conn minimum p hp mx C hc off)
      order degree minimum quota (by simpa [E] using hv) high
  have few : E.card≤1 := by
    apply card_le_one.mpr
    intro u hu v hv
    by_contra ne
    have pair := OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) u v ne
    have l := low u hu
    have r := low v hv
    omega
  have pop := card_add_card_compl p.support.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup] at pop
  change p.support.length+E.card=Fintype.card V at pop
  exact Graph189SixThreeConnected.traceable_of_four hcG cap degree minimum p hp (by omega)
theorem large (hc : G.Connected)
    (cap : (univ.image (distEven G)).max' (by simp)≤1+G.secondSmallestDegree)
    (degree : G.secondSmallestDegree=6) (order : 20 ≤ Fintype.card V) :
    ∃ a b, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  have point (v : V) : G.distEven v≤1+G.secondSmallestDegree :=
    (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  by_cases survives : ∀ z : V,(G.induce {v : V | v≠z}).Connected
  swap
  · push Not at survives
    exact Graph189CutH1.cut_vertex_case G hc point (by omega) survives
  have conn := Graph189ParentConnectivity.two_of_deletions hc (by omega) survives
  have minimum (v : V) : 3 ≤ G.degree v := by
    by_contra! small
    have lower := Graph189CutSides.connectivity_le_degree (G:=G) v
    have two : G.degree v=2 := by omega
    have n := Graph189LayerCutoff.order_of_small_degree G hc v 6 (fun u => by have := point u; omega) (by omega)
    rw [two] at n
    omega
  exact traceable hc cap degree conn minimum
end Graph189SixAllConnected
end
-- Source module Graph189SplitLow
section
open SimpleGraph Finset
namespace Graph189SplitLow
variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem maximum_bound (point : ∀ x, G.distEven x ≤ 1 + G.secondSmallestDegree) :
    (univ.image (distEven G)).max' (by simp) ≤ 1 + G.secondSmallestDegree := by
  apply Finset.max'_le
  intro x mem
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp mem
  exact point v
theorem six (hc : G.Connected) (point : ∀ x, G.distEven x ≤ 1+G.secondSmallestDegree)
    (k6 : G.secondSmallestDegree=6) (large : 21 ≤ Fintype.card V) :
    ∃ a b, ∃ p : G.Walk a b, p.IsHamiltonian :=
  Graph189SixAllConnected.large hc (maximum_bound point) k6 (by omega)
end Graph189SplitLow
end
theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro V _ _ _ G _ hc cap degree large
  exact Graph189SplitLow.six hc cap degree large
