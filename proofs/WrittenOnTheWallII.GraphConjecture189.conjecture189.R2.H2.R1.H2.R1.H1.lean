import OMAReductions.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1
-- Written on the Wall II, Graph 189. Integration by @ali-hamdan-007.
-- R2 by @carl2sheriff, with R1 path and metric arguments by
-- @computerfreak97 (PR 2971) and philipsaint's Dirac formalization.
-- The linked-set theorem of Ma, Ning and Zhao was formalized by @koolkao,
-- https://github.com/lefttosolve2/open-math-agents/pull/7971
-- Sources and credits are in github.com/ali-hamdan-007/open-math-agents,
-- research/parallel-lean-results, research/graph189/full/direct/continuation.
-- Source module Graph189FanCycle
section
open SimpleGraph Finset
namespace Graph189FanCycle
variable {V : Type*} {G : SimpleGraph V}
private def Cyc (G : SimpleGraph V) (c : List V) : Prop :=
  c.IsChain G.Adj ∧ ∀ a ∈ c.getLast?, ∀ b ∈ c.head?, G.Adj a b
private lemma rot {c : List V} (hc : Cyc G c) {q : V} (hq : q ∈ c) :
    ∃ c' : List V, c'.Perm c ∧ c'.IsChain G.Adj ∧ c'.head? = some q := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hq
  refine ⟨(q :: B) ++ A, List.perm_append_comm, ?_, by simp⟩
  obtain ⟨hch, hcl⟩ := hc
  rw [List.isChain_append] at hch
  refine List.isChain_append.2 ⟨hch.2.1, hch.1, ?_⟩
  intro x hx y hy
  apply hcl
  · rw [List.getLast?_append]
    have : (q :: B).getLast? = some x := hx
    simp [this]
  · rw [List.head?_append, hy]
    rfl
private lemma edge_not_mem {u v : V} (p : G.Walk u v) (hp : p.IsPath) (hlen : 2 ≤ p.length) :
    s(u, v) ∉ p.edges := by
  cases p with
  | nil => simp at hlen
  | @cons _ w _ hadj p' =>
    intro hmem
    rw [Walk.edges_cons, List.mem_cons] at hmem
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    rcases hmem with h | h
    · rcases Sym2.eq_iff.mp h with ⟨-, h2⟩ | ⟨h1, -⟩
      · subst h2
        have hp' : p'.IsPath := hp.of_cons
        have : p'.length = 0 := by
          rcases p' with _ | ⟨h'', p''⟩
          · rfl
          · exfalso
            have := hp'.support_nodup
            simp at this
        simp [this] at hlen
      · subst h1
        exact hadj.ne rfl
    · exact hnd.1 (Walk.fst_mem_support_of_mem_edges p' h)
private lemma cycle_of_list (c : List V) (hnd : c.Nodup) (hc : Cyc G c) (h3 : 3 ≤ c.length) :
    ∃ x, ∃ Q : G.Walk x x, Q.IsCycle ∧ Q.length = c.length := by
  have hne : c ≠ [] := by
    rintro rfl
    simp at h3
  set W := Walk.ofSupport c hne hc.1
  have hW : W.support = c := Walk.support_ofSupport hne hc.1
  have hWl : W.length = c.length - 1 := Walk.length_ofSupport hne hc.1
  have hpath : W.IsPath := Walk.IsPath.mk' (by rw [hW]; exact hnd)
  have hadj : G.Adj (c.head hne) (c.getLast hne) := by
    refine (?_ : G.Adj (c.getLast hne) (c.head hne)).symm
    apply hc.2
    · exact List.getLast?_eq_some_getLast hne
    · exact List.head?_eq_some_head hne
  refine ⟨c.head hne, Walk.cons hadj W.reverse, ?_, ?_⟩
  · rw [Walk.cons_isCycle_iff]
    refine ⟨hpath.reverse, ?_⟩
    rw [Walk.edges_reverse, List.mem_reverse]
    exact edge_not_mem W hpath (by omega)
  · rw [Walk.length_cons, Walk.length_reverse, hWl]
    omega
private lemma getD_zero (l : List V) (hl : l ≠ []) (d : V) : l.getD 0 d = l.head hl := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t => rfl
private lemma getD_last (l : List V) (hl : l ≠ []) (d : V) : l.getD (l.length - 1) d = l.getLast hl := by
  rw [List.getLast_eq_getElem, List.getD_eq_getElem]
private theorem rotate_low {low : V} {first : V} {T : List V}
    (nd : (low :: first :: T).Nodup) (ch : (low :: first :: T).IsChain G.Adj)
    (maximal : ∀ L : List V, L.Nodup → L.IsChain G.Adj → L.length ≤ (low :: first :: T).length)
    {w : V} (ew : G.Adj low w) (diff : w ≠ first) :
    ∃ L : List V, L.Perm (low :: first :: T) ∧ L.IsChain G.Adj ∧
      L.head? ≠ some low ∧ L.getLast? ≠ some low := by
  classical
  have mem : w ∈ T := by
    by_contra h
    have outside : w ∉ low :: first :: T := by simp [ew.ne.symm,diff,h]
    have ext := maximal (w :: low :: first :: T) (nd.cons outside)
      (List.IsChain.cons_of_ne_nil (by simp) ch ew.symm)
    simp at ext
  obtain ⟨A,B,rfl⟩ := List.append_of_mem mem
  let S := low :: first :: A
  let R := w :: B
  change (S ++ R).Nodup at nd
  change (S ++ R).IsChain _ at ch
  have rev : S.reverse.IsChain G.Adj := List.isChain_reverse.mpr
    (ch.left_of_append.imp fun _ _ e => e.symm)
  have chain : (S.reverse ++ R).IsChain G.Adj := by
    apply rev.append ch.right_of_append
    intro a ha b hb
    have av : low = a := by simpa [S] using ha
    have bv : w = b := by simpa [R] using hb
    exact av ▸ bv ▸ ew
  have outside : low ∉ (first :: A) ++ R := (List.nodup_cons.mp nd).1
  have head : (S.reverse ++ R).head? ≠ some low := by
    intro h
    rw [List.head?_append_of_ne_nil _ (by simp [S]),List.head?_reverse] at h
    have last : (first :: A).getLast? = some low := by simpa [S] using h
    exact outside (List.mem_append_left _ (List.mem_of_getLast? last))
  have last : (S.reverse ++ R).getLast? ≠ some low := by
    intro h
    have lastR : R.getLast? = some low := by simpa [R,List.getLast?_append] using h
    exact outside (List.mem_append_right _ (List.mem_of_getLast? lastR))
  exact ⟨_,(List.reverse_perm S).append_right R,chain,head,last⟩
variable [Fintype V] [DecidableEq V]
theorem longest_high_ends [DecidableRel G.Adj] (low : V) (atLeastTwo : 2 ≤ G.degree low) :
    ∃ l : List V, l.Nodup ∧ l.IsChain G.Adj ∧ 3 ≤ l.length ∧
      l.head? ≠ some low ∧ l.getLast? ≠ some low ∧
      ∀ t : List V, t.Nodup → t.IsChain G.Adj → t.length ≤ l.length := by
  classical
  have count : 1 < (G.neighborFinset low).card := by rw [G.card_neighborFinset_eq_degree]; omega
  obtain ⟨u,hu,v,hv,uv⟩ := Finset.one_lt_card.mp count
  have ea := (G.mem_neighborFinset _ _).mp hu
  have eb := (G.mem_neighborFinset _ _).mp hv
  let Good := fun n => ∃ L : List V, L.Nodup ∧ L.IsChain G.Adj ∧ L.length = n
  have nd3 : [u,low,v].Nodup := by simp [ea.ne.symm,eb.ne,uv]
  have base : Good 3 := ⟨[u,low,v],nd3,by simpa using And.intro ea.symm eb,rfl⟩
  obtain ⟨L,nd,ch,sz⟩ := Nat.findGreatest_spec (by simpa using nd3.length_le_card) base
  have maximal (t : List V) (tn : t.Nodup) (tc : t.IsChain G.Adj) : t.length ≤ L.length := by
    rw [sz]; exact Nat.le_findGreatest tn.length_le_card (show Good t.length from ⟨t,tn,tc,rfl⟩)
  have three := maximal _ nd3 (show [u,low,v].IsChain G.Adj by simpa using And.intro ea.symm eb)
  change 3 ≤ L.length at three
  have orient (A : List V) (perm : A.Perm L) (ac : A.IsChain G.Adj) (head : A.head? = some low) :
      ∃ t : List V, t.Perm L ∧ t.IsChain G.Adj ∧ t.head? ≠ some low ∧ t.getLast? ≠ some low := by
    cases A with
    | nil => simp at head
    | cons a A =>
      have ae : a = low := by simpa using head
      subst a
      cases A with
      | nil => have e := perm.length_eq; simp at e; omega
      | cons b T =>
        have bound (t : List V) (ht : t.Nodup) (hc : t.IsChain G.Adj) := (maximal t ht hc).trans_eq perm.length_eq.symm
        have rotate (w : V) (hw : G.Adj low w) (dw : w ≠ b) :=
          rotate_low (perm.nodup_iff.mpr nd) ac bound hw dw
        obtain ⟨t,tt,tc,t0,t1⟩ := (show ∃ t : List V, t.Perm (low :: b :: T) ∧ t.IsChain G.Adj ∧
            t.head? ≠ some low ∧ t.getLast? ≠ some low from by
          by_cases e : u = b
          · exact rotate v eb (fun h => uv (e.trans h.symm))
          exact rotate u ea e)
        exact ⟨t,tt.trans perm,tc,t0,t1⟩
  obtain ⟨l,perm,chain,h0,h1⟩ : ∃ l : List V, l.Perm L ∧ l.IsChain G.Adj ∧
      l.head? ≠ some low ∧ l.getLast? ≠ some low := by
    by_cases h0 : L.head? = some low
    · exact orient L (.refl _) ch h0
    by_cases h1 : L.getLast? = some low
    · exact orient L.reverse (List.reverse_perm _) (List.isChain_reverse.mpr (ch.imp fun _ _ e => e.symm)) (by simpa using h1)
    exact ⟨L,.refl _,ch,h0,h1⟩
  exact ⟨l,perm.nodup_iff.mpr nd,chain,three.trans_eq perm.length_eq.symm,h0,h1,
    fun t tn tc => (maximal t tn tc).trans_eq perm.length_eq.symm⟩
def leftMarks [DecidableRel G.Adj] (l : List V) (x : V) : Finset ℕ :=
  (Finset.range (l.length-1)).filter (fun j => G.Adj x (l.getD (j+1) x))
def rightMarks [DecidableRel G.Adj] (l : List V) (x y : V) : Finset ℕ :=
  (Finset.range (l.length-1)).filter (fun j => G.Adj (l.getD j x) y)
theorem endpoint_marks [DecidableRel G.Adj] {l : List V} (hl_ne : l ≠ [])
    (hlnd : l.Nodup) (hlch : l.IsChain G.Adj)
    (hmax : ∀ Q : List V, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ l.length) :
    G.degree (l.head hl_ne) ≤ (leftMarks (G:=G) l (l.head hl_ne)).card ∧
    G.degree (l.getLast hl_ne) ≤ (rightMarks (G:=G) l (l.head hl_ne) (l.getLast hl_ne)).card := by
  classical
  set q0 := l.head hl_ne
  set z := l.getLast hl_ne
  have ext_head : ∀ y, G.Adj q0 y → y ∈ l := by
    intro y hy
    by_contra hyl
    have := hmax (y :: l) (List.nodup_cons.2 ⟨hyl, hlnd⟩)
      (List.IsChain.cons_of_ne_nil hl_ne hlch ((hy).symm))
    simp at this
  have ext_last : ∀ y, G.Adj z y → y ∈ l := by
    intro y hy
    by_contra hyl
    have hch : (l ++ [y]).IsChain G.Adj := by
      refine List.isChain_append.2 ⟨hlch, List.isChain_singleton _, ?_⟩
      intro x hx y' hy'
      rw [List.getLast?_eq_some_getLast hl_ne] at hx
      simp at hx hy'
      subst hx hy'
      exact hy
    have hnd : (l ++ [y]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hlnd, List.nodup_singleton _, ?_⟩
      intro a ha b hb
      simp at hb
      subst hb
      rintro rfl
      exact hyl ha
    have := hmax _ hnd hch
    simp at this
  set m := l.length with hm
  have hq0 : l.getD 0 q0 = q0 := getD_zero l hl_ne q0
  have hz : l.getD (m - 1) q0 = z := getD_last l hl_ne q0
  let S := (Finset.range (m - 1)).filter (fun j => G.Adj q0 (l.getD (j + 1) q0))
  let T := (Finset.range (m - 1)).filter (fun j => G.Adj (l.getD j q0) z)
  have hS : G.degree q0 ≤ S.card := by
    rw [← card_neighborFinset_eq_degree]
    refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (s := S)
      (f := fun j => l.getD (j + 1) q0))
    intro y hy
    rw [mem_neighborFinset] at hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (ext_head y hy)
    have hk0 : k ≠ 0 := by
      rintro rfl
      apply hy.ne
      rw [← List.getD_eq_getElem (d := q0), hq0]
    rw [Finset.mem_image]
    refine ⟨k - 1, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rw [show k - 1 + 1 = k by omega, List.getD_eq_getElem _ _ hk]
      exact hy
    · rw [show k - 1 + 1 = k by omega, List.getD_eq_getElem _ _ hk]
  have hT : G.degree z ≤ T.card := by
    rw [← card_neighborFinset_eq_degree]
    refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (s := T)
      (f := fun j => l.getD j q0))
    intro y hy
    rw [mem_neighborFinset] at hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (ext_last y hy)
    have hkm : k ≠ m - 1 := by
      rintro rfl
      apply hy.ne
      rw [← List.getD_eq_getElem (d := q0), hz]
    rw [Finset.mem_image]
    refine ⟨k, ?_, List.getD_eq_getElem _ _ hk⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [List.getD_eq_getElem _ _ hk]
    exact (hy).symm
  exact ⟨hS,hT⟩
theorem spanning_of_common_mark [DecidableRel G.Adj] {l : List V} (hl_ne : l ≠ [])
    (hlnd : l.Nodup) (hlch : l.IsChain G.Adj) (h3 : 3 ≤ l.length)
    (hmax : ∀ Q : List V, Q.Nodup → Q.IsChain G.Adj → Q.length ≤ l.length)
    (conn : G.Preconnected) {j : ℕ} (hjS : j ∈ leftMarks (G:=G) l (l.head hl_ne))
    (hjT : j ∈ rightMarks (G:=G) l (l.head hl_ne) (l.getLast hl_ne)) :
    ∃ a, ∃ Q : G.Walk a a, Q.IsHamiltonianCycle := by
  classical
  let n := Fintype.card V
  let q0 := l.head hl_ne
  let z := l.getLast hl_ne
  let m := l.length
  change j ∈ (Finset.range (m-1)).filter (fun j => G.Adj q0 (l.getD (j+1) q0)) at hjS
  change j ∈ (Finset.range (m-1)).filter (fun j => G.Adj (l.getD j q0) z) at hjT
  rw [Finset.mem_filter, Finset.mem_range] at hjS hjT
  obtain ⟨hjm, hA⟩ := hjS
  obtain ⟨-, hB⟩ := hjT
  set c := l.take (j + 1) ++ (l.drop (j + 1)).reverse with hcdef
  have hperm : c.Perm l := by
    have := (List.Perm.append_left (l.take (j + 1)) (List.reverse_perm (l.drop (j + 1))))
    rw [List.take_append_drop] at this
    exact this
  have hcnd : c.Nodup := hperm.nodup_iff.mpr hlnd
  have hj1 : j < m := by omega
  have hj2 : j + 1 < m := by omega
  have e1 : (l.take (j + 1)).getLast? = some (l.getD j q0) := by
    rw [List.getLast?_take, List.getD_eq_getElem _ _ hj1]
    simp [List.getElem?_eq_getElem hj1]
  have e2 : (l.drop (j + 1)).reverse.head? = some z := by
    rw [List.head?_reverse, List.getLast?_drop, if_neg (by omega), List.getLast?_eq_some_getLast hl_ne]
  have e3 : c.getLast? = some (l.getD (j + 1) q0) := by
    rw [hcdef, List.getLast?_append, List.getLast?_reverse, List.head?_drop,
      List.getElem?_eq_getElem hj2, List.getD_eq_getElem _ _ hj2]
    rfl
  have e4 : c.head? = some q0 := by
    rw [hcdef, List.head?_append, List.head?_take]
    simp [List.head?_eq_some_head hl_ne, q0]
  have hcyc : Cyc G c := by
    refine ⟨List.isChain_append.2 ⟨hlch.take _, ?_, ?_⟩, ?_⟩
    · rw [List.isChain_reverse]
      exact (hlch.drop _).imp (fun a b h => h.symm)
    · intro x hx y hy
      rw [e1] at hx
      rw [e2] at hy
      simp at hx hy
      subst hx hy
      exact hB
    · intro a ha b hb
      rw [e3] at ha
      rw [e4] at hb
      simp at ha hb
      subst ha hb
      exact (hA).symm
  have hall : ∀ w, w ∈ l := by
    intro w
    by_contra hw
    obtain ⟨p⟩ := conn q0 w
    obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {x | x ∈ l} (List.head_mem hl_ne) hw
    have hqc : d.fst ∈ c := hperm.mem_iff.mpr hd1
    obtain ⟨c', hc'p, hc'ch, hc'h⟩ := rot hcyc hqc
    have hnd' : (d.snd :: c').Nodup := by
      refine List.nodup_cons.2 ⟨?_, (hc'p.trans hperm).nodup_iff.mpr hlnd⟩
      intro hmem
      exact hd2 ((hc'p.trans hperm).mem_iff.mp hmem)
    have hch' : (d.snd :: c').IsChain G.Adj := by
      refine List.isChain_cons.2 ⟨?_, hc'ch⟩
      intro y hy
      rw [hc'h] at hy
      simp at hy
      subst hy
      exact (d.adj).symm
    have := hmax _ hnd' hch'
    rw [List.length_cons, (hc'p.trans hperm).length_eq] at this
    omega
  have hmn' : m = n := by
    have h1 : l.toFinset = Finset.univ := by
      ext w
      simp [hall w]
    have h2 := List.toFinset_card_of_nodup hlnd
    rw [h1, Finset.card_univ] at h2
    dsimp [m,n]
    omega
  obtain ⟨a,Q,hQ,size⟩ := cycle_of_list c hcnd hcyc (by rw [hperm.length_eq]; exact h3)
  exact ⟨a,Q,Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hQ,size.trans (hperm.length_eq.trans hmn')⟩⟩
theorem internal_degree [DecidableRel G.Adj] (S : Finset V) (v : S) :
    (G.induce (S : Set V)).degree v = (G.neighborFinset v.val ∩ S).card := by
  classical
  let H := G.induce (S : Set V)
  let f : S ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have eq : (H.neighborFinset v).map f = G.neighborFinset v.val ∩ S := by
    ext t
    constructor
    · intro ht
      obtain ⟨u,hu,rfl⟩ := mem_map.mp ht
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp hu),u.property⟩
    · intro ht
      obtain ⟨adj,inside⟩ := mem_inter.mp ht
      exact mem_map.mpr ⟨⟨t,inside⟩,(H.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp adj),rfl⟩
  have h := congrArg Finset.card eq
  rwa [card_map,H.card_neighborFinset_eq_degree] at h
end Graph189FanCycle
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
section Helpers
theorem chain_rev {l : List V} (h : l.IsChain G.Adj) : l.reverse.IsChain G.Adj :=
  List.isChain_reverse.2 (h.imp fun _ _ hab => hab.symm)
variable {H : Finset V} {Q : List V}
variable {d : V} {T : ℕ → List V}
variable [DecidableRel G.Adj]
end Helpers
def CL (G : SimpleGraph V) (l : List V) : Prop :=
  l.IsChain G.Adj ∧ ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, G.Adj x y
lemma walk_of_chain : ∀ (l : List V) (x : V), (x :: l).IsChain G.Adj →
    ∃ y, ∃ p : G.Walk x y, p.support = x :: l ∧ (x :: l).getLast? = some y
  | [], x, _ => ⟨x, Walk.nil, rfl, rfl⟩
  | z :: l, x, h => by
    rw [List.isChain_cons_cons] at h
    obtain ⟨y, p, hp, hl⟩ := walk_of_chain l z h.2
    exact ⟨y, Walk.cons h.1 p, by simp [hp], by simpa using hl⟩
lemma start_edge {u v w : V} (p : G.Walk u v) (hp : p.IsPath) (h : s(u, w) ∈ p.edges) :
    w = p.getVert 1 := by
  cases p with
  | nil => simp at h
  | @cons _ x _ hadj q =>
    rw [Walk.edges_cons, List.mem_cons] at h
    rw [Walk.cons_isPath_iff] at hp
    rcases h with h | h
    · rcases Sym2.eq_iff.mp h with ⟨-, h2⟩ | ⟨h1, -⟩
      · simp [h2]
      · exact absurd h1 (G.ne_of_adj hadj)
    · exact absurd (q.fst_mem_support_of_mem_edges h) hp.2
lemma cycle_of_CL (l : List V) (hnd : l.Nodup) (hc : CL G l) (h3 : 3 ≤ l.length) :
    ∃ a, ∃ w : G.Walk a a, w.IsCycle ∧ w.length = l.length := by
  obtain _ | ⟨x, t⟩ := l
  · simp at h3
  obtain ⟨y, p, hp, hl⟩ := walk_of_chain t x hc.1
  have hyx : G.Adj y x := hc.2 y hl x rfl
  have hpath : p.IsPath := Walk.IsPath.mk' (by rw [hp]; exact hnd)
  have hlen : p.length + 1 = (x :: t).length := by
    rw [← hp, Walk.length_support]
  refine ⟨y, Walk.cons hyx p, ?_, by simp [hlen]⟩
  rw [Walk.cons_isCycle_iff]
  refine ⟨hpath, fun he => ?_⟩
  rw [Sym2.eq_swap] at he
  have h1 := start_edge p hpath he
  have hy : p.getVert p.length = y := p.getVert_length
  have := hpath.getVert_injOn (show 1 ∈ {i | i ≤ p.length} by simp; omega)
    (show p.length ∈ {i | i ≤ p.length} by simp) (by rw [hy, ← h1])
  omega
variable {c : ℕ} {f : ℕ → V}
variable {H : Finset V}
end OMA.BondyK
end
-- Source module Graph189FanCrossing
section
open SimpleGraph Finset
namespace Graph189FanCycle
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
theorem crossing_cycle {l : List V} (hl : l ≠ []) (nd : l.Nodup) (ch : l.IsChain G.Adj)
    (S T : Finset ℕ) (sMark : ∀ j ∈ S, j+1 < l.length ∧ G.Adj (l.head hl) (l.getD (j+1) (l.head hl)))
    (tMark : ∀ i ∈ T, i+1 < l.length ∧ G.Adj (l.getD i (l.head hl)) (l.getLast hl))
    (apart : Disjoint S T) (cross : ∃ i ∈ T, ∃ j ∈ S, i < j) (size : 3 ≤ S.card+T.card) :
    ∃ a, ∃ Q : G.Walk a a, Q.IsCycle ∧ S.card + T.card ≤ Q.length := by
  classical
  let Good := fun d => ∃ i ∈ T, ∃ j ∈ S, i < j ∧ j-i = d
  obtain ⟨i₀,iT₀,j₀,jS₀,lt₀⟩ := cross
  have yes : ∃ d, Good d := ⟨_,i₀,iT₀,j₀,jS₀,lt₀,rfl⟩
  obtain ⟨i,iT,j,jS,ij,gap⟩ := Nat.find_spec yes
  have least (a : ℕ) (aT : a ∈ T) (b : ℕ) (bS : b ∈ S) (ab : a < b) : j-i ≤ b-a := by
    rw [gap]; exact Nat.find_min' yes (show Good (b-a) from ⟨a,aT,b,bS,ab,rfl⟩)
  obtain ⟨jl,xj⟩ := sMark j jS
  obtain ⟨il,iy⟩ := tMark i iT
  have covered : S ∪ T ⊆ range (i+1) ∪ Ico j (l.length-1) := by
    intro a ha
    by_cases ai : a ≤ i
    · exact mem_union_left _ (mem_range.mpr (by omega))
    apply mem_union_right
    rcases mem_union.mp ha with aS|aT
    · have lower := least i iT a aS (by omega)
      have upper := (sMark a aS).1
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    · have upper := (tMark a aT).1
      have ja : j ≤ a := by
        by_contra! aj
        have lower := least a aT j jS aj
        omega
      exact mem_Ico.mpr ⟨ja,by omega⟩
  have cnt := (card_le_card covered).trans (card_union_le _ _)
  rw [card_union_of_disjoint apart,card_range,Nat.card_Ico] at cnt
  let A := l.take (i+1)
  let B := l.drop (j+1)
  let c := A ++ B.reverse
  have len : c.length = i+1+(l.length-(j+1)) := by simp [c,A,B,List.length_take_of_le (by omega : i+1 ≤ l.length)]
  have dis : A.Disjoint B.reverse := by
    have nd' : (A ++ l.drop (i+1)).Nodup := by simpa [A] using nd
    intro a ha hb
    exact nd'.disjoint ha ((List.drop_sublist_drop_left l (by omega : i+1 ≤ j+1)).subset (List.mem_reverse.mp hb))
  have ndc : c.Nodup := (nd.sublist (List.take_sublist _ _)).append
    (List.nodup_reverse.mpr (nd.sublist (List.drop_sublist _ _))) dis
  have e1 : A.getLast? = some (l.getD i (l.head hl)) := by
    rw [show A = l.take (i+1) from rfl,List.getLast?_take,List.getD_eq_getElem _ _ (by omega)]
    simp [List.getElem?_eq_getElem (by omega : i < l.length)]
  have e2 : B.reverse.head? = some (l.getLast hl) := by
    rw [List.head?_reverse,show B = l.drop (j+1) from rfl,List.getLast?_drop,if_neg (by omega),List.getLast?_eq_some_getLast hl]
  have e3 : c.getLast? = some (l.getD (j+1) (l.head hl)) := by
    rw [show c = A ++ B.reverse from rfl,List.getLast?_append,List.getLast?_reverse,show B = l.drop (j+1) from rfl,List.head?_drop,
      List.getElem?_eq_getElem jl,List.getD_eq_getElem _ _ jl]
    rfl
  have e4 : c.head? = some (l.head hl) := by simp [c,A,List.head?_append,List.head?_take,List.head?_eq_some_head hl]
  have cyc : OMA.BondyK.CL G c := by
    refine ⟨List.isChain_append.mpr ⟨ch.take _,List.isChain_reverse.mpr ((ch.drop _).imp fun _ _ h => h.symm),?_⟩,?_⟩
    · intro a ha b hb
      exact (Option.some.inj (e1.symm.trans ha)) ▸ (Option.some.inj (e2.symm.trans hb)) ▸ iy
    · intro a ha b hb
      exact (Option.some.inj (e3.symm.trans ha)) ▸ (Option.some.inj (e4.symm.trans hb)) ▸ xj.symm
  have bound : S.card+T.card ≤ c.length := by omega
  obtain ⟨a,Q,hQ,eq⟩ := OMA.BondyK.cycle_of_CL c ndc cyc (size.trans bound)
  exact ⟨a,Q,hQ,bound.trans_eq eq.symm⟩
end Graph189FanCycle
end
-- Source module Graph189FanLinkage
section
open SimpleGraph
namespace Graph189FanLinkage
variable {V : Type*} {G : SimpleGraph V} {A B : Set V}
structure Link (G : SimpleGraph V) (A B : Set V) (L : List V) : Prop where
  nodup : L.Nodup
  chain : L.IsChain G.Adj
  fromA : ∃ a ∈ A, L.head? = some a
  toB : ∃ b ∈ B, L.getLast? = some b
  onlyA : ∀ x ∈ L, x ∈ A → L.head? = some x
  onlyB : ∀ x ∈ L, x ∈ B → L.getLast? = some x
private theorem Link.reverse {L : List V} (h : Link G A B L) : Link G B A L.reverse := by
  refine ⟨List.nodup_reverse.mpr h.nodup,List.isChain_reverse.mpr (h.chain.imp fun _ _ e => e.symm),?_,?_,?_,?_⟩
  · simpa using h.toB
  · simpa using h.fromA
  · intro x hx b
    simpa using h.onlyB x (List.mem_reverse.mp hx) b
  · intro x hx a
    simpa using h.onlyA x (List.mem_reverse.mp hx) a
private theorem splice {I J U T : List V} {z : V}
    (hm : Link G A B (I ++ z :: J)) (hp : Link G A B (U ++ z :: T))
    (fresh : I.Disjoint (U ++ z :: T)) :
    Link G A B (I ++ z :: T) ∧ (I ++ z :: T).head? = (I ++ z :: J).head? ∧
      (I ++ z :: T).getLast? = (U ++ z :: T).getLast? := by
  have head : (I ++ z :: T).head? = (I ++ z :: J).head? := by simp [List.head?_append]
  have last : (I ++ z :: T).getLast? = (U ++ z :: T).getLast? := by simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil z T)]
  refine ⟨⟨hm.nodup.of_append_left.append hp.nodup.of_append_right (fun a ha h => fresh ha (List.mem_append_right _ h)),
    List.isChain_append.mpr ⟨hm.chain.left_of_append,hp.chain.right_of_append,
      (List.isChain_append.mp hm.chain).2.2⟩,?_,?_,?_,?_⟩,head,last⟩
  · rw [head]; exact hm.fromA
  · rw [last]; exact hp.toB
  · intro v hv a
    rw [head]
    rcases List.mem_append.mp hv with hi|hz
    · exact hm.onlyA v (List.mem_append_left _ hi) a
    rcases List.mem_cons.mp hz with rfl|ht
    · exact hm.onlyA v (by simp) a
    have he := hp.onlyA v (by simp [ht]) a
    let W := U ++ [z]
    have eq : W ++ T = U ++ z :: T := by simp [W]
    have wn : W ≠ [] := by simp [W]
    rw [←eq,List.head?_append_of_ne_nil _ wn] at he
    have nd : (W ++ T).Nodup := eq ▸ hp.nodup
    exact (nd.disjoint (List.mem_of_mem_head? he) ht).elim
  · intro v hv b
    rw [last]
    rcases List.mem_append.mp hv with hi|ht
    · have he := hm.onlyB v (List.mem_append_left _ hi) b
      have vj : v ∈ z :: J := List.mem_of_getLast? (by simpa only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil z J)] using he)
      exact (hm.nodup.disjoint hi vj).elim
    exact hp.onlyB v (List.mem_append_right _ ht) b
private theorem force_hit [Fintype V] [DecidableEq V] {M P Q : List V} (hm : Link G A B M) (hp : Link G A B P)
    (hq : Link G A B Q) (dis : P.Disjoint Q) (hit : ∃ z ∈ M, z ∈ P ∨ z ∈ Q) :
    ∃ U W : List V, Link G A B U ∧ Link G A B W ∧ U.Disjoint W ∧
      (U.head? = M.head? ∨ W.head? = M.head?) ∧ U.getLast? = P.getLast? ∧ W.getLast? = Q.getLast? := by
  obtain ⟨I,z,J,rfl,meets,first⟩ := OMA.BondyK.exists_first _ M hit
  have freshP : I.Disjoint P := fun a ai ap => first a ai (Or.inl ap)
  have freshQ : I.Disjoint Q := fun a ai aq => first a ai (Or.inr aq)
  rcases meets with zp|zq
  · obtain ⟨U,T,rfl⟩ := List.append_of_mem zp
    obtain ⟨path,head,last⟩ := splice hm hp freshP
    refine ⟨_,_,path,hq,?_,Or.inl head,last,rfl⟩
    intro a ha aq
    exact (List.mem_append.mp ha).elim (fun ai => freshQ ai aq) (fun at_ => dis (List.mem_append_right _ at_) aq)
  · obtain ⟨U,T,rfl⟩ := List.append_of_mem zq
    obtain ⟨path,head,last⟩ := splice hm hq freshQ
    refine ⟨_,_,hp,path,?_,Or.inr head,rfl,last⟩
    intro a ap ha
    exact (List.mem_append.mp ha).elim (fun ai => freshP ai ap) (fun at_ => dis ap (List.mem_append_right _ at_))
theorem force_ends [Fintype V] [DecidableEq V] {M P Q : List V} (hm : Link G A B M) (hp : Link G A B P)
    (hq : Link G A B Q) (dis : P.Disjoint Q) :
    ∃ U W : List V, Link G A B U ∧ Link G A B W ∧ U.Disjoint W ∧
      (U.head? = M.head? ∨ W.head? = M.head?) ∧ (U.getLast? = M.getLast? ∨ W.getLast? = M.getLast?) := by
  classical
  by_cases hit : ∃ z ∈ M, z ∈ P ∨ z ∈ Q
  · obtain ⟨U,W,hu,hw,uw,heads,_,_⟩ := force_hit hm hp hq dis hit
    obtain ⟨a,_,ma⟩ := hm.fromA
    have again : ∃ z ∈ M.reverse, z ∈ U.reverse ∨ z ∈ W.reverse := by
      refine ⟨a,List.mem_reverse.mpr (List.mem_of_mem_head? ma),?_⟩
      exact heads.imp (fun e => List.mem_reverse.mpr (List.mem_of_mem_head? (e.trans ma)))
        (fun e => List.mem_reverse.mpr (List.mem_of_mem_head? (e.trans ma)))
    have revDis : U.reverse.Disjoint W.reverse := fun a hu hw => uw (List.mem_reverse.mp hu) (List.mem_reverse.mp hw)
    obtain ⟨X,Y,hx,hy,xy,starts,lastX,lastY⟩ := force_hit hm.reverse hu.reverse hw.reverse revDis again
    refine ⟨X.reverse,Y.reverse,hx.reverse,hy.reverse,fun _ h k => xy (List.mem_reverse.mp h) (List.mem_reverse.mp k),?_,?_⟩
    · simpa only [List.head?_reverse,lastX,lastY,List.getLast?_reverse] using heads
    · simpa using starts
  · exact ⟨M,Q,hm,hq,fun z hz hq => hit ⟨z,hz,Or.inr hq⟩,Or.inl rfl,Or.inl rfl⟩
private theorem of_trimmed [DecidableEq V] {A B : Finset V} {L : List V}
    (p : OMA.BondyK.ABP G A B L) (apartA : ∀ x ∈ L.tail, x ∉ A)
    (apartB : ∀ x ∈ L.dropLast, x ∉ B) : Link G (A : Set V) B L := by
  obtain ⟨nd,ch,start,stop⟩ := p
  refine ⟨nd,ch,start,stop,?_,?_⟩
  · intro x hx xa
    cases L with
    | nil => simp at hx
    | cons a T =>
      rcases List.mem_cons.mp hx with rfl|h
      · rfl
      exact (apartA x h xa).elim
  · intro x hx xb
    obtain ⟨z,_,ze⟩ := stop
    have nn : L ≠ [] := List.ne_nil_of_mem hx
    have last : L.getLast nn = z := Option.some.inj ((List.getLast?_eq_some_getLast nn).symm.trans ze)
    have all := L.dropLast_append_getLast nn
    have pos : x ∈ L.dropLast ++ [L.getLast nn] := by rw [all]; exact hx
    rcases List.mem_append.mp pos with hd|hl
    · exact (apartB x hd xb).elim
    have xz : x = z := (List.mem_singleton.mp hl).trans last
    exact xz ▸ ze
theorem two_anchored_links [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (two : G.IsKConnected 2) (A B : Finset V) (wideA : 2 ≤ A.card) (wideB : 2 ≤ B.card)
    {M : List V} (middle : Link G (A : Set V) B M) :
    ∃ U W : List V, Link G (A : Set V) B U ∧ Link G (A : Set V) B W ∧ U.Disjoint W ∧
      (U.head? = M.head? ∨ W.head? = M.head?) ∧ (U.getLast? = M.getLast? ∨ W.getLast? = M.getLast?) := by
  classical
  obtain ⟨P,links,apart⟩ := OMA.BondyK.menger_trim (G:=G) A B 2 (by
    intro S barrier
    by_contra! small
    obtain ⟨a,aA,offA⟩ := Finset.exists_mem_notMem_of_card_lt_card (small.trans_le wideA)
    obtain ⟨b,bB,offB⟩ := Finset.exists_mem_notMem_of_card_lt_card (small.trans_le wideB)
    obtain ⟨q,hq⟩ := (two.2 S small).exists_isPath (⟨a,offA⟩ : {v : V | v ∉ S}) ⟨b,offB⟩
    obtain ⟨z,hz,zS⟩ := barrier (q.support.map Subtype.val) ⟨hq.support_nodup.map Subtype.val_injective,
      (List.isChain_map Subtype.val).mpr q.isChain_adj_support,
      ⟨a,aA,by rw [←q.cons_tail_support,List.map_cons,List.head?_cons]⟩,
      ⟨b,bB,by rw [List.getLast?_map,List.getLast?_eq_some_getLast q.support_ne_nil,q.getLast_support]; rfl⟩⟩
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hz
    exact v.property zS)
  have link (i : Fin 2) := of_trimmed (links i).1 (links i).2.1 (links i).2.2
  exact force_ends middle (link 0) (link 1) (fun v hv other => apart 0 1 (by decide) v hv other)
end Graph189FanLinkage
end
-- Source module Graph189FanRegions
section
open SimpleGraph Finset
namespace Graph189FanCycle
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
structure Regions (G : SimpleGraph V) (x y : V) where
  r : V
  s : V
  L : List V
  R : List V
  M : List V
  leftNodup : L.Nodup
  leftChain : L.IsChain G.Adj
  leftHead : L.head? = some x
  leftLast : L.getLast? = some r
  leftEdge : G.Adj x r
  leftNeighbors : ∀ v, G.Adj x v → v ∈ L
  rightNodup : R.Nodup
  rightChain : R.IsChain G.Adj
  rightHead : R.head? = some y
  rightLast : R.getLast? = some s
  rightEdge : G.Adj y s
  rightNeighbors : ∀ v, G.Adj y v → v ∈ R
  middle : Graph189FanLinkage.Link G (L.toFinset : Set V) R.toFinset M
  middleHead : M.head? = some r
  middleLast : M.getLast? = some s
  meet : ∀ v ∈ L, v ∈ R → v = r
private def seg (l : List V) (i j : ℕ) := (l.drop i).take (j+1-i)
omit [Fintype V] [DecidableEq V] in
private theorem mem_seg {l : List V} (x : V) {i j : ℕ} (ij : i ≤ j) (jl : j < l.length) {v : V} :
    v ∈ seg l i j ↔ ∃ t, i ≤ t ∧ t ≤ j ∧ l.getD t x = v := by
  unfold seg
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨u,ub,eq⟩
    have top := lt_of_lt_of_le ub (min_le_left _ _)
    refine ⟨i+u,by omega,by omega,?_⟩
    rw [List.getD_eq_getElem _ _ (by omega)]
    simpa only [List.getElem_drop] using eq
  · rintro ⟨t,ti,tj,eq⟩
    have pos : t-i < min (j+1-i) (l.drop i).length := by rw [List.length_drop]; omega
    refine ⟨t-i,pos,?_⟩
    rw [List.getElem_drop]
    simpa only [show i+(t-i)=t by omega,List.getD_eq_getElem _ _ (by omega : t < l.length)] using eq
omit [Fintype V] [DecidableEq V] in
private theorem seg_ends {l : List V} (x : V) {i j : ℕ} (ij : i ≤ j) (jl : j < l.length) :
    (seg l i j).head? = some (l.getD i x) ∧ (seg l i j).getLast? = some (l.getD j x) := by
  constructor
  · simp only [seg,List.head?_take,if_neg (by omega : j+1-i ≠ 0),List.head?_drop,
      List.getElem?_eq_getElem (by omega : i < l.length),List.getD_eq_getElem _ _ (by omega : i < l.length)]
  · rw [seg,List.getLast?_take,if_neg (by omega),List.getElem?_drop]
    have sum : i+(j+1-i-1)=j := by omega
    rw [sum,List.getElem?_eq_getElem jl,List.getD_eq_getElem _ _ jl]
    rfl
theorem regions_of_indices {l : List V} (nd : l.Nodup) (ch : l.IsChain G.Adj) (hn : l ≠ [])
    {x y : V} (start : l.head hn=x) (stop : l.getLast hn=y)
    {r s : ℕ} (rs : r ≤ s) (sl : s < l.length)
    (left : G.Adj x (l.getD r x)) (right : G.Adj y (l.getD s x))
    (before : ∀v, G.Adj x v → ∃i,i ≤ r ∧ l.getD i x=v)
    (after : ∀v, G.Adj y v → ∃ (t : ℕ), (s ≤ t) ∧ (t < l.length) ∧ l.getD t x = v) :
    Nonempty (Regions G x y) := by
  classical
  let last := l.length-1
  let A := seg l 0 r
  let B := (seg l s last).reverse
  let M := seg l r s
  have last_lt : last < l.length := by dsimp [last]; omega
  have slast : s ≤ last := by dsimp [last]; omega
  have ax := seg_ends x (Nat.zero_le r) (rs.trans_lt sl)
  have by' := seg_ends x slast last_lt
  have mids := seg_ends x rs sl
  have first : l.getD 0 x=x := by cases l with | nil => contradiction | cons a t => exact start
  have final : l.getD last x=y := by rw [List.getD_eq_getElem _ _ last_lt,←List.getLast_eq_getElem]; exact stop
  have inj (i j : ℕ) (hi : i < l.length) (hj : j < l.length) (eq : l.getD i x=l.getD j x) : i=j := by
    simp only [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj] at eq
    exact nd.getElem_inj_iff.mp eq
  have sub (i j : ℕ) : (seg l i j).Sublist l := (List.take_sublist _ _).trans (List.drop_sublist _ _)
  have chain (i j : ℕ) : (seg l i j).IsChain G.Adj := (ch.drop _).take _
  have am {v : V} : v∈A ↔ ∃ (t : ℕ), (0 ≤ t) ∧ (t ≤ r) ∧ l.getD t x = v := mem_seg x (Nat.zero_le _) (rs.trans_lt sl)
  have bm {v : V} : v∈B ↔ ∃ (t : ℕ), (s ≤ t) ∧ (t ≤ last) ∧ l.getD t x = v := by
    rw [show B=(seg l s last).reverse from rfl,List.mem_reverse,mem_seg x slast last_lt]
  have mm {v : V} : v∈M ↔ ∃ (t : ℕ), (r ≤ t) ∧ (t ≤ s) ∧ l.getD t x = v := mem_seg x rs sl
  have ra : l.getD r x ∈ A := am.mpr ⟨r,by omega,by omega,rfl⟩
  have sb : l.getD s x ∈ B := bm.mpr ⟨s,by omega,slast,rfl⟩
  have middle : Graph189FanLinkage.Link G (A.toFinset : Set V) B.toFinset M := by
    refine ⟨nd.sublist (sub _ _),chain _ _,⟨_,List.mem_toFinset.mpr ra,mids.1⟩,⟨_,List.mem_toFinset.mpr sb,mids.2⟩,?_,?_⟩
    · intro v vm va
      obtain ⟨i,ri,is,iv⟩ := mm.mp vm
      obtain ⟨j,_,jr,jv⟩ := am.mp (List.mem_toFinset.mp va)
      have eq := inj i j (by omega) (by omega) (iv.trans jv.symm)
      exact mids.1.trans (congrArg some ((show r=i by omega) ▸ iv))
    · intro v vm vb
      obtain ⟨i,ri,is,iv⟩ := mm.mp vm
      obtain ⟨j,sj,jl,jv⟩ := bm.mp (List.mem_toFinset.mp vb)
      have eq := inj i j (by omega) (by omega) (iv.trans jv.symm)
      exact mids.2.trans (congrArg some ((show s=i by omega) ▸ iv))
  refine ⟨⟨_,_,A,B,M,nd.sublist (sub _ _),chain _ _,ax.1.trans (congrArg some first),ax.2,left,?_,
    List.nodup_reverse.mpr (nd.sublist (sub _ _)),OMA.BondyK.chain_rev (chain _ _),?_,?_,right,?_,
    middle,mids.1,mids.2,?_⟩⟩
  · intro v e
    obtain ⟨i,ir,iv⟩ := before v e
    exact am.mpr ⟨i,by omega,ir,iv⟩
  · exact List.head?_reverse.trans (by'.2.trans (congrArg some final))
  · exact List.getLast?_reverse.trans by'.1
  · intro v e
    obtain ⟨i,si,il,iv⟩ := after v e
    exact bm.mpr ⟨i,si,by dsimp [last]; omega,iv⟩
  · intro v va vb
    obtain ⟨i,_,ir,iv⟩ := am.mp va
    obtain ⟨j,sj,jl,jv⟩ := bm.mp vb
    have eq := inj i j (by omega) (by omega) (iv.trans jv.symm)
    exact (show r=i by omega) ▸ iv.symm
end Graph189FanCycle
end
-- Source module Graph189FanCases
section
open SimpleGraph Finset
namespace Graph189FanCycle
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem cycle_or_regions (low : V) {q : ℕ} (dq : 2 ≤ q) (dz : 2 ≤ G.degree low)
    (conn : G.Preconnected) (high : ∀ u, u≠low → q ≤ G.degree u) :
    (∃ a, ∃ C : G.Walk a a, C.IsCycle ∧ min (Fintype.card V) (2*q) ≤ C.length) ∨
    ∃ x y, q ≤ G.degree x ∧ q ≤ G.degree y ∧ Nonempty (Regions G x y) := by
  classical
  obtain ⟨l,nd,ch,three,h0,h1,mx⟩ := longest_high_ends low dz
  have ne : l≠[] := by rintro rfl; simp at three
  let x := l.head ne
  let y := l.getLast ne
  have lh : l.head?=some x := List.head?_eq_some_head ne
  have lt : l.getLast?=some y := List.getLast?_eq_some_getLast ne
  have dx := high x (fun e => h0 (lh.trans (congrArg some e)))
  have dy := high y (fun e => h1 (lt.trans (congrArg some e)))
  let S := leftMarks (G:=G) l x
  let T := rightMarks (G:=G) l x y
  obtain ⟨cs,ct⟩ := endpoint_marks ne nd ch mx
  change G.degree x ≤ S.card at cs
  change G.degree y ≤ T.card at ct
  have sm (i : ℕ) (h : i∈S) : i+1 < l.length ∧ G.Adj x (l.getD (i+1) x) := by
    obtain ⟨hr,e⟩ := mem_filter.mp h
    have := mem_range.mp hr
    exact ⟨by omega,e⟩
  have tm (i : ℕ) (h : i∈T) : i+1 < l.length ∧ G.Adj (l.getD i x) y := by
    obtain ⟨hr,e⟩ := mem_filter.mp h
    have := mem_range.mp hr
    exact ⟨by omega,e⟩
  by_cases meet : ∃ j∈S,j∈T
  · obtain ⟨j,js,jt⟩ := meet
    obtain ⟨a,C,hC⟩ := spanning_of_common_mark ne nd ch three mx conn js jt
    exact Or.inl ⟨a,C,hC.isCycle,(min_le_left _ _).trans_eq hC.length_eq.symm⟩
  have dis : Disjoint S T := disjoint_left.mpr (fun j js jt => meet ⟨j,js,jt⟩)
  by_cases cross : ∃i∈T,∃j∈S,i < j
  · obtain ⟨a,C,hC,c⟩ := crossing_cycle ne nd ch S T sm tm dis cross (by omega)
    exact Or.inl ⟨a,C,hC,(min_le_right _ _).trans (by omega)⟩
  right
  have sn : S.Nonempty := card_pos.mp (by omega)
  have tn : T.Nonempty := card_pos.mp (by omega)
  let r := S.max' sn+1
  let s := T.min' tn
  have rm : S.max' sn∈S := max'_mem _ _
  have sm' : s∈T := min'_mem _ _
  have rs : r ≤ s := by
    by_contra! lt
    have n : s ≤ S.max' sn := by dsimp [r] at lt; omega
    rcases n.eq_or_lt with eq|strict
    · exact meet ⟨_,rm,eq ▸ sm'⟩
    exact cross ⟨_,sm',_,rm,strict⟩
  have first : l.getD 0 x=x := by cases l with | nil => contradiction | cons a b => rfl
  have last : l.getD (l.length-1) x=y := by rw [List.getD_eq_getElem _ _ (by omega),←List.getLast_eq_getElem]
  have startOn (v : V) (e : G.Adj x v) : v∈l := by
    by_contra outside
    have ext := mx (v::l) (List.nodup_cons.mpr ⟨outside,nd⟩) (List.IsChain.cons_of_ne_nil ne ch e.symm)
    simp at ext
  have stopOn (v : V) (e : G.Adj y v) : v∈l := by
    by_contra outside
    have nd' : (l++[v]).Nodup := by
      refine List.nodup_append.mpr ⟨nd,List.nodup_singleton _,?_⟩
      intro a ha b hb
      simp at hb
      subst b
      rintro rfl
      exact outside ha
    have ch' : (l++[v]).IsChain G.Adj := by
      refine List.isChain_append.mpr ⟨ch,List.isChain_singleton _,?_⟩
      intro a ha b hb
      rw [lt] at ha
      simp at ha hb
      subst a b
      exact e
    have ext := mx _ nd' ch'
    simp at ext
  refine ⟨x,y,dx,dy,regions_of_indices nd ch ne rfl rfl rs (by have := (tm _ sm').1; omega)
    (sm _ rm).2 (tm _ sm').2.symm ?_ ?_⟩
  · intro v e
    obtain ⟨i,il,iv⟩ := List.getElem_of_mem (startOn v e)
    have val : l.getD i x=v := (List.getD_eq_getElem _ _ il).trans iv
    have pos : i≠0 := by rintro rfl; exact e.ne (first.symm.trans val)
    have mark : i-1∈S := by
      apply mem_filter.mpr
      exact ⟨mem_range.mpr (by omega),by rwa [show i-1+1=i by omega,val]⟩
    have bound := le_max' S _ mark
    exact ⟨i,by dsimp [r]; omega,val⟩
  · intro v e
    obtain ⟨i,il,iv⟩ := List.getElem_of_mem (stopOn v e)
    have val : l.getD i x=v := (List.getD_eq_getElem _ _ il).trans iv
    have room : i≠l.length-1 := by rintro rfl; exact e.ne (last.symm.trans val)
    have mark : i∈T := mem_filter.mpr ⟨mem_range.mpr (by omega),by rw [val]; exact e.symm⟩
    exact ⟨i,min'_le T _ mark,il,val⟩
end Graph189FanCycle
end
-- Source module Graph189FanInduce
section
open SimpleGraph Finset
namespace Graph189FanCycle
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Fintype V] [DecidableRel G.Adj] in
theorem induced_two_connected (S : Finset V) (three : 3 ≤ S.card)
    (noncut : ∀ u∈S, (G.induce (S.erase u : Set V)).Preconnected) :
    (G.induce (S : Set V)).IsKConnected 2 := by
  classical
  let H := G.induce (S : Set V)
  have conn : H.Connected := by
    have pos : S.Nonempty := Finset.card_pos.mp (by omega)
    refine { preconnected := ?_, nonempty := ⟨⟨pos.choose,pos.choose_spec⟩⟩ }
    intro a b
    have few : ({a.val,b.val} : Finset V).card < S.card := (card_insert_le _ _).trans_lt (by simp; omega)
    obtain ⟨x,xS,sep⟩ := exists_mem_notMem_of_card_lt_card few
    have ae : a.val ∈ S.erase x := mem_erase.mpr ⟨fun eq => sep (by simp [eq]),a.property⟩
    have be : b.val ∈ S.erase x := mem_erase.mpr ⟨fun eq => sep (by simp [eq]),b.property⟩
    let f := (G.induceHomOfLE (show (S.erase x : Set V) ⊆ S from fun _ h => (mem_erase.mp h).2)).toHom
    exact ((noncut x xS) ⟨_,ae⟩ ⟨_,be⟩).map f
  refine ⟨by change 2 < Fintype.card S; rw [Fintype.card_coe]; omega,?_⟩
  intro D small
  by_cases empty : D=∅
  · subst D
    change (H.induce ((↑(∅ : Finset S) : Set S)ᶜ)).Connected
    rw [coe_empty,Set.compl_empty]
    exact H.induceUnivIso.connected_iff.mpr conn
  obtain ⟨z,rfl⟩ := Finset.card_eq_one.mp (show D.card=1 from by
    have e := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty); omega)
  let A := S.erase z.val
  let T : Set S := (({z} : Finset S) : Set S)ᶜ
  let f : (G.induce (A:Set V)) →g H.induce T := {
    toFun := fun v => ⟨⟨v.val,(mem_erase.mp v.property).2⟩,by
      change ¬ _ ∈ ({z}:Finset S)
      intro h
      have eq := congrArg (fun q : S => q.val) (mem_singleton.mp h)
      exact (mem_erase.mp v.property).1 eq⟩
    map_rel' := fun e => e }
  have up (v : T) : v.val.val ∈ A := mem_erase.mpr ⟨fun eq => v.property
    (show v.val∈({z}:Finset S) from mem_singleton.mpr (Subtype.ext eq)),v.val.property⟩
  obtain ⟨u,uS,uz⟩ := Finset.exists_mem_ne (show 1 < S.card by omega) z.val
  refine { preconnected := ?_, nonempty := ⟨f ⟨u,mem_erase.mpr ⟨uz,uS⟩⟩⟩ }
  intro a b
  exact ((noncut z.val z.property) ⟨_,up a⟩ ⟨_,up b⟩).map f
theorem degree_two_of_connected (two : G.IsKConnected 2) (z : V) : 2 ≤ G.degree z := by
  classical
  by_contra! small
  let D := G.neighborFinset z
  have size : D.card < 2 := by simpa [D] using small
  have width := two.1
  have room : (insert z D).card < (univ : Finset V).card := by
    have le := card_insert_le z D
    rw [card_univ]; omega
  obtain ⟨b,_,outside⟩ := exists_mem_notMem_of_card_lt_card room
  have off : b∉D := fun h => outside (mem_insert_of_mem h)
  let Z : {v : V | v∉D} := ⟨z,by simp [D]⟩
  let B : {v : V | v∉D} := ⟨b,off⟩
  let _ : Nontrivial {v : V | v∉D} := ⟨⟨B,Z,fun eq => outside (mem_insert.mpr
    (Or.inl (congrArg (fun v : {v : V | v∉D} => v.val) eq)))⟩⟩
  obtain ⟨w,e⟩ := (two.2 D size).preconnected.exists_adj_of_nontrivial Z
  exact w.property ((G.mem_neighborFinset _ _).mpr e)
end Graph189FanCycle
end
-- Source module Graph189FanAssembly
section
open SimpleGraph
namespace Graph189FanLinkage
variable {V : Type*} {G : SimpleGraph V} {A B : Set V}
private theorem walk_of_chain {S : List V} {x y : V} (chain : S.IsChain G.Adj)
    (first : S.head? = some x) (last : S.getLast? = some y) :
    ∃ w : G.Walk x y, w.support = S := by
  have ne : S ≠ [] := by
    intro e
    simp [e] at first
  have hx : S.head ne = x := Option.some.inj ((List.head?_eq_some_head ne).symm.trans first)
  have hy : S.getLast ne = y := Option.some.inj ((List.getLast?_eq_some_getLast ne).symm.trans last)
  exact ⟨(Walk.ofSupport S ne chain).copy hx hy, by
    rw [Walk.support_copy, Walk.support_ofSupport]⟩
private theorem head_not_mem_tail {S : List V} {a : V} (nd : S.Nodup)
    (head : S.head? = some a) : a ∉ S.tail := by
  cases S with
  | nil => simp
  | cons x T =>
    have xa : x = a := Option.some.inj head
    subst x
    exact (List.nodup_cons.mp nd).1
theorem join_routes {a b c d : V} (L R U W : List V)
    (left : L.Nodup) (leftChain : L.IsChain G.Adj)
    (leftStart : L.head? = some a) (leftEnd : L.getLast? = some c)
    (leftIn : ∀ x ∈ L, x ∈ A)
    (right : R.Nodup) (rightChain : R.IsChain G.Adj)
    (rightStart : R.head? = some b) (rightEnd : R.getLast? = some d)
    (rightIn : ∀ x ∈ R, x ∈ B)
    (meet : ∀ x ∈ L, x ∈ R → x = d)
    (first : Link G A B U) (second : Link G A B W) (apart : U.Disjoint W)
    (firstStart : U.head? = some a) (firstEnd : U.getLast? = some b)
    (secondStart : W.head? = some c) (secondEnd : W.getLast? = some d)
    (long : 3 ≤ (L.length - 1) + (R.length - 1) + (U.length - 1) + (W.length - 1)) :
    ∃ cycle : G.Walk a a, cycle.IsCycle ∧
      (∀ x, x ∈ L ∨ x ∈ R → x ∈ cycle.support) ∧
      cycle.length + 4 = L.length + R.length + U.length + W.length := by
  obtain ⟨l, hl⟩ := walk_of_chain leftChain leftStart leftEnd
  obtain ⟨r, hr⟩ := walk_of_chain rightChain rightStart rightEnd
  obtain ⟨u, hu⟩ := walk_of_chain first.chain firstStart firstEnd
  obtain ⟨w, hw⟩ := walk_of_chain second.chain secondStart secondEnd
  let cycle := l.append (w.append (r.reverse.append u.reverse))
  have length : cycle.length = l.length + w.length + r.length + u.length := by
    simp only [cycle, Walk.length_append, Walk.length_reverse]
    omega
  have ll := l.length_support
  have lr := r.length_support
  have lu := u.length_support
  have lw := w.length_support
  rw [hl] at ll
  rw [hr] at lr
  rw [hu] at lu
  rw [hw] at lw
  have enough : 3 ≤ cycle.length := by omega
  have revRight := List.nodup_reverse.mpr right
  have revFirst := List.nodup_reverse.mpr first.nodup
  have dOff : d ∉ R.reverse.tail := head_not_mem_tail revRight (by simpa using rightEnd)
  have bOff : b ∉ U.reverse.tail := head_not_mem_tail revFirst (by simpa using firstEnd)
  have aOff : a ∉ L.tail := head_not_mem_tail left leftStart
  have cOff : c ∉ W.tail := head_not_mem_tail second.nodup secondStart
  have lwDis : L.tail.Disjoint W.tail := by
    intro x xl xw
    have only := second.onlyA x (List.mem_of_mem_tail xw) (leftIn x (List.mem_of_mem_tail xl))
    have eq : x = c := Option.some.inj (only.symm.trans secondStart)
    exact cOff (eq ▸ xw)
  have lrDis : L.tail.Disjoint R.reverse.tail := by
    intro x xl xr
    have eq := meet x (List.mem_of_mem_tail xl) (List.mem_reverse.mp (List.mem_of_mem_tail xr))
    exact dOff (eq ▸ xr)
  have luDis : L.tail.Disjoint U.reverse.tail := by
    intro x xl xu
    have only := first.onlyA x (List.mem_reverse.mp (List.mem_of_mem_tail xu))
      (leftIn x (List.mem_of_mem_tail xl))
    have eq : x = a := Option.some.inj (only.symm.trans firstStart)
    exact aOff (eq ▸ xl)
  have wrDis : W.tail.Disjoint R.reverse.tail := by
    intro x xw xr
    have only := second.onlyB x (List.mem_of_mem_tail xw)
      (rightIn x (List.mem_reverse.mp (List.mem_of_mem_tail xr)))
    have eq : x = d := Option.some.inj (only.symm.trans secondEnd)
    exact dOff (eq ▸ xr)
  have wuDis : W.tail.Disjoint U.reverse.tail := by
    intro x xw xu
    exact apart (List.mem_reverse.mp (List.mem_of_mem_tail xu)) (List.mem_of_mem_tail xw)
  have ruDis : R.reverse.tail.Disjoint U.reverse.tail := by
    intro x xr xu
    have only := first.onlyB x (List.mem_reverse.mp (List.mem_of_mem_tail xu))
      (rightIn x (List.mem_reverse.mp (List.mem_of_mem_tail xr)))
    have eq : x = b := Option.some.inj (only.symm.trans firstEnd)
    exact bOff (eq ▸ xu)
  have isCycle : cycle.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨Walk.IsPath.mk' ?_, enough⟩
    rw [cycle.support_tail_of_not_nil (fun h => by have := h.length_eq_zero; omega)]
    simp only [cycle, Walk.tail_support_append, Walk.support_reverse, hl, hr, hu, hw]
    refine left.tail.append (second.nodup.tail.append (revRight.tail.append revFirst.tail ruDis) ?_) ?_
    · intro x inW inRest
      exact (List.mem_append.mp inRest).elim (wrDis inW) (wuDis inW)
    · intro x inL inRest
      rcases List.mem_append.mp inRest with inW | inRest
      · exact lwDis inL inW
      exact (List.mem_append.mp inRest).elim (lrDis inL) (luDis inL)
  refine ⟨cycle, isCycle, ?_, by omega⟩
  intro x hx
  rw [show cycle = l.append (w.append (r.reverse.append u.reverse)) from rfl]
  simp only [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse, hl, hr]
  exact hx.elim Or.inl (fun h => Or.inr (Or.inr (Or.inl h)))
end Graph189FanLinkage
end
-- Source module Graph189FanPrefix
section
open SimpleGraph
namespace Graph189FanCycle
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
theorem prefix_route {L : List V} {x r a : V} (nd : L.Nodup) (ch : L.IsChain G.Adj)
    (start : L.head? = some x) (stop : L.getLast? = some r) (edge : G.Adj x r)
    (on : a ∈ L) (distinct : a ≠ r) :
    ∃ W : List V, W.Nodup ∧ W.IsChain G.Adj ∧ W.head? = some a ∧ W.getLast? = some r ∧
      (∀ v ∈ W, v ∈ L) ∧ x ∈ W ∧ ∀ v ∈ L, G.Adj x v → v ∈ W := by
  classical
  obtain ⟨I,T,rfl⟩ := List.append_of_mem on
  let P := I ++ [a]
  have split : P ++ T = I ++ a :: T := by simp [P]
  have pn : P ≠ [] := by simp [P]
  have tn : T ≠ [] := by
    rintro rfl
    exact distinct (by simpa using stop)
  have last : T.getLast? = some r := by simpa only [←split,List.getLast?_append_of_ne_nil P tn] using stop
  have first : P.head? = some x := by simpa only [←split,List.head?_append_of_ne_nil _ pn] using start
  obtain ⟨A,b,B,eq,xb,no⟩ := OMA.BondyK.exists_first (G.Adj x) T ⟨r,List.mem_of_getLast? last,edge⟩
  subst T
  let Q := b :: B
  have newLast : Q.getLast? = some r := by simpa only [List.getLast?_append_cons] using last
  have nd' : (P ++ (A ++ Q)).Nodup := split ▸ nd
  have ch' : (P ++ (A ++ Q)).IsChain G.Adj := split ▸ ch
  have dis : P.reverse.Disjoint Q := fun _ vp vq => nd'.disjoint (List.mem_reverse.mp vp) (List.mem_append_right _ vq)
  have newChain : (P.reverse ++ Q).IsChain G.Adj := by
    apply (OMA.BondyK.chain_rev ch'.left_of_append).append ch'.right_of_append.right_of_append
    intro v hv u hu
    have ev : x = v := Option.some.inj (first.symm.trans (by simpa only [List.getLast?_reverse] using (show P.reverse.getLast? = some v from hv)))
    have eu : b = u := Option.some.inj hu
    exact ev ▸ eu ▸ xb
  refine ⟨P.reverse ++ Q,(List.nodup_reverse.mpr nd'.of_append_left).append nd'.of_append_right.of_append_right dis,
    newChain,?_,?_,?_,?_,?_⟩
  · simp [P]
  · rw [List.getLast?_append_of_ne_nil _ (show Q ≠ [] by simp [Q])]
    exact newLast
  · intro v hv
    rw [←split]
    rcases List.mem_append.mp hv with hp|hq
    · exact List.mem_append_left _ (List.mem_reverse.mp hp)
    exact List.mem_append_right _ (List.mem_append_right _ hq)
  · exact List.mem_append_left _ (List.mem_reverse.mpr (List.mem_of_mem_head? first))
  · intro v hv e
    rw [←split] at hv
    rcases List.mem_append.mp hv with hp|h
    · exact List.mem_append_left _ (List.mem_reverse.mpr hp)
    rcases List.mem_append.mp h with ha|hq
    · exact (no v ha e).elim
    exact List.mem_append_right _ hq
end Graph189FanCycle
end
-- Source module Graph189FanSeparated
section
open SimpleGraph
namespace Graph189FanCycle
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
private theorem neighbor_route_length {x : V} {T : List V} (nd : T.Nodup)
    (root : x ∈ T) (neighbors : ∀ v, G.Adj x v → v ∈ T) : G.degree x + 1 ≤ T.length := by
  have contained : insert x (G.neighborFinset x) ⊆ T.toFinset := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | h
    · exact List.mem_toFinset.mpr root
    exact List.mem_toFinset.mpr (neighbors v ((G.mem_neighborFinset _ _).mp h))
  have count := Finset.card_le_card contained
  rw [Finset.card_insert_of_notMem (by simp), G.card_neighborFinset_eq_degree,
    List.toFinset_card_of_nodup nd] at count
  exact count
theorem separated_routes (two : G.IsKConnected 2) {x y r s : V} (L R M : List V)
    (left : L.Nodup) (leftChain : L.IsChain G.Adj)
    (leftStart : L.head? = some x) (leftEnd : L.getLast? = some r) (leftChord : G.Adj x r)
    (leftNeighbors : ∀ v, G.Adj x v → v ∈ L)
    (right : R.Nodup) (rightChain : R.IsChain G.Adj)
    (rightStart : R.head? = some y) (rightEnd : R.getLast? = some s) (rightChord : G.Adj y s)
    (rightNeighbors : ∀ v, G.Adj y v → v ∈ R)
    (middle : Graph189FanLinkage.Link G (L.toFinset : Set V) (R.toFinset : Set V) M)
    (middleStart : M.head? = some r) (middleEnd : M.getLast? = some s)
    (meet : ∀ v ∈ L, v ∈ R → v = r) (degreeSum : 3 ≤ G.degree x + G.degree y) :
    ∃ a, ∃ cycle : G.Walk a a, cycle.IsCycle ∧ G.degree x + G.degree y ≤ cycle.length := by
  classical
  let A := L.toFinset
  let B := R.toFinset
  have wideA : 2 ≤ A.card := Finset.one_lt_card.mpr
    ⟨x,List.mem_toFinset.mpr (List.mem_of_mem_head? leftStart),
      r,List.mem_toFinset.mpr (List.mem_of_getLast? leftEnd),leftChord.ne⟩
  have wideB : 2 ≤ B.card := Finset.one_lt_card.mpr
    ⟨y,List.mem_toFinset.mpr (List.mem_of_mem_head? rightStart),
      s,List.mem_toFinset.mpr (List.mem_of_getLast? rightEnd),rightChord.ne⟩
  obtain ⟨P,Q,pLink,qLink,pq,starts,ends⟩ := Graph189FanLinkage.two_anchored_links two A B wideA wideB middle
  have assemble {U W : List V} (first : Graph189FanLinkage.Link G (A : Set V) (B : Set V) U)
      (second : Graph189FanLinkage.Link G (A : Set V) (B : Set V) W)
      (apart : U.Disjoint W) (secondStart : W.head? = some r)
      (finish : U.getLast? = some s ∨ W.getLast? = some s) :
      ∃ a, ∃ C : G.Walk a a, C.IsCycle ∧ G.degree x + G.degree y ≤ C.length := by
    obtain ⟨a,aA,firstStart⟩ := first.fromA
    obtain ⟨b,bB,firstEnd⟩ := first.toB
    obtain ⟨d,dB,secondEnd⟩ := second.toB
    have ar : a ≠ r := by
      intro eq
      subst a
      exact apart (List.mem_of_mem_head? firstStart) (List.mem_of_mem_head? secondStart)
    have bd : b ≠ d := by
      intro eq
      subst b
      exact apart (List.mem_of_getLast? firstEnd) (List.mem_of_getLast? secondEnd)
    obtain ⟨I,iNd,iCh,iStart,iEnd,iMem,xi,iNeighbors⟩ :=
      prefix_route left leftChain leftStart leftEnd leftChord (List.mem_toFinset.mp aA) ar
    obtain ⟨J,jNd,jCh,jStart,jEnd,jMem,yj,jNeighbors⟩ : ∃ J : List V,
        J.Nodup ∧ J.IsChain G.Adj ∧ J.head? = some b ∧ J.getLast? = some d ∧
        (∀ v ∈ J, v ∈ R) ∧ y ∈ J ∧ (∀ v, G.Adj y v → v ∈ J) := by
      rcases finish with bs | ds
      · have e : b = s := Option.some.inj (firstEnd.symm.trans bs)
        have ds : d ≠ s := fun h => bd (e.trans h.symm)
        obtain ⟨K,kNd,kCh,kStart,kEnd,kMem,yk,kNeighbors⟩ :=
          prefix_route right rightChain rightStart rightEnd rightChord (List.mem_toFinset.mp dB) ds
        refine ⟨K.reverse,List.nodup_reverse.mpr kNd,
          List.isChain_reverse.mpr (kCh.imp fun _ _ edge => edge.symm),?_,?_,?_,
          List.mem_reverse.mpr yk,?_⟩
        · simpa only [List.head?_reverse,← e] using kEnd
        · simpa only [List.getLast?_reverse] using kStart
        · exact fun v h => kMem v (List.mem_reverse.mp h)
        · exact fun v h => List.mem_reverse.mpr (kNeighbors v (rightNeighbors v h) h)
      · have e : d = s := Option.some.inj (secondEnd.symm.trans ds)
        have bs : b ≠ s := fun h => bd (h.trans e.symm)
        obtain ⟨K,kNd,kCh,kStart,kEnd,kMem,yk,kNeighbors⟩ :=
          prefix_route right rightChain rightStart rightEnd rightChord (List.mem_toFinset.mp bB) bs
        exact ⟨K,kNd,kCh,kStart,e.symm ▸ kEnd,kMem,yk,fun v h => kNeighbors v (rightNeighbors v h) h⟩
    have iIn : ∀ v ∈ I, v ∈ (A : Set V) := fun v h => List.mem_toFinset.mpr (iMem v h)
    have jIn : ∀ v ∈ J, v ∈ (B : Set V) := fun v h => List.mem_toFinset.mpr (jMem v h)
    have inter : ∀ v ∈ I, v ∈ J → v = d := by
      intro v vi vj
      have vr := meet v (iMem v vi) (jMem v vj)
      have vw : v ∈ W := vr.symm ▸ List.mem_of_mem_head? secondStart
      exact Option.some.inj ((second.onlyB v vw (jIn v vj)).symm.trans secondEnd)
    have iLen := neighbor_route_length iNd xi (fun v h => iNeighbors v (leftNeighbors v h) h)
    have jLen := neighbor_route_length jNd yj jNeighbors
    have uLen := List.length_pos_of_mem (List.mem_of_mem_head? firstStart)
    have wLen := List.length_pos_of_mem (List.mem_of_mem_head? secondStart)
    have long : 3 ≤ (I.length - 1) + (J.length - 1) + (U.length - 1) + (W.length - 1) := by omega
    obtain ⟨C,hC,_,len⟩ := Graph189FanLinkage.join_routes I J U W
      iNd iCh iStart iEnd iIn jNd jCh jStart jEnd jIn inter
      first second apart firstStart firstEnd secondStart secondEnd long
    exact ⟨a,C,hC,by omega⟩
  rw [middleStart] at starts
  rw [middleEnd] at ends
  rcases starts with pStarts | qStarts
  · exact assemble qLink pLink pq.symm pStarts (ends.elim Or.inr Or.inl)
  · exact assemble pLink qLink pq qStarts ends
end Graph189FanCycle
end
-- Source module Graph189FanCircumference
section
open SimpleGraph Finset
namespace Graph189FanCycle
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem one_exception_cycle (two : G.IsKConnected 2) (z : V) (q : ℕ)
    (degree : ∀ v, v≠z → q ≤ G.degree v) :
    ∃ a, ∃ C : G.Walk a a, C.IsCycle ∧ min (Fintype.card V) (2*q) ≤ C.length := by
  classical
  let d := max 2 q
  have dq : q ≤ d := le_max_right _ _
  have dt : 2 ≤ d := le_max_left _ _
  have every (v : V) := degree_two_of_connected two v
  have high (v : V) (vz : v≠z) : d ≤ G.degree v := max_le (every v) (degree v vz)
  have connected : G.Connected := by
    apply G.induceUnivIso.connected_iff.mp
    have h := two.2 (∅ : Finset V) (by simp)
    change (G.induce ((↑(∅ : Finset V) : Set V)ᶜ)).Connected at h
    rwa [coe_empty,Set.compl_empty] at h
  rcases cycle_or_regions z dt (every z) connected.preconnected high with ⟨a,C,hC,len⟩|⟨x,y,dx,dy,⟨D⟩⟩
  · exact ⟨a,C,hC,(min_le_min_left _ (Nat.mul_le_mul_left 2 dq)).trans len⟩
  obtain ⟨a,C,hC,len⟩ := separated_routes two D.L D.R D.M D.leftNodup D.leftChain D.leftHead D.leftLast
    D.leftEdge D.leftNeighbors D.rightNodup D.rightChain D.rightHead D.rightLast D.rightEdge
    D.rightNeighbors D.middle D.middleHead D.middleLast D.meet (by omega)
  exact ⟨a,C,hC,(min_le_right _ _).trans (by omega)⟩
theorem induced_long_cycles (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (z : V)
    (zs : z∈S) (q : ℕ) (three : 3 ≤ S.card) (large : 2*q < S.card)
    (noncut : ∀ u∈S, (G.induce (S.erase u : Set V)).Preconnected)
    (deg : ∀ u∈S, u≠z → q≤(G.neighborFinset u∩S).card) :
    ∃ a, ∃ C : G.Walk a a, C.IsCycle ∧ (∀ v∈C.support, v∈S) ∧ 2*q ≤ C.length := by
  classical
  let H := G.induce (S : Set V)
  let Z : S := ⟨z,zs⟩
  have high (v : S) (vz : v≠Z) : q ≤ H.degree v := by
    rw [internal_degree S v]; exact deg v.val v.property (fun eq => vz (Subtype.ext eq))
  obtain ⟨a,C,hC,len⟩ := one_exception_cycle (induced_two_connected S three noncut) Z q high
  change min (Fintype.card S) (2*q) ≤ C.length at len
  rw [Fintype.card_coe,min_eq_right large.le] at len
  let f := (Embedding.induce (G:=G) (S:Set V)).toHom
  refine ⟨f a,C.map f,hC.map Subtype.val_injective,?_,len.trans_eq (Walk.length_map f C).symm⟩
  intro v hv
  rw [Walk.support_map f C] at hv
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
  exact u.property
end Graph189FanCycle
end

theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1.H1 := by
  intro V _ _ G _
  exact Graph189FanCycle.induced_long_cycles G
