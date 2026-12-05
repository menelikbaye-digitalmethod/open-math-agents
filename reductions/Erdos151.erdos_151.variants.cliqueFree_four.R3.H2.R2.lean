import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R3
import Mathlib.Combinatorics.SimpleGraph.Operations

-- Credit: @econman-aristotle
/-! A reduction of the residual that by the parent's bound_of_residual implies the exact root.
Separate two pure triangle-free Ramsey estimates from the remaining K4-free graph case.
Minimize the number of triangles at the first bad order, then complete to diameter at most
2 without changing the triangles. Substantial extra conditions all hold on this same graph.
The Ramsey estimates have existing checked proofs; the graph hypothesis is open.
The parent block and link tests are retained, not assumed invariant under minimization.
H_attained and the edge-colouring comparison are adapted from the Apache-2.0 parent
R3 by @FelixDou, which credits @dk8827. The separator and exchange proofs are from
@econman-aristotle's public diameter-two reduction; its research package credits
@GMoney4362 for the boundary approach and Xu, Xie and Radziszowski for Ramsey padding. -/
open Finset SimpleGraph Erdos151
open scoped Classical
namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R3_H2_R2

/-- An extra boundary vertex in the inverse triangle-free Ramsey profile. -/
def H1 : Prop := ∀ p q n : ℕ, 0 < p → 0 < q → p+q ≤ n → H p + H q < H n →
  (p+q < n → H (p+1) + H (q+1) < H n + 1) → p+q+min (H p) (H q)+1 < n

/-- The coarse order lower bound needed to exclude three-vertex separators. -/
def H2 : Prop := ∀ n : ℕ, 7 ≤ H n → 3 * H n < n

/-- One simultaneous residual; big maximal cliques are always ambient. -/
def H3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 4 →
    (∀ v, (G.neighborFinset v).card < H n) →
    (∀ A B : Finset (Fin n), B.Nonempty → 2 * B.card ≤ n → A ⊆ B →
      (∀ t, G.IsBigMaximalClique t → (∃ x ∈ t, x ∈ A) → ∃ y ∈ t, y ∈ B \ A) →
      A.card + Erdos151.H (n - B.card) < Erdos151.H n) →
    (∃ S : Finset (Fin n), S.Nonempty ∧ ∀ v ∈ S,
      let L := G.induce (↑(S.filter (G.Adj v)) : Set (Fin n))
      ∃ C : L.ConnectedComponent, ¬ ∃ (side : ↥(S.filter (G.Adj v)) → Bool)
        (a b : ↥(S.filter (G.Adj v))), ∀ x y, L.Adj x y →
          L.connectedComponentMk x = C → side x = side y →
            (x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    (∀ P Q : Finset (Fin n), P.Nonempty → Q.Nonempty → Disjoint P Q →
      (∀ p ∈ P, ∀ q ∈ Q, ¬ G.Adj p q) →
      let s := (P ∪ Q)ᶜ.card
      min (H P.card) (H Q.card)+2 ≤ s ∧ n ≤ s*H n ∧
      4*(P.card*Q.card) ≤ s*(H n-1)^2 ∧ (7 ≤ H n → 4 ≤ s)) →
    (∀ u v : Fin n, G.Adj u v → (∃ z, G.Adj u z ∧ G.Adj v z) →
      ∃ W : Finset (Fin n), W.card=H n ∧ u∈W ∧ v∈W ∧
        (∃ z ∈ W, G.Adj u z ∧ G.Adj v z) ∧ (G \ edge u v).IsCliqueTransversal Wᶜ ∧
        G.IsCliqueTransversal (W.erase u)ᶜ ∧ G.IsCliqueTransversal (W.erase v)ᶜ) →
    ∃ W : Finset (Fin n), G.IsCliqueTransversal Wᶜ ∧ H n ≤ W.card

section Proof

private theorem H_attained {n : ℕ} (F : SimpleGraph (Fin n)) (hF : F.CliqueFree 3) :
    ∃ s, F.IsNIndepSet (Erdos151.H n) s := by
  let sizes : Set ℕ :=
    {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s}
  have hnonempty : sizes.Nonempty := by
    refine ⟨0, ?_⟩
    intro G _
    exact ⟨∅,by simp [SimpleGraph.isNIndepSet_iff]⟩
  have hfinite : sizes.Finite := by
    refine (Set.finite_Iic n).subset ?_
    intro k hk
    obtain ⟨s,hs⟩ := hk F hF
    simpa [hs.card_eq] using Finset.card_le_univ s
  have hmem : Erdos151.H n ∈ sizes := hnonempty.csSup_mem hfinite
  exact hmem F hF



private theorem H_le_order (n : ℕ) : H n ≤ n := by
  obtain ⟨I,hI⟩ := H_attained (⊥ : SimpleGraph (Fin n)) (cliqueFree_bot (by decide))
  simpa [hI.card_eq] using card_le_univ I

private theorem free_at_threshold {n : ℕ} (G : SimpleGraph (Fin n))
    (ok : G.cliqueTransversalNumber ≤ n-H n) :
    ∃ W : Finset (Fin n), G.IsCliqueTransversal Wᶜ ∧ H n ≤ W.card := by
  classical
  let sizes : Set ℕ := {k | ∃ X : Finset (Fin n), G.IsCliqueTransversal X ∧ X.card=k}
  have allV : G.IsCliqueTransversal univ := by
    intro T t
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by have := t.2; omega)
    exact ⟨x,hx,mem_univ _⟩
  obtain ⟨X,hX,eq⟩ := Nat.sInf_mem (show sizes.Nonempty from ⟨_,univ,allV,rfl⟩)
  change X.card=G.cliqueTransversalNumber at eq
  have ct : Xᶜ.card+X.card=n := by simp
  have h := H_le_order n
  exact ⟨Xᶜ,by simpa using hX,by omega⟩

private theorem free_image {m n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin m ↪ Fin n)
    (S : Finset (Fin m)) (hs : (G.comap f).IsCliqueTransversal Sᶜ) :
    G.IsCliqueTransversal (S.map f)ᶜ := by
  classical
  intro T hT
  by_contra no
  have incl : T ⊆ S.map f := fun x hx => by
    by_contra out
    exact no ⟨x,hx,mem_compl.mpr out⟩
  have cover (x : Fin n) (hx : x ∈ T) : ∃ i, f i=x := by
    obtain ⟨i,_,h⟩ := mem_map.mp (incl hx)
    exact ⟨i,h⟩
  obtain ⟨i,hi,out⟩ := hs _ (OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R3.pullback_big_clique G f T hT cover)
  obtain ⟨j,hj,eq⟩ := mem_map.mp (incl (mem_preimage.mp hi))
  exact (mem_compl.mp out) (f.injective eq ▸ hj)


private theorem on_part {n : ℕ} (G : SimpleGraph (Fin n)) (four : G.CliqueFree 4)
    (smaller : (∀ m < n, ∀ J : SimpleGraph (Fin m), J.CliqueFree 4 → J.cliqueTransversalNumber ≤ m - H m)) (U : Finset (Fin n)) (proper : U.card < n) :
    ∃ A ⊆ U, G.IsCliqueTransversal Aᶜ ∧ H U.card ≤ A.card := by
  classical
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥U = U.card by simp)).symm
  let f := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
  have tf : (G.comap f).CliqueFree 4 := SimpleGraph.CliqueFree.comap
    (isContained_iff_exists_le_comap.mpr ⟨f,le_rfl⟩) four
  obtain ⟨S, free, size⟩ := free_at_threshold _ (smaller _ proper _ tf)
  refine ⟨S.map f, ?_, free_image G f S free, by simpa using size⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_map.mp hx
  exact (e i).property

private theorem below {n : ℕ} (G : SimpleGraph (Fin n))
    (bad : n - H n < G.cliqueTransversalNumber) {W : Finset (Fin n)}
    (free : G.IsCliqueTransversal Wᶜ) : W.card < H n := by
  classical
  have tr : G.cliqueTransversalNumber ≤ Wᶜ.card := Nat.sInf_le ⟨Wᶜ,free,rfl⟩
  have s : Wᶜ.card + W.card = n := by simp
  omega

/-- Two ambient-free sets on opposite banks can share any number of boundary vertices.
Keep a shared-boundary vertex only if both choices kept it. The loss from the two
cardinalities is precisely the size of the union of the two chosen boundary traces. -/
theorem glue {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P Q X A B : Finset V) (dis : Disjoint P Q)
    (ac : ∀ p ∈ P, ∀ q ∈ Q, ¬ G.Adj p q)
    (la : A ⊆ P ∪ X) (rb : B ⊆ Q ∪ X)
    (af : G.IsCliqueTransversal Aᶜ) (bf : G.IsCliqueTransversal Bᶜ) :
    ∃ Z : Finset V, G.IsCliqueTransversal Zᶜ ∧
      A.card + B.card = Z.card + ((A ∩ X) ∪ (B ∩ X)).card := by
  classical
  let L := A \ X
  let R := B \ X
  let K := (A ∩ X) ∩ (B ∩ X)
  let Z := (L ∪ R) ∪ K
  have lp {x} (hx : x ∈ L) : x ∈ P := (mem_union.mp (la (mem_sdiff.mp hx).1)).resolve_right (mem_sdiff.mp hx).2
  have rq {x} (hx : x ∈ R) : x ∈ Q := (mem_union.mp (rb (mem_sdiff.mp hx).1)).resolve_right (mem_sdiff.mp hx).2
  have lr : Disjoint L R := disjoint_left.mpr fun _ u v => disjoint_left.mp dis (lp u) (rq v)
  have lk : Disjoint (L ∪ R) K := by
    apply Finset.disjoint_left.mpr
    intro x h hk
    have xx := (mem_inter.mp (mem_inter.mp hk).1).2
    exact (mem_union.mp h).elim (fun hl => (mem_sdiff.mp hl).2 xx) (fun hr => (mem_sdiff.mp hr).2 xx)
  refine ⟨Z, ?_, ?_⟩
  · intro T hT
    obtain ⟨a,ha,na⟩ := af T hT
    obtain ⟨b,hb,nb⟩ := bf T hT
    by_contra no
    have near (x) (hx : x ∈ T) : x ∈ (L ∪ R) ∪ K := by
      by_contra out
      exact no ⟨x,hx,mem_compl.mpr out⟩
    have qa : a ∈ Q := by
      rcases mem_union.mp (near a ha) with h|h
      · rcases mem_union.mp h with h|h
        · exact ((mem_compl.mp na) (mem_sdiff.mp h).1).elim
        · exact rq h
      · exact ((mem_compl.mp na) (mem_inter.mp (mem_inter.mp h).1).1).elim
    have pb : b ∈ P := by
      rcases mem_union.mp (near b hb) with h|h
      · rcases mem_union.mp h with h|h
        · exact lp h
        · exact ((mem_compl.mp nb) (mem_sdiff.mp h).1).elim
      · exact ((mem_compl.mp nb) (mem_inter.mp (mem_inter.mp h).2).1).elim
    have ne : b ≠ a := fun eq => disjoint_left.mp dis (eq ▸ pb) qa
    exact ac b pb a qa (hT.1.1 hb ha ne)
  · change A.card + B.card = ((L ∪ R) ∪ K).card + ((A ∩ X) ∪ (B ∩ X)).card
    rw [card_union_of_disjoint lk, card_union_of_disjoint lr]
    have ca := card_sdiff_add_card_inter A X
    have cb := card_sdiff_add_card_inter B X
    have ci := card_union_add_card_inter (A ∩ X) (B ∩ X)
    dsimp [L,R,K]
    omega

/-- For every subset X of a separating set, the smaller induced banks give a
lower bound for the maximum free size. This version needs no Ramsey tables. -/
theorem trace_bound {n : ℕ} (G : SimpleGraph (Fin n)) (four : G.CliqueFree 4)
    (smaller : (∀ m < n, ∀ J : SimpleGraph (Fin m), J.CliqueFree 4 → J.cliqueTransversalNumber ≤ m - H m)) (bad : n - H n < G.cliqueTransversalNumber)
    (P Q X : Finset (Fin n)) (dis : Disjoint P Q) (px : Disjoint P X) (qx : Disjoint Q X)
    (ac : ∀ p ∈ P, ∀ q ∈ Q, ¬ G.Adj p q)
    (pl : P.card + X.card < n) (ql : Q.card + X.card < n) :
    H (P.card + X.card) + H (Q.card + X.card) < H n + X.card := by
  classical
  have pc := card_union_of_disjoint px
  have qc := card_union_of_disjoint qx
  obtain ⟨A,la,af,sa⟩ := on_part G four smaller (P∪X) (by omega)
  obtain ⟨B,rb,bf,sb⟩ := on_part G four smaller (Q∪X) (by omega)
  obtain ⟨Z,zf,cz⟩ := glue G P Q X A B dis ac la rb af bf
  have sub : (A∩X) ∪ (B∩X) ⊆ X := union_subset inter_subset_right inter_subset_right
  have sz := card_le_card sub
  have cap := below G bad zf
  rw [pc] at sa
  rw [qc] at sb
  omega
theorem separator_bound {n : ℕ} (G : SimpleGraph (Fin n)) (four : G.CliqueFree 4)
    (hnum : H1) (smaller : (∀ m < n, ∀ J : SimpleGraph (Fin m), J.CliqueFree 4 → J.cliqueTransversalNumber ≤ m - H m)) (bad : n - H n < G.cliqueTransversalNumber)
    (P Q : Finset (Fin n)) (pn : P.Nonempty) (qn : Q.Nonempty) (dis : Disjoint P Q)
    (ac : ∀ p ∈ P, ∀ q ∈ Q, ¬ G.Adj p q) :
    min (H P.card) (H Q.card) + 2 ≤ (P ∪ Q)ᶜ.card := by
  classical
  have total : (P∪Q)ᶜ.card + (P.card + Q.card) = n := by
    simpa [card_union_of_disjoint dis] using card_compl_add_card (P ∪ Q)
  have pp := card_pos.mpr pn
  have qp := card_pos.mpr qn
  have lo := trace_bound G four smaller bad P Q ∅ dis (by simp) (by simp) ac (by simp; omega) (by simp; omega)
  simp only [card_empty, Nat.add_zero] at lo
  have strong := hnum P.card Q.card n pp qp (by omega) lo (by
    intro lt
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (P∪Q)ᶜ.card by omega)
    have out := mem_compl.mp hx
    have px : Disjoint P {x} := disjoint_singleton_right.mpr (fun h => out (mem_union_left _ h))
    have qx : Disjoint Q {x} := disjoint_singleton_right.mpr (fun h => out (mem_union_right _ h))
    have pin := trace_bound G four smaller bad P Q {x} dis px qx ac (by simp; omega) (by simp; omega)
    simpa only [card_singleton] using pin)
  omega

private theorem clique_after {V : Type*} [DecidableEq V] (G : SimpleGraph V) (u v : V)
    (far : ¬ ∃ z, G.Adj u z ∧ G.Adj v z) (T : Finset V)
    (cl : (G ⊔ edge u v).IsClique (T : Set V)) : G.IsClique (T : Set V) ∨ T ⊆ {u,v} := by
  classical
  by_cases uv : u ∈ T ∧ v ∈ T
  · right
    intro w hw
    by_contra outside
    have wu : w ≠ u := fun e => outside (by simp [e])
    have wv : w ≠ v := fun e => outside (by simp [e])
    have old {x : V} (e : (G ⊔ edge u v).Adj x w) : G.Adj x w := by
      rcases e with g|g
      · exact g
      · rcases ((edge_adj u v x w).mp g).1 with h|h
        · exact (wv h.2).elim
        · exact (wu h.2).elim
    exact far ⟨w,old (cl uv.1 hw wu.symm),old (cl uv.2 hw wv.symm)⟩
  · left
    intro a ha b hb ne
    rcases cl ha hb ne with g|g
    · exact g
    · rcases ((edge_adj u v a b).mp g).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact (uv ⟨ha,hb⟩).elim
      · exact (uv ⟨hb,ha⟩).elim

/-- Joining vertices with no path of length one or two creates no large old-clique
extensions and no four-clique. The newly added edge is itself maximal. -/
theorem add_far {V : Type*} [DecidableEq V] (G : SimpleGraph V) (four : G.CliqueFree 4)
    (u v : V) (ne : u ≠ v) (non : ¬G.Adj u v) (far : ¬∃ z, G.Adj u z ∧ G.Adj v z) :
    (G ⊔ edge u v).CliqueFree 4 ∧ ∀ Q, G.IsBigMaximalClique Q →
      (G ⊔ edge u v).IsBigMaximalClique Q := by
  classical
  have pc : ({u,v} : Finset V).card = 2 := by simp [ne]
  constructor
  · intro T ht
    rcases clique_after G u v far T ht.1 with h|h
    · exact four T ⟨h,ht.2⟩
    · have c := card_le_card h; rw [pc,ht.2] at c; omega
  · intro Q hQ
    refine ⟨⟨SimpleGraph.IsClique.mono le_sup_left hQ.1.1,?_⟩,hQ.2⟩
    intro T cl sub
    rcases clique_after G u v far T cl with h|h
    · exact hQ.1.le_of_ge h sub
    · have eq := eq_of_subset_of_card_le (sub.trans h) (pc ▸ hQ.2)
      have incl := hQ.1.1
      rw [eq] at incl
      exact (non (incl (by simp) (by simp) ne)).elim

/-- The order and the triangle set are unchanged, and every original forbidden
clique is still maximal. Thus this choice is compatible with triangle minimization. -/
theorem completion {n : ℕ} (G : SimpleGraph (Fin n)) (four : G.CliqueFree 4) :
    ∃ F : SimpleGraph (Fin n), G ≤ F ∧ F.CliqueFree 4 ∧
      (∀ T, G.IsBigMaximalClique T → F.IsBigMaximalClique T) ∧
      (∀ T, F.IsNClique 3 T → G.IsNClique 3 T) ∧ (∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z) := by
  classical
  let _ := Fintype.ofFinite (SimpleGraph (Fin n))
  let good := fun F : SimpleGraph (Fin n) => G ≤ F ∧ F.CliqueFree 4 ∧
    (∀ T, G.IsBigMaximalClique T → F.IsBigMaximalClique T) ∧
    (∀ T, F.IsNClique 3 T → G.IsNClique 3 T)
  let pool := univ.filter good
  have gmem : G ∈ pool := mem_filter.mpr ⟨mem_univ _,le_rfl,four,(fun _ h => h),(fun _ h => h)⟩
  obtain ⟨F,hF,best⟩ := Finset.exists_maximal (s := pool) ⟨G,gmem⟩
  obtain ⟨gf,tf,keep,tris⟩ := (mem_filter.mp hF).2
  refine ⟨F,gf,tf,keep,tris,?_⟩
  intro x y ne non
  by_contra far
  have a := add_far F tf x y ne non far
  have same (T) (ct : (F ⊔ edge x y).IsNClique 3 T) : G.IsNClique 3 T := by
    rcases clique_after F x y far T ct.1 with old|small
    · exact tris T ⟨old,ct.2⟩
    · have c := card_le_card small
      rw [ct.2] at c
      simp [ne] at c
  have hm : F ⊔ edge x y ∈ pool := mem_filter.mpr
    ⟨mem_univ _,gf.trans le_sup_left,a.1,(fun T h => a.2 T (keep T h)),same⟩
  have back : F ⊔ edge x y ≤ F := best hm le_sup_left
  exact non (back (Or.inr ((edge_adj x y x y).mpr ⟨Or.inl ⟨rfl,rfl⟩,ne⟩)))

/-- Retaining all original maximal cliques cannot lower the transversal number. -/
theorem tau_mono {V : Type*} [Fintype V] [DecidableEq V] (G F : SimpleGraph V)
    (keep : ∀ T, G.IsBigMaximalClique T → F.IsBigMaximalClique T) :
    G.cliqueTransversalNumber ≤ F.cliqueTransversalNumber := by
  classical
  have allF : F.IsCliqueTransversal univ := by
    intro T hT
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by have := hT.2; omega)
    exact ⟨x,hx,mem_univ _⟩
  let K : Set ℕ := {k | ∃ X : Finset V, F.IsCliqueTransversal X ∧ X.card = k}
  have mem : sInf K ∈ K := Nat.sInf_mem ⟨_,univ,allF,rfl⟩
  obtain ⟨X,hit,sz⟩ := mem
  exact Nat.sInf_le ⟨X,(fun T h => hit T (keep T h)),sz⟩

private theorem neighborhood_free {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    G.IsCliqueTransversal (G.neighborFinset v)ᶜ := by
  classical
  intro T hT
  by_contra h
  have nt {w} (hw : w ∈ T) : w ∈ G.neighborFinset v := by
    by_contra out
    exact h ⟨w,hw,mem_compl.mpr out⟩
  have ext : G.IsClique (↑(insert v T) : Set (Fin n)) := by
    rw [coe_insert, isClique_insert]
    exact ⟨hT.1.1,fun w hw _ => (G.mem_neighborFinset v w).mp (nt hw)⟩
  have vt := hT.1.le_of_ge ext (subset_insert v T) (mem_insert_self v T)
  exact G.irrefl ((G.mem_neighborFinset v v).mp (nt vt))

theorem degree_cap {n : ℕ} (G : SimpleGraph (Fin n))
    (bad : n - H n < G.cliqueTransversalNumber) (x : Fin n) :
    (G.neighborFinset x).card < H n := by
  classical
  have tau : G.cliqueTransversalNumber ≤ (G.neighborFinset x)ᶜ.card :=
    Nat.sInf_le ⟨_,neighborhood_free G x,rfl⟩
  have ct : (G.neighborFinset x)ᶜ.card + (G.neighborFinset x).card = n := by
    simpa only [Fintype.card_fin] using card_compl_add_card (G.neighborFinset x)
  omega

private theorem bridge {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    (two : (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)) (P Q : Finset V) (dis : Disjoint P Q)
    (ac : ∀ p ∈ P, ∀ q ∈ Q, ¬ G.Adj p q) {p q} (hp : p∈P) (hq : q∈Q) :
    ∃ z ∈ (P∪Q)ᶜ, G.Adj z p ∧ G.Adj z q := by
  have ne : p ≠ q := fun e => disjoint_left.mp dis (e ▸ hp) hq
  obtain ⟨z,pz,qz⟩ := two p q ne (ac p hp q hq)
  refine ⟨z,mem_compl.mpr ?_,pz.symm,qz.symm⟩
  intro h
  exact (mem_union.mp h).elim (fun zp => ac z zp q hq qz.symm) (fun zq => ac p hp z zq pz)

/-- The separating set dominates both nonempty banks; every cross pair is
covered by the product of the two sets of neighbors of some separator vertex. -/
theorem cut_counts {n : ℕ} (G : SimpleGraph (Fin n)) (two : (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z))
    (P Q : Finset (Fin n)) (pn : P.Nonempty) (qn : Q.Nonempty) (dis : Disjoint P Q)
    (ac : ∀ p ∈ P, ∀ q ∈ Q, ¬ G.Adj p q) (d : ℕ)
    (deg : ∀ x, (G.neighborFinset x).card ≤ d) :
    n ≤ (P∪Q)ᶜ.card * (d+1) ∧ 4 * (P.card * Q.card) ≤ (P∪Q)ᶜ.card * d^2 := by
  classical
  let S := (P∪Q)ᶜ
  let N := fun z : Fin n => G.neighborFinset z
  have dom : P∪Q ⊆ S.biUnion N := by
    intro x hx
    rcases mem_union.mp hx with xp|xq
    · obtain ⟨q,hq⟩ := qn
      obtain ⟨z,hz,zx,_⟩ := bridge G two P Q dis ac xp hq
      exact mem_biUnion.mpr ⟨z,hz,(G.mem_neighborFinset z x).mpr zx⟩
    · obtain ⟨p,hp⟩ := pn
      obtain ⟨z,hz,_,zx⟩ := bridge G two P Q dis ac hp xq
      exact mem_biUnion.mpr ⟨z,hz,(G.mem_neighborFinset z x).mpr zx⟩
  have dsum : (P∪Q).card ≤ S.card*d := calc
    _ ≤ (S.biUnion N).card := card_le_card dom
    _ ≤ ∑ z ∈ S, (N z).card := card_biUnion_le
    _ ≤ ∑ _z ∈ S, d := sum_le_sum (fun i _ => deg i)
    _ = _ := by simp
  have total : S.card + (P∪Q).card = n := by
    simpa only [Fintype.card_fin] using card_compl_add_card (P∪Q)
  refine ⟨by change n ≤ S.card*(d+1); rw [Nat.mul_add, Nat.mul_one]; omega,?_⟩
  let A := fun z => P ∩ N z
  let B := fun z => Q ∩ N z
  have pairs : P ×ˢ Q ⊆ S.biUnion (fun z => A z ×ˢ B z) := by
    intro t ht
    obtain ⟨p,q⟩ := t
    obtain ⟨hp,hq⟩ := mem_product.mp ht
    obtain ⟨z,hz,pz,qz⟩ := bridge G two P Q dis ac hp hq
    exact mem_biUnion.mpr ⟨z,hz,mem_product.mpr ⟨mem_inter.mpr ⟨hp,(G.mem_neighborFinset _ _).mpr pz⟩,
      mem_inter.mpr ⟨hq,(G.mem_neighborFinset _ _).mpr qz⟩⟩⟩
  have raw : P.card*Q.card ≤ ∑ z ∈ S, (A z).card * (B z).card := calc
    _ = (P ×ˢ Q).card := (card_product P Q).symm
    _ ≤ _ := card_le_card pairs
    _ ≤ _ := card_biUnion_le
    _ = _ := by simp
  have row (z : Fin n) : 4 * ((A z).card * (B z).card) ≤ d^2 := by
    have ab : Disjoint (A z) (B z) := dis.mono inter_subset_left inter_subset_left
    have sub : (A z) ∪ (B z) ⊆ N z := union_subset inter_subset_right inter_subset_right
    have sum := (card_le_card sub).trans (deg z)
    rw [card_union_of_disjoint ab] at sum
    have square := Nat.pow_le_pow_left sum 2
    zify at square ⊢
    nlinarith only [square,sq_nonneg (((A z).card : ℤ) - (B z).card)]
  calc
    _ ≤ 4 * ∑ z ∈ S, (A z).card * (B z).card := Nat.mul_le_mul_left 4 raw
    _ = ∑ z ∈ S, 4*((A z).card*(B z).card) := mul_sum _ _ _
    _ ≤ ∑ _z ∈ S, d^2 := sum_le_sum (fun z _ => row z)
    _ = _ := by simp [S]
/-- Minimize the triangle count first, then fill distant pairs without changing
that count. Both properties hold on the *same* counterexample. -/
theorem minimize {n : ℕ} (G : SimpleGraph (Fin n)) (four : G.CliqueFree 4)
    (bad : n-H n < G.cliqueTransversalNumber) :
    ∃ F : SimpleGraph (Fin n), F.CliqueFree 4 ∧ n-H n < F.cliqueTransversalNumber ∧
      (∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z) ∧ ∀ J : SimpleGraph (Fin n), J.CliqueFree 4 →
        (J.cliqueFinset 3).card < (F.cliqueFinset 3).card → J.cliqueTransversalNumber ≤ n-H n := by
  classical
  let _ := Fintype.ofFinite (SimpleGraph (Fin n))
  let pool := univ.filter (fun J : SimpleGraph (Fin n) => J.CliqueFree 4 ∧ n-H n < J.cliqueTransversalNumber)
  have mem : G ∈ pool := mem_filter.mpr ⟨mem_univ _,four,bad⟩
  obtain ⟨K,hK,best⟩ := exists_min_image pool (fun J => (J.cliqueFinset 3).card) ⟨G,mem⟩
  obtain ⟨kf,kb⟩ := (mem_filter.mp hK).2
  obtain ⟨F,_,ff,keep,ts,two⟩ := completion K kf
  refine ⟨F,ff,lt_of_lt_of_le kb (tau_mono K F keep),two,?_⟩
  intro J jf fewer
  by_contra! jb
  have lo := best J (mem_filter.mpr ⟨mem_univ _,jf,jb⟩)
  have sub : F.cliqueFinset 3 ⊆ K.cliqueFinset 3 := fun T ht =>
    mem_cliqueFinset_iff.mpr (ts T (mem_cliqueFinset_iff.mp ht))
  exact (not_lt_of_ge (le_trans (card_le_card sub) lo)) fewer

private theorem retained {n : ℕ} (F : SimpleGraph (Fin n)) {u v : Fin n}
    {T : Finset (Fin n)} (big : F.IsBigMaximalClique T) (miss : u ∉ T ∨ v ∉ T) :
    (F \ edge u v).IsBigMaximalClique T := by
  classical
  have sub : F \ edge u v ≤ F := fun _ _ h => h.1
  refine ⟨⟨?_,fun U cl incl => big.1.le_of_ge (SimpleGraph.IsClique.mono sub cl) incl⟩,big.2⟩
  intro a ha b hb ne
  refine ⟨big.1.1 ha hb ne,?_⟩
  intro e
  rcases ((edge_adj u v a b).mp e).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact miss.elim (fun h => h ha) (fun h => h hb)
  · exact miss.elim (fun h => h hb) (fun h => h ha)

private theorem free_cap {n : ℕ} (F : SimpleGraph (Fin n)) (bad : n-H n < F.cliqueTransversalNumber)
    {W : Finset (Fin n)} (free : F.IsCliqueTransversal Wᶜ) : W.card < H n := by
  have h : F.cliqueTransversalNumber ≤ Wᶜ.card := Nat.sInf_le ⟨_,free,rfl⟩
  have c : Wᶜ.card + W.card = n := by simp
  omega

private theorem triangle_drop {n : ℕ} (D F : SimpleGraph (Fin n)) (sub : D ≤ F) {u v z : Fin n}
    (ns : ¬ D.Adj u v) (uv : F.Adj u v) (uz : F.Adj u z) (vz : F.Adj v z) :
    (D.cliqueFinset 3).card < (F.cliqueFinset 3).card := by
  classical
  have tri : F.IsNClique 3 {u,v,z} := is3Clique_triple_iff.mpr ⟨uv,uz,vz⟩
  have ss : D.cliqueFinset 3 ⊂ F.cliqueFinset 3 := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨(fun T ht => mem_cliqueFinset_iff.mpr (SimpleGraph.IsNClique.mono sub (mem_cliqueFinset_iff.mp ht))),?_⟩
    intro eq
    have ht := mem_cliqueFinset_iff.mpr tri
    rw [←eq] at ht
    exact ns (is3Clique_triple_iff.mp (mem_cliqueFinset_iff.mp ht)).1
  exact card_lt_card ss

private theorem lift_erase {n : ℕ} (F : SimpleGraph (Fin n)) {u v : Fin n}
    {W : Finset (Fin n)} (dfree : (F \ edge u v).IsCliqueTransversal Wᶜ)
    (x : Fin n) (xb : x = u ∨ x = v) : F.IsCliqueTransversal (W.erase x)ᶜ := by
  intro T big
  by_cases xt : x ∈ T
  · exact ⟨x,xt,mem_compl.mpr (notMem_erase _ _)⟩
  · have miss : u ∉ T ∨ v ∉ T := xb.elim (fun e => Or.inl (e ▸ xt)) (fun e => Or.inr (e ▸ xt))
    obtain ⟨w,hw,out⟩ := dfree T (retained F big miss)
    exact ⟨w,hw,mem_compl.mpr (fun he => (mem_compl.mp out) (mem_of_mem_erase he))⟩

private theorem touches {n : ℕ} (F : SimpleGraph (Fin n)) (bad : n-H n < F.cliqueTransversalNumber)
    {u v z : Fin n} (uv : F.Adj u v) (uz : F.Adj u z) (vz : F.Adj v z) {W : Finset (Fin n)}
    (dfree : (F \ edge u v).IsCliqueTransversal Wᶜ) (sz : H n ≤ W.card) :
    ∃ w ∈ W, F.Adj u w ∧ F.Adj v w := by
  classical
  have tri : F.IsNClique 3 {u,v,z} := is3Clique_triple_iff.mpr ⟨uv,uz,vz⟩
  by_contra no
  have whole : F.IsCliqueTransversal Wᶜ := by
    intro T big
    by_contra absent
    have tw : T ⊆ W := fun x hx => by by_contra nx; exact absent ⟨x,hx,mem_compl.mpr nx⟩
    have ends : u ∈ T ∧ v ∈ T := by
      by_contra notBoth
      have miss : u ∉ T ∨ v ∉ T := not_and_or.mp notBoth
      obtain ⟨w,hw,out⟩ := dfree T (retained F big miss)
      exact (mem_compl.mp out) (tw hw)
    have all : T ⊆ {u,v} := by
      intro w hw
      by_contra out
      have uw : u ≠ w := fun e => out (by simp [← e])
      have vw : v ≠ w := fun e => out (by simp [← e])
      exact no ⟨w,tw hw,big.1.1 ends.1 hw uw,big.1.1 ends.2 hw vw⟩
    have bigsub : T ⊆ {u,v,z} := by
      intro w hw
      have h := all hw
      simp only [mem_insert,mem_singleton] at h ⊢
      exact h.elim Or.inl (fun a => Or.inr (Or.inl a))
    have zt : z ∈ T := big.1.le_of_ge tri.1 bigsub (by simp)
    exact no ⟨z,tw zt,uz,vz⟩
  exact (free_cap F bad whole).not_ge sz

private theorem erase_count {V : Type*} [DecidableEq V] {k : ℕ} (W : Finset V) (x : V)
    (lo : k ≤ W.card) (hi : (W.erase x).card < k) : x ∈ W ∧ W.card = k := by
  by_cases hx : x ∈ W
  · have pos : 0 < W.card := card_pos.mpr ⟨x,hx⟩
    rw [card_erase_of_mem hx] at hi
    exact ⟨hx, by omega⟩
  · rw [erase_eq_of_notMem hx] at hi
    omega

/-- At each supported edge uv of the triangle-minimal representative there is a
threshold-size W free after deletion, and it contains u, v, and a common neighbor.
Erasing either endpoint gives an original free set of maximum possible size H(n)-1. -/
theorem at_edge {n : ℕ} (F : SimpleGraph (Fin n)) (four : F.CliqueFree 4)
    (bad : n-H n < F.cliqueTransversalNumber)
    (fewer : ∀ J : SimpleGraph (Fin n), J.CliqueFree 4 →
      (J.cliqueFinset 3).card < (F.cliqueFinset 3).card → J.cliqueTransversalNumber ≤ n-H n)
    {u v : Fin n} (uv : F.Adj u v) (supported : ∃ z, F.Adj u z ∧ F.Adj v z) :
    ∃ W : Finset (Fin n), W.card = H n ∧ u ∈ W ∧ v ∈ W ∧
      (∃ w ∈ W, F.Adj u w ∧ F.Adj v w) ∧ (F \ edge u v).IsCliqueTransversal Wᶜ ∧
      F.IsCliqueTransversal (W.erase u)ᶜ ∧ F.IsCliqueTransversal (W.erase v)ᶜ := by
  classical
  let D := F \ edge u v
  have sub : D ≤ F := fun _ _ h => h.1
  have df : D.CliqueFree 4 := fun T ht => four T (SimpleGraph.IsNClique.mono sub ht)
  obtain ⟨z,uz,vz⟩ := supported
  have ns : ¬D.Adj u v := fun e => e.2 ((edge_adj u v u v).mpr ⟨Or.inl ⟨rfl,rfl⟩,uv.ne⟩)
  have db : D.cliqueTransversalNumber ≤ n-H n := fewer D df (triangle_drop D F sub ns uv uz vz)
  obtain ⟨W,dfree,sz⟩ := free_at_threshold D db
  have ef := lift_erase F (u:=u) (v:=v) (W:=W) dfree u (Or.inl rfl)
  have eg := lift_erase F (u:=u) (v:=v) (W:=W) dfree v (Or.inr rfl)
  have a := erase_count W u sz (free_cap F (W:=W.erase u) bad ef)
  have b := erase_count W v sz (free_cap F (W:=W.erase v) bad eg)
  exact ⟨W,a.2,a.1,b.1,touches F (W:=W) (u:=u) (v:=v) (z:=z) bad uv uz vz dfree sz,dfree,ef,eg⟩

private theorem transversal_of_edge_coloring {n : ℕ} (G : SimpleGraph (Fin n))
    (c : Fin n → Fin n → Bool) (hs : ∀ x y, c x y = c y x)
    (hc : ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z →
      ∀ b, ¬ (c x y = b ∧ c x z = b ∧ c y z = b)) :
    cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  let F : SimpleGraph (Fin n) := {
    Adj := fun x y => G.Adj x y ∧ (c x y = true ∨ ¬ ∃ w, G.Adj x w ∧ G.Adj y w)
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.elim (fun h => Or.inl ((hs _ _).trans h))
      (fun h => Or.inr (fun ⟨w,hw,hw'⟩ => h ⟨w,hw',hw⟩))⟩⟩
    loopless := ⟨fun _ h => G.irrefl h.1⟩ }
  have hF : F.CliqueFree 3 := by
    intro t h
    obtain ⟨x,y,z,hxy,hxz,hyz,-⟩ := is3Clique_iff.mp h
    exact hc x y z hxy.1 hxz.1 hyz.1 true
      ⟨hxy.2.resolve_right (fun h => h ⟨z,hxz.1,hyz.1⟩),
        hxz.2.resolve_right (fun h => h ⟨y,hxy.1,hyz.1.symm⟩),
        hyz.2.resolve_right (fun h => h ⟨x,hxy.1.symm,hxz.1.symm⟩)⟩
  obtain ⟨I,hI⟩ := H_attained F hF
  have hhit : G.IsCliqueTransversal Iᶜ := by
    intro t ht
    by_contra! h
    have hIn {x : Fin n} (hx : x ∈ t) : x ∈ I := by simpa using h x hx
    have hNo {x y : Fin n} (hx : x ∈ t) (hy : y ∈ t) (hxy : G.Adj x y) :
        c x y = false := by
      cases hb : c x y
      · rfl
      · exact (hI.isIndepSet (hIn hx) (hIn hy) hxy.ne ⟨hxy,Or.inl hb⟩).elim
    have hNotThree : t.card < 3 := by
      by_contra! hLarge
      obtain ⟨u,hu,huC⟩ := exists_subset_card_eq hLarge
      have hClique : G.IsNClique 3 u :=
        ⟨fun _ hx _ hy hxy => ht.1.1 (hu hx) (hu hy) hxy,huC⟩
      obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := is3Clique_iff.mp hClique
      have hx : x ∈ t := hu (by simp)
      have hy : y ∈ t := hu (by simp)
      have hz : z ∈ t := hu (by simp)
      exact hc x y z hxy hxz hyz false ⟨hNo hx hy hxy,hNo hx hz hxz,hNo hy hz hyz⟩
    have hTwo : t.card = 2 := by have := ht.2; omega
    obtain ⟨x,y,hxy,htxy⟩ := card_eq_two.mp hTwo
    have hx : x ∈ t := by simp [htxy]
    have hy : y ∈ t := by simp [htxy]
    have hAdj := ht.1.1 hx hy hxy
    have hN : ¬ ∃ w, G.Adj x w ∧ G.Adj y w := by
      rintro ⟨w,hwx,hwy⟩
      have hSub : G.IsClique (↑(insert w t) : Set (Fin n)) := by
        rw [coe_insert]
        apply ht.1.1.insert
        intro u hu _
        have : u = x ∨ u = y := by simpa [htxy] using hu
        exact this.elim (fun h => h ▸ hwx.symm) (fun h => h ▸ hwy.symm)
      have hwMem : w ∈ t := ht.1.2 hSub (subset_insert _ _) (mem_insert_self _ _)
      have : w = x ∨ w = y := by simpa [htxy] using hwMem
      exact this.elim hwx.ne.symm hwy.ne.symm
    exact hI.isIndepSet (hIn hx) (hIn hy) hxy ⟨hAdj,Or.inr hN⟩
  apply csInf_le'
  exact ⟨Iᶜ,hhit,by rw [card_compl,Fintype.card_fin,hI.card_eq]⟩


private theorem strict_of_bad {n : ℕ} (G : SimpleGraph (Fin n)) (four : G.CliqueFree 4)
    (smaller : (∀ m < n, ∀ J : SimpleGraph (Fin m), J.CliqueFree 4 → J.cliqueTransversalNumber ≤ m - H m)) (bad : n-H n < G.cliqueTransversalNumber) : (∀ A B : Finset (Fin n), B.Nonempty → 2 * B.card ≤ n → A ⊆ B →
      (∀ t, G.IsBigMaximalClique t → (∃ x ∈ t, x ∈ A) → ∃ y ∈ t, y ∈ B \ A) →
      A.card + Erdos151.H (n - B.card) < Erdos151.H n) := by
  classical
  intro A B hb _ hAB hg
  by_contra! gain
  have hbn : B.card ≤ n := by simpa using card_le_univ B
  have ha := card_le_card hAB
  have hp := card_pos.mpr hb
  let U := Bᶜ
  let f := Fintype.equivFinOfCardEq (show Fintype.card (↥U) = n-B.card by simp [U])
  let e := f.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
  have cover (x : Fin n) (hx : x ∉ B) : ∃ i, e i=x := by
    let z : ↥U := ⟨x, mem_compl.mpr hx⟩
    exact ⟨f z, by simp [e,z]⟩
  have sm := smaller (n-B.card) (by omega) (G.comap e)
    (CliqueFree.comap (SimpleGraph.Embedding.comap e G).isContained four)
  have d := OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R3.delete_block G A B hAB hg e cover
  have h := H_le_order (n-B.card)
  omega

private theorem core_of_bad {n : ℕ} (G : SimpleGraph (Fin n))
    (bad : n-H n < G.cliqueTransversalNumber) : (∃ S : Finset (Fin n), S.Nonempty ∧ ∀ v ∈ S,
      let L := G.induce (↑(S.filter (G.Adj v)) : Set (Fin n))
      ∃ C : L.ConnectedComponent, ¬ ∃ (side : ↥(S.filter (G.Adj v)) → Bool)
        (a b : ↥(S.filter (G.Adj v))), ∀ x y, L.Adj x y →
          L.connectedComponentMk x = C → side x = side y →
            (x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
  classical
  by_contra no
  obtain ⟨c,hs,hc⟩ := OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R3.edge_coloring_of_links G OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R3.component_coloring (by
    intro S hS
    by_contra fail
    apply no
    refine ⟨S,hS,?_⟩
    intro v hv
    apply not_forall.mp
    exact fun hall => fail ⟨v,hv,hall⟩)
  exact (not_le_of_gt bad) (transversal_of_edge_coloring G c hs hc)


/-- Normalization at the first bad order gives the original numerical bound from the
three independent hypotheses. This is conditional, not a solution of the conjecture. -/
theorem at_all_orders (hn : H1) (ho : H2) (hg : H3) :
    ∀ n, ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 → G.cliqueTransversalNumber ≤ n-H n := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n smaller =>
    intro G four
    by_contra! bad
    obtain ⟨F,ff,bf,two,fewer⟩ := minimize G four bad
    have low := degree_cap F bf
    have d (x : Fin n) : (F.neighborFinset x).card ≤ H n-1 := by have := low x; omega
    have cuts (P Q : Finset (Fin n)) (p : P.Nonempty) (q : Q.Nonempty) (di : Disjoint P Q)
        (ac : ∀ x ∈ P, ∀ y ∈ Q, ¬ F.Adj x y) :
        let s := (P∪Q)ᶜ.card
        min (H P.card) (H Q.card)+2 ≤ s ∧ n ≤ s*H n ∧
        4*(P.card*Q.card) ≤ s*(H n-1)^2 ∧ (7 ≤ H n → 4 ≤ s) := by
      dsimp only
      have a := separator_bound F ff hn smaller bf P Q p q di ac
      obtain ⟨b,c⟩ := cut_counts F two P Q p q di ac (H n-1) d
      have positive := low p.choose
      have e : H n-1+1=H n := by omega
      rw [e] at b
      refine ⟨a,b,c,?_⟩
      intro h7
      by_contra! small
      have z := Nat.mul_le_mul_right (H n) (show (P∪Q)ᶜ.card ≤ 3 by omega)
      have horder := ho n h7
      omega
    obtain ⟨W,free,sz⟩ := hg n F ff low (strict_of_bad F ff smaller bf) (core_of_bad F bf)
      two cuts (fun _ _ uv s => at_edge F ff bf fewer uv s)
    have cap : F.cliqueTransversalNumber ≤ Wᶜ.card := Nat.sInf_le ⟨_,free,rfl⟩
    have ct : Wᶜ.card+W.card=n := by simp
    omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R3.H2 := by
  intro hn ho hg n G four _ _ _
  exact at_all_orders hn ho hg n G four

end Proof
end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R3_H2_R2
