import OMAReductions.R_Arxiv_2605_02731_dean_conjecture_variants_five_R1
import Mathlib
/-! H3 -/
open scoped Finset Classical



section Aliases
open SimpleGraph
abbrev Γ := SimpleGraph
abbrev Φ := Finset
abbrev Τ := Fintype
abbrev Δ := DecidableEq
abbrev Θ {A B : Sort*} := @DecidableRel A B
abbrev Ξ := Option
abbrev Ψ := Nonempty
abbrev ς := Set
abbrev α := @Or.inl
abbrev β := @Or.inr
abbrev ψ := @Subtype.ext
abbrev ω := @congrArg
abbrev ř := @Option.some.inj
abbrev Ŭ := @Function.Injective
abbrev Ġ := @Ne.symm
abbrev Ĝ := @absurd
abbrev Ö := @Option.some
abbrev ę := @Option.none
abbrev Â {A B : Type*} [Insert A B] (a : A) (b : B) := insert a b
abbrev ý {A : Type*} [PartialOrder A] [OrderBot A] (a b : A) := Disjoint a b
abbrev SimpleGraph.a {V : Type*} (G : Γ V) := G.Adj
abbrev SimpleGraph.N {V : Type*} (G : Γ V) (v : V) [Τ (G.neighborSet v)] := G.neighborFinset v
lemma SimpleGraph.m {V : Type*} (G : Γ V) (v w : V) [Τ (G.neighborSet v)] : w ∈ G.N v ↔ G.a v w := G.mem_neighborFinset v w
abbrev SimpleGraph.E {V : Type*} (G : Γ V) [Τ G.edgeSet] := G.edgeFinset
abbrev SimpleGraph.I {V : Type*} (G : Γ V) (s : ς V) := G.induce s
abbrev SimpleGraph.W {V : Type*} (G : Γ V) := G.Walk
abbrev SimpleGraph.cL {V : Type*} (G : Γ V) := G.cycleLengths
abbrev SimpleGraph.C {V : Type*} (G : Γ V) := G.Connected
abbrev SimpleGraph.Walk.c {V : Type*} {G : Γ V} {u v w : V} (p : G.W u v) (h : G.a v w) := p.concat h
abbrev SimpleGraph.Walk.p {V : Type*} {G : Γ V} {u v w : V} (p : G.W u v) (q : G.W v w) := p.append q
abbrev ä := Fin
abbrev ĥ := @Sum.inl
abbrev ō := @Sum.inr
abbrev 𝔌 := @SimpleGraph.Walk.support_bypass_subset_support
abbrev SimpleGraph.d {V : Type*} (G : Γ V) (v : V) [Τ (G.neighborSet v)] := G.degree v
abbrev SimpleGraph.Walk.S {V : Type*} {G : Γ V} {u v : V} (p : G.W u v) := p.support
abbrev SimpleGraph.Walk.L {V : Type*} {G : Γ V} {u v : V} (p : G.W u v) := p.length
abbrev SimpleGraph.Walk.P {V : Type*} {G : Γ V} {u v : V} (p : G.W u v) := p.IsPath
abbrev SimpleGraph.Walk.R {V : Type*} {G : Γ V} {u v : V} (p : G.W u v) := p.reverse
abbrev SimpleGraph.Walk.IsPath.c {V : Type*} {G : Γ V} {u v w : V} {p : G.W u v} (h : p.P) := @Walk.IsPath.concat V G u v w p h
abbrev SimpleGraph.Walk.IsPath.R {V : Type*} {G : Γ V} {u v : V} {p : G.W u v} (h : p.P) := h.reverse
abbrev Finset.O {A : Type*} (s : Φ A) := s.Nonempty
abbrev Finset.D {A : Type*} [Δ A] (s : Φ A) (a : A) := s.erase a
abbrev Finset.F {A : Type*} (s : Φ A) (p : A → Prop) [DecidablePred p] := s.filter p
abbrev Υ {A : Type*} [Τ A] : Φ A := Finset.univ
abbrev Or.l {a b : Prop} := @Or.resolve_left a b
abbrev Or.r {a b : Prop} := @Or.resolve_right a b
section F0
open Finset
variable {A B : Type*} {s t : Φ A} {a b : A} {p : A → Prop} [DecidablePred p]
abbrev φ := @mem_filter A p _ s a
abbrev δ := @disjoint_left A s t
abbrev σ := @mem_singleton A a b
abbrev μ := @card_le_card A s t
abbrev ξ := @card_pos A s
abbrev ě := @exists_mem_ne A s
abbrev ĭ := @one_lt_card A s
abbrev Ϫ := @card_singleton A
abbrev œ := @filter_subset A
abbrev ĺ := @eq_of_subset_of_card_le A s t
abbrev ŀ := @exists_mem_notMem_of_card_lt_card A s t
abbrev Ŀ := @mem_singleton_self A
abbrev Ϗ := @mem_coe A a s
abbrev Ś := @notMem_empty A
abbrev ĳ := @singleton_subset_iff A s a
abbrev Ὤ := @eq_singleton_iff_unique_mem A s a
abbrev Š := @disjoint_right A s t
abbrev ϒ := @card_filter_le A
abbrev Ŵ := @not_nonempty_iff_eq_empty A s
abbrev ϫ := @card_empty A
abbrev Ĵ {a b c : ℕ} := @mem_Icc ℕ _ _ a b c
abbrev Ἑ {t : Φ B} (f : A → B) := @card_le_card_of_injOn A B s t f
end F0
section F1
open Finset
variable {A : Type*} [Δ A] {s t : Φ A} {a b : A}
abbrev ο := @mem_of_mem_erase A _ s a b
abbrev ν := @ne_of_mem_erase A _ s a b
abbrev ε := @mem_erase A _ a b s
abbrev κ := @mem_insert A _ s a b
abbrev η := @mem_insert_of_mem A _ s a b
abbrev θ := @mem_insert_self A _
abbrev τ := @card_insert_of_notMem A s a _
abbrev ζ := @mem_sdiff A _ s t a
abbrev Ĉ := @card_erase_of_mem A s a _
abbrev ò := @notMem_erase A _
abbrev ú := @erase_subset A _
abbrev υ := @mem_union A _ s t a
abbrev ŷ := @card_union_of_disjoint A s t _
abbrev Ń := @insert_subset_iff A _ s t a
abbrev Ÿ := @card_insert_le A _
abbrev Ĺ := @mem_union_left A _ s a
abbrev Ŏ := @mem_union_right A _ t a
abbrev Ĳ := @mem_inter A _ a s t
abbrev ϓ := @card_le_two A _ a b
abbrev Ἰ := @union_comm A _
abbrev Ἐ := @card_union_le A _
abbrev Ἲ := @subset_union_left A _ s t
abbrev Ἱ := @subset_union_right A _ s t
abbrev Ę := @insert_subset A _ s t a
abbrev ἕ := @sdiff_subset A _ s t
abbrev ἗ := @empty_union A _ s
abbrev ϩ := @card_pair A a b _
abbrev ŭ := @inter_subset_right A _ s t
abbrev Ἴ := @inter_subset_left A _ s t
abbrev Ἳ := @subset_insert A _
end F1
section F2
open Finset
variable {A B : Type*} [Δ B] {s : Φ A} {a : A} {f : A → B} {b : B}
abbrev ϑ := @mem_image A B _ f s b
abbrev ἖ := @mem_image_of_mem A B _
end F2
section F3
open Finset
variable {A : Type*} [Τ A] {s : Φ A} {a : A}
abbrev χ [Δ A] := @mem_compl A s _ _ a
abbrev ᾘ [Δ A] := @card_compl A _ _
lemma Ħ (a : A) : a ∈ (Υ : Φ A) := mem_univ a
lemma ś : #(Υ : Φ A) = Fintype.card A := card_univ
abbrev ϐ := @card_le_univ A _
end F3
section W
variable {V W : Type} {G : Γ V} {H : Γ W} {u v w x : V}
lemma γ (G : Γ V) (v w : V) [Τ (G.neighborSet v)] : w ∈ G.N v ↔ G.a v w := mem_neighborFinset G v w
lemma Λ (G : Γ V) (v : V) [Τ (G.neighborSet v)] : #(G.N v) = G.d v := card_neighborFinset_eq_degree G v
lemma Ż (h : G.a u v) (p : G.W v w) : (Walk.cons h p).P ↔ p.P ∧ u ∉ p.S := Walk.cons_isPath_iff h p
lemma ύ (f : G →g H) (p : G.W u v) : (p.map f).S = p.S.map f := Walk.support_map f p
lemma ἓ (f : G →g H) (p : G.W u v) : (p.map f).L = p.L := Walk.length_map f p
lemma ŉ (h : G.a u v) (p : G.W v w) : (Walk.cons h p).S = u :: p.S := Walk.support_cons h p
lemma ἵ (p : G.W u v) (h : G.a v w) : (p.c h).S = p.S ++ [w] := Walk.support_concat p h
lemma Ū (h : G.a u v) (p : G.W v w) : (Walk.cons h p).L = p.L + 1 := Walk.length_cons h p
lemma ἔ (p : G.W u v) (h : G.a v w) : (p.c h).L = p.L + 1 := Walk.length_concat p h
lemma ἶ (p : G.W u v) (q : G.W v w) : (p.p q).L = p.L + q.L := Walk.length_append p q
lemma ἷ (p : G.W u v) : u :: p.S.tail = p.S := Walk.cons_tail_support p
lemma Ϩ (p : G.W u v) (q : G.W v w) : x ∈ (p.p q).S ↔ x ∈ p.S ∨ x ∈ q.S := Walk.mem_support_append_iff p q
abbrev ώ := @Walk.nil V G u
lemma ϧ {p : G.W u v} : p.P ↔ p.S.Nodup := Walk.isPath_def p
lemma ᾔ (p : G.W u v) (q : G.W v w) : (p.p q).S = p.S ++ q.S.tail := Walk.support_append p q
lemma ᾕ (p : G.W u v) : p.R.L = p.L := Walk.length_reverse p
end W
section L
open List
variable {A B : Type*} {a b : A} {l s t : List A}
abbrev Ι := @mem_cons A b l a
abbrev ᾗ := @mem_append A a s t
abbrev ᾖ {f : A → B} {b : B} := @mem_map A B b f l
abbrev 𝓓 := @mem_singleton A a b
abbrev 𝔊 := @not_mem_nil A a
abbrev 𝓒 := @mem_of_mem_tail A a l
end L
section S
open Set
variable {A : Type*} {a b : A} {s t u : ς A}
abbrev 𝓑 := @mem_insert_iff A a b s
abbrev 𝔉 := @disjoint_left A s t
end S
abbrev Ĥ := @SimpleGraph.Walk.cons
abbrev ĸ := @Subtype.val
abbrev ū := @Subtype.val_injective
abbrev Ὢ := @Nat.zero_le
abbrev Eq.s {A : Sort*} {a b : A} (h : a = b) := h.symm
abbrev Ne.s {A : Sort*} {a b : A} (h : a ≠ b) := h.symm
abbrev Iff.s {a b : Prop} (h : a ↔ b) := h.symm
abbrev SimpleGraph.Adj.s {V : Type*} {G : Γ V} {u v : V} (h : G.a u v) := h.symm
abbrev Disjoint.s {A : Type*} [PartialOrder A] [OrderBot A] {s t : A} (h : Disjoint s t) := h.symm
abbrev False.e {A : Sort*} (h : False) : A := h.elim
abbrev Exists.e := @Exists.elim
abbrev Nonempty.e := @Nonempty.elim
abbrev Or.s {a b : Prop} (h : a ∨ b) := h.symm
lemma Nonempty.s {V : Type*} {G : Γ V} {u v : V} (h : Ψ (G.W u v)) : Ψ (G.W v u) := h.e (λ p ↦ ⟨p.R⟩)
lemma Nonempty.t {V : Type*} {G : Γ V} {u v w : V} (h : Ψ (G.W u v)) (k : Ψ (G.W v w)) : Ψ (G.W u w) := h.e (λ p ↦ k.e (λ q ↦ ⟨p.append q⟩))
abbrev Eq.t {A : Sort*} {a b c : A} (h : a = b) := h.trans (c := c)
abbrev Iff.t {a b c : Prop} (h : a ↔ b) := h.trans (c := c)
abbrev LE.le.t {A : Type*} [Preorder A] {a b c : A} (h : a ≤ b) := @le_trans A _ a b c h
abbrev Or.e {a b c : Prop} (h : a ∨ b) := @Or.elim a b c h
abbrev Option.e := @Option.elim
abbrev Ὣ := @Fintype.card
end Aliases
section M0
namespace DeanK5
open SimpleGraph
def Þ {V : Type} [Τ V] (G : Γ V) (k : ℕ):=
  k < Fintype.card V ∧
    ∀ S : Φ V,#S < k →
      (G.I ((S : ς V)ᶜ)).C
def ą {V : Type} [Τ V] (G : Γ V) (x y : V):=
  x≠y∧Þ (G ⊔ SimpleGraph.edge x y) 2
def Ô {V : Type} (G : Γ V) (x y : V) (q : ℕ):=
  ∃ a d : ℕ,2≤ a∧(d=1∨d=2) ∧
    ∀ i : ä q,∃ p : G.W x y,p.P∧p.L=a+i.1*d
def ĩ:=
  ∀ (V : Type) [Τ V] [Δ V] (G : Γ V)
    [Θ G.a] (x y : V) (z : Ξ V) (q : ℕ),
    1≤ q→ q≤ 4→ ą G x y →
    (∃ v : V,v≠x∧v≠y∧z≠Ö v) →
    (∀ v : V,v≠x→ v≠y→ z≠Ö v→ q+1≤ G.d v) →
    Ô G x y q
def ğ {V : Type} (G : Γ V):=
  ∀ v : V,∀ w : G.W v v,w.IsCycle→ ¬ 5∣w.L
variable {V W : Type} {G : Γ V}
lemma ῜ {w : G.W v v} (g : w.IsCycle) :
    w.L∈G.cL :=
  ⟨v,w,g,rfl⟩
lemma Ą : ğ G↔∀ m∈G.cL,¬ 5∣m:=by
  constructor
  · rintro h m ⟨v,w,g,rfl⟩
    exact h v w g
  · intro h v w g
    exact h _ (῜ g)
lemma Ϻ {H : Γ W} (f : G →g H) (i : Ŭ f)
 {p : G.W u v} (h : p.P) : (p.map f).P :=
  (Walk.isPath_map_iff_of_injective i).2 h
lemma Ϟ (s : ς V) {u v : s} {p : (G.I s).W u v}
    (h : p.P) :
    ∃ q : G.W u v,q.P∧q.L=p.L ∧
      q.S=p.S.map ĸ∧∀ a∈q.S,a∈s:=by
  let e : G.I s ↪g G:=SimpleGraph.Embedding.induce s
  let ⟨q,m,o,i⟩ : ∃ q : G.W u v,q.P∧q.L=p.L ∧
      q.S=p.S.map ĸ :=
    ⟨p.map e.toHom,Ϻ _ e.injective h,ἓ _ _,
      ύ _ _⟩
  refine ⟨q,m,o,i,λ a j↦?_⟩
  rw [i,ᾖ] at j
  obtain ⟨b,-,rfl⟩:=j
  exact b.2
lemma 𝓗 (h : G.Reachable u v) : ∃ p : G.W u v,p.P :=
  h.exists_isPath
lemma ᾡ (w : G.W u v) :
    ∃ p : G.W u v,p.P∧p.S⊆w.S∧p.L≤ w.L:=by
  exact ⟨w.bypass,w.bypass_isPath,w.support_bypass_subset_support,
    w.length_bypass_le_length⟩
lemma ἡ [Τ V] {x y : V} (h : ą G x y) : ą G y x:=by
  let ⟨g,i⟩:=h
  refine ⟨g.s,?_⟩
  rwa [SimpleGraph.edge_comm]
lemma Ὴ {p : G.W u v} (g : p.P) :
    u∉p.S.tail∧p.S.tail.Nodup:=by
  let h:=ϧ.1 g
  rw [← ἷ] at h
  exact List.nodup_cons.1 h
lemma ᾑ {p : G.W u v} (g : p.P) :
    u∉p.S.tail :=
  (Ὴ g).1
lemma ŝ {p : G.W u v} {q : G.W v w}
 (i : p.P) (h : q.P) (g : ∀ a,a∈p.S→ a∈q.S→ a=v) :
    (p.p q).P∧(p.p q).L=p.L+q.L ∧
      (p.p q).S=p.S ++ q.S.tail:=by
  refine ⟨?_,ἶ p q,ᾔ p q⟩
  rw [ϧ,ᾔ,List.nodup_append']
  refine ⟨i.support_nodup,(Ὴ h).2,?_⟩
  intro a o m
  have j:=g a o (𝓒 m)
  subst j
  exact ᾑ h m
lemma ᾎ (h : G.a u v) {p : G.W v w}
 (i : p.P) (g : u∉p.S) :
    (Ĥ h p).P∧(Ĥ h p).L=p.L+1 :=by simp_all
lemma 𝓼 {p : G.W u v} (i : p.P)
 (h : G.a v w) (g : w∉p.S) :
    (p.c h).P∧(p.c h).L=p.L+1 :=
  ⟨i.c g h,ἔ p h⟩
lemma Ή {p q : G.W x y} (j : p.P) (i : q.P)
 (g : ∀ v,v∈p.S→ v∈q.S→ v=x∨v=y)
 (m : 3≤ p.L+q.L) :
    (p.p q.R).IsCycle∧p.L+q.L∈G.cL:=by
  let E : (p.p q.R).IsCycle:=by
    refine j.isCycle_append i.R ?_ ?_
    · intro v z w
      let o : v∈q.S:=by
        let h:=𝓒 w
        rwa [Walk.support_reverse,List.mem_reverse] at h
      rcases g v (𝓒 z) o with rfl|rfl
      exacts [ᾑ j z,ᾑ i.R w]
    · rw [Walk.length_reverse]; dsimp [Walk.L] at *; omega
  refine ⟨E,?_⟩
  let h:=῜ E
  rwa [ἶ,ᾕ] at h
lemma Ϡ (m : ğ G) {x y : V} {p q : G.W x y} (j : p.P)
    (i : q.P) (h : ∀ v,v∈p.S→ v∈q.S→ v=x∨v=y)
    (g : 3≤ p.L+q.L) : ¬ 5∣p.L+q.L :=
  Ą.1 m _ (Ή j i h g).2
lemma 𝓳 {d : ℕ} (g : d=1∨d=2) (a : ℕ) :
    ∃ i : ä 5,5∣a+i.1*d:=by
  rcases g with rfl|rfl
  exacts [⟨⟨(5 - a % 5) % 5,by omega⟩,by dsimp only;omega⟩,⟨⟨(5 - a % 5)*3 % 5,by omega⟩,by dsimp only;omega⟩]
lemma 𝒡 (w : 1≤ p) (o : 1≤ q)
 (m : d₁=1∨d₁=2) (g : d₂=1∨d₂=2) :
    ∃ d,(d=1∨d=2)∧∀ k,k < p+q - 1 →
      ∃ i j,i < p∧j < q∧i*d₁+j*d₂=k*d:=by
  rcases m with rfl|rfl <;> rcases g with rfl|rfl
  · refine ⟨1,α rfl,λ k z↦?_⟩
    by_cases h : k < p
    exacts [⟨k,0,h,o,by omega⟩,⟨p - 1,k - (p - 1),by omega,by omega,by omega⟩]
  · by_cases I : p=1
    · subst I
      exact ⟨2,β rfl,λ k z↦⟨0,k,by omega,by omega,by omega⟩⟩
    · refine ⟨1,α rfl,λ k z↦?_⟩
      by_cases h : k / 2 < q
      exacts [⟨k % 2,k / 2,by omega,h,by omega⟩,⟨k - 2*(q - 1),q - 1,by omega,by omega,by omega⟩]
  · by_cases E : q=1
    · subst E
      exact ⟨2,β rfl,λ k z↦⟨k,0,by omega,by omega,by omega⟩⟩
    · refine ⟨1,α rfl,λ k z↦?_⟩
      by_cases h : k / 2 < p
      exacts [⟨k / 2,k % 2,h,by omega,by omega⟩,⟨p - 1,k - 2*(p - 1),by omega,by omega,by omega⟩]
  · refine ⟨2,β rfl,λ k z↦?_⟩
    by_cases h : k < p
    exacts [⟨k,0,h,o,by omega⟩,⟨p - 1,k - (p - 1),by omega,by omega,by omega⟩]
lemma ᾅ (w : 1≤ p) (o : 1≤ q)
 (m : d₁=1∨d₁=2) (g : d₂=1∨d₂=2) (a₁ a₂ : ℕ) :
    ∃ a d,a₁+a₂≤ a∧(d=1∨d=2) ∧
      ∀ k : ä (p+q - 1),∃ (i : ä p) (j : ä q),
        (a₁+i.1*d₁)+(a₂+j.1*d₂)=a+k.1*d:=by
  let ⟨d,J,h⟩:=𝒡 w o m g
  refine ⟨a₁+a₂,d,le_rfl,J,λ k↦?_⟩
  let ⟨i,j,I,z,E⟩:=h k.1 k.isLt
  exact ⟨⟨i,I⟩,⟨j,z⟩,by dsimp only;omega⟩
lemma ῕ {p q w o : ℕ} (I : 1≤ p) (z : 1≤ q) (E : 6≤ p+q)
    (m : w=1∨w=2) (g : o=1∨o=2) (a₁ a₂ b : ℕ) :
    ∃ (i : ä p) (j : ä q),5∣(a₁+i.1*w)+(a₂+j.1*o)+b:=by
  obtain ⟨a,d,-,L,h⟩:=ᾅ I z m g a₁ a₂
  let ⟨k,M⟩:=𝓳 L (a+b)
  let ⟨i,j,J⟩:=h ⟨k.1,by omega⟩
  refine ⟨i,j,?_⟩
  rw [J]
  show 5∣a+k.1*d+b
  omega
lemma Ῑ {d : ℕ} (g : d=1∨d=2) (a b : ℕ) :
    Ŭ (λ i : ä 3↦(a+i.1*d+b) % 5):=by
  intro i j h
  let w : (a+i.1*d+b) % 5=(a+j.1*d+b) % 5:=h
  let o:=i.isLt
  let m:=j.isLt
  apply Fin.ext
  rcases g with rfl|rfl <;> omega
lemma 𝓿 (f g : ä 3→ ℕ) (b : ℕ)
    (o : Ŭ (λ i↦f i % 5))
    (m : Ŭ (λ j↦g j % 5)) :
    ∃ i j : ä 3,5∣f i+g j+b:=by
  let I : Ŭ (λ j↦(5 - (g j+b) % 5) % 5):=by
    intro j J h
    let U : (5 - (g j+b) % 5) % 5=(5 - (g J+b) % 5) % 5:=h
    apply m
    show g j % 5=g J % 5
    omega
  let M : #(Υ.image (λ i↦f i % 5))=3:=by
    rw [Finset.card_image_of_injective _ o,ś,Fintype.card_fin]
  let L : #(Υ.image (λ j↦(5 - (g j+b) % 5) % 5))=3:=by
    rw [Finset.card_image_of_injective _ I,ś,Fintype.card_fin]
  let w : Υ.image (λ i↦f i % 5) ∪
      Υ.image (λ j↦(5 - (g j+b) % 5) % 5)⊆Finset.range 5:=by
    intro r z
    simp at z
    rw [Finset.mem_range]
    rcases z with ⟨i,rfl⟩|⟨j,rfl⟩ <;> omega
  let E : (Υ.image (λ i↦f i % 5) ∩
      Υ.image (λ j↦(5 - (g j+b) % 5) % 5)).O:=by
    apply Finset.nonempty_iff_ne_empty.2
    intro h
    let Q:=Finset.card_union_add_card_inter (Υ.image (λ i↦f i % 5))
      (Υ.image (λ j↦(5 - (g j+b) % 5) % 5))
    let N:=μ w
    rw [h,ϫ,M,L] at Q
    rw [Finset.card_range] at N
    omega
  let ⟨r,z⟩:=E
  simp at z
  let ⟨⟨i,R⟩,⟨j,hj⟩⟩:=z
  exact ⟨i,j,by omega⟩
lemma 𝓪 (f g : ä 3→ ℕ)
    (m : Ŭ (λ i↦f i % 5))
    (h : Ŭ (λ j↦g j % 5)) :
    ∃ i j : ä 3,5∣f i+g j:=by
  simpa using 𝓿 f g 0 m h
lemma 𝔇 (U : ğ G) {x y : V}
    {p q a₁ a₂ I E b : ℕ} (R : 1≤ p) (N : 1≤ q) (o : 6≤ p+q)
    (z : I=1∨I=2) (w : E=1∨E=2)
    (P : ä p→ G.W x y) (Q : ä q→ G.W x y)
    (M : ∀ i,(P i).P∧(P i).L=a₁+i.1*I)
    (J : ∀ j,(Q j).P∧(Q j).L=a₂+j.1*E+b)
    (m : ∀ i j v,v∈(P i).S→ v∈(Q j).S→ v=x∨v=y)
    (g : ∀ i j,3≤ (P i).L+(Q j).L) : False:=by
  let ⟨i,j,h⟩:=῕ R N o z w a₁ a₂ b
  apply Ϡ U (M i).1 (J j).1 (m i j) (g i j)
  rw [(M i).2,(J j).2]
  omega
lemma ῝ (J : ğ G) {x y : V}
    (f g : ä 3→ G.W x y) (I : ∀ i,(f i).P) (E : ∀ j,(g j).P)
    (o : ∀ i j v,v∈(f i).S→ v∈(g j).S→ v=x∨v=y)
    (m : ∀ i j,3≤ (f i).L+(g j).L)
    (z : Ŭ (λ i↦(f i).L % 5))
    (w : Ŭ (λ j↦(g j).L % 5)) : False:=by
  let ⟨i,j,h⟩ :=
    𝓪 (λ i↦(f i).L) (λ j↦(g j).L) z w
  exact Ϡ J (I i) (E j) (o i j) (m i j) h
lemma ϵ {x y : V} {q : ℕ} (h : Ô G x y q) :
    Ô G y x q:=by
  let ⟨a,d,o,m,w⟩:=h
  refine ⟨a,d,o,m,λ i↦?_⟩
  let ⟨p,g,j⟩:=w i
  exact ⟨p.R,g.R,by rw [ᾕ,j]⟩
lemma ϊ (g : q'≤ q) (h : Ô G x y q) :
    Ô G x y q':=by
  let ⟨a,d,m,j,o⟩:=h
  exact ⟨a,d,m,j,λ i↦o (Fin.castLE g i)⟩
lemma ᾄ {H : Γ W} (f : G →g H) (j : Ŭ f)
    {x y : V} {q : ℕ} (h : Ô G x y q) : Ô H (f x) (f y) q:=by
  let ⟨a,d,z,w,E⟩:=h
  refine ⟨a,d,z,w,λ i↦?_⟩
  let ⟨p,m,o⟩:=E i
  exact ⟨p.map f,Ϻ f j m,by rw [ἓ,o]⟩
lemma ῄ {H : Γ V} (g : H≤ G) {x y : V} {q : ℕ}
    (h : Ô H x y q) : Ô G x y q :=
  ᾄ (SimpleGraph.Hom.ofLE g) (λ _ _ i↦i) h
end DeanK5
end M0
section M1
namespace Dt
open SimpleGraph
variable {V : Type} {J : Γ V}
abbrev ũ (J : Γ V):=∀ n∈J.cL,6≤ n∧n≠10
def Ē (J : Γ V) (f : ℕ→ V) (n : ℕ):=
  (∀ k < n,J.a (f k) (f (k+1)))∧Set.InjOn f (Set.Iic n)
lemma Ē.restrict 
 (p : Ē J f n) (i : s≤ t) (g : t≤ n) : Ē J (λ k↦f (s+k)) (t-s):=by
  refine ⟨λ k j↦p.1 (s+k) (by omega),?_⟩
  intro k j l m h
  change k≤ t-s at j
  change l≤ t-s at m
  have:=p.2 (by omega:s+k≤ n) (by omega:s+l≤ n) h
  omega
structure Ê (J : Γ V) (A : ς V) (a b : V) (n : ℕ) where
  walk : J.Walk a b
  simple : walk.IsPath
  length : walk.length=n
  å : ∀ x∈walk.support,x∈A
namespace Ê
variable {A B : ς V} {a b c x y : V} {n m : ℕ}
def ofTrace (f : ℕ→ V) (h : Ē J f n) (ha : f 0=a) (hb : f n=b)
    (hm : ∀ k≤ n,f k∈A) : Ê J A a b n:=by
  let l:=List.ofFn λ k : ä (n+1)↦f k
  have hn : l≠[]:=by simp [l]
  have hc : l.IsChain J.a:=List.isChain_ofFn.2 λ k hk↦h.1 k (by omega)
  refine ⟨(Walk.ofSupport l hn hc).copy ?_ ?_,?_,?_,?_⟩
  · simpa [l,List.head_ofFn] using ha
  · simpa only [l,List.getLast_ofFn,Nat.add_sub_cancel] using hb
  · rw [Walk.isPath_def,Walk.support_copy,Walk.support_ofSupport]
    exact List.nodup_ofFn_ofInjective λ i j e↦Fin.ext (h.2 (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) e)
  · simp [l]
  · simp only [Walk.support_copy,Walk.support_ofSupport,l,List.mem_ofFn]
    rintro x ⟨k,rfl⟩
    exact hm k (by omega)
def cast (p : Ê J A a b n) (ha : a=x) (hb : b=y) (hn : n=m) : Ê J A x y m :=
  ha ▸ hb ▸ hn ▸ p
def mono (p : Ê J A a b n) (h : A⊆B) : Ê J B a b n :=
  { p with å:=λ x hx↦h (p.å x hx) }
def f (p : Ê J A a b n):=p.walk.getVert
lemma path (p : Ê J A a b n) : Ē J p.f n:=by
  rcases p with ⟨w,g,rfl,_⟩
  exact ⟨λ _↦w.adj_getVert_succ,g.getVert_injOn⟩
lemma first (p : Ê J A a b n) : p.f 0=a:=p.walk.getVert_zero
lemma last (p : Ê J A a b n) : p.f n=b:=(ω p.walk.getVert p.length.s).t p.walk.getVert_length
lemma 𝓐 (p : Ê J A a b n) (k : ℕ) (g : k≤ n) : p.f k∈A :=
  p.å _ (Walk.mem_support_iff_exists_getVert.2 ⟨k,rfl,by simpa [p.length] using g⟩)
lemma ne (p : Ê J A a b n) (g : 0 < n) : a≠b:=by
  intro e
  have:=p.path.2 (le_rfl:n≤ n) (Ὢ _) (p.last.t (e.s.t p.first.s))
  omega
def reverse (p : Ê J A a b n) : Ê J A b a n :=
  ⟨p.walk.reverse,p.simple.reverse,by simp [p.length],λ x hx↦p.å x (by simpa using hx)⟩
lemma not_tail (p : Ê J A a b n) : a∉p.walk.support.tail:=by
  let h:=p.simple.support_nodup
  rw [← p.walk.cons_tail_support,List.nodup_cons] at h
  exact h.1
def join (p : Ê J A a b n) (q : Ê J B b c m)
    (h : ∀ x∈A,x∈B→ x=b) : Ê J (A∪B) a c (n+m) where
  walk:=p.walk.append q.walk
  length:=by simp [p.length,q.length]
  simple:=by
    rw [Walk.isPath_def,Walk.support_append,List.nodup_append]
    refine ⟨p.simple.support_nodup,q.simple.support_nodup.tail,?_⟩
    rintro x hx _ hy rfl
    exact q.not_tail (h _ (p.å _ hx) (q.å _ (List.mem_of_mem_tail hy)) ▸ hy)
  å:=by
    simp only [Walk.support_append,ᾗ]
    rintro x (hx|hx)
    exacts [α (p.å x hx),β (q.å x (List.mem_of_mem_tail hx))]
lemma ş (p : Ê J A a b n) (q : Ê J B b a m) (g : 3≤ n+m)
    (h : ∀ x∈A,x∈B→ x=a∨x=b) : n+m∈J.cL:=by
  refine ⟨a,p.walk.append q.walk,p.simple.isCycle_append q.simple ?_ ?_,by simp [p.length,q.length]⟩
  · refine List.disjoint_left.2 (λ x j i↦?_)
    rcases h x (p.å x (List.mem_of_mem_tail j)) (q.å x (List.mem_of_mem_tail i)) with rfl|rfl
    exacts [p.not_tail j,q.not_tail i]
  · rw [p.length,q.length]
    omega
def edge (h : J.a a b) : Ê J ({a,b} : ς V) a b 1 :=
  ⟨.cons h .nil,by simp [Walk.isPath_def,h.ne],rfl,by simp⟩
def via (h : J.a a b) (h' : J.a b c) (hne : a≠c) :
    Ê J ({a,b,c} : ς V) a c 2 :=
  ((edge h).join (edge h') (by
    simp only [𝓑,Set.mem_singleton_iff]
    rintro x (rfl|rfl) (h₁|h₂) <;> simp_all)).mono (by simp [Set.insert_subset_iff])
end Ê
def ὀ {P : ä 3→ Type} (p : P 0) (q : P 1) (r : P 2) (i : ä 3) : P i:=by
  refine Fin.cases p (λ j↦?_) i
  refine Fin.cases q (λ k↦?_) j
  exact Fin.cases r (λ z↦z.elim0) k
structure Ú (J : Γ V) where
  a : V
  b : V
  l : ä 3→ ℕ
  p : ∀ i,Ê J Set.univ a b (l i)
  pos : ∀ i,0 < l i
  two : ∀ i j,i≠j→ 3≤ l i+l j
  cross : ∀ i j,i≠j→ ∀ x∈(p i).walk.support,x∈(p j).walk.support→ x=a∨x=b
namespace Ú
variable (T : Ú J)
def f (i : ä 3):=(T.p i).f
lemma start (i : ä 3) : T.f i 0=T.a:=(T.p i).first
lemma stop (i : ä 3) : T.f i (T.l i)=T.b:=(T.p i).last
lemma adj (i : ä 3) : ∀ k < T.l i,J.a (T.f i k) (T.f i (k+1)) :=
  (T.p i).path.1
lemma a_ne_b : T.a≠T.b:=(T.p 0).ne (T.pos 0)
def Á [Δ V] : Φ V :=
  Υ.biUnion λ i↦(T.p i).walk.support.toFinset
def len:=T.l 0+T.l 1+T.l 2
def IsMin:=∀ U : Ú J,T.len≤ U.len
def Edge (x y : V):=
  ∃ i,∃ k < T.l i,(T.f i k=x∧T.f i (k+1)=y)∨(T.f i k=y∧T.f i (k+1)=x)
abbrev Ind [Δ V] : Prop:=∀ x∈T.Á,∀ y∈T.Á,J.a x y→ T.Edge x y
def rev : Ú J where
  a:=T.b
  b:=T.a
  l:=T.l
  p i:=(T.p i).reverse
  pos:=T.pos
  two:=T.two
  cross i j h x hx hy:=(T.cross i j h x (by simpa [Ê.reverse] using hx)
    (by simpa [Ê.reverse] using hy)).s
lemma ű : T.rev.l=T.l:=rfl
lemma Ἷ (i : ä 3) (k : ℕ) : T.rev.f i k=T.f i (T.l i-k):=by
  simp [rev,f,Ê.f,Ê.reverse,Walk.getVert_reverse,(T.p i).length]
lemma rev_verts [Δ V] : T.rev.Á=T.Á:=by
  ext x
  simp [rev,Á,Ê.reverse]
variable {T}
lemma IsMin.rev (h : T.IsMin) : T.rev.IsMin:=h
lemma Ϯ {i : ä 3} {k m : ℕ} (j : k≤ T.l i) (g : m≤ T.l i)
    (h : T.f i k=T.f i m) : k=m:=(T.p i).path.2 j g h
lemma ὂ {i : ä 3} {k : ℕ} (g : k≤ T.l i) (h : T.f i k=T.a) : k=0 :=
  Ϯ g (Ὢ _) (h.t (T.start i).s)
lemma ἇ {i : ä 3} {k : ℕ} (g : k≤ T.l i) (h : T.f i k=T.b) : k=T.l i :=
  Ϯ g le_rfl (h.t (T.stop i).s)
lemma ὧ {i : ä 3} {k : ℕ} (g : k≤ T.l i) :
    T.f i k∈(T.p i).walk.support :=
  Walk.mem_support_iff_exists_getVert.2 ⟨k,rfl,by simpa [(T.p i).length] using g⟩
lemma Ὃ {i j : ä 3} (w : i≠j) {k m : ℕ} (o : k≤ T.l i) (g : m≤ T.l j)
    (h : T.f i k=T.f j m) : (k=0∧m=0)∨(k=T.l i∧m=T.l j):=by
  rcases T.cross i j w _ (ὧ o) (h ▸ ὧ g) with e|e
  exacts [α ⟨ὂ o e,ὂ g (h.s.t e)⟩,β ⟨ἇ o e,ἇ g (h.s.t e)⟩]
lemma inj (i j : ä 3) (k m : ℕ) (o : k≤ T.l i) (g : m≤ T.l j)
    (h : T.f i k=T.f j m) : (i=j∧k=m)∨(k=0∧m=0)∨(k=T.l i∧m=T.l j):=by
  by_cases e : i=j
  · subst j
    exact α ⟨rfl,Ϯ o g h⟩
  · exact β (Ὃ e o g h)
lemma Ì [Δ V] {x : V} : x∈T.Á↔∃ i k,k≤ T.l i∧T.f i k=x:=by
  simp [Á,Walk.mem_support_iff_exists_getVert,f,Ê.f,Ê.length,and_comm]
lemma f_mem [Δ V] {i : ä 3} {k : ℕ} (g : k≤ T.l i) : T.f i k∈T.Á :=
  Ì.2 ⟨i,k,g,rfl⟩
lemma ἆ [Δ V] : T.a∈T.Á:=by
  rw [← T.start 0]
  exact f_mem (Ὢ _)
lemma Ἶ [Δ V] : T.b∈T.Á:=by
  rw [← T.stop 0]
  exact f_mem le_rfl
lemma third (i j : ä 3) (g : i≠j) :
    ∃ k : ä 3,k≠i∧k≠j∧∀ m : ä 3,m=i∨m=j∨m=k:=by
  fin_cases i <;> fin_cases j <;> simp at g ⊢ <;> decide
lemma len_eq (m : i≠j) (h : i≠k) (g : j≠k) :
    T.l i+T.l j+T.l k=T.len:=by
  unfold len
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at m h g ⊢ <;> omega
@[simp] def span (T : Ú J) (i : ä 3) (s t : ℕ) : ς V :=
  {x|∃ k,s≤ k∧k≤ t∧k≤ T.l i∧T.f i k=x}
lemma span_mem [Δ V] :
    T.span i s t⊆(T.Á : ς V):=by
  rintro _ ⟨k,_,_,g,rfl⟩
  exact f_mem g
def seg (T : Ú J) (i : ä 3) {s t : ℕ} (hst : s≤ t) (ht : t≤ T.l i) :
    Ê J (T.span i s t) (T.f i s) (T.f i t) (t-s) :=
  Ê.ofTrace _ ((T.p i).path.restrict hst ht) rfl (ω (T.f i) (by omega))
    (λ k hk↦⟨s+k,by omega,by omega,by omega,rfl⟩)
def pre (T : Ú J) (i : ä 3) {t : ℕ} (ht : t≤ T.l i) :
    Ê J (T.span i 0 t) T.a (T.f i t) t :=
  (T.seg i (Ὢ _) ht).cast (T.start i) rfl (Nat.sub_zero _)
def post (T : Ú J) (i : ä 3) {s : ℕ} (hs : s≤ T.l i) :
    Ê J (T.span i s (T.l i)) (T.f i s) T.b (T.l i-s) :=
  (T.seg i hs le_rfl).cast rfl (T.stop i) rfl
def arm (T : Ú J) (i : ä 3) :
    Ê J (T.span i 0 (T.l i)) T.a T.b (T.l i) :=
  (T.pre i le_rfl).cast rfl (T.stop i) rfl
end Ú
namespace Ú
@[simp] def rim [Δ V] (T : Ú J) (a b : V) : ς V :=
  {x|x=a∨x=b∨x∉T.Á}
end Ú
namespace Ú
variable (T : Ú J)
lemma ok [Δ V] : (∀ i j {u v}, u ≤ T.l i → v ≤ T.l j → T.f i u = T.f j v → (i = j ∧ u = v) ∨ (u = 0 ∧ v = 0) ∨ (u = T.l i ∧ v = T.l j)) ∧ (∀ i, T.f i 0 = T.a) ∧ (∀ i, T.f i (T.l i) = T.b) ∧ (∀ i k, k ≤ T.l i → T.f i k ∈ T.Á) := ⟨T.inj, T.start, T.stop, λ _ _ h ↦ T.f_mem h⟩
lemma armCycle (g : i≠j) : T.l i+T.l j∈J.cL :=
  (T.arm i).ş (T.arm j).reverse (T.two i j g) (by simp; let:=T.ok; grind)
lemma girthArms (h : ũ J) {i j : ä 3} (g : i≠j) : 6≤ T.l i+T.l j :=
  (h _ (T.armCycle g)).1
end Ú
def Ú.ofRoutes {A B C : ς V} {a b : V} {l m n : ℕ}
    (p : Ê J A a b l) (q : Ê J B a b m) (r : Ê J C a b n)
    (hp : 0 < l) (hq : 0 < m) (hr : 0 < n)
    (h₁ : 3≤ l+m) (h₂ : 3≤ l+n) (h₃ : 3≤ m+n)
    (hpq : ∀ x∈A,x∈B→ x=a∨x=b)
    (hpr : ∀ x∈A,x∈C→ x=a∨x=b)
    (hqr : ∀ x∈B,x∈C→ x=a∨x=b) : Ú J:=by
  let arm : (i : ä 3)→ Ê J Set.univ a b (![l,m,n] i) :=
    ὀ (p.mono (Set.subset_univ _)) (q.mono (Set.subset_univ _)) (r.mono (Set.subset_univ _))
  refine ⟨a,b,![l,m,n],arm,?_,?_,?_⟩
  · intro i
    fin_cases i <;> simpa
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega
  · intro i j hij x hx hy
    fin_cases i <;> fin_cases j <;> simp at hij
    · exact hpq x (p.å x hx) (q.å x hy)
    · exact hpr x (p.å x hx) (r.å x hy)
    · exact hpq x (p.å x hy) (q.å x hx)
    · exact hqr x (q.å x hx) (r.å x hy)
    · exact hpr x (p.å x hy) (r.å x hx)
    · exact hqr x (q.å x hy) (r.å x hx)
namespace Ú
variable {T : Ú J}
lemma Ῥ (h : T.Edge x y) : T.Edge y x:=by
  let ⟨i,k,g,h⟩:=h
  exact ⟨i,k,g,h.s⟩
variable [Δ V]
abbrev Detour (T : Ú J) (x y : V) (d : ℕ) :=
  Ê J (T.rim x y) x y d
def Ἀ {x y : V} {d : ℕ} (R : T.Detour x y d) :
    T.Detour y x d :=
  R.reverse.mono λ _ h↦h.e (β ∘ α) (Or.imp_right β)
lemma Ὑ (z : ũ J) (g : T.IsMin) {i : ä 3} {s t d : ℕ}
    (m : s < t) (o : t≤ T.l i) (I : 0 < d) (E : d≤ 2)
    (R : T.Detour (T.f i s) (T.f i t) d)
    (w : d=1→ ¬ T.Edge (T.f i s) (T.f i t)) : False:=by
  let Y : 3≤ t-s+d:=by
    by_contra h
    exact w (by omega) ⟨i,s,by omega,α ⟨rfl,ω (T.f i) (by omega)⟩⟩
  let 𝕥:=(z _ ((T.seg i m.le o).ş R.reverse Y (by simp; let:=T.ok; grind))).1
  let ⟨j,N,_,_⟩:=third i (i+1) (by fin_cases i <;> decide)
  let ⟨k,U,M,_⟩:=third i j N.s
  let V:=T.len_eq N.s U.s M.s
  let p:=((T.pre i (by omega:s≤ T.l i)).join R (by simp; let:=T.ok; grind)).join
    (T.post i o) (by simp; let:=T.ok; grind)
  have L (j : ä 3) : 3≤ s+d+(T.l i-t)+T.l j:=by
    have:=T.pos j
    by_contra h
    apply w (by omega)
    let Z : s=0:=by omega
    let Q : t=T.l i:=by omega
    let 𝕤 : T.l j=1:=by omega
    exact ⟨j,0,by omega,α ⟨by rw [Z,T.start,T.start],
      by rw [Q,T.stop,← 𝕤,Nat.zero_add,T.stop]⟩⟩
  let h:=g (ofRoutes p (T.arm j) (T.arm k) (by omega) (T.pos j) (T.pos k)
    (L j) (L k) (T.two j k M.s)
    (by simp; let:=T.ok; grind) (by simp; let:=T.ok; grind) (by simp; let:=T.ok; grind))
  change T.len≤ s+d+(T.l i-t)+T.l j+T.l k at h
  omega
lemma ὄ (o : ũ J) (g : T.IsMin) {i : ä 3} {s t d : ℕ}
    (E : s≤ T.l i) (z : t≤ T.l i) (m : 0 < d) (j : d≤ 2)
    (R : T.Detour (T.f i s) (T.f i t) d)
    (w : d=1→ ¬ T.Edge (T.f i s) (T.f i t)) : False:=by
  let I:=λ h↦R.ne m (ω (T.f i) h)
  rcases lt_or_gt_of_ne I with h|h
  exacts [Ὑ o g h z m j R w,Ὑ o g h E m j (Ἀ R) (λ m e↦w m (Ῥ e))]
lemma Ἒ (g : T.IsMin) {i j : ä 3} (m : i≠j) {s t d : ℕ}
    (z : 0 < s) (E : s < T.l i) (w : 0 < t) (o : t < T.l j) (I : 0 < d)
    (R : T.Detour (T.f i s) (T.f j t) d) : s≤ d:=by
  let ⟨k,L,J,_⟩:=third i j m
  let M:=T.len_eq m L.s J.s
  let p:=(T.pre j o.le).reverse.join (T.arm k) (by simp; let:=T.ok; grind)
  let q:=R.reverse.join (T.post i E.le) (by simp; let:=T.ok; grind)
  let h:=g (ofRoutes (T.post j o.le) p q (by omega) (by have:=T.pos k;omega)
    (by omega) (by have:=T.two j k J.s;omega) (by omega) (by have:=T.pos k;omega)
    (by simp; let:=T.ok; grind) (by simp; let:=T.ok; grind) (by simp; let:=T.ok; grind))
  change T.len≤ T.l j-t+(t+T.l k)+(d+(T.l i-s)) at h
  omega
lemma ὓ (E : ũ J) {i j : ä 3} (z : i≠j) {s t d : ℕ}
    (o : 0 < s) (w : s < T.l i) (g : 0 < t) (m : t < T.l j) (I : 0 < d)
    (R : T.Detour (T.f i s) (T.f j t) d) : 6≤ s+d+t:=by
  let q:=R.join (T.pre j m.le).reverse (by simp; let:=T.ok; grind)
  let h:=(E _ ((T.pre i w.le).ş q (by omega) (by simp; let:=T.ok; grind))).1
  omega
def ῲ {i j : ä 3} (hij : i≠j) (hi : T.l i=4) (hj : T.l j=4)
    (R : T.Detour (T.f i 2) (T.f j 2) 2) : Ú J :=
  let p:=(T.pre i (t:=2) (by omega)).reverse.join (T.pre j (t:=2) (by omega))
    (by simp; let:=T.ok; grind)
  let q:=(T.post i (s:=2) (by omega)).join (T.post j (s:=2) (by omega)).reverse
    (by simp; let:=T.ok; grind)
  ofRoutes p (q.cast rfl rfl (by omega : (T.l i-2)+(T.l j-2)=4)) R
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp; let:=T.ok; grind) (by simp; let:=T.ok; grind) (by simp; let:=T.ok; grind)
lemma ů (o : ũ J) (g : T.IsMin) {i j : ä 3} {s t d : ℕ}
    (E : s≤ T.l i) (z : t≤ T.l j) (m : 0 < d) (w : d≤ 2)
    (R : T.Detour (T.f i s) (T.f j t) d)
    (I : d=1→ ¬ T.Edge (T.f i s) (T.f j t)) :
    d=2∧i≠j∧s=2∧t=2∧T.l i=4∧T.l j=4 ∧
      ∀ k,k≠i→ k≠j→ T.l k=2:=by
  by_cases L : i=j
  · subst j
    exact (ὄ o g E z m w R I).e
  have M (i j : ä 3) : T.f i 0=T.f j 0:=(T.start i).t (T.start j).s
  have 𝕦 (i j : ä 3) : T.f i (T.l i)=T.f j (T.l j):=(T.stop i).t (T.stop j).s
  have move {x y : V} (hx : T.f i s=x) (hy : T.f j t=y) :
      T.Detour x y d:=hx ▸ hy ▸ R
  have same {k : ä 3} {u v : ℕ} (hu : u≤ T.l k) (hv : v≤ T.l k)
      (𝕥 : T.f i s=T.f k u) (𝕤 : T.f j t=T.f k v) : False :=
    ὄ o g hu hv m w (move 𝕥 𝕤) (by simpa [← 𝕥,← 𝕤] using I)
  let U : 0 < s:=by
    by_contra h
    obtain rfl : s=0:=by omega
    exact same (Ὢ _) z (M i j) rfl
  let Y : s < T.l i:=by grind
  let N : 0 < t:=by
    by_contra h
    obtain rfl : t=0:=by omega
    exact same E (Ὢ _) rfl (M j i)
  let Q : t < T.l j:=by grind
  let 𝕥 : T.f i s=T.rev.f i (T.l i-s):=by rw [Ἷ];congr 1;omega
  let 𝕤 : T.f j t=T.rev.f j (T.l j-t):=by rw [Ἷ];congr 1;omega
  let 𝕨 : T.rev.Detour (T.rev.f i (T.l i-s)) (T.rev.f j (T.l j-t)) d :=
    (move 𝕥 𝕤).mono (by simp [rim,rev_verts])
  let 𝕳:=Ἒ g L U Y N Q m R
  let 𝕲:=Ἒ g (Ġ L) N Q U Y m (Ἀ R)
  let 𝕱:=Ἒ g.rev L (by omega) (by rw [ű];omega) (by omega) (by rw [ű];omega) m 𝕨
  let 𝕰:=Ἒ g.rev (Ġ L) (by omega) (by rw [ű];omega) (by omega) (by rw [ű];omega) m
    (Ἀ 𝕨)
  let 𝕯:=ὓ o L U Y N Q m R
  let 𝕮:=ὓ o L (by omega) (by rw [ű];omega) (by omega) (by rw [ű];omega) m 𝕨
  let ⟨𝕭,𝕬,𝕫,𝕪,𝕩⟩ : d=2∧s=2∧t=2∧T.l i=4∧T.l j=4:=by omega
  subst d s t
  refine ⟨rfl,L,rfl,rfl,𝕪,𝕩,λ k Z 𝕧↦?_⟩
  let h:=g (ῲ L 𝕪 𝕩 R)
  change T.len≤ 10 at h
  have:=T.len_eq L Z.s 𝕧.s
  have:=T.girthArms o Z.s
  omega
end Ú
def Ê.ê {A B : ς V} {a b : V} {n : ℕ}
    (p : Ê J A a b n) (ha : a∈B) (hb : b∈B) (h : A⊆B) :
    (J.I B).Walk ⟨a,ha⟩ ⟨b,hb⟩ :=
  p.walk.induce B λ _ hx↦h (p.å _ hx)
lemma Ê.inside_spec {A B : ς V} {a b : V} {n : ℕ}
    (p : Ê J A a b n) (i : a∈B) (g : b∈B) (h : A⊆B) :
    (p.ê i g h).IsPath∧(p.ê i g h).length=n:=by
  let j:=Walk.map_induce p.walk (λ _ m↦h (p.å _ m))
  exact ⟨Walk.IsPath.of_map (f:=(Embedding.induce B).toHom) (j ▸ p.simple),
    (ἓ ..).s.t ((ω Walk.length j).t p.length)⟩
namespace Ú
variable [Δ V] (T : Ú J)
lemma connFrom (S : ς V) (g : S.Subsingleton) (j : T.a∉S) :
    (J.I ((T.Á : ς V)\S)).C:=by
  let A:=(T.Á : ς V)\S
  change (J.I A).C
  dsimp [SimpleGraph.C]; rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨T.a,ἆ,j⟩,?_⟩
  rintro ⟨x,N,w⟩
  obtain ⟨i,k,M,rfl⟩:=Ì.1 N
  by_cases h : ∃ m≤ k,T.f i m∈S
  · let ⟨m,E,o⟩:=h
    let 𝕥 : 0 < m:=by
      by_contra h
      exact j (by simpa [show m=0 by omega,T.start] using o)
    let 𝕦:=lt_of_le_of_ne E (λ h↦w (h ▸ o))
    let Y : T.b∉S:=λ h↦by
      have:=ἇ (T:=T) (E.t M) (g o h)
      omega
    let U : i+1≠i:=by fin_cases i <;> decide
    let 𝕤 : T.span (i+1) 0 (T.l (i+1))⊆(T.Á : ς V)\S:=by
      rintro y ⟨q,_,_,Q,rfl⟩
      refine ⟨f_mem Q,λ z↦?_⟩
      rcases Ὃ U Q (E.t M) (g z o) with h|h <;> omega
    let Z : T.span i k (T.l i)⊆(T.Á : ς V)\S:=by
      rintro y ⟨q,Q,_,L,rfl⟩
      refine ⟨f_mem L,λ z↦?_⟩
      have:=Ϯ L (E.t M) (g z o)
      omega
    exact ⟨((T.arm (i+1)).ê (B:=A) ⟨ἆ,j⟩ ⟨Ἶ,Y⟩ 𝕤).append
      ((T.post i M).ê (B:=A) ⟨N,w⟩ ⟨Ἶ,Y⟩ Z).reverse⟩
  · exact ⟨(T.pre i M).ê (B:=A) ⟨ἆ,j⟩ ⟨N,w⟩
      (by rintro _ ⟨m,_,E,R,rfl⟩;exact ⟨f_mem R,λ o↦h ⟨m,E,o⟩⟩)⟩
lemma conn (S : ς V) (g : S.Subsingleton) :
    (J.I ((T.Á : ς V)\S)).C:=by
  by_cases h : T.a∈S
  · rw [← T.rev_verts]
    exact T.rev.connFrom S g (λ i↦T.a_ne_b (g h i))
  · exact T.connFrom S g h
lemma large (g : ũ J) : 2 < T.Á.card:=by
  have:=T.girthArms g (show (0 : ä 3)≠1 by simp)
  let ⟨i,j⟩ : ∃ i,3≤ T.l i:=by
    by_cases h : 3≤ T.l 0
    exacts [⟨0,h⟩,⟨1,by omega⟩]
  refine Finset.two_lt_card_iff.2 ⟨T.f i 0,T.f i 1,T.f i 2,
    f_mem (by omega),f_mem (by omega),f_mem (by omega),?_,?_,?_⟩ <;>
    (intro h;have:=Ϯ (by omega) (by omega) h;omega)
lemma deg [Τ V] [Θ J.a] (m : T.Ind) {x : V} (g : x∈T.Á) :
    #(J.N x∩T.Á)≤ 3:=by
  obtain ⟨i,s,R,rfl⟩:=Ì.1 g
  let f : ä 3→ V:=if s=0 then λ j↦T.f j 1 else
    if s=T.l i then λ j↦T.f j (T.l j-1) else ![T.f i (s-1),T.f i (s+1),T.f i s]
  refine (μ (t:=Υ.image f) ?_).t (Finset.card_image_le.t (by simp))
  intro y z
  simp only [Ĳ,γ] at z
  let ⟨j,k,U,h⟩:=m _ g y z.2 z.1
  have candidate {v : V} (j : ä 3) (h : f j=v) : v∈Υ.image f :=
    ϑ.2 ⟨j,by simp,h⟩
  let L:=T.pos i
  let M:=T.inj j i
  by_cases w : s=0
  · let o : T.f j 1∈Υ.image f:=candidate j (by simp [f,w])
    grind only
  by_cases o : s=T.l i
  · let Q : T.f j (T.l j-1)∈Υ.image f:=candidate j (by simp only [f,if_neg w,if_pos o])
    grind only
  let I : T.f i (s-1)∈Υ.image f:=candidate 0 (by simp [f,w,o])
  let E : T.f i (s+1)∈Υ.image f:=candidate 1 (by simp [f,w,o])
  grind only
end Ú
def Ὀ {a b : V} (p : J.Walk a b) (hp : p.IsPath) {s t : ℕ}
    (hst : s≤ t) (ht : t≤ p.length) :
    Ê J {x|∃ k,s≤ k∧k≤ t∧p.getVert k=x}
      (p.getVert s) (p.getVert t) (t-s) :=
  Ê.ofTrace _ ((show Ē J p.getVert p.length from
    ⟨λ _↦p.adj_getVert_succ,hp.getVert_injOn⟩).restrict hst ht)
    rfl (ω p.getVert (by omega)) (λ k hk↦⟨s+k,by omega,by omega,rfl⟩)
lemma Ὼ [Τ V] [Δ V] [Θ J.a] [Ψ V]
    (g : ∀ v,4≤ J.d v) : Ψ (Ú J):=by
  let ⟨a,b,p,E,L⟩:=Walk.exists_isPath_forall_isPath_length_le_length J
  have I (y : V) (m : y∈(J.N a).erase (p.getVert 1)) :
      ∃ k,2≤ k∧k≤ p.length∧p.getVert k=y∧J.a (p.getVert 0) y:=by
    simp only [ε,γ] at m
    let 𝕤 : y∈p.support:=by
      by_contra 𝕤
      have:=L y b (.cons m.2.s p) (E.cons 𝕤)
      simp at this
    let ⟨k,o,𝕨⟩:=Walk.mem_support_iff_exists_getVert.1 𝕤
    let 𝕬 : k≠0:=λ h↦m.2.ne (by simpa [h] using o)
    let 𝕫 : k≠1:=λ h↦m.1 (by simpa [h] using o.s)
    exact ⟨k,by omega,𝕨,o,by simpa using m.2⟩
  let w:=Finset.pred_card_le_card_erase (s:=J.N a) (a:=p.getVert 1)
  rw [Λ] at w
  let 𝕰:=g a
  let ⟨x,z,y,m,Z⟩:=ĭ.1 (by omega : 1 < #((J.N a).erase (p.getVert 1)))
  obtain ⟨i,𝕩,𝕧,rfl,Y⟩:=I x z
  obtain ⟨j,M,𝕥,rfl,U⟩:=I y m
  suffices key : ∀ {i j},2≤ i→ i < j→ j≤ p.length →
      J.a (p.getVert 0) (p.getVert i)→ J.a (p.getVert 0) (p.getVert j)→ Ψ (Ú J) by
    rcases lt_or_gt_of_ne (show i≠j from λ h=>Z (ω p.getVert h)) with h|h
    exacts [key 𝕩 h 𝕥 Y U,key M h 𝕧 U Y]
  intro i j 𝕩 𝕦 M Y U
  let P:=Ὀ p E (Ὢ i) (by omega:i≤ p.length)
  let Q:=Ê.edge Y
  let R:=(Ê.edge U).join (Ὀ p E 𝕦.le M).reverse (by
    intro x z m
    simp only [𝓑,Set.mem_singleton_iff] at z
    let ⟨k,𝕨,𝕭,o⟩:=m
    rcases z with rfl|rfl
    · have:=E.getVert_injOn (by omega:k≤ p.length) (by omega:0≤ p.length) o
      omega
    · rfl)
  refine ⟨Ú.ofRoutes P Q R (by omega) (by simp) (by omega) (by omega) (by omega) (by omega)
    (λ _ _ h↦h) ?_ (λ _ h _↦h)⟩
  intro x z m
  obtain ⟨k,_,𝕮,rfl⟩:=z
  rcases m with h|⟨l,𝕯,𝕪,o⟩
  · simp only [𝓑,Set.mem_singleton_iff] at h
    rcases h with h|h
    · exact α h
    · have:=E.getVert_injOn (by omega:k≤ p.length) M h
      omega
  · have:=E.getVert_injOn (by omega:l≤ p.length) (by omega:k≤ p.length) o
    exact β (ω p.getVert (by omega))
lemma ῧ [Τ V] [Δ V] [Θ J.a] [Ψ V]
    (g : ∀ v,4≤ J.d v) : ∃ T : Ú J,T.IsMin:=by
  let ⟨T⟩:=Ὼ g
  let h : ∃ n,∃ T : Ú J,T.len=n:=⟨T.len,T,rfl⟩
  let ⟨T,i⟩:=Nat.find_spec h
  exact ⟨T,λ U↦i ▸ Nat.find_min' h ⟨U,rfl⟩⟩
abbrev Č (J : Γ V) (A : ς V) :=
  ∃ x y : V,x≠y∧∃ n : ä 3→ ℕ,Ŭ (λ i↦n i % 5) ∧
    Ψ (∀ i,Ê J A x y (n i))
lemma Ὕ {A : ς V} {x y : V} {l m n : ℕ}
    (p : Ê J A x y l) (q : Ê J A x y m) (r : Ê J A x y n) (g : 0 < l)
    (z : l%5≠m%5) (w : l%5≠n%5) (o : m%5≠n%5) : Č J A:=by
  refine ⟨x,y,p.ne g,![l,m,n],?_,⟨?_⟩⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega
  · exact ὀ p q r
abbrev Ũ (J : Γ V) (U : ς V) :=
  ∃ x y : U,x≠y∧∃ p : ä 3→ (J.I U).Walk x y,
    (∀ i,(p i).IsPath)∧Ŭ (λ i↦(p i).length % 5)
lemma Č.paths {A B : ς V} (H : Č J A) (h : A⊆B) : Ũ J B:=by
  let ⟨x,y,o,n,w,⟨p⟩⟩:=H
  let m:=h ((p 0).first ▸ (p 0).𝓐 0 (Ὢ _))
  let g:=h ((p 0).last ▸ (p 0).𝓐 _ le_rfl)
  refine ⟨⟨x,m⟩,⟨y,g⟩,λ e↦o (ω ĸ e),
    λ i↦(p i).ê m g h,λ i↦((p i).inside_spec m g h).1,?_⟩
  intro i j e
  apply w
  simpa [(p i).inside_spec m g h |>.2,(p j).inside_spec m g h |>.2] using e
namespace Ú
variable [Δ V] (T : Ú J)
lemma twoResidues {i j k : ä 3} (o : i≠j) (m : i≠k)
    (w : 3≤ T.l i) (e : T.l i%5=T.l j%5) (g : T.l k%5≠T.l i%5) :
    Č J (T.Á : ς V):=by
  have z (c : ℕ) (hc : c < T.l i)
      (h₁ : (T.l i-c)%5≠(c+T.l j)%5) (h₂ : (T.l i-c)%5≠(c+T.l k)%5)
      (h₃ : (c+T.l j)%5≠(c+T.l k)%5) : Č J (T.Á : ς V):=by
    let p:=(T.pre i hc.le).reverse
    exact Ὕ ((T.post i hc.le).mono T.span_mem)
      ((p.join (T.arm j) (by simp; let:=T.ok; grind)).mono (Set.union_subset T.span_mem T.span_mem))
      ((p.join (T.arm k) (by simp; let:=T.ok; grind)).mono (Set.union_subset T.span_mem T.span_mem))
      (by omega) h₁ h₂ h₃
  by_cases h : (T.l i-1)%5=(1+T.l k)%5
  exacts [z 2 (by omega) (by omega) (by omega) (by omega),z 1 (by omega) (by omega) h (by omega)]
lemma allResidues {i j k : ä 3} (m : i≠j) (h : i≠k) (g : j≠k)
    (w : 3≤ T.l i) (o : 3≤ T.l j) (E : T.l i%5=T.l j%5) (z : T.l j%5=T.l k%5) :
    Č J (T.Á : ς V):=by
  let a:=(T.pre i (t:=1) (by omega)).reverse
  let b:=T.post i (s:=1) (by omega)
  let c:=(T.post j (s:=2) (by omega)).reverse
  let d:=T.pre j (t:=2) (by omega)
  let p:=b.join c (by simp; let:=T.ok; grind)
  let q:=(a.join (T.arm k) (by simp; let:=T.ok; grind)).join c (by simp; let:=T.ok; grind)
  let r:=(b.join (T.arm k).reverse (by simp; let:=T.ok; grind)).join d (by simp; let:=T.ok; grind)
  exact Ὕ (p.mono (Set.union_subset T.span_mem T.span_mem))
    (q.mono (Set.union_subset (Set.union_subset T.span_mem T.span_mem) T.span_mem))
    (r.mono (Set.union_subset (Set.union_subset T.span_mem T.span_mem) T.span_mem))
    (by omega) (by omega) (by omega) (by omega)
lemma Ů (g : ũ J) : Č J (T.Á : ς V):=by
  by_cases h : Ŭ (λ i↦T.l i%5)
  · exact ⟨T.a,T.b,T.a_ne_b,T.l,h,⟨λ i↦(T.arm i).mono T.span_mem⟩⟩
  let ⟨i,j,e,m⟩ : ∃ i j,T.l i%5=T.l j%5∧i≠j:=by
    by_contra H
    exact h λ i j e↦by_contra λ h↦H ⟨i,j,e,h⟩
  let ⟨k,w,o,_⟩:=third i j m
  have:=T.girthArms g m
  have:=T.girthArms g w
  have:=T.girthArms g o
  by_cases E : T.l k%5=T.l i%5
  · by_cases z : 3≤ T.l i
    · by_cases I : 3≤ T.l j
      exacts [T.allResidues m w.s o.s z I e (by omega),T.allResidues w.s m o z (by omega) E.s (by omega)]
    · exact T.allResidues o.s m.s w (by omega) (by omega) (by omega) E
  · by_cases z : 3≤ T.l i
    exacts [T.twoResidues m w.s z e E,T.twoResidues m.s o.s (by omega) e.s (by omega)]
end Ú
def Ὡ (v : ä 10) : List (ä 10) :=
  ![[1,5,8],[0,2],[1,3,9],[2,4],[3,7,8],[0,6],[5,7,9],[4,6],[0,4],[2,6]] v
def Ἁ : ℕ→ ä 10→ List (List (ä 10))
  | 0,a=>[[a]]
  | n+1,a=>(Ὡ a).flatMap λ b =>
      (Ἁ n b).filterMap λ p↦if a∈p then none else some (a :: p)
def Ă (a b : ä 10) (n : ℕ) (p : List (ä 10)):=
  p[0]! = a∧p[n]! = b∧(∀ i : ä n,p[i.1+1]!∈Ὡ p[i.1]!) ∧
    ∀ i j : ä (n+1),p[i.1]! = p[j.1]!→ i=j
instance (a b : ä 10) (n : ℕ) (p : List (ä 10)) :
    Decidable (Ă a b n p):=by unfold Ă;infer_instance
lemma ῱ : ∀ a b : ä 10,a≠b→ b∉Ὡ a →
    ∃ n∈([2,3,4] : List ℕ),∃ p∈Ἁ n a,Ă a b n p:=by decide
lemma ῾ : ∀ a b : ä 10,a≠b →
    ∃ n∈([1,2,3,8] : List ℕ),∃ p∈Ἁ n a,Ă a b n p:=by decide
lemma ΰ : ∀ a : ä 10,(Ὡ a).toFinset.card≤ 3:=by decide
def Ă.route {a b : ä 10} {n : ℕ} {p : List (ä 10)}
    (h : Ă a b n p) (f : ä 10→ V) (hf : Ŭ f)
    (hE : ∀ i j,j∈Ὡ i→ J.a (f i) (f j)) :
    Ê J (Set.range f) (f a) (f b) n :=
  Ê.ofTrace (λ k↦f p[k]!)
    ⟨λ k hk↦hE _ _ (h.2.2.1 ⟨k,hk⟩),λ i hi j hj he ↦
      ω Fin.val (h.2.2.2 ⟨i,Nat.lt_succ_of_le hi⟩ ⟨j,Nat.lt_succ_of_le hj⟩ (hf he))⟩
    (ω f h.1) (ω f h.2.1) (λ k _↦⟨p[k]!,rfl⟩)
def Ő (T : Ú J) (i j k : ä 3) (w : V) (x : ä 10) : V :=
  if x.1≤ 4 then T.f i x.1 else if x.1≤ 7 then T.f j (x.1-4)
  else if x.1=8 then T.f k 1 else w
namespace Ú
variable [Δ V] {T : Ú J} {i j k : ä 3} {w : V}
lemma Ž (o : i≠j) (m : k≠i) (g : k≠j)
    (J : T.l i=4) (I : T.l j=4) (E : T.l k=2) (z : w∉T.Á) :
    Ŭ (Ő T i j k w):=by
  intro x y h
  apply Fin.ext
  let N:=x.isLt
  let M:=y.isLt
  let L:=T.inj
  have Q (r : ä 3) (s : ℕ) (hs : s≤ T.l r) : T.f r s∈T.Á:=f_mem hs
  simp [Ő] at h
  split_ifs at h <;> grind only
omit [Δ V] in
lemma Ţ (g : T.l i=4) (o : T.l j=4) (m : T.l k=2)
    (E : J.a (T.f i 2) w) (z : J.a w (T.f j 2)) :
    ∀ x y,y∈Ὡ x→ J.a (Ő T i j k w x) (Ő T i j k w y):=by
  let U:=(T.start j).t (T.start i).s
  let R : T.f j 4=T.f i 4:=by simpa [g,o] using (T.stop j).t (T.stop i).s
  let Q:=(T.start k).t (T.start i).s
  let N : T.f k 2=T.f i 4:=by rw [← m,T.stop,← g,T.stop]
  let M:=T.adj i
  let L:=T.adj j
  let I:=T.adj k
  have Y (u v : V) : J.a u v→ J.a v u:=Adj.s
  intro x y h
  fin_cases x <;> fin_cases y
  all_goals try (exfalso;revert h;decide)
  all_goals
    norm_num [Ő]
    grind only
lemma ţ (g : ∀ r,r=i∨r=j∨r=k)
    (h : T.l i=4) (z : T.l j=4) (o : T.l k=2) :
    Set.range (Ő T i j k w)=↑(Â w T.Á):=by
  ext v
  constructor
  · rintro ⟨r,rfl⟩
    rw [Ϗ,κ]
    unfold Ő
    split_ifs <;> first|exact α rfl|exact β (f_mem (by omega))
  · simp only [Ϗ,κ,Ì]
    rintro (rfl|⟨r,m,J,rfl⟩)
    · exact ⟨9,rfl⟩
    rcases g r with e|e|e <;> subst r
    · exact ⟨⟨m,by omega⟩,by simp [Ő,show m≤ 4 by omega]⟩
    · by_cases I : m=0
      · exact ⟨0,by simp [Ő,I,T.start]⟩
      by_cases E : m=4
      · exact ⟨4,by simpa [Ő,E,h,z] using (T.stop i).t (T.stop j).s⟩
      exact ⟨⟨m+4,by omega⟩,by simp [Ő,show ¬m+4≤ 4 by omega,show m+4≤ 7 by omega]⟩
    · have : m≤ 2:=by omega
      interval_cases m
      · exact ⟨0,by simp [Ő,T.start]⟩
      · exact ⟨8,rfl⟩
      · exact ⟨4,by simpa [Ő,h,o] using (T.stop i).t (T.stop k).s⟩
end Ú
lemma ῰ [Τ V] [Δ V] [Θ J.a] (i : ũ J)
    (U : Φ V) (f : ä 10→ V) (j : Ŭ f) (g : Set.range f=↑U)
    (m : ∀ a b,b∈Ὡ a→ J.a (f a) (f b)) :
    (∀ x∈U,#(J.N x∩U)≤ 3) ∧
    ∀ z,z∉U→ #(J.N z∩U)≤ 1:=by
  constructor
  · intro x E
    obtain ⟨a,rfl⟩ : x∈Set.range f:=g.s ▸ E
    refine (μ (t:=(Ὡ a).toFinset.image f) ?_).t
      (Finset.card_image_le.t (ΰ a))
    intro y o
    simp at o
    obtain ⟨b,rfl⟩ : y∈Set.range f:=g.s ▸ o.2
    refine ϑ.2 ⟨b,List.mem_toFinset.2 ?_,rfl⟩
    by_contra Q
    let ⟨n,M,p,_,L⟩:=῱ a b (λ h↦o.1.ne (ω f h)) Q
    simp at M
    have:=(i _ ((L.route f j m).ş (Ê.edge o.1.s) (by omega)
      (by intro y _ o;simpa [or_comm] using o))).1
    omega
  · intro z R
    by_contra h
    let ⟨x,E,y,o,w⟩:=ĭ.1 (by omega : 1 < #(J.N z∩U))
    simp at E o
    obtain ⟨a,rfl⟩ : x∈Set.range f:=g.s ▸ E.2
    obtain ⟨b,rfl⟩ : y∈Set.range f:=g.s ▸ o.2
    let ⟨n,Q,p,_,L⟩:=῾ a b (λ e↦w (ω f e))
    simp at Q
    let Y:=(L.route f j m).ş (Ê.via o.1.s E.1 w.s) (by omega) (by
      intro v 𝕥 I
      simp at I
      rcases I with rfl|rfl|rfl
      · exact β rfl
      · exact (R (show _∈(U : ς V) by rwa [← g])).e
      · exact α rfl)
    let ⟨𝕤,Z⟩:=i _ Y
    omega
lemma ῷ (i : (J.I A).C) (g : A⊆B)
 (j : ∀ x∈B,x∈A∨∃ y∈A,J.a x y) : (J.I B).C:=by
  let ⟨v⟩:=i.nonempty
  let m : ∀ (y : V) (o : y∈A),
      (J.I B).Reachable ⟨v.1,g v.2⟩ ⟨y,g o⟩:=λ y o↦(i.preconnected v ⟨y,o⟩).map (J.induceHomOfLE g).toHom
  dsimp [SimpleGraph.C]; rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨v.1,g v.2⟩,?_⟩
  rintro ⟨x,z⟩
  rcases j x z with h|⟨y,o,w⟩
  exacts [m x h,(m y o).t (Adj.reachable (induce_adj.2 w.s))]
lemma Ῡ [Δ V] (T : Ú J) {w x y : V}
    (j : x∈T.Á) (i : y∈T.Á) (g : x≠y)
    (o : J.a w x) (m : J.a w y) (S : Φ V) (E : #S < 2) :
    (J.I ((↑(Â w T.Á) : ς V)\↑S)).C:=by
  let N : (S : ς V).Subsingleton:=Finset.card_le_one.1 (by omega)
  refine ῷ (T.conn ↑S N) (λ v M↦⟨η M.1,M.2⟩) ?_
  intro z L
  rcases κ.1 L.1 with rfl|Q
  · by_cases h : x∈S
    exacts [β ⟨y,⟨i,λ R↦g (N h R)⟩,m⟩,β ⟨x,⟨j,h⟩,o⟩]
  · exact α ⟨Q,L.2⟩
lemma Ú.induced [Δ V] {T : Ú J} (m : ũ J) (g : T.IsMin) :
    T.Ind:=by
  intro x w y o h
  by_contra I
  obtain ⟨i,s,E,rfl⟩:=T.Ì.1 w
  obtain ⟨j,t,z,rfl⟩:=T.Ì.1 o
  let p:=(Ê.edge h).mono (B:=T.rim (T.f i s) (T.f j t))
    (by simp [Ú.rim,Set.insert_subset_iff])
  let h:=(T.ů m g E z (by simp) (by simp) p (λ _↦I)).1
  omega
lemma š :
    ∀ (V : Type) [Τ V] [Δ V] (J : Γ V)
      [Θ J.a],
      (∀ v,4≤ J.d v) →
      (∀ S : Φ V,#S < 2→ (J.I ((S : ς V)ᶜ)).C) →
      (∀ n∈({3,4,5,10} : Φ ℕ),n∉J.cL) →
      ∃ U : Φ V,2 < #U ∧
        (∀ S : Φ V,#S < 2 →
          (J.I ((U : ς V)\(S : ς V))).C) ∧
        (∀ v∈U,#(J.N v∩U)≤ 3) ∧
        (∀ v,v∉U→ #(J.N v∩U)≤ 1) ∧
        ∃ x y : (U : ς V),x≠y ∧
          ∃ p : ä 3→ (J.I (U : ς V)).Walk x y,
            (∀ i,(p i).IsPath)∧Ŭ (λ i↦(p i).length % 5):=by
  intro V _ _ J _ 𝕤 L z
  let E : ũ J:=by
    rintro n ⟨v,p,𝕪,rfl⟩
    let 𝕬:=𝕪.three_le_length
    let 𝕫 : p.length∈J.cL:=⟨v,p,𝕪,rfl⟩
    refine ⟨?_,λ h↦z _ (by simp [h]) 𝕫⟩
    by_contra h
    rcases (by omega:p.length=3∨p.length=4∨p.length=5) with e|e|e <;>
      exact z _ (by simp [e]) 𝕫
  have : Ψ V:=by
    let ⟨v⟩:=(L ∅ (by simp)).nonempty
    exact ⟨v.1⟩
  let ⟨T,o⟩:=ῧ 𝕤
  by_cases h : ∃ w,w∉T.Á∧1 < #(J.N w∩T.Á)
  · let ⟨w,𝕦,𝕯⟩:=h
    let ⟨x,g,y,M,Q⟩:=ĭ.1 𝕯
    simp at g M
    obtain ⟨i,s,𝕮,rfl⟩:=T.Ì.1 g.2
    obtain ⟨j,t,𝕭,rfl⟩:=T.Ì.1 M.2
    let p:=(Ê.via g.1.s M.1 Q).mono (B:=T.rim (T.f i s) (T.f j t))
      (by simp [Ú.rim,Set.insert_subset_iff,𝕦])
    obtain ⟨_,Z,rfl,rfl,𝕩,𝕨,𝕬⟩:=T.ů E o 𝕮 𝕭 (by simp) le_rfl p (by omega)
    let ⟨k,Y,R,𝕥⟩:=Ú.third i j Z
    let 𝕧:=𝕬 k Y R
    let ⟨𝕱,𝕰⟩:=῰ E _ _ (T.Ž Z Y R 𝕩 𝕨 𝕧 𝕦)
      (T.ţ 𝕥 𝕩 𝕨 𝕧) (T.Ţ 𝕩 𝕨 𝕧 g.1.s M.1)
    let m:=Finset.subset_insert w T.Á
    exact ⟨Â w T.Á,(T.large E).trans_le (μ m),(Ῡ T g.2 M.2 Q g.1 M.1),𝕱,𝕰,
      (T.Ů E).paths m⟩
  · exact ⟨T.Á,T.large E,λ S 𝕳↦T.conn ↑S (Finset.card_le_one.1 (by omega)),
      λ _ g↦T.deg (T.induced E o) g,λ w 𝕦↦Nat.le_of_not_gt (λ 𝕲↦h ⟨w,𝕦,𝕲⟩),
      (T.Ů E).paths subset_rfl⟩
end Dt
end M1
section M2
namespace DeanK5
open SimpleGraph
variable {V W : Type} {G : Γ V}
def È (G : Γ V) (t : Φ V) (u v : V):=
  ∃ p : G.W u v,∀ a∈p.S,a∈t
def à (G : Γ V) (t : Φ V):=
  ∀ u∈t,∀ v∈t,È G t u v
lemma È.refl {t : Φ V} {u : V} (g : u∈t) : È G t u u :=
  ⟨ώ,λ a h↦by rw [Walk.mem_support_nil_iff] at h;exact h ▸ g⟩
lemma È.s {t : Φ V} {u v : V} (h : È G t u v) : È G t v u:=by
  let ⟨p,g⟩:=h
  exact ⟨p.R,λ a i↦g a (by simpa using i)⟩
lemma È.t {t : Φ V} {u v w : V} (h : È G t u v) (g : È G t v w) :
    È G t u w:=by
  let ⟨p,m⟩:=h
  let ⟨q,j⟩:=g
  refine ⟨p.p q,λ a i↦?_⟩
  rcases (Ϩ p q).1 i with i|i
  exacts [m a i,j a i]
lemma È.adj {t : Φ V} {u v : V} (i : u∈t) (g : v∈t) (h : G.a u v) :
    È G t u v :=
  ⟨Ĥ h ώ,λ a j↦by
    simp only [ŉ,Walk.support_nil,Ι,𝔊,
      or_false] at j
    rcases j with rfl|rfl <;> assumption⟩
lemma È.mono {s t : Φ V} {u v : V} (g : s⊆t) (h : È G s u v) :
    È G t u v:=by
  let ⟨p,i⟩:=h
  exact ⟨p,λ a j↦g (i a j)⟩
lemma È.left_mem {t : Φ V} {u v : V} (h : È G t u v) : u∈t :=
  h.e λ p g↦g u p.start_mem_support
lemma È.right_mem {t : Φ V} {u v : V} (h : È G t u v) : v∈t :=
  h.e λ p g↦g v p.end_mem_support
lemma ὕ {H : Γ W} (f : V→ W) (p : G.W u v)
 (g : ∀ a∈p.S,∀ b∈p.S,G.a a b→ f a=f b∨H.a (f a) (f b)) :
    ∃ q : H.W (f u) (f v),∀ c∈q.S,∃ a∈p.S,f a=c:=by
  induction p with
  | nil=>exact ⟨ώ,λ c i =>
      ⟨_,Walk.start_mem_support _,(Walk.mem_support_nil_iff.1 i).s⟩⟩
  | @cons a b w h p ih =>
    let ⟨q,I⟩:=ih λ x o y E m↦g x (by simp [o]) y (by simp [E]) m
    let j : ∀ c∈q.S,∃ x∈(Ĥ h p).S,f x=c:=λ c i↦by
      obtain ⟨x,o,rfl⟩:=I c i
      exact ⟨x,by simp [o],rfl⟩
    rcases g a (by simp) b (by simp) h with z|z
    · exact ⟨q.copy z.s rfl,λ c i↦j c (by simpa using i)⟩
    · refine ⟨Ĥ z q,λ c i↦?_⟩
      rw [ŉ,Ι] at i
      rcases i with rfl|i
      exacts [⟨a,by simp,rfl⟩,j c i]
lemma È.proj {H : Γ W} (f : V→ W) {s : Φ V}
 {t : Φ W} 
 (i : ∀ a∈s,∀ b∈s,G.a a b→ f a=f b∨H.a (f a) (f b))
 (g : ∀ a∈s,f a∈t) (h : È G s u v) : È H t (f u) (f v):=by
  let ⟨p,j⟩:=h
  let ⟨q,o⟩:=ὕ (H:=H) f p λ a m b z↦i a (j a m) b (j b z)
  refine ⟨q,λ c w↦?_⟩
  obtain ⟨a,m,rfl⟩:=o c w
  exact g a (j a m)
lemma È.map {H : Γ W} (f : G →g H) {s : Φ V}
    {t : Φ W} {u v : V} (i : ∀ a∈s,f a∈t) (h : È G s u v) :
    È H t (f u) (f v) :=
  h.proj f (λ _ _ _ _ j↦β (f.map_adj j)) i
lemma È.ì {H : Γ V} (g : G≤ H) {t : Φ V} {u v : V}
    (h : È G t u v) : È H t u v:=by
  let ⟨p,i⟩:=h
  exact ⟨p.mapLe g,λ a j↦i a (by simpa using j)⟩
lemma ł {t : Φ V} (c : V) (h : ∀ v∈t,È G t c v) : à G t :=
  λ u i v g↦(h u i).s.t (h v g)
lemma à.ì {H : Γ V} (g : G≤ H) {t : Φ V}
    (h : à G t) : à H t :=
  λ u j v i↦(h u j v i).ì g
lemma ſ (t : Φ V) (g : u∈t) :
    ∃ R⊆t,u∈R∧(∀ a∈R,∀ d∈t,G.a a d→ d∈R)∧∀ a∈R,È G t u a:=by
  refine ⟨t.F (È G t u),œ _ _,
    φ.2 ⟨g,È.refl g⟩,λ a j d m i↦?_,
    λ a j↦(φ.1 j).2⟩
  let h:=φ.1 j
  exact φ.2 ⟨m,h.2.t (È.adj h.1 m i)⟩
lemma ᾋ {t : Φ V} (h : ¬ à G t) :
    ∃ R⊆t,R.O∧(∃ v∈t,v∉R)∧∀ a∈R,∀ d∈t,G.a a d→ d∈R:=by
  simp [à,not_forall] at h
  let ⟨u,E,v,z,j⟩:=h
  let ⟨R,w,m,o,g⟩:=ſ (G:=G) t E
  exact ⟨R,w,⟨u,m⟩,⟨v,z,λ i↦j (g v i)⟩,o⟩
lemma Ŋ {C : Φ V} {D : V→ Prop}
    (g : ∀ c∈C,∀ w,G.a c w→ w∈C∨D w) :
    ∀ {u v : V} (p : G.W u v),u∈C→ (∀ a∈p.S,¬ D a) →
      ∀ a∈p.S,a∈C:=by
  intro u v p
  induction p with
  | nil =>
    intro i _ a m
    rw [Walk.mem_support_nil_iff] at m
    exact m ▸ i
  | @cons a b c h p ih =>
    intro i o x j
    let z:=(g a i b h).r (o b (by simp))
    rw [ŉ,Ι] at j
    rcases j with rfl|j
    · exact i
    · grind
lemma ὦ [Δ V] {C : Φ V} {g v : V} (o : ∀ c∈C,∀ w,G.a c w→ w∈C∨w=g)
    {p : G.W g v} (i : p.P) (j : g∉C) (m : v∉C) : ∀ a∈p.S,a∉C:=by
  cases p with
  | nil =>
    intro a z
    rw [Walk.mem_support_nil_iff] at z
    exact z ▸ j
  | cons h q =>
    intro a z E
    rw [Ż] at i
    rw [ŉ,Ι] at z
    rcases z with rfl|z
    · exact j E
    · exact m (Ŋ (D:=(·=g)) o (q.dropUntil a z) E
        (λ y J I↦i.2 (I ▸ q.support_dropUntil_subset_support z J)) _
        (Walk.end_mem_support _))
lemma 𝓣 (f : G ↪g H) :
    ∀ {a b : W} (p : H.W a b) (u v : V),f u=a→ f v=b →
      (∀ c∈p.S,c∈Set.range f) →
      ∃ q : G.W u v,q.L=p.L∧q.S.map f=p.S:=by
  intro a b p
  induction p with
  | nil =>
    intro u v i j _
    obtain rfl : u=v:=f.injective (i.t j.s)
    exact ⟨ώ,rfl,by simp [i]⟩
  | @cons a c b h p ih =>
    intro u v i j m
    obtain ⟨t,rfl⟩:=m c (by simp)
    let ⟨q,z,w⟩:=ih t v rfl j λ x o↦m x (by simp [o])
    subst i
    exact ⟨Ĥ (f.map_adj_iff.1 h) q,by simp [z],by simp [w]⟩
lemma Ϸ (S : V→ Prop) :
    ∀ {u v : V} (p : G.W u v),S v→ ∃ r,S r∧∃ q : G.W u r,
      (∀ t∈q.S,t∈p.S)∧(∀ t∈q.S,S t→ t=r) ∧
      (p.P→ q.P):=by
  intro u v p
  induction p with
  | nil=>exact λ hv=>⟨_,hv,ώ,λ t g=>g,λ t g _=>by simpa using g,
      λ _↦Walk.IsPath.nil⟩
  | @cons a b c h p ih =>
    intro J
    by_cases w : S a
    · exact ⟨a,w,ώ,λ t g↦by simp_all,λ t g _↦by simpa using g,
        λ _↦Walk.IsPath.nil⟩
    let ⟨r,E,q,o,j,i⟩:=ih J
    refine ⟨r,E,Ĥ h q,λ t g↦?_,λ t g z↦?_,λ m↦?_⟩
    · rw [ŉ,Ι] at g ⊢
      exact g.imp_right (o t)
    · rw [ŉ,Ι] at g
      rcases g with rfl|g
      exacts [Ĝ z w,j t g z]
    · rw [Ż] at m ⊢
      exact ⟨i m.1,λ I↦m.2 (o a I)⟩
lemma Ὶ {s : Φ V} (h : (G.I (s : ς V)).C) :
    à G s:=by
  intro u m v j
  let ⟨p⟩:=h ⟨u,m⟩ ⟨v,j⟩
  let e : G.I (s : ς V) ↪g G:=Embedding.induce _
  refine ⟨p.map e.toHom,λ a o↦?_⟩
  let i : a∈(p.map e.toHom).S:=o
  rw [ύ,ᾖ] at i
  obtain ⟨b,-,rfl⟩:=i
  exact b.2
lemma ᾐ (g : s.O) (h : à G s) :
    (G.I (s : ς V)).C:=by
  let ⟨c,j⟩:=g
  let i : ∀ v : (s : ς V),(G.I (s : ς V)).Reachable ⟨c,j⟩ v:=λ v↦by
    let ⟨p,m⟩:=h c j v.1 v.2
    exact ⟨p.induce _ λ a o↦Ϗ.2 (m a o)⟩
  have : Ψ (s : ς V):=⟨⟨c,j⟩⟩
  exact ⟨λ u v↦(i u).s.t (i v)⟩
lemma ϶ [Τ V] (h : 2 < Fintype.card V) (u v : V) : ∃ w,w≠u∧w≠v:=by
  obtain ⟨w,-,g⟩:=ŀ (s:={u,v})
    (t:=Υ) (by rw [ś];exact lt_of_le_of_lt ϓ h)
  simp at g
  exact ⟨w,g.1,g.2⟩
lemma Ὥ [Τ V] {i g : ℕ} (j : i≤ g) (h : Þ G g) : Þ G i :=
  ⟨lt_of_le_of_lt j h.1,λ S m↦h.2 S (lt_of_lt_of_le m j)⟩
lemma Í [Τ V] [Δ V] {k : ℕ} :
    Þ G k↔k < Fintype.card V∧∀ S : Φ V,#S < k→ à G Sᶜ:=by
  refine and_congr_right λ m↦forall_congr' λ S↦imp_congr_right λ j↦?_
  let i : ((Sᶜ : Φ V) : ς V)=(S : ς V)ᶜ:=Finset.coe_compl S
  constructor
  · intro h
    apply Ὶ
    rwa [i]
  · intro h
    let g : (Sᶜ : Φ V).O:=by
      by_contra g
      rw [Ŵ,Finset.compl_eq_empty_iff] at g
      rw [g,ś] at j
      omega
    rw [← i]
    exact ᾐ g h
lemma Ð [Τ V] [Δ V] :
    Þ G 2↔2 < Fintype.card V∧∀ w,à G (Υ.erase w):=by
  rw [Í]
  refine and_congr_right λ m↦⟨λ h w↦?_,λ h S z↦?_⟩
  · have:=h {w} (by simp)
    rwa [Finset.compl_singleton] at this
  · rcases (by omega : #S=0∨#S=1) with j|o
    · rw [Finset.card_eq_zero] at j
      subst j
      intro u _ v _
      let ⟨w,i,g⟩:=϶ m u v
      exact (h w u (by simp [i.s]) v (by simp [g.s])).mono (by simp)
    · obtain ⟨w,rfl⟩:=Finset.card_eq_one.1 o
      rw [Finset.compl_singleton]
      exact h w
lemma Ş [Τ V] : Þ G 1↔1 < Fintype.card V∧G.C:=by
  rw [Í]
  refine and_congr_right λ j↦⟨λ h↦?_,λ h S i↦?_⟩
  · let g:=h ∅ (by simp)
    rw [Finset.compl_empty] at g
    have : Ψ V:=Fintype.card_pos_iff.1 (by omega)
    exact ⟨λ u v↦(g u (by simp) v (by simp)).e λ p _↦⟨p⟩⟩
  · rw [Nat.lt_one_iff,Finset.card_eq_zero] at i
    subst i
    intro u _ v _
    let ⟨p⟩:=h.preconnected u v
    exact ⟨p,by simp⟩
lemma ἰ [Τ V] (h : Þ G 2) : G.C :=
  (Ş.1 (Ὥ (by omega) h)).2
lemma ϸ [Τ V] [Δ V] [Θ G.a] {k : ℕ}
    (h : Þ G k) (v : V) : k≤ G.d v:=by
  by_contra i
  rw [not_le] at i
  let ⟨E,o⟩:=Í.1 h
  let z : #(G.N v) < k:=by rwa [Λ]
  obtain ⟨w,-,g⟩:=ŀ
    (s:=Â v (G.N v)) (t:=Υ)
    (by rw [ś];exact lt_of_le_of_lt (Ÿ _ _) (by omega))
  rw [κ,not_or] at g
  let ⟨p,j⟩:=o _ z v (by simp) w (χ.2 g.2)
  cases p with
  | nil=>exact g.1 rfl
  | cons ha q =>
    exact χ.1 (j _ (by simp)) ((G.m v _).2 ha)
lemma 𝔆 [Τ V] [Τ W] {H : Γ W} (f : G →g H)
 (i : Function.Bijective f) (h : Þ G k) : Þ H k:=by
  let ⟨z,w⟩:=Í.1 h
  refine Í.2 ⟨by rw [← Fintype.card_of_bijective i];exact z,
    λ S I u o v m↦?_⟩
  obtain ⟨u,rfl⟩:=i.2 u
  obtain ⟨v,rfl⟩:=i.2 v
  let E : #(Υ.F λ a↦f a∈S) < k :=
    lt_of_le_of_lt (Ἑ f (λ a j↦by simpa using j)
      i.1.injOn) I
  exact (w _ E u (by simpa using o) v (by simpa using m)).map f
    (λ a j↦by simpa using j)
lemma 𝓭 [Τ V] [Τ W] {H : Γ W} (e : G ≃g H) 
 (h : Þ G k) : Þ H k :=
  𝔆 e.toHom e.bijective h
lemma 𝔄 [Τ V] [Δ V] {k r : ℕ} (T : Φ V)
    (g : #T≤ r) (h : Þ G (k+r)) : Þ (G.I ((T : ς V)ᶜ)) k:=by
  let ⟨Z,R⟩:=Í.1 h
  refine Í.2 ⟨?_,λ S 𝕤 u Q v N↦?_⟩
  · let L : Fintype.card (T : ς V)=#T:=by simp
    rw [Fintype.card_compl_set,L]
    omega
  let j : #(T∪S.image ĸ) < k+r :=
    lt_of_le_of_lt (Ἐ _ _) (by
      have:=Finset.card_image_le (s:=S) (f:=ĸ)
      omega)
  let i : ∀ a : ((T : ς V)ᶜ : ς V),a∉S→ a.1∉T∪S.image ĸ:=by
    intro a w o
    rcases υ.1 o with o|o
    · exact a.2 o
    · let ⟨b,U,E⟩:=ϑ.1 o
      exact w (ψ E ▸ U)
  let ⟨p,M⟩:=R _ j u.1 (χ.2 (i u (χ.1 Q)))
    v.1 (χ.2 (i v (χ.1 N)))
  let z : ∀ a∈p.S,a∈((T : ς V)ᶜ):=λ a w Y ↦
    χ.1 (M a w) (Ĺ _ Y)
  refine ⟨p.induce _ z,λ a w↦?_⟩
  let m:=w
  dsimp [Walk.S] at m; rw [Walk.support_induce,List.mem_attachWith] at m
  refine χ.2 λ J↦χ.1 (M _ m) ?_
  exact Ŏ _ (἖ _ J)
lemma 𝓲 [Τ V] [Δ V] [Θ G.a] 
 (h : Þ G k) {Q U : Φ V} (o : Q.O) (j : U.O) (i : ý Q U)
 (g : ∀ q∈Q,∀ u∈U,¬ G.a q u) :
    k≤ #((Q.biUnion λ q↦G.N q)\Q):=by
  by_contra E
  rw [not_le] at E
  let ⟨q,Y⟩:=o
  let ⟨u,R⟩:=j
  let J : u∈((Q.biUnion λ q↦G.N q)\Q)ᶜ:=χ.2 λ M↦by
    let ⟨Z,L,I⟩:=Finset.mem_biUnion.1 (ζ.1 M).1
    exact g Z L u R ((G.m _ _).1 I)
  let ⟨p,𝕥⟩:=(Í.1 h).2 _ E q
    (χ.2 λ M↦(ζ.1 M).2 Y) u J
  let 𝕨 : ∀ c∈Q,∀ w,G.a c w→ w∈Q∨w∈(Q.biUnion λ q↦G.N q)\Q :=
    λ c 𝕦 w 𝕤↦by
      by_cases z : w∈Q
      · exact α z
      · exact β (ζ.2
          ⟨Finset.mem_biUnion.2 ⟨c,𝕦,(G.m _ _).2 𝕤⟩,z⟩)
  have:=Ŋ 𝕨 p Y (λ a 𝕧↦χ.1 (𝕥 a 𝕧)) u p.end_mem_support
  exact δ.1 i this R
lemma 𝔁 (o : G.C) {Q S : Φ V} (m : Q.O) (j : S.O)
    (i : ý Q S) (g : ∀ q∈Q,∀ w,G.a q w→ w∈Q∨w∈S) :
    ∃ q∈Q,∃ s∈S,G.a q s:=by
  let ⟨q,J⟩:=m
  let ⟨s,I⟩:=j
  let ⟨p⟩:=o.preconnected q s
  obtain ⟨d,-,z,E⟩ :=
    p.exists_boundary_dart (Q : ς V) J λ h↦δ.1 i h I
  exact ⟨d.fst,z,d.snd,(g _ z _ d.adj).l E,d.adj⟩
def Ķ (G : Γ V) (Z : Φ V) : Γ (Ξ V) where
  Adj a b:=match a,b with
    | some u,some v=>G.a u v
    | none,some v=>v∈Z
    | some u,none=>u∈Z
    | none,none=>False
  symm:=⟨by
    rintro (_|a) (_|b) h
    exacts [h,h,h,h.s]⟩
  loopless:=⟨by
    rintro (_|a) h
    exacts [h,G.irrefl h]⟩
@[simp] theorem ϥ {Z : Φ V} {u v : V} :
    (Ķ G Z).a (Ö u) (Ö v)↔G.a u v:=Iff.rfl
@[simp] theorem ź {Z : Φ V} {v : V} :
    (Ķ G Z).a ę (Ö v)↔v∈Z:=Iff.rfl
@[simp] theorem Ź {Z : Φ V} {v : V} :
    (Ķ G Z).a (Ö v) ę↔v∈Z:=Iff.rfl
@[simp] theorem Ė {Z : Φ V} : ¬ (Ķ G Z).a ę ę:=id
instance [Δ V] [Θ G.a] (Z : Φ V) :
    Θ (Ķ G Z).a:=λ a b ↦
  match a,b with
  | some u,some v=>inferInstanceAs (Decidable (G.a u v))
  | none,some v=>inferInstanceAs (Decidable (v∈Z))
  | some u,none=>inferInstanceAs (Decidable (u∈Z))
  | none,none=>inferInstanceAs (Decidable False)
def ἑ (G : Γ V) (Z : Φ V) : G ↪g Ķ G Z where
  toFun:=some
  inj':=Option.some_injective V
  map_rel_iff':=Iff.rfl
@[simp] theorem ἳ {Z : Φ V} : ⇑(ἑ G Z)=some:=rfl
lemma 𝔃 [Τ V] [Δ V] [Θ G.a] (Z : Φ V)
    (v : V) : (Ķ G Z).d (Ö v)=G.d v+if v∈Z then 1 else 0:=by
  change (Ķ G Z).degree (Ö v) = G.degree v + _; rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree,
    neighborFinset_eq_filter,neighborFinset_eq_filter,Finset.card_filter,Finset.card_filter,
    Fintype.sum_option]
  simp [add_comm]
lemma ᾊ [Δ V] (s : Φ V) (g : 2 < #s)
    (h : ∀ w∈s,à G (s.erase w)) : Þ (G.I (s : ς V)) 2:=by
  refine Ð.2 ⟨by simpa using g,λ w u J v E↦?_⟩
  let ⟨p,z⟩:=h w.1 w.2 u.1
    (ε.2 ⟨λ j↦ν J (ψ j),u.2⟩) v.1
    (ε.2 ⟨λ j↦ν E (ψ j),v.2⟩)
  let m : ∀ a∈p.S,a∈(s : ς V):=λ a o ↦
    Ϗ.2 (ο (z a o))
  refine ⟨p.induce _ m,λ a o↦?_⟩
  let i:=o
  dsimp [Walk.S] at i; rw [Walk.support_induce,List.mem_attachWith] at i
  exact ε.2
    ⟨λ j↦ν (z _ i) (ω ĸ j),Ħ _⟩
lemma 𝓁 (s : ς V) (h : x∈s) (g : y∈s) :
    (G ⊔ edge x y).I s=G.I s ⊔ edge ⟨x,h⟩ ⟨y,g⟩:=by
  ext a b
  simp [edge_adj,Subtype.ext_iff]
lemma Ε [Δ V] (g : x≠y)
 (m : 2 < #s) (h : ∀ w∈s,à (G ⊔ edge x y) (s.erase w)) (j : x∈s)
 (i : y∈s) : ą (G.I (s : ς V)) ⟨x,j⟩ ⟨y,i⟩ :=
  ⟨λ o↦g (ω ĸ o),by
    rw [← 𝓁]
    exact ᾊ s m h⟩
def ı (G : Γ V) (u v : V) : Γ V:=G\edge u v
lemma ă [Τ V] {x y : V} : ą (ı G x y) x y↔ą G x y:=by
  unfold ą ı
  rw [sdiff_sup_self]
lemma Ϲ {x y : V} {t : Φ V} {u v : V} (g : x∉t∨y∉t)
    (h : È (G ⊔ edge x y) t u v) : È G t u v :=
  h.proj (H:=G) id (λ a j b m i↦by
    simp [sup_adj,edge_adj] at i
    rcases i with i|⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,-⟩
    · exact β i
    · exact (g.e (λ h↦h j) (λ h↦h m)).e
    · exact (g.e (λ h↦h m) (λ h↦h j)).e) (λ a j↦j)
lemma 𝓤 [Τ V] [Δ V] {x y : V} (h : ą G x y) :
    G.C:=by
  let ⟨E,w⟩:=Ð.1 h.2
  let o : ∀ a,a≠y→ G.Reachable a x:=λ a m ↦
    (Ϲ (β (ò y _))
      (w y a (by simp [m]) x (by simp [h.1]))).e λ p _↦⟨p⟩
  let z : ∀ a,a≠x→ G.Reachable a y:=λ a m ↦
    (Ϲ (α (ò x _))
      (w x a (by simp [m]) y (by simp [h.1.s]))).e λ p _↦⟨p⟩
  let ⟨t,j,i⟩:=϶ E x y
  have : Ψ V:=⟨x⟩
  let g : ∀ a,G.Reachable a x:=λ a ↦
    if hay : a=y then hay ▸ ((o t i).s.t (z t j)).s else o a hay
  exact ⟨λ a b↦(g a).t (g b).s⟩
def Η (G : Γ V) (B : Φ V) (b : V):=
  b∈B∧2≤ #B∧(∀ v∈B,v≠b→ ∀ w,G.a v w→ w∈B) ∧
    (2=#B∨Þ (G.I (B : ς V)) 2)
lemma ῐ [Δ V] {B : Φ V} {b : V} (g : Η G B b) :
    ∀ c∈B.erase b,∀ d,G.a c d→ d∈B.erase b∨d=b:=λ c i d m↦by
  let j:=g.2.2.1 c (ο i) (ν i) d m
  by_cases h : d=b
  · exact β h
  · grind
lemma ᾒ [Δ V] :
    ∀ (C : Φ V) (b : V),b∉C→ C.O →
      (∀ c∈C,∀ w,G.a c w→ w∈C∨w=b) →
      ∃ B b',Η G B b'∧B.erase b'⊆C∧b'∈Â b C:=by
  intro C
  induction C using Finset.strongInduction with
  | H C ih =>
  intro b 𝕯 𝕫 Y
  let 𝕲 : #(Â b C)=#C+1:=τ 𝕯
  let 𝕱:=𝕫.card_pos
  by_cases h : ∀ w∈Â b C,à G ((Â b C).D w)
  · refine ⟨Â b C,b,⟨θ b C,by omega,λ v 𝕰 𝕩 w N↦?_,?_⟩,
      by rw [Finset.erase_insert 𝕯],θ b C⟩
    · rcases Y v ((κ.1 𝕰).l 𝕩) w N with j|rfl
      exacts [η j,θ _ _]
    · by_cases 𝕴 : #C=1
      exacts [α (by omega),β (ᾊ _ (by omega) h)]
  simp only [not_forall] at h
  let ⟨w,N,Z⟩:=h
  let ⟨R,L,𝕤,⟨v,𝕨,𝕪⟩,hRcl⟩:=ᾋ Z
  let m : ∀ a∈(Â b C).D w,a≠b→ a∈C:=λ a J 𝕮 ↦
    (κ.1 (ο J)).l 𝕮
  let U : ∀ c∈C,∀ d,G.a c d→ d≠w→ d∈(Â b C).D w:=λ c o d E i ↦
    ε.2 ⟨i,by
      rcases Y c o d E with j|rfl
      exacts [η j,θ _ _]⟩
  suffices key : ∃ P ⊂ C,w∉P∧P.O∧∀ c∈P,∀ d,G.a c d→ d∈P∨d=w by
    let ⟨P,M,𝕧,𝕥,𝕦⟩:=key
    let ⟨B,b',𝕳,g,𝕭⟩:=ih P M w 𝕧 𝕥 𝕦
    refine ⟨B,b',𝕳,g.t M.subset,?_⟩
    rcases κ.1 𝕭 with rfl|j
    exacts [N,η (M.subset j)]
  by_cases I : b∈R
  · let z : w≠b:=by
      rintro rfl
      exact ò w _ (L I)
    let g : (Â b C).D w\R⊆C:=λ a J↦m a (ζ.1 J).1
      λ j↦(ζ.1 J).2 (j ▸ I)
    refine ⟨_,(Finset.ssubset_iff_of_subset g).2 ⟨w,hmem' N z,λ j ↦
      ò w _ (ζ.1 j).1⟩,λ j ↦
      ò w _ (ζ.1 j).1,⟨v,ζ.2 ⟨𝕨,𝕪⟩⟩,
      λ c o d E↦?_⟩
    by_cases i : d=w
    · exact β i
    · refine α (ζ.2 ⟨U c (g o) d E i,λ 𝕬↦?_⟩)
      exact (ζ.1 o).2 (hRcl d 𝕬 c (ζ.1 o).1 E.s)
  · let g : R⊆C:=λ a J↦m a (L J) λ j↦I (j ▸ J)
    let Q : ∃ a∈C,a∉R:=by grind
    refine ⟨R,(Finset.ssubset_iff_of_subset g).2 Q,
      λ j↦ò w _ (L j),𝕤,λ c o d E↦?_⟩
    by_cases i : d=w
    exacts [β i,α (hRcl c o d (U c (g o) d E i) E)]
where
  hmem' {C : Φ V} {b w : V} (N : w∈Â b C) (z : w≠b) : w∈C :=
    (κ.1 N).l z
lemma 𝔅 [Τ V] [Δ V] (h : G.C)
    (g : 2 < Fintype.card V) (i : ¬ Þ G 2) :
    ∃ B₁ b₁ B₂ b₂,Η G B₁ b₁∧Η G B₂ b₂ ∧
      ý (B₁.erase b₁) (B₂.erase b₂)∧b₁∉B₂.erase b₂∧b₂∉B₁.erase b₁ ∧
      ∃ P : G.W b₁ b₂,P.P∧∀ a∈P.S,a∉B₁.erase b₁∧a∉B₂.erase b₂:=by
  let ⟨w,𝕯⟩ : ∃ w,¬ à G (Υ.D w):=by
    by_contra L
    simp at L
    exact i (Ð.2 ⟨g,L⟩)
  let ⟨R,𝕫,Y,⟨v,𝕥,𝕦⟩,hRcl⟩:=ᾋ 𝕯
  let N : w∉R:=λ M↦ò w _ (𝕫 M)
  let U : ∀ c∈R,∀ d,G.a c d→ d∈R∨d=w:=λ c g d 𝕨↦by
    by_cases I : d=w
    · exact β I
    · exact α (hRcl c g d (by simp [I]) 𝕨)
  let Q : ∀ c∈Υ.D w\R,∀ d,G.a c d →
      d∈Υ.D w\R∨d=w:=λ c g d 𝕨↦by
    by_cases I : d=w
    · exact β I
    · exact α (ζ.2 ⟨by simp [I],λ 𝕧 ↦
        (ζ.1 g).2 (hRcl d 𝕧 c (ζ.1 g).1 𝕨.s)⟩)
  let ⟨B₁,b₁,𝕤,o,𝕪⟩:=ᾒ R w N Y U
  let ⟨B₂,b₂,Z,m,𝕩⟩:=ᾒ _ w
    (λ M↦ò w _ (ζ.1 M).1)
    ⟨v,ζ.2 ⟨𝕥,𝕦⟩⟩ Q
  let j : ý R (Υ.D w\R):=Finset.disjoint_sdiff
  let E : b₁∉B₂.D b₂:=λ M↦by
    let J:=m M
    rcases κ.1 𝕪 with rfl|𝕬
    exacts [ò b₁ _ (ζ.1 J).1,δ.1 j 𝕬 J]
  let z : b₂∉B₁.D b₁:=λ M↦by
    let J:=o M
    rcases κ.1 𝕩 with rfl|𝕬
    exacts [N J,Š.1 j 𝕬 J]
  let ⟨P,𝕭⟩:=(h.preconnected b₁ b₂).exists_isPath
  refine ⟨B₁,b₁,B₂,b₂,𝕤,Z,Disjoint.mono o m j,E,z,P,𝕭,
    λ a 𝕮↦⟨ὦ (ῐ 𝕤) 𝕭 (ò _ _) z a 𝕮,
      ὦ (ῐ Z) 𝕭.R (ò _ _) E a
        (by simpa using 𝕮)⟩⟩
def ἅ (G : Γ V) (b : V):=
  ∃ u v,u≠b∧v≠b∧∀ p : G.W u v,b∈p.S
lemma ῗ [Τ V] [Δ V] (g : 2 < Fintype.card V)
    (h : ¬ Þ G 2) : ∃ b,ἅ G b:=by
  by_contra i
  refine h (Ð.2 ⟨g,λ w u m v j↦?_⟩)
  by_contra o
  refine i ⟨w,u,v,ν m,ν j,λ p↦?_⟩
  by_contra z
  exact o ⟨p,λ a E↦ε.2 ⟨λ I↦z (I ▸ E),Ħ a⟩⟩
lemma ῁ [Τ V] [Δ V] {x y b : V} (h : ą G x y)
    (J : b≠x) (E : b≠y) {C : Φ V} (i : x∈C) (o : y∉C) (j : b∉C)
    (z : ∀ c∈C,∀ w,G.a c w→ w∈C∨w=b) (g : à G C) (M : C≠{x})
    (m : x∈Â b C) (L : b∈Â b C) :
    ą (G.I ((Â b C : Φ V) : ς V)) ⟨x,m⟩ ⟨b,L⟩:=by
  obtain ⟨-,𝕪⟩:=Ð.1 h.2
  let U : 2 < #(Â b C):=by
    rw [τ j]
    have : 1 < #C:=by
      by_contra 𝕧
      exact M (Ὤ.2
        ⟨i,λ a Q↦Finset.card_le_one.1 (by omega) a Q x i⟩)
    omega
  let 𝕤 : y∉Â b C:=by simp [E.s,o]
  let Z : ∀ a d,G.a a d→ a∈Â b C→ d∉Â b C→ a=b:=λ a d N Q Y↦by
    rcases κ.1 Q with rfl|𝕥
    · rfl
    · rcases z a 𝕥 d N with 𝕧|rfl
      exacts [Ĝ (η 𝕧) Y,Ĝ (θ _ _) Y]
  refine Ε J.s U (λ w 𝕫↦?_) m L
  by_cases R : w=b
  · subst R
    rw [Finset.erase_insert j]
    exact g.ì le_sup_left
  refine ł b λ v 𝕦↦?_
  let 𝕩:=𝕪 w b (by simp [Ġ R]) v (by simp [ν 𝕦])
  have 𝕨:=𝕩.proj (H:=G ⊔ edge x b) (t:=(Â b C).D w)
    (λ a↦if a∈Â b C then a else b)
    (λ a _ d _ N↦?_) (λ a Q↦?_)
  · rwa [if_pos (θ b C),if_pos (ο 𝕦)] at 𝕨
  · simp [sup_adj,edge_adj] at N
    rcases N with N|⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,-⟩
    · split_ifs with Q Y Y
      · exact β (α N)
      · exact α (Z a d N Q Y)
      · exact α (Z d a N.s Y Q).s
      · exact α rfl
    · rw [if_pos m,if_neg 𝕤]
      exact β (β (by grind))
    · rw [if_pos m,if_neg 𝕤]
      exact β (β (by grind))
  · split_ifs with ha'
    exacts [ε.2 ⟨ν Q,ha'⟩,ε.2 ⟨Ġ R,θ b C⟩]
lemma ῍ [Τ V] [Δ V] {x y b : V} (h : ą G x y)
    (g : ἅ G b) :
    b≠x∧b≠y∧∃ Cx Cy : Φ V,x∈Cx∧y∈Cy∧b∉Cx∧b∉Cy ∧
      ý Cx Cy∧(∀ a,a≠b→ a∈Cx∨a∈Cy) ∧
      (∀ c∈Cx,∀ w,G.a c w→ w∈Cx∨w=b) ∧
      (∀ c∈Cy,∀ w,G.a c w→ w∈Cy∨w=b)∧à G Cx∧à G Cy ∧
      (Cx={x}∨∀ (h₁ : x∈Â b Cx) (h₂ : b∈Â b Cx),
        ą (G.I ((Â b Cx : Φ V) : ς V)) ⟨x,h₁⟩ ⟨b,h₂⟩) ∧
      (Cy={y}∨∀ (h₁ : b∈Â b Cy) (h₂ : y∈Â b Cy),
        ą (G.I ((Â b Cy : Φ V) : ς V)) ⟨b,h₁⟩ ⟨y,h₂⟩):=by
  let ⟨𝕹,𝕸,𝕧,𝕦,𝕬⟩:=g
  obtain ⟨-,𝖀⟩:=Ð.1 h.2
  set t:=Υ.D b with ht
  let i : ∀ a,a≠b→ a∈t:=λ a 𝕩↦ε.2 ⟨𝕩,Ħ a⟩
  let j : ¬ È G t 𝕹 𝕸:=λ ⟨p,𝕰⟩↦ò b _ (𝕰 b (𝕬 p))
  let L : b≠x:=by
    rintro rfl
    exact j (Ϲ (α (ò _ _))
      (𝖀 b 𝕹 (i _ 𝕧) 𝕸 (i _ 𝕦)))
  let M : b≠y:=by
    rintro rfl
    exact j (Ϲ (β (ò _ _))
      (𝖀 b 𝕹 (i _ 𝕧) 𝕸 (i _ 𝕦)))
  let E : ∀ a∈t,È G t a x∨È G t a y:=λ a 𝕩↦by
    let ⟨p,𝕰⟩:=𝖀 b a 𝕩 x (i _ L.s)
    obtain ⟨r,𝖉,q,𝕾,𝕯,-⟩:=Ϸ (λ z↦z=x∨z=y) p (α rfl)
    let ⟨𝖇,𝕿⟩:=ὕ (H:=G) id q λ 𝖎 𝖄 𝖍 𝖁 o↦by
      simp at o
      rcases o with o|o
      · exact β o
      · rw [edge_adj] at o
        obtain ⟨𝖆,-⟩:=o
        let 𝖌:=𝕯 𝖎 𝖄 (by rcases 𝖆 with ⟨rfl,-⟩|⟨rfl,-⟩ <;> simp)
        let 𝖋:=𝕯 𝖍 𝖁 (by rcases 𝖆 with ⟨-,rfl⟩|⟨-,rfl⟩ <;> simp)
        exact α (𝖌.t 𝖋.s)
    let J : È G t a r:=⟨𝖇,λ z 𝕼↦by
      obtain ⟨𝖅,𝕻,rfl⟩:=𝕿 z 𝕼
      exact 𝕰 𝖅 (𝕾 𝖅 𝕻)⟩
    rcases 𝖉 with rfl|rfl
    exacts [α J,β J]
  let 𝕱 : ¬ È G t x y:=λ 𝕽↦j (by
    let 𝕫 : ∀ a∈t,È G t a x:=λ a 𝕩 ↦
      (E a 𝕩).e id λ 𝕪↦𝕪.t 𝕽.s
    exact (𝕫 𝕹 (i _ 𝕧)).t (𝕫 𝕸 (i _ 𝕦)).s)
  let N : ∀ r,r≠b→ r∈t.F (È G t r)∧b∉t.F (È G t r) ∧
      (∀ c∈t.F (È G t r),∀ w,G.a c w→ w∈t.F (È G t r)∨w=b) ∧
      à G (t.F (È G t r)):=by
    intro r 𝕭
    set C:=t.F (È G t r) with hC
    let 𝕮 : r∈C:=φ.2 ⟨i _ 𝕭,È.refl (i _ 𝕭)⟩
    let 𝕴 : ∀ c∈C,∀ w,G.a c w→ w∈C∨w=b:=λ c 𝖊 w 𝖈↦by
      by_cases 𝕥 : w=b
      · exact β 𝕥
      · let 𝕵:=φ.1 𝖊
        exact α (φ.2
          ⟨i _ 𝕥,𝕵.2.t (È.adj 𝕵.1 (i _ 𝕥) 𝖈)⟩)
    refine ⟨𝕮,λ 𝕪↦ò b _ (φ.1 𝕪).1,𝕴,
      ł r λ a 𝕩↦?_⟩
    let ⟨p,𝕰⟩:=(φ.1 𝕩).2
    exact ⟨p,Ŋ (D:=(·=b)) 𝕴 p 𝕮
      (λ z 𝕼 𝕺↦ò b _ (𝕺 ▸ 𝕰 z 𝕼))⟩
  let ⟨𝕤,Y,R,𝕳⟩:=N x L.s
  let ⟨Z,U,Q,𝕲⟩:=N y M.s
  let m : ý (t.F (È G t x)) (t.F (È G t y)) :=
    δ.2 λ a 𝖃 𝖂 ↦
      𝕱 ((φ.1 𝖃).2.t (φ.1 𝖂).2.s)
  refine ⟨L,M,_,_,𝕤,Z,Y,U,m,λ a 𝕨↦?_,R,Q,𝕳,𝕲,
    ?_,?_⟩
  · rcases E a (i _ 𝕨) with 𝕪|𝕪
    exacts [α (φ.2 ⟨i _ 𝕨,𝕪.s⟩),β (φ.2 ⟨i _ 𝕨,𝕪.s⟩)]
  · by_cases 𝕷 : t.F (È G t x)={x}
    · exact α 𝕷
    · exact β λ h₁ h₂↦῁ h L M 𝕤
        (Š.1 m Z) Y R 𝕳 𝕷 h₁ h₂
  · by_cases 𝕶 : t.F (È G t y)={y}
    · exact α 𝕶
    · exact β λ h₁ h₂↦ἡ (῁ (ἡ h) M L Z
        (δ.1 m 𝕤) U Q 𝕲 𝕶 h₂ h₁)
section Boundary
variable {Q : Γ W} {A₁ A₂ : Φ W}
lemma Ō (i : ä 2) : i=0∨i=1:=by grind
def ť (A₁ A₂ : Φ W) (i : ä 2) : Φ W:=if i=0 then A₁ else A₂
@[simp] theorem Ť : ť A₁ A₂ 0=A₁:=by simp [ť]
@[simp] theorem ŵ : ť A₁ A₂ 1=A₂:=by simp [ť]
def Ě (Q : Γ W) (A₁ A₂ : Φ W) : Γ (ä 2 ⊕ W) where
  Adj a b:=match a,b with
    | Sum.inr u,Sum.inr v=>Q.a u v
    | Sum.inl i,Sum.inr u=>u∈ť A₁ A₂ i
    | Sum.inr u,Sum.inl i=>u∈ť A₁ A₂ i
    | Sum.inl _,Sum.inl _=>False
  symm:=⟨by
    rintro (i|u) (j|v) h
    exacts [h,h,h,h.s]⟩
  loopless:=⟨by
    rintro (i|u) h
    exacts [h,Q.irrefl h]⟩
@[simp] theorem ἴ {u v : W} :
    (Ě Q A₁ A₂).a (ō u) (ō v)↔Q.a u v:=Iff.rfl
@[simp] theorem Ϥ {i : ä 2} {u : W} :
    (Ě Q A₁ A₂).a (ĥ i) (ō u)↔u∈ť A₁ A₂ i:=Iff.rfl
@[simp] theorem ϣ {i : ä 2} {u : W} :
    (Ě Q A₁ A₂).a (ō u) (ĥ i)↔u∈ť A₁ A₂ i:=Iff.rfl
@[simp] theorem ő {i j : ä 2} :
    ¬ (Ě Q A₁ A₂).a (ĥ i) (ĥ j):=id
lemma Ἓ {H : Γ (ä 2 ⊕ W)} (i : Ě Q A₁ A₂≤ H)
    {s : Φ W} {t : Φ (ä 2 ⊕ W)} {u v : W} (g : ∀ a∈s,ō a∈t)
    (h : È Q s u v) : È H t (ō u) (ō v) :=
  h.proj ō (λ _ _ _ _ j↦β (i j)) g
lemma ᾭ [Τ W] [Δ W] {H : Γ (ä 2 ⊕ W)}
    (g : Ě Q A₁ A₂≤ H) (z : Q.C) (m : A₁.O)
    (h : A₂.O)
    (o : ∀ w : W,È H (Υ.erase (ō w)) (ĥ 0) (ĥ 1) ∧
      ∀ u,u≠w→ È H (Υ.erase (ō w)) (ĥ 0) (ō u)) :
    Þ H 2:=by
  let ⟨a₁,J⟩:=m
  let ⟨a₂,I⟩:=h
  have L : ∀ u v : W,È Q Υ u v:=λ u v ↦
    (z.preconnected u v).e λ p↦⟨p,by simp⟩
  refine Ð.2 ⟨?_,λ w↦?_⟩
  · rw [Fintype.card_sum,Fintype.card_fin]
    have:=Fintype.card_pos_iff.2 ⟨a₁⟩
    omega
  have root : ∀ i j : ä 2,i≠j→ ∀ a∈ť A₁ A₂ j,
      à H (Υ.D (ĥ i)):=λ i j E a U↦by
    have N : (ĥ j : ä 2 ⊕ W)∈Υ.D (ĥ i):=by simp [Ġ E]
    refine ł (ĥ j) λ v M↦?_
    rcases v with k|u
    · have R : k=j:=by
        rcases Ō i with rfl|rfl <;> rcases Ō j with rfl|rfl <;>
          rcases Ō k with rfl|rfl <;> simp_all
      subst R
      exact È.refl N
    · exact (È.adj N (by simp) (g (show (Ě Q A₁ A₂).a (ĥ j)
        (ō a) from U))).t
        (Ἓ g (λ _ _↦by simp) (L a u))
  rcases w with i|w
  · rcases Ō i with rfl|rfl
    exacts [root 0 1 (by simp) a₂ (by simpa using I),root 1 0 (by simp) a₁ (by simpa using J)]
  refine ł (ĥ 0) λ v M↦?_
  rcases v with k|u
  · rcases Ō k with rfl|rfl
    exacts [È.refl (by simp),(o w).1]
  · exact (o w).2 u λ V↦by simp [V] at M
lemma 𝓅 [Τ W] [Δ W] (j : Q.C) (i : A₁.O)
    (h : A₂.O)
    (g : ∀ w : W,∀ C⊆Υ.erase w,C.O →
      (∀ c∈C,∀ d∈Υ.erase w,Q.a c d→ d∈C)→ ∃ c∈C,c∈A₁∨c∈A₂) :
    ą (Ě Q A₁ A₂) (ĥ 0) (ĥ 1):=by
  let m : Ě Q A₁ A₂≤ Ě Q A₁ A₂ ⊔ edge (ĥ 0) (ĥ 1) :=
    le_sup_left
  let o : (Ě Q A₁ A₂ ⊔ edge (ĥ 0) (ĥ 1)).a (ĥ 0)
      (ĥ 1):=β (by simp [edge_adj])
  refine ⟨by simp,ᾭ m j i h λ w↦?_⟩
  let N : È (Ě Q A₁ A₂ ⊔ edge (ĥ 0) (ĥ 1))
      (Υ.D (ō w)) (ĥ 0) (ĥ 1) :=
    È.adj (by simp) (by simp) o
  refine ⟨N,λ u Y↦?_⟩
  let ⟨R,L,U,M,V⟩:=ſ (G:=Q) (u:=u) (Υ.D w)
    (by simpa using Y)
  let ⟨c,I,J⟩:=g w R L ⟨u,U⟩ M
  let z:=ν (L I)
  let E:=(Ἓ m (t:=Υ.D (ō w)) (λ a Z↦by
    simpa using ν Z) (V c I)).s
  rcases J with J|J
  · exact (È.adj (by simp) (by simp [z]) (m (show (Ě Q A₁ A₂).a
      (ĥ 0) (ō c) by simpa using J))).t E
  · exact (N.t (È.adj (by simp) (by simp [z]) (m (show (Ě Q A₁ A₂).a
      (ĥ 1) (ō c) by simpa using J)))).t E
lemma 𝓫 [Τ W] [Δ W] (i : Þ Q 2) (h : 2≤ #A₁)
    (g : 2≤ #A₂) : Þ (Ě Q A₁ A₂) 2:=by
  obtain ⟨-,E⟩:=Ð.1 i
  refine ᾭ le_rfl (ἰ i) (ξ.1 (by omega))
    (ξ.1 (by omega)) λ w↦?_
  let ⟨a,M,j⟩:=ě h w
  let ⟨b,L,o⟩:=ě g w
  let m : ∀ x∈Υ.D w,(ō x : ä 2 ⊕ W)∈Υ.D (ō w) :=
    λ x I↦by simpa using ν I
  let z : È (Ě Q A₁ A₂) (Υ.D (ō w)) (ĥ 0)
      (ō a):=È.adj (by simp) (by simp [j]) (by simpa using M)
  refine ⟨(z.t (Ἓ le_rfl m (E w a (by simp [j]) b (by simp [o])))).t
    (È.adj (by simp [o]) (by simp) (by simpa using L)),λ u J ↦
    z.t (Ἓ le_rfl m (E w a (by simp [j]) u (by simp [J])))⟩
lemma ῥ :
    ∀ {a b : ä 2 ⊕ W} (p : (Ě Q A₁ A₂).W a b) (u : W),a=ō u →
      b=ĥ 1→ p.P→ ĥ 0∉p.S →
      ∃ u₂∈A₂,∃ m : Q.W u u₂,p.L=m.L+1 ∧
        p.S=m.S.map ō ++ [ĥ 1]:=by
  intro a b p
  induction p with
  | nil =>
    intro u o g
    exact Ĝ (o.s.t g) (by simp)
  | @cons a c b h p ih =>
    intro u o g w z
    subst o
    rw [Ż] at w
    cases c with
    | inl i =>
      rcases Ō i with rfl|rfl
      · exact Ĝ (by simp) z
      · subst g
        obtain rfl:=(Walk.isPath_iff_nil.1 w.1).eq_nil
        exact ⟨u,by simpa using h,ώ,by simp,by simp⟩
    | inr v =>
      let ⟨u₂,j,m,I,E⟩:=ih v rfl g w.1 λ J↦z (by simp [J])
      exact ⟨u₂,j,Ĥ (show Q.a u v from h) m,by simp [I],by simp [E]⟩
lemma ᾏ {p : (Ě Q A₁ A₂).W (ĥ 0) (ĥ 1)}
    (g : p.P) :
    ∃ u₁∈A₁,∃ u₂∈A₂,∃ m : Q.W u₁ u₂,m.P∧p.L=m.L+2 ∧
      p.S=ĥ 0 :: (m.S.map ō ++ [ĥ 1]):=by
  let z : ∀ {a b} (p : (Ě Q A₁ A₂).W a b),a=ĥ 0→ b=ĥ 1 →
      p.P→ ∃ u₁∈A₁,∃ u₂∈A₂,∃ m : Q.W u₁ u₂,p.L=m.L+2 ∧
        p.S=ĥ 0 :: (m.S.map ō ++ [ĥ 1]):=by
    intro a b p M J g
    cases p with
    | nil=>exact Ĝ (M.s.t J) (by simp)
    | @cons _ c _ h p =>
      subst M
      rw [Ż] at g
      cases c with
      | inl i=>exact Ĝ h ő
      | inr u =>
        let ⟨u₂,j,m,I,w⟩:=ῥ p u rfl J g.1 g.2
        exact ⟨u,by simpa using h,u₂,j,m,by simp [I],by simp [w]⟩
  let ⟨u₁,E,u₂,j,m,I,w⟩:=z p rfl rfl g
  refine ⟨u₁,E,u₂,j,m,?_,I,w⟩
  let o:=ϧ.1 g
  rw [w,List.nodup_cons] at o
  exact Walk.IsPath.mk' (List.Nodup.of_map ō (o.2.sublist (List.sublist_append_left _ _)))
end Boundary
lemma Ἣ {p : (Ķ G Z).W ę (Ö v)}
 (g : p.P) :
    ∃ a∈Z,∃ m : G.W a v,m.P∧p.L=m.L+1 ∧
      p.S=ę :: m.S.map some:=by
  cases p with
  | @cons _ c _ h q =>
    rw [Ż] at g
    cases c with
    | none=>exact Ĝ h Ė
    | some a =>
      let ⟨m,w,o⟩:=𝓣 (ἑ G Z) q a v rfl rfl λ c z↦by
        cases c with
        | none=>exact Ĝ z g.2
        | some c=>exact ⟨c,rfl⟩
      let i : m.S.map some=q.S:=by simpa using o
      refine ⟨a,h,m,?_,by simp [w],by simp [i]⟩
      let j:=ϧ.1 g.1
      rw [← i] at j
      exact Walk.IsPath.mk' (j.of_map _)
def Ř [Τ V] [Δ V] (G : Γ V) [Θ G.a]
    (S : Φ V) : Γ (Ξ ((S : ς V)ᶜ : ς V)) :=
  Ķ (G.I ((S : ς V)ᶜ)) (Υ.filter λ v↦∃ s∈S,G.a v.1 s)
lemma 𝓕 [Τ V] [Δ V] [Θ G.a] {S : Φ V}
    {k : ℕ} (g : Þ G k) (i : S.O) (j : Þ (G.I ((S : ς V)ᶜ)) (k - 1)) :
    Þ (Ř G S) k:=by
  obtain ⟨-,𝕧⟩:=Í.1 g
  let ⟨𝕨,Q⟩:=Í.1 j
  refine Í.2 ⟨by rw [Fintype.card_option];omega,λ T 𝕬 u M v L↦?_⟩
  by_cases E : ę∈T
  · obtain ⟨u,rfl⟩:=Option.ne_none_iff_exists'.1 λ h : u=ę ↦
      χ.1 M (h ▸ E)
    obtain ⟨v,rfl⟩:=Option.ne_none_iff_exists'.1 λ h : v=ę ↦
      χ.1 L (h ▸ E)
    let z : Â ę ((Υ.F λ a↦Ö a∈T).map
        Function.Embedding.some)⊆T:=λ o Y↦by
      simp only [κ,Finset.mem_map,φ,Ħ,
        true_and,Function.Embedding.some_apply] at Y
      rcases Y with rfl|⟨a,m,rfl⟩
      exacts [E,m]
    let 𝕩:=μ z
    rw [τ (by simp),Finset.card_map] at 𝕩
    exact (Q (Υ.F λ a↦Ö a∈T) (by omega) u (by simpa using M) v
      (by simpa using L)).map
      (ἑ _ _).toHom (λ a m↦by simpa using m)
  let ⟨Z,N⟩:=i
  let π : V→ Ξ ((S : ς V)ᶜ : ς V):=λ a ↦
    if h : a∈S then ę else Ö ⟨a,h⟩
  let ρ : Ξ ((S : ς V)ᶜ : ς V)→ V:=λ o↦o.e Z ĸ
  have hπρ : ∀ o,π (ρ o)=o:=by
    rintro (_|x)
    · simp [π,ρ,N]
    · grind
  let R : #(Υ.F λ a↦π a∈T) < k:=by
    refine lt_of_le_of_lt (Ἑ π (λ a m↦by simpa using m)
      λ a m b 𝕪 𝕫↦?_) 𝕬
    let 𝕦 : a∉S:=λ U↦E (by simpa [π,U] using (φ.1 m).2)
    let 𝕥 : b∉S:=λ U↦E (by simpa [π,U] using (φ.1 𝕪).2)
    grind
  let 𝕤:=𝕧 _ R (ρ u) (by simpa [hπρ] using M) (ρ v) (by simpa [hπρ] using L)
  have:=𝕤.proj (H:=Ř G S) (t:=Tᶜ) π (λ a _ d _ w↦?_)
    (λ a m↦by simpa using m)
  · rwa [hπρ,hπρ] at this
  by_cases m : a∈S <;> by_cases J : d∈S
  · exact α (by simp [π,m,J])
  · exact β (by simpa [π,m,J,Ř] using ⟨a,m,w.s⟩)
  · exact β (by simpa [π,m,J,Ř] using ⟨d,J,w⟩)
  · exact β (by simpa [π,m,J,Ř] using w)
lemma 𝓟 [Τ V] [Δ V] [Θ G.a] {S : Φ V}
    {v : ((S : ς V)ᶜ : ς V)} {p : (Ř G S).W ę (Ö v)} (g : p.P) :
    ∃ s∈S,∃ q : G.W s v.1,q.P∧q.L=p.L ∧
      ∀ a∈q.S.tail,a∉S:=by
  obtain ⟨a,J,m,E,I,-⟩:=Ἣ g
  let ⟨s,o,i⟩:=(φ.1 J).2
  obtain ⟨q,z,j,-,h⟩:=Ϟ _ E
  refine ⟨s,o,Ĥ i.s q,(Ż _ _).2 ⟨z,λ M ↦
    h s M o⟩,by rw [Ū,j];exact I.s,λ b w↦?_⟩
  rw [ŉ,List.tail_cons] at w
  exact h b w
def Ἄ (G : Γ V) (u v : V):=
  ∃ A B : G.W u v,A.P∧B.P ∧
    (∀ z∈A.S,z∈B.S→ z=u∨z=v)∧3≤ A.L+B.L
lemma ϟ {u v : V} (p : G.W u v) (h : u≠v) : 0 < p.L :=by grind
lemma 𝓸 {u v : V} : ∀ p : G.W u v,p.L=1→ s(u,v)∈p.edges
  | .nil,h=>by simp at h
  | .cons _ .nil,_=>by simp
  | .cons _ (.cons _ _),h=>by simp at h
lemma 𝒤 [Τ V] [Δ V] (h : Þ G 2) (g : G.a u v) :
    Ἄ G u v:=by
  let ⟨R,M⟩:=Ð.1 h
  let ⟨t,E,w⟩:=϶ R u v
  let ⟨m,J⟩:=M v u (by simp [g.ne]) t (by simp [w])
  let ⟨j,I⟩:=M u t (by simp [E]) v (by simp [g.ne.s])
  have o : s(u,v)∉(m.p j).edges:=by
    intro i
    rw [Walk.edges_append,ᾗ] at i
    exact (i).e (λ i↦ò v _ (J v (m.snd_mem_support_of_mem_edges i))) (λ i↦ò u _ (I u (j.fst_mem_support_of_mem_edges i)))
  have U : 2≤ (m.p j).bypass.L:=by
    have Y:=ϟ (m.p j).bypass g.ne
    by_contra Q
    exact o (Walk.edges_bypass_subset_edges _ (𝓸 _ (by dsimp [Walk.L] at *; omega)))
  refine ⟨Ĥ g ώ,(m.p j).bypass,(Ż _ _).2 ⟨Walk.IsPath.nil,
    by simpa using g.ne⟩,Walk.bypass_isPath _,λ z N _↦by simpa using N,?_⟩
  rw [Ū]; dsimp [Walk.L,ώ] at *; omega
lemma ᾮ [Δ V] {g m : G.W u w} (I : g.P)
 (M : m.P) (N : ∀ z∈g.S,z∈m.S→ z=u∨z=w) (L : u≠w)
 (E : u≠v) (i : G.a v w) (h : x∈g.S) (o : x≠w) {J : G.W v x}
 (Q : J.P) (j : ∀ z∈J.S,z∈g.S∨z∈m.S→ z=x) :
    Ἄ G u v:=by
  have 𝕥 : v∉m.S:=λ 𝕨↦by
    rcases N v ((j v J.start_mem_support (β 𝕨)) ▸ h) 𝕨 with Z|Z
    exacts [E Z.s,i.ne Z]
  have 𝕧 : w∉(g.takeUntil x h).S :=
    Walk.endpoint_notMem_support_takeUntil I h o.s
  have 𝕦 : ∀ z∈(g.takeUntil x h).S,z∈g.S:=λ z 𝕩 ↦
    g.support_takeUntil_subset_support h 𝕩
  obtain ⟨𝕪,-,-⟩:=ŝ (I.takeUntil h) Q.R λ z Y U ↦
    j z (by simpa using U) (α (𝕦 z Y))
  refine ⟨m.c i.s,_,M.c 𝕥 i.s,𝕪,λ z Y U↦?_,?_⟩
  · rw [ἵ,ᾗ,𝓓] at Y
    rcases Y with Y|rfl
    · rw [Ϩ] at U
      rcases U with U|U
      · rcases N z (𝕦 z U) Y with Z|rfl
        exacts [α Z,Ĝ U 𝕧]
      · have 𝕤:=j z (by simpa using U) (β Y)
        rcases N z (𝕤 ▸ h) Y with Z|Z
        exacts [α Z,Ĝ (𝕤 ▸ Z) o]
    · exact β rfl
  · have 𝕬:=ϟ m L
    have 𝕫:=ϟ ((g.takeUntil x h).p J.R) E
    rw [ἔ]; dsimp [Walk.R] at *; omega
lemma 𝓙 [Τ V] [Δ V] (h : Þ G 2) (g : u≠v) :
    Ἄ G u v:=by
  obtain ⟨-,𝕥⟩:=Ð.1 h
  let ⟨p⟩:=(ἰ h).preconnected v u
  induction p with
  | nil=>exact Ĝ rfl g
  | @cons v w u hvw p ih =>
    by_cases i : w=u
    · subst i
      exact 𝒤 h hvw.s
    obtain ⟨U,𝕨,E,o,R,-⟩:=ih (Ġ i)
    let ⟨Q,𝕧⟩:=𝕥 w v (by simp [hvw.ne]) u (by simp [Ġ i])
    let ⟨x,M,𝕩,I,m,J⟩:=Ϸ
      (λ z↦z∈U.S∨z∈𝕨.S) Q.bypass (α U.start_mem_support)
    let L:=J Q.bypass_isPath
    let j : x≠w:=λ j↦ò w _
      (j ▸ 𝕧 x (Q.support_bypass_subset_support (I x 𝕩.end_mem_support)))
    rcases M with N|N
    · exact ᾮ E o R (Ġ i) g hvw N j L m
    · exact ᾮ o E (λ z Y Z↦R z Z Y) (Ġ i) g hvw N j L
        λ z 𝕤 𝕦↦m z 𝕤 𝕦.s
lemma 𝓢 [Τ V] [Δ V] (h : Þ G 2) 
 (i : 2≤ #A) (g : 2≤ #B) :
    ∃ a₁∈A,∃ a₂∈A,∃ b₁∈B,∃ b₂∈B,a₁≠a₂∧b₁≠b₂ ∧
      ∃ (P₁ : G.W a₁ b₁) (P₂ : G.W a₂ b₂),P₁.P∧P₂.P ∧
        ∀ z∈P₁.S,z∉P₂.S:=by
  obtain ⟨P,R,𝕦,𝕥,Z,-⟩:=𝓙 (𝓫 h i g)
    (by simp : (ĥ 0 : ä 2 ⊕ V)≠ĥ 1)
  obtain ⟨a₁,Y,b₁,Q,o,M,-,J⟩:=ᾏ 𝕦
  obtain ⟨a₂,U,b₂,N,m,L,-,I⟩:=ᾏ 𝕥
  let j : ∀ z∈o.S,z∉m.S:=λ z E w↦by
    have:=Z (ō z) (by rw [J];simp [E]) (by rw [I];simp [w])
    simp at this
  exact ⟨a₁,Y,a₂,U,b₁,Q,b₂,N,
    λ 𝕤↦j a₁ o.start_mem_support (𝕤 ▸ m.start_mem_support),
    λ 𝕤↦j b₁ o.end_mem_support (𝕤 ▸ m.end_mem_support),o,m,M,L,j⟩
lemma 𝓚 [Τ V] [Δ V] (h : Þ G 2) 
 (i : a₁≠a₂) (g : b₁≠b₂) :
    (∃ (P₁ : G.W a₁ b₁) (P₂ : G.W a₂ b₂),P₁.P∧P₂.P ∧
      ∀ z∈P₁.S,z∉P₂.S) ∨
    (∃ (P₁ : G.W a₁ b₂) (P₂ : G.W a₂ b₁),P₁.P∧P₂.P ∧
      ∀ z∈P₁.S,z∉P₂.S):=by
  let ⟨𝕤,I,Z,E,Y,w,U,o,R,Q,P₁,P₂,m,j,L⟩ :=
    𝓢 h (ϩ i).ge (ϩ g).ge
  let J:=λ z M N↦L z N M
  simp at I E w o
  rcases I with rfl|rfl <;> rcases E with rfl|rfl <;> rcases w with rfl|rfl <;>
    rcases o with rfl|rfl
  all_goals first
    | exact Ĝ rfl R
    | exact Ĝ rfl Q
    | exact α ⟨P₁,P₂,m,j,L⟩
    | exact β ⟨P₁,P₂,m,j,L⟩
    | exact α ⟨P₂,P₁,j,m,J⟩
    | exact β ⟨P₂,P₁,j,m,J⟩
end DeanK5
end M2
section M3
namespace DeanK5
open SimpleGraph Finset
variable {V W : Type} {G B : Γ V}
def ų (G : Γ V) (x y : V) (q : ℕ) (S : ς V):=
  ∃ a d : ℕ, 2 ≤ a ∧ (d = 1 ∨ d = 2) ∧
    ∀ i : ä q, ∃ p : G.W x y, p.P ∧ p.L = a + i.1 * d ∧ ∀ v ∈ p.S, v ∈ S
lemma 𝓛 {H : Γ W} (f : H →g G) (j : Ŭ f) {x y : W} 
 (h : Ô H x y q) : ų G (f x) (f y) q (Set.range f) := by
  let ⟨a, d, J, I, E⟩ := h
  refine ⟨a, d, J, I, λ i ↦ ?_⟩
  let ⟨p, o, m⟩ := E i
  refine ⟨p.map f, Ϻ f j o, (ἓ f p).t m, λ v z ↦ ?_⟩
  rw [ύ, ᾖ] at z
  obtain ⟨w, -, rfl⟩ := z; exact ⟨w, rfl⟩
lemma 𝓎 [Θ B.a] (X : Φ V) (v : (X : ς V)) :
    (B.I (X : ς V)).d v = #(X.filter (B.a v.1)) := by
  rw [← Λ]
  refine card_bij (λ w _ ↦ w.1) (λ w j ↦ by rw [γ] at j; exact φ.2 ⟨w.2, j⟩)
    (λ _ _ _ _ h ↦ ψ h) (λ b i ↦ let ⟨g, i⟩ := φ.1 i; ⟨⟨b, g⟩, (γ _ _ _).2 i, rfl⟩)
lemma ἲ [Θ B.a] (g : v ∈ X) :
    #(X.filter (B.a v)) < #X :=
  card_lt_card (filter_ssubset.2 ⟨v, g, B.irrefl⟩)
lemma ϡ [Τ V] [Θ B.a] (v : V) :
    B.d v = #(Υ.filter (B.a v)) := by
  rw [← Λ]; exact ω Finset.card (neighborFinset_eq_filter B)
lemma ᾌ {T C : Φ V} (o : à B T) (i : C ⊆ T) (j : c ∈ C)
 (m : u ∈ T) (g : u ∉ C) : ∃ a ∈ C, ∃ d ∈ T, d ∉ C ∧ B.a a d := by
  by_contra z; push Not at z; have ⟨p, M⟩ := o c (i j) u m
  exact g (Ŋ (D := λ w ↦ w ∉ T) (λ a J w L ↦ (em (w ∈ T)).imp (λ E ↦ not_not.1 λ I ↦ z a J w E I L) id) p j (λ a J h ↦ h (M a J)) u p.end_mem_support)
lemma ᾇ (Y : Φ V) (g : u ∈ Y) :
    ∃ Q ⊆ Y, (∀ a, a ∈ Q ↔ È B Y u a) ∧ à B Q ∧ ∀ q ∈ Q, ∀ d ∈ Y, B.a q d → d ∈ Q := by
  let i : ∀ q ∈ Y.F (È B Y u), ∀ d ∈ Y, B.a q d → d ∈ Y.F (È B Y u) :=
    λ q j d o h ↦ φ.2 ⟨o, (φ.1 j).2.t (È.adj (φ.1 j).1 o h)⟩
  refine ⟨_, œ _ _, λ a ↦ ⟨λ h ↦ (φ.1 h).2, λ h ↦ φ.2 ⟨h.right_mem, h⟩⟩, ł u λ a m ↦ ?_, i⟩
  let ⟨p, E⟩ := (φ.1 m).2
  exact ⟨p, Ŋ (D := λ w ↦ w ∉ Y) (λ q j w z ↦ (em (w ∈ Y)).imp (λ h ↦ i q j w h z) id) p (φ.2 ⟨g, È.refl g⟩) (λ a m h ↦ h (E a m))⟩
lemma Ἵ (m : ĩ) [Τ V] [Δ V] [Θ B.a] {X : Φ V}
    {a b : V} (j : a ∈ X) (g : b ∈ X) (o : ą (B.I (X : ς V)) ⟨a, j⟩ ⟨b, g⟩)
    (z : ∀ v ∈ X, v ≠ a → v ≠ b → 4 ≤ #(X.filter (B.a v))) :
    ų B a b 3 (X : ς V) := by
  let ⟨w, L, J⟩ := ϶ o.2.1 ⟨a, j⟩ ⟨b, g⟩
  let Z := m (X : ς V) (B.I (X : ς V)) ⟨a, j⟩ ⟨b, g⟩ ę 3 (by simp) (by simp) o
    ⟨w, L, J, by simp⟩
    (λ v N M _ ↦ by rw [𝓎]; exact z v.1 v.2 (λ e ↦ N (ψ e)) (λ e ↦ M (ψ e)))
  let h := 𝓛 (Embedding.induce (G := B) (X : ς V)).toHom ū Z
  exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2.1,
    λ i ↦ let ⟨p, Q, E, Y⟩ := h.choose_spec.choose_spec.2.2 i; ⟨p, Q, E, λ v U ↦ let ⟨w, R⟩ := Y v U; R ▸ w.2⟩⟩
end DeanK5
end M3
section M4
namespace DeanK5
open SimpleGraph Finset
variable {V : Type} [Τ V] [Δ V] {G : Γ V} [Θ G.a]
lemma 𝒶 {V : Type} {G : Γ V} (w : ğ G) {x y z u v : V}
    (i : G.a x y) (h : G.a y z) (g : G.a z u) (m : G.a u v) (j : G.a v x)
    (o : [x, y, z, u, v].Nodup) : False :=
  w _ (Ĥ j (Ĥ i (Ĥ h (Ĥ g m.toWalk))))
    (Walk.isCycle_iff_isPath_tail_and_le_length.2 ⟨Walk.IsPath.mk' o, by change 3 ≤ 5; decide⟩) (by change 5 ∣ 5; decide)
lemma ὚ (N : ĩ) (R : ğ G) (U : Þ G 4) (J : ∀ v, 5 ≤ G.d v)
    {x y a b : V} (M : x ≠ b) (o : G.a x y) (g : G.a x a) (z : G.a y a)
    (h : G.a y b) (E : G.a a b) : False := by
  let T : Φ V := {a, b}
  let X := Tᶜ
  have 𝕺 : #T = 2 := by simp [T, E.ne]
  have 𝕪 : x ∈ X := by simp [X, T, g.ne, M]
  have 𝕩 : y ∈ X := by simp [X, T, z.ne, h.ne]
  have Y (w : V) (hwx : w ≠ x) (hwy : w ≠ y) : ¬ (G.a w a ∧ G.a w b) := by
    rintro ⟨𝕭, 𝕬⟩
    exact 𝒶 R o h 𝕬.s 𝕭 g.s
      (by simp [o.ne, M, hwx.s, g.ne, h.ne, hwy.s, z.ne, 𝕬.ne.s, E.ne.s, 𝕭.ne])
  have 𝕱 : 6 ≤ Fintype.card V := by
    have := J x; have := ἲ (B := G) (Ħ x); rw [← ϡ, card_univ] at this; omega
  have 𝕽 : 4 ≤ #X := by rw [ᾘ, 𝕺]; omega
  have 𝕶 : ą (G.I (X : ς V)) ⟨x, 𝕪⟩ ⟨y, 𝕩⟩ := by
    apply Ε o.ne (by omega) _ 𝕪 𝕩
    intro w _
    have 𝕷 : X.erase w = (Â w T)ᶜ := by ext v; simp [X, T, and_left_comm]
    rw [𝕷]
    exact ((Í.1 U).2 _ (lt_of_le_of_lt (Ÿ _ _) (by omega))).ì le_sup_left
  have Z : ų G x y 3 (X : ς V) := Ἵ N 𝕪 𝕩 𝕶 λ v 𝕴 𝕯 𝕮 ↦ by
    have 𝕻 : #(T.filter (G.a v)) ≤ 1 := by
      apply Finset.card_le_one_iff.2; intro u w 𝕰 𝕫
      let ⟨𝕰, 𝕦⟩ := φ.1 𝕰; have ⟨𝕫, 𝕥⟩ := φ.1 𝕫
      simp only [T, κ, σ] at 𝕰 𝕫
      rcases 𝕰 with rfl | rfl <;> rcases 𝕫 with rfl | rfl
      · rfl
      · exact (Y v 𝕯 𝕮 ⟨𝕦, 𝕥⟩).e
      · exact (Y v 𝕯 𝕮 ⟨𝕥, 𝕦⟩).e
      · rfl
    have 𝕹 := card_filter_add_card_filter_not (s := Υ.filter (G.a v)) (· ∉ T)
    have 𝕳 : (Υ.filter (G.a v)).filter (· ∉ T) = X.filter (G.a v) := by ext w; simp [X, and_comm]
    have 𝕲 : (Υ.filter (G.a v)).filter (λ w ↦ ¬ w ∉ T) = T.filter (G.a v) := by ext w; simp [and_comm]
    rw [𝕳, 𝕲, ← ϡ] at 𝕹; have := J v; omega
  let ⟨m, d, 𝕼, 𝕸, Z⟩ := Z
  choose P hP using Z
  let Q : ä 3 → G.W x y := ![o.toWalk, Ĥ g z.s.toWalk, Ĥ g (Ĥ E h.s.toWalk)]
  have 𝕨 (i : ä 3) : (Q i).P := by
    fin_cases i <;> simp [Q, ϧ, o.ne, g.ne, M, z.ne.s, E.ne, h.ne.s]
  have 𝕤 (i : ä 3) : (Q i).L = i.1 + 1 := by fin_cases i <;> rfl
  refine ῝ R P Q (λ i ↦ (hP i).1) 𝕨 ?_ ?_ ?_ ?_
  · intro i j v 𝕴 𝕫
    have 𝕵:= χ.1 ((hP i).2.2 v 𝕴)
    fin_cases j <;> simp [Q] at 𝕫 <;> simp_all [T]
  · intro i j; rw [(hP i).2.1, 𝕤]; omega
  · intro i j 𝕧; apply Ῑ 𝕸 m 0; change (P i).L % 5 = (P j).L % 5 at 𝕧
    grind
  · intro i j 𝕧; change (Q i).L % 5 = (Q j).L % 5 at 𝕧; rw [𝕤, 𝕤] at 𝕧
    exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
lemma 𝒹 {W : Type} [Τ W] [Δ W] {G : Γ W} [Θ G.a]
    {S : Φ W} [Θ (Ř G S).a] (v : ((S : ς W)ᶜ : ς W))
    (g : ∀ a ∈ S, ∀ b ∈ S, G.a v.1 a → G.a v.1 b → a = b) :
    (Ř G S).d (Ö v) = G.d v.1 := by
  symm; rw [← Λ, ← Λ]
  let f (a : W) := if i : a ∈ S then ę else Ö (⟨a, i⟩ : ((S : ς W)ᶜ : ς W))
  refine card_bij (λ a _ ↦ f a) ?_ ?_ ?_
  · intro a i; rw [γ] at i ⊢
    by_cases h : a ∈ S
    · rw [show f a = ę by simp [f, h]]; exact φ.2 ⟨Ħ _, a, h, i⟩
    · simpa [f, h, Ř] using i
  · intro a i b E w; rw [γ] at i E
    by_cases m : a ∈ S <;> by_cases j : b ∈ S
    · exact g a m b j i E
    · simp [f, m, j] at w
    · simp [f, m, j] at w
    · simpa [f, m, j] using w
  · intro o I; rw [γ] at I
    rcases o with _ | a
    · let ⟨b, E, z⟩ := (φ.1 I).2; exact ⟨b, (γ _ _ _).2 z, by simp [f, E]⟩
    · let i : a.1 ∉ S := a.2; exact ⟨a.1, (γ _ _ _).2 I, by simp [f, i]⟩
omit [Τ V] [Δ V] in
lemma Ὰ {G : Γ V} (o : ğ G) (i : G.a e p) (h : G.a e t)
 (g : G.a t p) {w : G.W e p} (j : w.P) (m : 2 ≤ w.L) (z : t ∉ w.S) :
    (¬ 5 ∣ w.L + 1) ∧ (¬ 5 ∣ w.L + 2) := by
  let E := Ĥ h g.toWalk
  let J : E.P := by simp [E, ϧ, h.ne, i.ne, g.ne]
  refine ⟨Ϡ o j i.isPath_toWalk (λ v _ M ↦ by simpa using M) (by change 3 ≤ w.L + 1; omega),
    Ϡ o j J (λ v M I ↦ ?_) (by change 3 ≤ w.L + 2; omega)⟩
  change v ∈ [e, t, p] at I; simp at I
  rcases I with rfl | rfl | rfl
  · exact α rfl
  · exact (z M).e
  · exact β rfl
lemma 𝔀 (o : ğ G) {p q r : V} (m : G.a p q) (j : G.a p r) (h : G.a q r)
    {z : p ∈ (({q, r} : Φ V) : ς V)ᶜ}
    (g : Ô (Ř G ({q, r} : Φ V)) ę (Ö ⟨p, z⟩) 4) : False := by
  let ⟨a, d, 𝕪, 𝕤, g⟩ := g
  have I (i : ä 4) : (¬ 5 ∣ a + i.1 * d + 1) ∧ (¬ 5 ∣ a + i.1 * d + 2) := by
    let ⟨w, Z, M⟩ := g i
    let ⟨e, Y, U, L, E, J⟩ := 𝓟 Z
    simp at Y; rw [M] at E
    let Q : ∀ b ∈ ({q, r} : Φ V), b ≠ e → b ∉ U.S := λ b 𝕥 R N ↦ by
      rw [← ἷ U, Ι] at N; exact J b (N.l R) 𝕥
    rcases Y with rfl | rfl
    · simpa [E] using Ὰ o m.s h j.s L (by omega) (Q r (by simp) h.ne.s)
    · simpa [E] using Ὰ o j.s h.s m.s L (by omega) (Q q (by simp) h.ne)
  let 𝕩 := I 0; have 𝕨 := I 1; have 𝕧 := I 2; have 𝕦 := I 3
  rcases 𝕤 with rfl | rfl <;> norm_num at 𝕩 𝕨 𝕧 𝕦 <;> omega
lemma ῴ (i : ĩ) (m : ğ G) (j : Þ G 4) (h : ∀ v, 5 ≤ G.d v) :
    3 ∉ G.cL := by
  intro M
  let ⟨s, 𝕭⟩ := (is3Clique_iff_exists_cycle_length_three (G := G)).2 M
  obtain ⟨p, q, r, J, E, z, -⟩ := is3Clique_iff.1 𝕭
  let S : Φ V := {q, r}
  let Q := ((S : ς V)ᶜ : ς V)
  let R : Q := ⟨p, by change p ∉ S; simp [S, J.ne, E.ne]⟩
  let K := Ř G S
  let H := ı K (Ö R) ę
  let : Θ K.a := by unfold K Ř; infer_instance
  let : Θ H.a := by unfold H ı; infer_instance
  let 𝕲 : #S = 2 := by simp [S, z.ne]
  let 𝕧 : Þ (G.I ((S : ς V)ᶜ)) 2 := 𝔄 (k := 2) (r := 2) S (by omega) j
  let 𝕨 : Þ K 2 := 𝓕 (Ὥ (by simp) j) ⟨q, by simp [S]⟩ (Ὥ (by simp) 𝕧)
  let 𝕮 : ą H (Ö R) ę :=
    ă.2 ⟨by simp, 𝕨.1, λ U 𝕱 ↦ (𝕨.2 U 𝕱).mono (λ _ _ 𝕤 ↦ α 𝕤)⟩
  obtain ⟨w, 𝕫, -⟩ := ϶ 𝕧.1 R R
  let L : Ô H (Ö R) ę 4 :=
    i (Ξ Q) H (Ö R) ę ę 4 (by simp) (by simp) 𝕮
      ⟨Ö w, λ e ↦ 𝕫 (ř e), by simp, by simp⟩ (by
        rintro (_ | v) 𝕬 𝕯 _
        · exact (𝕯 rfl).e
        · let Y : v ≠ R := λ 𝕰 ↦ 𝕬 (ω Ö 𝕰)
          let Z : H.N (Ö v) = K.N (Ö v) := by
            ext o; rw [γ, γ]; simp [H, ı, edge_adj, Y]
          rw [← Λ, Z, Λ, 𝒹]
          · exact h v.1
          · intro a 𝕪 b 𝕩 𝕦 𝕥
            simp only [S, κ, σ] at 𝕪 𝕩
            rcases 𝕪 with rfl | rfl <;> rcases 𝕩 with rfl | rfl
            · rfl
            · exact (὚ i m j h (λ e ↦ Y (ψ e.s)) J E z 𝕦.s 𝕥.s).e
            · exact (὚ i m j h (λ e ↦ Y (ψ e.s)) J E z 𝕥.s 𝕦.s).e
            · rfl)
  exact 𝔀 m J E z (ϵ (ᾄ (⟨id, λ {_ _} 𝕤 ↦ 𝕤.1⟩ : H →g K) Function.injective_id L))
end DeanK5
end M4
section M5
namespace DeanK5
open SimpleGraph
def ģ {X : Type} (G : Γ X) (S T : Φ X):=
  ∀ a∈S,∀ b∈T,G.a a b
def č {X : Type} (G : Γ X) (S T : Φ X) (x y : X):=
  x∈S∧y∈T∧∀ a∈S,∀ b∈T,G.a a b↔a≠x∨b≠y
lemma ģ.flip {X : Type} {G : Γ X} {S T : Φ X}
    (h : ģ G S T) : ģ G T S :=
  λ b g a i↦(h a i b g).s
lemma č.flip {X : Type} {G : Γ X} {S T : Φ X} {x y : X}
    (h : č G S T x y) : č G T S y x :=
  ⟨h.2.1,h.1,λ b g a i↦(G.adj_comm b a).t ((h.2.2 a i b g).t or_comm)⟩
def Ê {X : Type} [Δ X] (G : Γ X) (F : Φ X)
    (a b : X) (n : ℕ):=
  ∃ p : G.W a b,p.P∧p.L=n∧∀ v∈p.S,v∈F
section Č
variable {X : Type} [Δ X] {G : Γ X} {F S T : Φ X}
lemma Ê.mono {K : Φ X} {a b : X} {n : ℕ}
    (h : Ê G F a b n) (hK : F⊆K) : Ê G K a b n:=by
  let ⟨p,j,m,i⟩:=h
  exact ⟨p,j,m,λ v g↦hK (i v g)⟩
lemma Ê.rev {a b : X} {n : ℕ} (h : Ê G F a b n) : Ê G F b a n:=by
  let ⟨p,j,m,i⟩:=h
  exact ⟨p.R,j.R,by simpa using m,λ v g↦i v (by simpa using g)⟩
lemma Ê.edge {a b : X} (h : a∈F) (g : b∈F) (e : G.a a b) :
    Ê G F a b 1 :=
  ⟨e.toWalk,(Adj.isPath_toWalk e),rfl,by simp [Adj.toWalk,h,g]⟩
lemma Ê.prepend {a b c : X} (e : G.a a b) (g : a∉F)
 (h : Ê G F b c n) : Ê G (Â a F) a c (n+1):=by
  obtain ⟨p,m,rfl,j⟩:=h
  refine ⟨Ĥ e p,(ᾎ e m (λ i↦g (j _ i))).1,rfl,?_⟩
  intro v i
  simp at i
  exact κ.2 (i.imp_right (j v))
lemma ὑ {a t u b : X} (i : ý S T)
 (j : a∈S) (g : t∈T) (e : G.a a t) (f : G.a t u)
 (h : Ê G (S.erase a∪T.erase t) u b n) : Ê G (S∪T) a b (n+2):=by
  let w : t∉S:=λ z↦δ.1 i z g
  let m : a∉T:=λ z↦δ.1 i j z
  let o : a≠t:=λ e↦m (e ▸ g)
  let E:=(h.prepend f (by simp [w])).prepend e (by simp [o,m])
  exact E.mono (by simp [j,g,Ń,Finset.union_subset_iff,
    (ú a S).t Ἲ,
    (ú t T).t Ἱ])
lemma ϲ (i : ℕ) {a b : X} (o : ý S T) (j : ģ G S T)
    (g : a∈S) (m : b∈T) (E : i+1≤ #S) (z : i+1≤ #T) :
    Ê G (S∪T) a b (2*i+1):=by
  induction i generalizing S T a b with
  | zero=>exact Ê.edge (Ĺ _ g) (Ŏ _ m) (j a g b m)
  | succ i ih =>
    let ⟨u,M,J⟩:=ě (by omega : 1 < #S) a
    let ⟨t,I,L⟩:=ě (by omega : 1 < #T) b
    let h:=ih (o.mono (ú _ _) (ú _ _))
      (λ v Q w N↦j v (ο Q) w (ο N))
      (ε.2 ⟨J,M⟩) (ε.2 ⟨Ġ L,m⟩)
      (by rw [Ĉ g];omega) (by rw [Ĉ I];omega)
    convert ὑ o g I (j a g t I) (j u M t I).s h using 1
    omega
lemma ὶ (i : ℕ) {a b : X} (m : ý S T) (o : ģ G S T)
    (g : a∈S) (E : b∈S) (j : a≠b) (I : i+2≤ #S) (z : i+1≤ #T) :
    Ê G (S∪T) a b (2*i+2):=by
  let ⟨t,J⟩:=ξ.1 (by omega : 0 < #T)
  let h:=ϲ i (m.mono_left (ú a S))
    (λ v L w M↦o v (ο L) w M)
    (ε.2 ⟨j.s,E⟩) J (by rw [Ĉ g];omega) z
  let N:=h.rev.prepend (o a g t J) (by simp [λ L↦δ.1 m g L])
  exact N.mono (by simp [g,Ń,Finset.union_subset_iff,
    (ú a S).t Ἲ])
lemma ᾠ (i : ℕ) {a b y : X} (g : ý S T)
    (o : č G S T a y) (j : b∈T)
    (E : i+2≤ #S) (z : i+2≤ #T) (m : 3≤ #T) :
    Ê G (S∪T) a b (2*(i+1)+1):=by
  let ⟨R,Z,Q⟩:=o
  let ⟨t,M,L⟩:=ě
    (by rw [Ĉ j];omega : 1 < #(T.D b)) y
  let ⟨N,I⟩:=ε.1 M
  let ⟨u,V,J⟩:=ě (by omega : 1 < #S) a
  let h:=ϲ i (g.mono (ú a S) (ú t T))
    (λ v U w Y↦(Q v (ο U) w (ο Y)).2
      (α (ν U))) (ε.2 ⟨J,V⟩)
    (ε.2 ⟨N.s,j⟩)
    (by rw [Ĉ R];omega) (by rw [Ĉ I];omega)
  convert ὑ g R I ((Q a R t I).2 (β L))
    ((Q u V t I).2 (α J)).s h using 1
  omega
lemma ὜ (i : ℕ) {a b x y : X} (o : ý S T)
    (J : č G S T x y) (m : a∈S) (g : b∈T) (e : G.a a b)
    (M : i+1≤ #S) (E : i+1≤ #T) (I : 3≤ #S) (z : 3≤ #T) :
    Ê G (S∪T) a b (2*i+1):=by
  cases i with
  | zero=>exact Ê.edge (Ĺ _ m) (Ŏ _ g) e
  | succ i =>
    by_cases Y : a=x
    · subst x
      exact ᾠ i o J g M E z
    by_cases V : b=y
    · subst y
      let h:=ᾠ i o.s J.flip m E M I
      simpa [Ἰ T S] using h.rev
    let ⟨𝕪,𝕤,𝕦⟩:=J
    cases i with
    | zero =>
      let h:=ϲ 1 (o.mono_left (ú x S))
        (λ v N w 𝕧↦(𝕦 v (ο N) w 𝕧).2
          (α (ν N))) (ε.2 ⟨Y,m⟩) g
        (by rw [Ĉ 𝕪];omega) E
      exact h.mono (Finset.union_subset_union (ú _ _) Finset.Subset.rfl)
    | succ j =>
      let L:=S.D a
      let R:=(T.D b).D y
      let Q : L⊆S:=ú _ _
      let U : R⊆T:=(ú _ _).t (ú _ _)
      let ⟨u,𝕰,𝕥⟩:=ě
        (by dsimp [L];rw [Ĉ m];omega : 1 < #L) x
      let 𝕩 : x∈L:=ε.2 ⟨Ġ Y,𝕪⟩
      let h:=ὶ j (o.mono Q U)
        (λ v N w 𝕧↦(𝕦 v (Q N) w (U 𝕧)).2 (β (ν 𝕧)))
        𝕰 𝕩 𝕥 (by dsimp [L];rw [Ĉ m];omega)
        (by dsimp [R];rw [Ĉ (ε.2 ⟨Ġ V,𝕤⟩),
          Ĉ g];omega)
      let 𝕨 : y∉L:=λ N↦δ.1 o (Q N) 𝕤
      let Z : a∉T:=λ N↦δ.1 o m N
      let 𝕭 : b∉S:=λ N↦δ.1 o N g
      let 𝕮 : a≠y:=λ 𝕬↦Z (𝕬 ▸ 𝕤)
      let 𝕱:=(h.prepend ((𝕦 u (Q 𝕰) y 𝕤).2 (α 𝕥)).s
        (by simp [𝕨,R])).prepend ((𝕦 a m y 𝕤).2 (α Y))
        (by have 𝕫 : a∉R:=λ N↦Z (U N);simp [𝕮,L,𝕫])
      let 𝕯:=𝕱.rev.prepend ((𝕦 x 𝕪 b g).2 (β V)).s
        (by have 𝕫 : b∉L:=λ N↦𝕭 (Q N)
            simp [V,Ġ (show a≠b from λ 𝕬↦Z (𝕬 ▸ g)),𝕫,R])
      convert 𝕯.rev.mono (K:=S∪T) ?_ using 1
      · omega
      · simp [Ń,Finset.union_subset_iff,m,g,𝕤,
          Q.t Ἲ,U.t Ἱ]
end Č
section Cores
variable {X : Type} [Δ X] {G : Γ X} {S T : Φ X}
def Ģ (G : Γ X) (s t : ℕ):=
  ∃ S T : Φ X,#S=s∧#T=t∧ý S T∧ģ G S T
def Ἇ (G : Γ X) (r : ℕ):=
  ∃ S T : Φ X,#S=r∧#T=r∧ý S T ∧
    ∃ x y,č G S T x y
lemma ϗ (i : 3∉G.cL) {a b c : X}
    (e : G.a a b) (f : G.a b c) (g : G.a c a) : False:=by
  let h:=(Ê.edge (F:={c,b}) (by simp) (by simp) f.s).prepend g.s
    (by simp [e.ne,g.ne.s])
  obtain ⟨p,o,j,-⟩:=h
  exact i (by simpa [j] using (Ή o (Adj.isPath_toWalk e)
    (λ v _ m↦by simpa [Adj.toWalk] using m) (by simp [j,Adj.toWalk])).2)
lemma 𝒴 (i : 4∈G.cL) : Ģ G 2 2:=by
  let ⟨a,p,N,m⟩:=i
  cases p with
  | nil=>simp at m
  | @cons _ b _ e p =>
    let o:=(Walk.cons_isCycle_iff p e).1 N |>.1
    cases p with
    | nil=>simp at m
    | @cons _ c _ f p =>
      cases p with
      | nil=>simp at m
      | @cons _ d _ g p =>
        cases p with
        | nil=>simp at m
        | @cons _ z _ k p =>
          let j : p.Nil:=Walk.length_eq_zero_iff.1 (by simp only [Ū,Walk.L] at m;omega)
          cases j
          let M:=o.support_nodup
          simp only [ŉ,Walk.support_nil,List.nodup_cons,Ι,
            𝔊,or_false,not_false_eq_true,
            List.nodup_nil,and_true] at M
          let ⟨R,Q,U⟩:=M
          let E : a≠c:=λ h↦Q (β h.s)
          let w : b≠d:=λ h↦R (β (α h))
          refine ⟨{a,c},{b,d},by simp [E],by simp [w],?_,?_⟩
          · simp [δ,e.ne,k.ne.s,f.ne.s,g.ne]
          · intro u J v I
            simp at J I
            rcases J with rfl|rfl <;> rcases I with rfl|rfl
            exacts [e,k.s,f.s,g]
lemma ᾬ (g : ğ G) {a b : X} (e : G.a a b)
    (h : Ê G (S∪T) a b 9) : False:=by
  obtain ⟨p,m,i,-⟩:=h
  apply Ϡ g m (Adj.isPath_toWalk e)
    (λ v _ j↦by simpa [Adj.toWalk] using j) (by simp [i,Adj.toWalk])
  simp [i,Adj.toWalk]
lemma 𝒦 (g : ğ G) (h : Ģ G s s) : s≤ 4:=by
  by_contra! o
  let ⟨S,T,E,z,w,i⟩:=h
  let ⟨a,m⟩:=ξ.1 (by omega : 0 < #S)
  let ⟨b,j⟩:=ξ.1 (by omega : 0 < #T)
  exact ᾬ g (i a m b j) (ϲ 4 w i m j (by omega) (by omega))
lemma 𝒢 (g : ğ G) (h : Ἇ G r) : r≤ 4:=by
  by_contra! o
  let ⟨S,T,E,z,w,x,y,i⟩:=h
  let ⟨b,m,j⟩:=ě (by omega : 1 < #T) y
  let e:=(i.2.2 x i.1 b m).2 (β j)
  exact ᾬ g e
    (὜ 4 w i i.1 m e (by omega) (by omega) (by omega) (by omega))
variable [Θ G.a]
structure õ (G : Γ X) [Θ G.a]
    (r : ℕ) (S T : Φ X) : Prop where
  ļ : 2≤ r
  Ļ : r≤ 4
  Đ : r≤ #S
  þ : r≤ #T
  â : ý S T
  ď : (ģ G S T∧(#S=r∨#T=r)) ∨
    ∃ x y,č G S T x y∧#S=r∧#T=r∧3≤ r
  Ī : ∀ v∉S∪T,#((S∪T).filter (G.a v))≤ r - 1
lemma õ.flip (h : õ G r S T) : õ G r T S where
  ļ:=h.ļ
  Ļ:=h.Ļ
  Đ:=h.þ
  þ:=h.Đ
  â:=h.â.s
  ď:=h.ď.e (λ ⟨o,g⟩↦α ⟨o.flip,g.s⟩)
    (λ ⟨x,y,m,g,i,j⟩↦β ⟨y,x,m.flip,i,g,j⟩)
  Ī:=by simpa [Ἰ T S] using h.Ī
omit [Δ X] in
lemma ϔ (v : X) (h : #S≤ #(S.filter (G.a v))) :
    ∀ a∈S,G.a v a:=by
  intro a g
  exact (φ.1 ((ĺ (œ (G.a v) S) h).s ▸ g)).2
lemma 𝓃 (z : 3∉G.cL) {x y v : X}
 (j : #S=r) (i : #T=r) (I : 3≤ r) (o : ý S T)
 (E : č G S T x y) (m : v∉S∪T) (g : ¬ Ģ G r r) :
    #((S∪T).filter (G.a v))≤ r - 1:=by
  let ⟨𝕭,𝕬,Y⟩:=E
  let R:=λ h↦m (Ĺ _ h)
  let Q:=λ h↦m (Ŏ _ h)
  let 𝕨 : #(S.filter (G.a v)) < r:=by
    by_contra! 𝕩
    let M:=ϔ v (j ▸ 𝕩)
    apply g
    refine ⟨S,Â v (T.D y),j,?_,?_,?_⟩
    · rw [τ (λ h↦Q (ο h)),
        Ĉ 𝕬,i]
      omega
    · exact Finset.disjoint_insert_right.2 ⟨R,o.mono_right (ú _ _)⟩
    · intro a L b J
      rcases κ.1 J with rfl|J
      exacts [(M a L).s,(Y a L b (ο J)).2 (β (ν J))]
  let V : #(T.filter (G.a v)) < r:=by
    by_contra! 𝕩
    let M:=ϔ v (i ▸ 𝕩)
    apply g
    refine ⟨Â v (S.D x),T,?_,i,?_,?_⟩
    · rw [τ (λ h↦R (ο h)),
        Ĉ 𝕭,j]
      omega
    · exact Finset.disjoint_insert_left.2 ⟨Q,o.mono_left (ú _ _)⟩
    · intro a L b J
      rcases κ.1 L with rfl|L
      exacts [M b J,(Y a (ο L) b J).2 (α (ν L))]
  by_cases 𝕫 : (S.filter (G.a v)).O
  · by_cases 𝕪 : (T.filter (G.a v)).O
    · let ⟨a,L⟩:=𝕫
      let ⟨b,J⟩:=𝕪
      let ⟨L,𝕧⟩:=φ.1 L
      let ⟨J,𝕦⟩:=φ.1 J
      let U : (S∪T).filter (G.a v)⊆{x,y}:=by
        intro w 𝕥
        let ⟨𝕥,N⟩:=φ.1 𝕥
        rcases υ.1 𝕥 with 𝕤|Z
        · by_cases h : w=x
          · simp [h]
          · exact (ϗ z N ((Y w 𝕤 b J).2 (α h)) 𝕦.s).e
        · by_cases h : w=y
          · simp [h]
          · exact (ϗ z 𝕧 ((Y a L w Z).2 (β h)) N.s).e
      have:=(μ U).t ϓ
      omega
    · rw [Finset.filter_union,Ŵ.1 𝕪,Finset.union_empty]
      omega
  · rw [Finset.filter_union,Ŵ.1 𝕫,἗]
    omega
lemma 𝓇 (J : 3∉G.cL) {v : X}
 (m : #S=s) (E : #T=t) (I : s≤ t)
 (w : ý S T) (o : ģ G S T) (z : v∉S∪T)
 (g : ∀ n,Ģ G s n→ n≤ t) (i : ¬ Ģ G (s+1) (s+1))
 (j : ¬ Ἇ G (s+1)) : #((S∪T).filter (G.a v))≤ s - 1:=by
  let Y : v∉S:=λ h↦z (Ĺ _ h)
  let V : v∉T:=λ h↦z (Ŏ _ h)
  let 𝕭 : #(S.filter (G.a v)) < s:=by
    by_contra! 𝕮
    let 𝕯:=ϔ v (m ▸ 𝕮)
    let hK : Ģ G s (t+1):=⟨S,Â v T,m,by
      rw [τ V,E],Finset.disjoint_insert_right.2 ⟨Y,w⟩,
      λ a L b N↦(κ.1 N).e (λ h↦h ▸ (𝕯 a L).s)
        (o a L b)⟩
    have:=g _ hK
    omega
  let 𝕧 : #(T.filter (G.a v)) < s:=by
    by_contra! 𝕮
    by_cases Z : t=s
    · let 𝕯:=ϔ v (by omega : #T≤ #(T.filter (G.a v)))
      let hK : Ģ G s (t+1):=⟨T,Â v S,E.t Z,by
        rw [τ Y,m,Z],Finset.disjoint_insert_right.2
        ⟨V,w.s⟩,λ a L b N↦(κ.1 N).e
          (λ h↦h ▸ (𝕯 a L).s) (o.flip a L b)⟩
      have:=g _ hK
      omega
    · let ⟨R,𝕨,𝕱⟩:=Finset.exists_subset_card_eq 𝕮
      let ⟨y,𝕳,𝕩⟩:=ŀ
        (by omega : #R < #T)
      let Q:=Ę 𝕳 (𝕨.t (œ (G.a v) T))
      let 𝕤:=Finset.disjoint_insert_left.2 ⟨λ h↦V (Q h),w.mono_right Q⟩
      let 𝕦 : #(Â v S)=s+1:=by rw [τ Y,m]
      let 𝕥 : #(Â y R)=s+1:=by rw [τ 𝕩,𝕱]
      let U : ∀ a∈Â v S,∀ b∈Â y R,a≠v∨b≠y→ G.a a b:=by
        intro a L b N M
        rcases κ.1 L with rfl|L
        · let 𝕰:=(κ.1 N).l (M.l (by simp))
          exact (φ.1 (𝕨 𝕰)).2
        · exact o a L b (Q N)
      by_cases 𝕪 : G.a v y
      · apply i
        refine ⟨_,_,𝕦,𝕥,𝕤,λ a L b N↦?_⟩
        by_cases M : a≠v∨b≠y
        · exact U a L b N M
        · push Not at M
          grind
      · apply j
        refine ⟨_,_,𝕦,𝕥,𝕤,v,y,by simp,by simp,λ a L b N↦⟨?_,U a L b N⟩⟩
        intro e
        by_contra! M
        exact 𝕪 (by simpa [M.1,M.2] using e)
  by_cases 𝕲 : (S.filter (G.a v)).O
  · let ⟨a,L⟩:=𝕲
    let ⟨L,𝕬⟩:=φ.1 L
    let 𝕨 : T.filter (G.a v)=∅:=Finset.eq_empty_of_forall_notMem λ b N↦by
      let ⟨N,𝕫⟩:=φ.1 N
      exact ϗ J 𝕬 (o a L b N) 𝕫.s
    rw [Finset.filter_union,𝕨,Finset.union_empty]
    omega
  · rw [Finset.filter_union,Ŵ.1 𝕲,἗]
    omega
lemma ῶ [Τ X] (g : ğ G) (h : 3∉G.cL)
    (i : 4∈G.cL) : ∃ r S T,õ G r S T:=by
  let s:=Nat.findGreatest (λ n↦Ģ G n n) 4
  let L:=𝒴 i
  let U : 2≤ s:=Nat.le_findGreatest (by simp) L
  let R : s≤ 4:=Nat.findGreatest_le _
  let m : Ģ G s s:=Nat.findGreatest_spec (P:=λ n↦Ģ G n n) (by simp : 2≤ 4) L
  let j : ¬ Ģ G (s+1) (s+1):=λ I↦by
    have : s+1≤ s:=Nat.le_findGreatest (𝒦 g I) I
    omega
  by_cases V : Ἇ G (s+1)
  · let Z:=𝒢 g V
    let ⟨S,T,z,M,J,x,y,o⟩:=V
    exact ⟨s+1,S,T,by
      refine ⟨by omega,Z,by omega,by omega,J,β ⟨x,y,o,z,M,by omega⟩,?_⟩
      exact λ v N↦𝓃 h z M (by omega) J o N j⟩
  · let t:=Nat.findGreatest (Ģ G s) (Ὣ X)
    let Y : ∀ n,Ģ G s n→ n≤ Ὣ X:=by
      rintro n ⟨_,T,-,rfl,-,-⟩
      exact ϐ T
    let Q : s≤ t:=Nat.le_findGreatest (Y s m) m
    let E : ∀ n,Ģ G s n→ n≤ t:=λ n I↦Nat.le_findGreatest (Y n I) I
    let w : Ģ G s t:=Nat.findGreatest_spec (Y s m) m
    let ⟨S,T,z,M,J,𝕤⟩:=w
    exact ⟨s,S,T,by
      refine ⟨U,R,by omega,by omega,J,α ⟨𝕤,α z⟩,?_⟩
      exact λ v N↦𝓇 h z M Q J 𝕤 N E j V⟩
end Cores
section Components
open Finset
variable {X : Type} [Τ X] [Δ X] {G : Γ X} [Θ G.a]
variable {S T F Q : Φ X}
omit [Τ X] [Θ G.a] in
lemma ὿ (m : 3 ∉ G.cL) (h : ģ G S T) (g : T.O) {a b : X}
    (j : a ∈ S) (i : b ∈ S) : ¬ G.a a b := by
  let ⟨t, g⟩ := g; exact λ e ↦ ϗ m e (h b i t g) (h a j t g).s
lemma ᾛ (g : ∀ v, v ∈ S ∪ T) {b : X} (j : ∀ a ∈ S, G.a b a)
    (i : ∀ a ∈ T, ¬ G.a b a) : G.d b = #S := by
  rw [ϡ]; congr 1; ext a; simp
  exact ⟨λ h ↦ (υ.1 (g a)).r (λ m ↦ i a m h), j a⟩
lemma 𝒺 (i : 3 ∉ G.cL) (h : õ G r S T)
 (g : ∀ v, 5 ≤ G.d v) : ∃ v, v ∉ S ∪ T := by
  by_contra! m
  rcases h.ď with ⟨o, N | J⟩ | ⟨x, y, Q, N, J, U⟩
  · let ⟨b, w⟩ := ξ.1 (by have := h.ļ; have := h.þ; omega : 0 < #T)
    have := ᾛ m (λ a j ↦ (o a j b w).s)
      (λ a j ↦ ὿ i o.flip (ξ.1 (by have := h.ļ; omega)) w j)
    have := g b; have := h.Ļ; omega
  · let ⟨b, w⟩ := ξ.1 (by have := h.ļ; have := h.Đ; omega : 0 < #S)
    have := ᾛ (S := T) (T := S) (by simpa [Ἰ T S] using m)
      (λ a j ↦ o b w a j)
      (λ a j ↦ ὿ i o (ξ.1 (by have := h.ļ; omega)) w j)
    have := g b; have := h.Ļ; omega
  · let ⟨I, M, o⟩ := Q
    let z : ģ G S (T.D y) := λ a j b w ↦
      (o a j b (ο w)).2 (β (ν w))
    let L := ξ.1 (by rw [Ĉ M, J]; omega : 0 < #(T.D y))
    let R : G.d x = #(T.D y) := by
      rw [ϡ]; congr 1; ext a; simp
      refine ⟨λ e ↦ ?_, λ ⟨E, j⟩ ↦ (o x I a j).2 (β E)⟩
      obtain j | j := υ.1 (m a)
      exacts [(὿ i z L I j e).e,⟨((o x I a j).1 e).l (by simp), j⟩]
    rw [Ĉ M, J] at R; have := h.Ļ; have := g x; omega
structure Ć (G : Γ X) (F Q : Φ X) : Prop where
  â : ý Q F
  ã : à G Q
  Ċ : ∀ v ∈ Q, ∀ w, G.a v w → w ∈ Q ∨ w ∈ F
  c2 : 2 ≤ #Q
lemma ᾶ (g : v ∈ Q) (i : ý Q F) (j : ∀ v ∈ Q, ∀ w, G.a v w → w ∈ Q ∨ w ∈ F) :
    G.d v = #(Q.filter (G.a v)) + #(F.filter (G.a v)) := by
  rw [ϡ, ← ŷ (i.mono (œ _ Q) (œ _ F))]
  congr 1; ext w; simp
  exact ⟨λ e ↦ (j v g w e).imp (λ h ↦ ⟨h, e⟩) (λ h ↦ ⟨h, e⟩), λ h ↦ h.e And.right And.right⟩
lemma 𝒣 (h : õ G r S T) (g : ∀ v, 5 ≤ G.d v) (i : ∃ v, v ∉ S ∪ T) :
    ∃ Q, Ć G (S ∪ T) Q := by
  let ⟨u, z⟩ := i
  let ⟨Q, R, j, J, L⟩ := ᾇ (B := G) ((S ∪ T)ᶜ) (u := u) (χ.2 z)
  let m := (j u).2 (È.refl (χ.2 z))
  let E:= δ.2 λ _ N M ↦ χ.1 (R N) M
  let o : ∀ v ∈ Q, ∀ w, G.a v w → w ∈ Q ∨ w ∈ S ∪ T := λ v I w e ↦
    if hw : w ∈ S ∪ T then β hw else α (L v I w (χ.2 hw) e)
  refine ⟨Q, E, J, o, ?_⟩
  have := ᾶ m E o; have := ἲ (B := G) m; have := g u; have := h.Ī u z; have := h.Ļ; omega
def ἢ (G : Γ X) [Θ G.a] (F Q : Φ X) : Φ X :=
  F.filter λ a ↦ ∃ v ∈ Q, G.a v a
lemma ᾯ (g : Þ G 4) (h : Ć G F Q) (i : 4 ≤ #F) : 4 ≤ #(ἢ G F Q) := by
  by_contra! j
  let R := ἢ G F Q; change #R < 4 at j
  let ⟨a, U, o⟩ := ŀ (by omega:#R < #F)
  let ⟨v, L⟩ := ξ.1 (by have := h.c2; omega : 0 < #Q)
  let ⟨w, I, z, J, m, e⟩ := ᾌ ((Í.1 g).2 R j)
    (λ _ N ↦ χ.2 λ M ↦ δ.1 h.â N ((œ _ _) M))
    L (χ.2 o) (λ E ↦ δ.1 h.â E U)
  exact χ.1 J (φ.2 ⟨(h.Ċ w I z e).l m, w, I, e⟩)
end Components
section Boundary
open Finset
variable {V : Type} [Τ V] [Δ V] {G : Γ V} [Θ G.a]
variable {F Q O : Φ V}
omit [Τ V] [Δ V] [Θ G.a] in
lemma 𝓍 {W : Type} {I : Γ W} (f : I →g G) (o : Ŭ f)
    {K : ς V} (i : ∀ w, f w ∉ K) {A₁ A₂ : Φ W} {P : V → V → Prop}
    (h : ∀ u ∈ A₁, ∀ v ∈ A₂, ∃ a b, P a b ∧ a ∈ K ∧ b ∈ K ∧ a ≠ b ∧ G.a a (f u) ∧ G.a (f v) b)
    {p : (Ě I A₁ A₂).W (ĥ 0) (ĥ 1)} (j : p.P) :
    ∃ a b, P a b ∧ ∃ q : G.W a b, q.P ∧ q.L = p.L ∧ ∀ z ∈ q.S, z ∈ K → z = a ∨ z = b := by
  obtain ⟨u, 𝕧, v, 𝕦, m, 𝕨, 𝕩, -⟩ := ᾏ j
  let ⟨a, b, M, Z, R, Y, 𝕥, 𝕤⟩ := h u 𝕧 v 𝕦
  let n := m.map f
  let Q := Ϻ f o 𝕨
  let E : ∀ z ∈ n.S, z ∉ K := λ z J ↦ by
    rw [ύ, ᾖ] at J; obtain ⟨w, -, rfl⟩ := J; exact i w
  let U : a ∉ (n.c 𝕤).S := by
    simp
    exact ⟨λ J ↦ E a J Z, Y⟩
  refine ⟨a, b, M, Ĥ 𝕥 (n.c 𝕤), (ᾎ 𝕥 (Q.c (λ J ↦ E b J R) 𝕤) U).1, by simp [n, 𝕩], ?_⟩
  intro z J N
  simp at J
  exact J.e α λ J ↦ J.e (λ Q ↦ (E z Q N).e) β
omit [Θ G.a] in
lemma 𝒳 (o : Þ G 4) (h : Ć G F Q) (j : O ⊆ F) (z : #O ≤ 1) (E : 4 ≤ #F)
    {A₁ A₂ : Φ (Q : ς V)} (g : A₁.O) (m : A₂.O)
    (i : ∀ v : (Q : ς V), ∀ a ∈ F, a ∉ O → G.a v.1 a → v ∈ A₁ ∨ v ∈ A₂) :
    ą (Ě (G.I (Q : ς V)) A₁ A₂) (ĥ 0) (ĥ 1) := by
  refine 𝓅 (ᾐ ⟨g.choose.1, g.choose.2⟩ h.ã) g m λ w C 𝕱 Y 𝕤 ↦ ?_
  let 𝕫 := C.image ĸ
  let 𝕨 : 𝕫 ⊆ (Â w.1 O)ᶜ := λ x 𝕬 ↦ by
    obtain ⟨a, M, rfl⟩ := ϑ.1 𝕬
    refine χ.2 λ 𝕮 ↦ ?_
    rcases κ.1 𝕮 with L | 𝕧
    exacts [ν (𝕱 M) (ψ L),δ.1 h.â a.2 (j 𝕧)]
  let ⟨a, M, 𝕥⟩ := ŀ (by omega : #O < #F)
  let J : a ∈ (Â w.1 O)ᶜ := χ.2 (by simp [𝕥, show a ≠ w.1 from λ L ↦ δ.1 h.â w.2 (L ▸ M)])
  let 𝕦 : a ∉ 𝕫 := λ J ↦ by obtain ⟨u, -, rfl⟩ := ϑ.1 J; exact δ.1 h.â u.2 M
  let ⟨b, 𝕰⟩ := Y
  let ⟨u, 𝕭, v, 𝕩, U, e⟩ := ᾌ ((Í.1 o).2 _ (by have := Ÿ w.1 O; dsimp [Â]; omega))
    𝕨 (἖ _ 𝕰) J 𝕦
  obtain ⟨c, 𝕪, rfl⟩ := ϑ.1 𝕭
  rcases h.Ċ c.1 c.2 v e with N | R
  · let d : (Q : ς V) := ⟨v, N⟩
    let Z : d ≠ w := λ L ↦ χ.1 𝕩 (κ.2 (α (ω ĸ L)))
    exact (U (἖ _ (𝕤 c 𝕪 d (by simp [Z]) e))).e
  · exact ⟨c, 𝕪, i c v R (λ 𝕯 ↦ χ.1 𝕩 (η 𝕯)) e⟩
omit [Τ V] in
lemma 𝒲 [Θ (Ě (G.I (Q : ς V)) A₁ A₂).a] (v : (Q : ς V)) :
    (Ě (G.I (Q : ς V)) A₁ A₂).d (ō v) =
      #(Q.filter (G.a v.1)) + ((if v ∈ A₁ then 1 else 0) + (if v ∈ A₂ then 1 else 0)) := by
  let I := G.I (Q : ς V)
  let R := Υ.F λ i : ä 2 ↦ v ∈ ť A₁ A₂ i
  let g : (Ě I A₁ A₂).N (ō v) = R.disjSum (I.N v) := by
    ext z; rcases z with i | w <;> simp [R]
  rw [← Λ, g, card_disjSum, Λ, 𝓎]
  simp only [R, card_filter, Fin.sum_univ_two, Ť, ŵ]; ac_rfl
def Ὠ (G : Γ V) (F : Φ V) (P : V → V → Prop) (q : ℕ):=
  ∃ m d, 2 ≤ m ∧ (d = 1 ∨ d = 2) ∧ ∀ i : ä q,
    ∃ a b, P a b ∧ ∃ p : G.W a b, p.P ∧ p.L = m + i.1 * d ∧ ∀ z ∈ p.S, z ∈ F → z = a ∨ z = b
lemma ᾷ (J : ĩ) (U : Þ G 4) (g : ∀ v, 5 ≤ G.d v)
 (c : Ć G F Q) (E : O ⊆ F) (N : #O ≤ 1) (R : 4 ≤ #F)
 {A₁ A₂ : Φ (Q : ς V)} (L : A₁.O) (M : A₂.O)
 (j : ∀ v : (Q : ς V), ∀ a ∈ F, a ∉ O → G.a v.1 a → v ∈ A₁ ∨ v ∈ A₂)
 (z : 1 ≤ q) (o : q ≤ 4)
 (loss : ∀ v : (Q : ς V), #(F.filter (G.a v.1)) + q ≤
 4 + ((if v ∈ A₁ then 1 else 0) + (if v ∈ A₂ then 1 else 0)))
 {P : V → V → Prop}
 (h : ∀ u ∈ A₁, ∀ v ∈ A₂, ∃ a b, P a b ∧ a ∈ F ∧ b ∈ F ∧ a ≠ b ∧ G.a a u.1 ∧ G.a v.1 b) :
    Ὠ G F P q := by
  let I := G.I (Q : ς V)
  let H := Ě I A₁ A₂
  let ⟨m, d, 𝕫, 𝕭, 𝕩⟩ := J (ä 2 ⊕ (Q : ς V)) H (ĥ 0) (ĥ 1) ę q z o (𝒳 U c E N R L M j)
    ⟨ō L.choose, by simp, by simp, by simp⟩ (by
      rintro (i | v) 𝕧 𝕦 _
      · rcases Ō i with rfl | rfl <;> contradiction
      · have := loss v; have 𝕯 := ᾶ v.2 c.â c.Ċ
        let 𝕮 := 𝒲 (G := G) (A₁ := A₁) (A₂ := A₂) v
        change H.d (Sum.inr v) = _ at 𝕮; have := g v.1; omega)
  refine ⟨m, d, 𝕫, 𝕭, λ i ↦ ?_⟩
  let ⟨p, 𝕪, 𝕬⟩ := 𝕩 i
  obtain ⟨a, b, 𝕤, t, 𝕨, Y, Z⟩ := 𝓍 (Embedding.induce (G := G) (Q : ς V)).toHom
    ū (K := (F : ς V)) (λ w 𝕥 ↦ δ.1 c.â w.2 𝕥) h 𝕪
  exact ⟨a, b, 𝕤, t, 𝕨, Y.t 𝕬, Z⟩
omit [Τ V] [Θ G.a] in
lemma ᾦ (w : ğ G) {P : V → V → Prop} (o : 1 ≤ p) (h : 1 ≤ q) (E : 6 ≤ p + q)
 (I : 1 ≤ n) (g : Ὠ G F P q) (À : ∀ a b, P a b → ∀ i : ä p, Ê G F a b (n + i.1 * 2)) :
    False := by
  let ⟨m, d, 𝕧, 𝕦, 𝕥⟩ := g
  let ⟨j, i, M⟩ := ῕ h o (by omega) 𝕦 (β rfl) m n 0
  let ⟨a, b, Y, t, 𝕤, J, Q⟩ := 𝕥 j
  let ⟨s, U, L, R⟩ := À a b Y i
  exact Ϡ w 𝕤 U (λ z Z N ↦ Q z Z (R z N)) (by rw [J, L]; omega) (by rw [J, L]; simpa using M)
def ŋ (G : Γ V) (Q S : Φ V):= ∃ v ∈ Q, ∃ a ∈ S, G.a v a
lemma ὠ (j : ĩ) (I : ğ G) (J : Þ G 4) (g : ∀ v, 5 ≤ G.d v)
 {S T Q O : Φ V} (c : õ G r S T) (e : Ć G (S ∪ T) Q)
 (h : O ⊆ T) (E : #O ≤ 1) (z : #O ≤ r - 2) (m : ģ G S (T \ O))
 (w : ŋ G Q S) (o : ŋ G Q (T \ O)) : False := by
  let A₁ : Φ (Q : ς V) := Υ.filter λ v ↦ ∃ a ∈ S, G.a v.1 a
  let A₂ : Φ (Q : ς V) := Υ.filter λ v ↦ ∃ b ∈ T \ O, G.a v.1 b
  let 𝕪 : A₁.O := let ⟨u, 𝕫, a, L, e⟩ := w; ⟨⟨u, 𝕫⟩, by simp [A₁]; exact ⟨a, L, e⟩⟩
  let 𝕩 : A₂.O := let ⟨v, 𝕤, b, U, e⟩ := o; ⟨⟨v, 𝕤⟩, φ.2 ⟨Ħ _, b, U, e⟩⟩
  let Z : ∀ v : (Q : ς V), ∀ a ∈ S ∪ T, a ∉ O → G.a v.1 a → v ∈ A₁ ∨ v ∈ A₂ := λ v a L 𝕭 Y ↦
    (υ.1 L).e (λ L ↦ α (by simp [A₁]; exact ⟨a, L, Y⟩))
      (λ L ↦ β (φ.2 ⟨Ħ _, a, ζ.2 ⟨L, 𝕭⟩, Y⟩))
  let 𝕰 := c.ļ; have 𝕯 := c.Ļ
  let 𝕴 : 4 ≤ #(S ∪ T) := by rw [ŷ c.â]; have := c.Đ; have := c.þ; omega
  refine ᾦ I (F := S ∪ T) (P := λ a b ↦ a ∈ S ∧ b ∈ T ∧ G.a a b) (p := r) (q := 6 - r) (n := 1)
    (by omega) (by omega) (by omega) (by simp) ?_ ?_
  · refine ᾷ j J g e (h.t Ἱ) E 𝕴 𝕪 𝕩 Z (by omega) (by omega) ?_ ?_
    · intro v
      let 𝕨 := c.Ī v.1 (λ 𝕤 ↦ δ.1 e.â v.2 𝕤)
      by_cases M : v ∈ A₁
      · simp only [M, if_true]; omega
      by_cases N : v ∈ A₂
      · simp only [M, N, if_false, if_true]; omega
      let 𝕥 : (S ∪ T).filter (G.a v.1) ⊆ O := λ a L ↦ by
        let ⟨L, Y⟩ := φ.1 L; by_contra 𝕱; exact (Z v a L 𝕱 Y).e M N
      have := μ 𝕥; simp only [M, N, if_false]; omega
    · intro u 𝕫 v 𝕤
      let ⟨a, L, Y⟩ := (φ.1 𝕫).2; have ⟨b, U, 𝕵⟩ := (φ.1 𝕤).2
      let R := (ζ.1 U).1
      exact ⟨a, b, ⟨L, R, m a L b U⟩, Ĺ _ L, Ŏ _ R,
        λ 𝕳 ↦ δ.1 c.â L (𝕳 ▸ R), Y.s, 𝕵⟩
  · intro a b ⟨L, U, 𝕮⟩ i
    let 𝕧 : i.1 + 1 ≤ #S := i.isLt.trans_le c.Đ
    let 𝕦 : i.1 + 1 ≤ #T := i.isLt.trans_le c.þ
    rcases c.ď with ⟨𝕬, -⟩ | ⟨x, y, 𝕲, 𝕷, 𝕶, 𝕸⟩
    · simpa [Nat.add_comm, Nat.mul_comm] using ϲ i.1 c.â 𝕬 L U 𝕧 𝕦
    · simpa [Nat.add_comm, Nat.mul_comm] using ὜ i.1 c.â 𝕲 L U 𝕮 𝕧 𝕦 (by omega) (by omega)
lemma ᾤ (h : ĩ) (o : ğ G) (w : Þ G 4) (g : ∀ v, 5 ≤ G.d v)
 {S T Q : Φ V} (c : õ G r S T) (e : Ć G (S ∪ T) Q)
 (i : č G S T x y) (z : 3 ≤ r) (m : ŋ G Q S) (j : ŋ G Q (T.erase y)) : False :=
  ὠ h o w g c e (O := {y}) (by simpa using i.2.1) (by simp) (by simp; omega)
    (λ a I b E ↦ (i.2.2 a I b (ζ.1 E).1).2 (β (by simpa using (ζ.1 E).2)))
    m (by simpa [sdiff_singleton_eq_erase] using j)
lemma ὆ (j : ĩ) (z : ğ G) (m : Þ G 4) (g : ∀ v, 5 ≤ G.d v)
 {S T Q : Φ V} (c : õ G r S T) (e : Ć G (S ∪ T) Q) (o : ¬ ŋ G Q T) : False := by
  let 𝖀 := c.ļ; have 𝕿 := c.Ļ
  let 𝕻 : 4 ≤ #(S ∪ T) := by rw [ŷ c.â]; have := c.Đ; have := c.þ; omega
  have left (v : (Q : ς V)) {a : V} (E : a ∈ S ∪ T) (M : G.a v.1 a) : a ∈ S :=
    (υ.1 E).r (λ 𝕶 ↦ o ⟨v.1, v.2, a, 𝕶, M⟩)
  let R := ἢ G (S ∪ T) Q
  let 𝖃 : 4 ≤ #R := ᾯ m e 𝕻
  let 𝕦 : R ⊆ S := λ a E ↦ let ⟨E, v, L, 𝕷⟩ := φ.1 E; left ⟨v, L⟩ E 𝕷
  let 𝖌 : 4 ≤ #S := 𝖃.t (μ 𝕦)
  let ⟨U, 𝕵⟩ := ξ.1 (by omega : 0 < #R)
  let ⟨𝖆, Z, 𝕴⟩ := ě (by omega : 1 < #R) U
  obtain ⟨-, u, 𝕭, 𝖍⟩ := φ.1 𝕵
  obtain ⟨-, v, L, 𝕷⟩ := φ.1 Z
  let N (w : (Q : ς V)) := S.filter (G.a w.1)
  have 𝕧 (w : (Q : ς V)) : (S ∪ T).filter (G.a w.1) = N w := by
    ext a; simp only [φ, N]
    exact ⟨λ h ↦ ⟨left w h.1 h.2, h.2⟩, λ h ↦ ⟨Ĺ _ h.1, h.2⟩⟩
  let A₁ := Υ.filter λ w ↦ 2 ≤ #(N w) ∨ U ∈ N w
  let A₂ := Υ.filter λ w ↦ ((N w).D U).O
  let 𝕪 : A₁.O := ⟨⟨u, 𝕭⟩, by grind⟩
  let 𝕩 : A₂.O := ⟨⟨v, L⟩, by simp [A₂]; exact ⟨𝖆, ε.2 ⟨𝕴, φ.2 ⟨𝕦 Z, 𝕷⟩⟩⟩⟩
  have J (w : (Q : ς V)) (a : V) (E : a ∈ N w) : w ∈ A₁ ∨ w ∈ A₂ :=
    if h : a = U then α (by simp [A₁, h ▸ E]) else β (by simp [A₂]; exact ⟨a, ε.2 ⟨h, E⟩⟩)
  let q := if r = 2 then 4 else 3
  let p := 6 - q
  let 𝖋 : q = 4 ∨ q = 3 := by dsimp [q]; split_ifs <;> simp
  refine ᾦ z (F := S ∪ T) (P := λ a b ↦ a ∈ S ∧ b ∈ S ∧ a ≠ b) (p := p) (q := q) (n := 2)
    (by dsimp [p]; omega) (by omega) (by dsimp [p]; omega) (by simp) ?_ ?_
  · refine ᾷ j m g e (O := ∅) (by simp) (by simp) 𝕻 𝕪 𝕩
      (λ w a E _ M ↦ J w a (φ.2 ⟨left w E M, M⟩)) (by omega) (by omega) ?_ ?_
    · intro w; rw [𝕧]
      let 𝕱 := c.Ī w.1 (λ 𝕬 ↦ δ.1 e.â w.2 𝕬); rw [𝕧] at 𝕱
      by_cases 𝕸 : 2 ≤ #(N w)
      · let ⟨a, E, 𝕯⟩ := ě (by omega : 1 < #(N w)) U
        let 𝕽 : w ∈ A₁ := by simp [A₁, 𝕸]
        let 𝕼 : w ∈ A₂ := by simp [A₂]; exact ⟨a, ε.2 ⟨𝕯, E⟩⟩
        let 𝕮 : q = 3 := by dsimp [q]; rw [if_neg (by omega)]
        simp only [𝕽, 𝕼, if_true, 𝕮]; omega
      · by_cases 𝖈 : #(N w) = 0
        · omega
        · let ⟨a, E⟩ := ξ.1 (by omega : 0 < #(N w))
          rcases J w a E with Y | Y <;> simp only [Y, if_true] <;> omega
    · intro w 𝕬 𝖇 𝕫
      let ⟨b, 𝕨⟩ := (φ.1 𝕫).2
      let ⟨𝕳, 𝕲⟩ := ε.1 𝕨
      let ⟨a, E, I⟩ : ∃ a ∈ N w, a ≠ b := (φ.1 𝕬).2.e
        (λ Y ↦ ě (by omega) b) (λ Y ↦ ⟨U, Y, 𝕳.s⟩)
      let ⟨𝕥, M⟩ := φ.1 E; have ⟨𝕤, 𝖅⟩ := φ.1 𝕲
      exact ⟨a, b, ⟨𝕥, 𝕤, I⟩, Ĺ _ 𝕥, Ĺ _ 𝕤, I, M.s, 𝖅⟩
  · intro a b ⟨E, 𝕨, I⟩ i
    let 𝕺 := i.isLt
    let 𝖁 : i.1 < 3 := by dsimp [p] at 𝕺; omega
    let 𝕰 : i.1 + 1 ≤ #T := by
      let 𝕾 := c.þ
      by_cases 𝖂 : r = 2
      · simp [p, q, 𝖂] at 𝕺; omega
      · omega
    rcases c.ď with ⟨𝕱, -⟩ | ⟨x, y, 𝕹, 𝖉, 𝕾, 𝖊⟩
    · simpa [Nat.add_comm, Nat.mul_comm] using ὶ i.1 c.â 𝕱 E 𝕨 I (by omega) 𝕰
    · let 𝖄 := ὶ i.1 (c.â.mono_right (ú y T))
        (λ u 𝕭 v L ↦ (𝕹.2.2 u 𝕭 v (ο L)).2 (β (ν L)))
        E 𝕨 I (by omega) (by rw [Ĉ 𝕹.2.1]; omega)
      simpa [Nat.add_comm, Nat.mul_comm] using 𝖄.mono (union_subset_union Subset.rfl (ú y T))
lemma Ῠ (h : ĩ) (i : ğ G) (j : Þ G 4) (g : ∀ v, 5 ≤ G.d v)
    (m : 3 ∉ G.cL) : 4 ∉ G.cL := by
  intro M
  let ⟨r, S, T, c⟩ := ῶ i m M
  let ⟨Q, e⟩ := 𝒣 c g (𝒺 m c g)
  let Z : Ć G (T ∪ S) Q := by simpa [Ἰ T S] using e
  by_cases L : ŋ G Q S
  · by_cases I : ŋ G Q T
    · rcases c.ď with ⟨V, -⟩ | ⟨x, y, U, 𝕧, 𝕦, R⟩
      · exact ὠ h i j g c e (O := ∅) (by simp) (by simp) (by simp) (by simpa using V) L (by simpa using I)
      · by_cases E : ŋ G Q (T.D y)
        · exact ᾤ h i j g c e U R L E
        · let J : ŋ G Q (S.D x) := by
            by_contra 𝕤
            let 𝕥 : 4 ≤ #(S ∪ T) := by rw [ŷ c.â]; omega
            let V := ᾯ j e 𝕥
            let w : ἢ G (S ∪ T) Q ⊆ {x, y} := λ a o ↦ by
              let ⟨o, v, N, Y⟩ := φ.1 o
              rcases υ.1 o with o | o
              · by_cases z : a = x
                · simp [z]
                · exact (𝕤 ⟨v, N, a, ε.2 ⟨z, o⟩, Y⟩).e
              · by_cases z : a = y
                · simp [z]
                · exact (E ⟨v, N, a, ε.2 ⟨z, o⟩, Y⟩).e
            have := (μ w).t ϓ; omega
          exact ᾤ h i j g c.flip Z U.flip R I J
    · exact ὆ h i j g c e I
  · exact ὆ h i j g c.flip Z L
end Boundary
end DeanK5
end M5
section M6
namespace DeanK5
open SimpleGraph Finset
variable {V : Type} {B : Γ V}
structure Ľ (B : Γ V) (x y : V) (S : ς V) where
  walk : B.W x y
  ĉ : walk.P
  ê : ∀ v ∈ walk.S, v ∈ S
def ϯ {X : Φ V} {x y : (X : ς V)} (p : (B.I (X : ς V)).W x y) (hp : p.P) :
    Ľ B x.1 y.1 (X : ς V) where
  walk := p.map (Embedding.induce (X : ς V)).toHom
  ĉ := Ϻ _ (Embedding.induce (G := B) (X : ς V)).injective hp
  ê := λ v hv ↦ by
    change v ∈ (p.map (Embedding.induce (G := B) (X : ς V)).toHom).S at hv
    rw [ύ, ᾖ] at hv; obtain ⟨w, -, rfl⟩ := hv; exact w.2
def Ľ.attach {x y u v : V} {S : ς V} (P : Ľ B x y S) (hu : B.a u x) (hv : B.a y v)
    (huS : u ∉ S) (hvS : v ∉ S) (hne : u ≠ v) : Ľ B u v (Â u (Â v S)) where
  walk := (Ĥ hu P.walk).c hv
  ĉ := (𝓼 (ᾎ hu P.ĉ (λ h ↦ huS (P.ê _ h))).1 hv (by
    simp only [ŉ, Ι, not_or]; exact ⟨hne.s, λ h ↦ hvS (P.ê _ h)⟩)).1
  ê := λ z hz ↦ by
    simp only [ἵ, ŉ, ᾗ, Ι, 𝔊, or_false] at hz
    exact hz.e (λ h ↦ h.e α (λ h ↦ β (β (P.ê _ h)))) (λ h ↦ β (α h))
lemma ᾪ (I : ğ B) {a b c d : V} {S T L R : ς V} (A : ų B a b 3 S) (C : ų B c d 3 T)
    (P : Ľ B a c L) (Q : Ľ B d b R) (g : ∀ z ∈ S, z ∈ T → z = a ∨ z = b)
    (m : ∀ z ∈ S, z ∈ L → z = a) (h : ∀ z ∈ S, z ∈ R → z = b)
    (w : ∀ z ∈ L, z ∈ T → z = c) (o : ∀ z ∈ R, z ∈ T → z = d) (E : ý L R) : False := by
  let ⟨s, 𝕧, 𝕥, U, A⟩ := A; have ⟨t, 𝕦, 𝕤, N, C⟩ := C
  choose p hp hlp hsp using A; choose q hq hlq hsq using C
  have Z (j : ä 3) : (P.walk.p (q j)).P :=
    (ŝ P.ĉ (hq j) (λ z M J ↦ w z (P.ê z M) (hsq j z J))).1
  have Y (j : ä 3) : ((P.walk.p (q j)).p Q.walk).P :=
    (ŝ (Z j) Q.ĉ λ z M J ↦ by
      rcases (Ϩ _ _).1 M with M | M
      · exact (𝔉.1 E (P.ê z M) (Q.ê z J)).e
      · exact o z (Q.ê z J) (hsq j z M)).1
  refine 𝔇 I (a₁ := s) (a₂ := t) (b := P.walk.L + Q.walk.L)
    (by simp) (by simp) (by simp) U N p (λ j ↦ (P.walk.p (q j)).p Q.walk)
    (λ i ↦ ⟨hp i, hlp i⟩) (λ j ↦ ⟨Y j, by simp only [ἶ, hlq]; omega⟩) ?_ ?_
  · intro i j z M J; simp only [Ϩ] at J
    rcases J with (J | J) | J
    · exact α (m z (hsp i z M) (P.ê z J))
    · exact g z (hsp i z M) (hsq j z J)
    · exact β (h z (hsp i z M) (Q.ê z J))
  · intro i j; simp only [ἶ, hlp, hlq]; omega
def Ŗ (X : Φ V) (Y : Φ (X : ς V)) : Φ V := Y.map ⟨ĸ, ū⟩
lemma û :
    v ∈ Ŗ X Y ↔ ∃ hv : v ∈ X, (⟨v, hv⟩ : (X : ς V)) ∈ Y := by
  simp only [Ŗ, mem_map, Function.Embedding.coeFn_mk]
  exact ⟨λ ⟨⟨w, h⟩, g, e⟩ ↦ e ▸ ⟨h, g⟩, λ ⟨hv, g⟩ ↦ ⟨⟨v, hv⟩, g, rfl⟩⟩
lemma ι : Ŗ X Y ⊆ X := λ _ h ↦ (û.1 h).choose
lemma ö : v.1 ∈ Ŗ X Y ↔ v ∈ Y :=
  ⟨λ h ↦ (û.1 h).choose_spec, λ h ↦ û.2 ⟨v.2, h⟩⟩
def 𝒿 (X : Φ V) (Y : Φ (X : ς V)) :
    (B.I (X : ς V)).I (Y : ς (X : ς V)) ≃g B.I (Ŗ X Y : ς V) where
  toEquiv := ⟨λ v ↦ ⟨v.1.1, ö.2 v.2⟩,
    λ v ↦ ⟨⟨v.1, ι v.2⟩, ö.1 v.2⟩, λ _ ↦ rfl, λ _ ↦ rfl⟩
  map_rel_iff' := Iff.rfl
def ὗ {K : Φ V} {a b : (K : ς V)} (p : (B.I (K : ς V)).W a b) (hp : p.P) :
    Ľ B a.1 b.1 {z | ∃ w ∈ p.S, w.1 = z} where
  walk := (ϯ p hp).walk
  ĉ := (ϯ p hp).ĉ
  ê := λ _ hz ↦ ᾖ.1 ((ύ (Embedding.induce (G := B) (K : ς V)).toHom p) ▸ hz)
def Ľ.𝔋 {a b : V} {S : ς V} (P : Ľ B a b S) : Ľ B b a S :=
  ⟨P.walk.R, P.ĉ.R, λ z hz ↦ P.ê z (by simpa only [Walk.support_reverse, List.mem_reverse] using hz)⟩
section Host
variable [Τ V] [Δ V] [Θ B.a]
lemma ᾵ (K : Φ V) (v : V) :
    B.d v = #(K.filter (B.a v)) + #(Kᶜ.filter (B.a v)) := by
  rw [ϡ, ← ŷ (disjoint_compl_right.mono (œ _ K) (œ _ Kᶜ))]
  congr 1; ext w; simp; tauto
lemma ϛ (g : ∀ v, 5 ≤ B.d v) {K X : Φ V} {v : V} (i : #(K.filter (B.a v)) ≤ 1)
    (h : ∀ w ∈ Kᶜ, B.a v w → w ∈ X) : 4 ≤ #(X.filter (B.a v)) := by
  let m := ᾵ (B := B) K v
  let E : #(Kᶜ.filter (B.a v)) ≤ #(X.filter (B.a v)) :=
    μ λ w z ↦ let ⟨o, j⟩ := φ.1 z; φ.2 ⟨h w o j, j⟩
  have := g v; omega
omit [Τ V] [Δ V] [Θ B.a] in
lemma ῭ {X : Φ V} (i : Þ (B.I (X : ς V)) 2) {a b : V} (h : a ∈ X) (j : b ∈ X) (g : a ≠ b) :
    ą (B.I (X : ς V)) ⟨a, h⟩ ⟨b, j⟩ :=
  ⟨λ e ↦ g (ω ĸ e), i.1, λ S m ↦ (i.2 S m).mono (λ _ _ h ↦ α h)⟩
lemma ϰ (h : ĩ) {X : Φ V} {a b : V} (j : a ∈ X) (i : b ∈ X) (g : a ≠ b)
    (o : Þ (B.I (X : ς V)) 2) (m : ∀ v ∈ X, v ≠ a → v ≠ b → 4 ≤ #(X.filter (B.a v))) :
    ų B a b 3 (X : ς V) :=
  Ἵ h j i (῭ o j i g) m
noncomputable def á (B : Γ V) (K X : Φ V) : Φ V := by
  classical exact K.filter λ y ↦ ∃ x ∈ X, B.a y x
omit [Τ V] [Δ V] [Θ B.a] in
lemma ß : y ∈ á B K X ↔ y ∈ K ∧ ∃ x ∈ X, B.a y x := by
  classical exact φ
omit [Θ B.a] in
lemma ὁ (z : Þ B 4) {K X T : Φ V} (w : X ⊆ Kᶜ) (j : X.O) (o : ý X T)
 (m : ∀ x ∈ X, ∀ v ∈ Kᶜ, B.a x v → v ∈ X ∨ v ∈ T) (g : y ∉ X) (h : y ∉ T)
 (i : y ∉ á B K X) : 4 ≤ #(T ∪ á B K X) := by
  by_contra! I
  let ⟨x, Y⟩ := j
  let M : X ⊆ (T ∪ á B K X)ᶜ := λ v L ↦ χ.2 λ R ↦
    (υ.1 R).e (δ.1 o L) (λ R ↦ χ.1 (w L) (ß.1 R).1)
  let ⟨u, U, v, L, N, E⟩ := ᾌ ((Í.1 z).2 _ I) M Y (by simp [h, i]) g
  by_cases J : v ∈ K
  exacts [χ.1 L (Ŏ _ (ß.2 ⟨J, u, U, E.s⟩)),(m u U v (χ.2 J) E).e N (λ Q ↦ χ.1 L (Ĺ _ Q))]
structure Ϧ (B : Γ V) [Τ V] [Δ V] [Θ B.a] (K : Φ V) : Prop where
  conn : Þ (B.I (K : ς V)) 2
  ŏ : ∀ v ∈ Kᶜ, #(K.filter (B.a v)) ≤ 1
structure Ł (B : Γ V) (W E : Φ V) (b : V) : Prop where
  Ϭ : b ∈ E
  sub : E ⊆ W
  conn : Þ (B.I (E : ς V)) 2
  Ċ : ∀ v ∈ E, v ≠ b → ∀ w ∈ W, B.a v w → w ∈ E
omit [Τ V] [Δ V] [Θ B.a] in
lemma ῢ {K : Φ V} (hK : Þ (B.I (K : ς V)) 2) {a b : V} (h : a ∈ K) (g : b ∈ K) :
    Ψ (Ľ B a b (K : ς V)) :=
  let ⟨p, i⟩ := 𝓗 ((ἰ hK).preconnected ⟨a, h⟩ ⟨b, g⟩); ⟨ϯ p i⟩
omit [Τ V] [Δ V] in
lemma ᾝ {Q W : Φ V} (i : Q ⊆ W) (h : ∀ v ∈ Q, ∀ w ∈ W, B.a v w → w ∈ Q)
    (j : ∀ v ∈ Q, 4 ≤ #(Q.filter (B.a v))) {E : Φ (Q : ς V)} {b : (Q : ς V)}
    (g : Η (B.I (Q : ς V)) E b) : Ł B W (Ŗ Q E) b.1 := by
  let z : ∀ v ∈ Ŗ Q E, v ≠ b.1 → ∀ w ∈ W, B.a v w → w ∈ Ŗ Q E := λ v N L w R J ↦ by
    let ⟨M, o⟩ := û.1 N
    let m := h v M w R J
    exact û.2 ⟨m, g.2.2.1 ⟨v, M⟩ o (λ e ↦ L (ω ĸ e)) ⟨w, m⟩ J⟩
  let ⟨v, N, L⟩ := ě (by have := g.2.1; omega : 1 < #E) b
  let o := ö.2 N
  let U := ἲ (B := B) o
  let 𝕤 : #(Q.filter (B.a v.1)) ≤ #((Ŗ Q E).filter (B.a v.1)) :=
    μ λ w R ↦ let ⟨m, Y⟩ := φ.1 R
      φ.2 ⟨z _ o (λ e ↦ L (ψ e)) w (i m) Y, Y⟩
  let Z := j v.1 v.2
  let 𝕥 : #(Ŗ Q E) = #E := card_map _
  exact ⟨ö.2 g.1, λ _ N ↦ i (ι N), 𝓭 (𝒿 Q E) (g.2.2.2.l (by omega)), z⟩
lemma Έ (g : Þ B 4) {K E : Φ V} (C : Ϧ B K) {b : V} (A : Ł B Kᶜ E b) :
    3 ≤ #(á B K (E.erase b)) := by
  by_contra! R
  let U : 2 < #K := by simpa using C.conn.1
  let ⟨y, J, j⟩ := ŀ (by omega : #(á B K (E.erase b)) < #K)
  let Y : 2 < #E := by simpa using A.conn.1
  let ⟨u, N, z⟩ := ě (by omega : 1 < #E) b
  let L := ὁ g (K := K) (X := E.erase b) (T := {b}) (λ _ h ↦ A.sub (ο h))
    ⟨u, ε.2 ⟨z, N⟩⟩ (by simp) (λ v h w M Q ↦ by
      let o := A.Ċ v (ο h) (ν h) w M Q
      by_cases e : w = b <;> simp [o, e])
    (λ m ↦ χ.1 (A.sub (ο m)) J)
    (λ i ↦ χ.1 (A.sub A.Ϭ) (σ.1 i ▸ J)) j
  let I := Ἐ ({b} : Φ V) (á B K (E.erase b))
  rw [Ϫ] at I; omega
lemma ὴ (m : ĩ) (U : ğ B) (N : Þ B 4) (g : ∀ v, 5 ≤ B.d v)
    {K Q : Φ V} (C : Ϧ B K) (o : Q ⊆ Kᶜ) (J : Q.O) (i : à B Q)
    (j : ∀ v ∈ Q, ∀ w ∈ Kᶜ, B.a v w → w ∈ Q) : Þ (B.I (Q : ς V)) 2 := by
  have hd v (Z : v ∈ Q) := ϛ g (C.ŏ v (o Z)) (j v Z)
  let ⟨q, 𝕶⟩ := J
  let 𝕩 : 2 < Ὣ (Q : ς V) := by have := hd q 𝕶; have := ἲ (B := B) 𝕶; simpa using (by omega:2 < #Q)
  by_contra 𝕸
  let ⟨E, b, F, d, 𝖐, 𝖏, 𝖁, 𝕼, 𝕻, p, 𝖈, 𝕷⟩ := 𝔅 (ᾐ ⟨q, 𝕶⟩ i) 𝕩 𝕸
  let X := Ŗ Q E; let Y := Ŗ Q F; let W := Kᶜ
  let A : Ł B W X b.1 := ᾝ o j hd 𝖐
  let D : Ł B W Y d.1 := ᾝ o j hd 𝖏
  let 𝖀 : ∀ v ∈ X, v ∉ K := λ _ Z ↦ χ.1 (A.sub Z)
  let 𝕿 : ∀ v ∈ Y, v ∉ K := λ _ Z ↦ χ.1 (D.sub Z)
  have hx v (Z : v ∈ X) (hvb : v ≠ b.1) := ϛ g (C.ŏ v (A.sub Z)) (A.Ċ v Z hvb)
  have hy v (Z : v ∈ Y) (𝕤 : v ≠ d.1) := ϛ g (C.ŏ v (D.sub Z)) (D.Ċ v Z 𝕤)
  let 𝕮 : ∀ v ∈ X, v ∈ Y → v = b.1 ∧ v = d.1 := λ v Z 𝖆 ↦ by
    let ⟨𝕦, 𝕳⟩ := û.1 Z
    let 𝕫 := (ö (v := ⟨v, 𝕦⟩)).1 𝖆
    by_cases e : (⟨v, 𝕦⟩ : (Q : ς V)) = b
    · let 𝖉 : (⟨v, 𝕦⟩ : (Q : ς V)) = d := by by_contra 𝕭; exact 𝕼 (e ▸ ε.2 ⟨𝕭, 𝕫⟩)
      exact ⟨ω ĸ e, ω ĸ 𝖉⟩
    · let 𝕧 := ε.2 ⟨e, 𝕳⟩
      by_cases f : (⟨v, 𝕦⟩ : (Q : ς V)) = d
      exacts [(𝕻 (f ▸ 𝕧)).e,(δ.1 𝖁 𝕧 (ε.2 ⟨f, 𝕫⟩)).e]
  let R : ς V := {z | z ∈ W ∧ (z ∈ X → z = b.1) ∧ (z ∈ Y → z = d.1)}
  let l := ϯ p 𝖈
  let P : Ľ B b.1 d.1 R := ⟨l.walk, l.ĉ, λ v Z ↦ by
    rw [show l.walk.S = p.S.map ĸ from ύ _ p, ᾖ] at Z
    obtain ⟨z, 𝕪, rfl⟩ := Z; have ⟨𝖄, 𝖃⟩ := 𝕷 z 𝕪
    refine ⟨o z.2, λ 𝕲 ↦ ?_, λ 𝕱 ↦ ?_⟩
    · by_contra e; exact 𝖄 (ε.2 ⟨λ f ↦ e (ω ĸ f), ö.1 𝕲⟩)
    · by_contra e; exact 𝖃 (ε.2 ⟨λ f ↦ e (ω ĸ f), ö.1 𝕱⟩)⟩
  let 𝖎 := Έ N C A; have 𝖍 := Έ N C D
  let ⟨a, 𝖌⟩ := ξ.1 (by omega : 0 < #(á B K (X.erase b.1)))
  let ⟨e, 𝖊, 𝖋⟩ := ě (by omega : 1 < #(á B K (Y.erase d.1))) a
  let ⟨𝕾, u, 𝖂, 𝕽⟩ := ß.1 𝖌
  let ⟨𝕺, v, Z, 𝕹⟩ := ß.1 𝖊
  let 𝕨 := ο 𝖂; have 𝕥 := ο Z
  let 𝕬 := ν 𝖂; have 𝕤 := ν Z
  let 𝕵 : u ∉ Y := λ h ↦ 𝕬 (𝕮 u 𝕨 h).1
  let 𝖇 : v ∉ X := λ h ↦ 𝕤 (𝕮 v h 𝕥).2
  let 𝕴 : u ≠ v := λ e ↦ 𝕵 (e ▸ 𝕥)
  let ⟨L⟩ := ῢ C.conn 𝕾 𝕺
  let M := L.attach 𝕽.s 𝕹 (𝖀 u 𝕨) (𝕿 v 𝕥) 𝕴
  let 𝖑 : Ľ B v u (Â u (Â v (K : ς V))) := M.𝔋
  refine ᾪ U (ϰ m 𝕥 D.Ϭ 𝕤 D.conn (λ z 𝕪 _ 𝕯 ↦ hy z 𝕪 𝕯)) (ϰ m 𝕨 A.Ϭ 𝕬 A.conn (λ z 𝕪 _ 𝕰 ↦ hx z 𝕪 𝕰)) 𝖑 P ?_ ?_ ?_ ?_ ?_ (𝔉.2 ?_)
  all_goals
    intro z; simp
    let 𝖅 : z ∈ W → z ∉ K := χ.1; grind
lemma ὾ {K : Φ V} (C : Ϧ B K) {x a b : V} (j : x ∈ Kᶜ) (o : a ∈ K) (m : b ∈ K)
    (i : a ≠ b) (h : B.a x a) (g : B.a x b) : False :=
  (show ¬ 1 < #(K.filter (B.a x)) by have := C.ŏ x j; omega)
    (ĭ.2 ⟨a, φ.2 ⟨o, h⟩, b, φ.2 ⟨m, g⟩, i⟩)
lemma ὥ (U : ĩ) (𝕱 : ğ B) (E : ∀ v, 5 ≤ B.d v)
    {K X Y : Φ V} (C : Ϧ B K) (𝕬 : X ⊆ Kᶜ) (𝕩 : Y ⊆ Kᶜ) (𝕪 : ý X Y)
    (𝕫 : Þ (B.I (X : ς V)) 2) (𝕨 : Þ (B.I (Y : ς V)) 2)
    (R : ∀ v ∈ X, ∀ w ∈ Kᶜ, B.a v w → w ∈ X) (Q : ∀ v ∈ Y, ∀ w ∈ Kᶜ, B.a v w → w ∈ Y)
    {a₁ a₂ 𝕦 𝕥 : (K : ς V)} {L J 𝕤 Z : V} (h : L ∈ X) (j : J ∈ X) (g : 𝕤 ∈ Y) (i : Z ∈ Y)
    (N : B.a L a₁.1) (o : B.a a₂.1 J) (M : B.a 𝕦.1 𝕤) (m : B.a Z 𝕥.1)
    (𝕰 : a₁ ≠ a₂) (𝕯 : 𝕦 ≠ 𝕥) {p : (B.I (K : ς V)).W a₁ 𝕦} {q : (B.I (K : ς V)).W a₂ 𝕥}
    (𝕮 : p.P) (𝕭 : q.P) (𝕧 : ∀ z ∈ p.S, z ∉ q.S) : False := by
  let 𝕶 : ∀ z ∈ X, z ∉ K := λ _ 𝕲 ↦ χ.1 (𝕬 𝕲)
  let 𝕵 : ∀ z ∈ Y, z ∉ K := λ _ 𝕲 ↦ χ.1 (𝕩 𝕲)
  have hxu v (𝕳 : v ∈ X) := ϛ E (C.ŏ v (𝕬 𝕳)) (R v 𝕳)
  have hyv v (𝕳 : v ∈ Y) := ϛ E (C.ŏ v (𝕩 𝕳)) (Q v 𝕳)
  let 𝕼 : L ≠ J := by rintro rfl; exact ὾ C (𝕬 h) a₁.2 a₂.2 (λ e ↦ 𝕰 (ψ e)) N o.s
  let 𝕳 : 𝕤 ≠ Z := by rintro rfl; exact ὾ C (𝕩 g) 𝕦.2 𝕥.2 (λ e ↦ 𝕯 (ψ e)) M.s m
  let 𝕴 : ∀ z ∈ X, z ∉ Y := δ.1 𝕪
  let A : ς V := {z | ∃ w ∈ p.S, w.1 = z}
  let D : ς V := {z | ∃ w ∈ q.S, w.1 = z}
  let 𝕸 : A ⊆ (K : ς V) := by rintro _ ⟨w, -, rfl⟩; exact w.2
  let 𝕷 : D ⊆ (K : ς V) := by rintro _ ⟨w, -, rfl⟩; exact w.2
  let 𝕻 : ∀ z ∈ A, z ∉ D := by rintro _ ⟨w, 𝕽, rfl⟩ ⟨v, 𝕳, e⟩; exact 𝕧 w 𝕽 ((ψ e : v = w) ▸ 𝕳)
  refine ᾪ 𝕱 (ϰ U h j 𝕼 𝕫 (λ v 𝕳 _ _ ↦ hxu v 𝕳)) (ϰ U g i 𝕳 𝕨 (λ v 𝕳 _ _ ↦ hyv v 𝕳)) ((ὗ p 𝕮).attach N M (λ 𝕲 ↦ 𝕶 L h (𝕸 𝕲)) (λ 𝕲 ↦ 𝕵 𝕤 g (𝕸 𝕲)) (λ e ↦ 𝕴 L h (e ▸ g))) (((ὗ q 𝕭).attach o.s m.s (λ 𝕲 ↦ 𝕶 J j (𝕷 𝕲)) (λ 𝕲 ↦ 𝕵 Z i (𝕷 𝕲)) (λ e ↦ 𝕴 J j (e ▸ i))).𝔋) ?_ ?_ ?_ ?_ ?_ (𝔉.2 ?_)
  all_goals
    intro z; simp only [𝓑, Ϗ]
    let 𝕺 : z ∈ A → z ∈ K := λ 𝕲 ↦ 𝕸 𝕲
    let 𝕹 : z ∈ D → z ∈ K := λ 𝕲 ↦ 𝕷 𝕲
    clear * - 𝕴 𝕶 𝕵 𝕺 𝕹 𝕻 𝕼 𝕳 h j g i; grind
lemma 𝒟 (h : ĩ) (i : ğ B) (j : Þ B 4) (g : ∀ v, 5 ≤ B.d v)
    {K : Φ V} (C : Ϧ B K) : à B Kᶜ := by
  let W := Kᶜ
  by_contra Z
  change ¬ à B W at Z; unfold à at Z; push Not at Z
  let ⟨x, 𝕹, y, 𝕷, 𝕸⟩ := Z
  let ⟨X, 𝕴, 𝕱, 𝖂, E⟩ := ᾇ (B := B) W 𝕹
  let ⟨Y, 𝕳, 𝕯, 𝖁, m⟩ := ᾇ (B := B) W 𝕷
  let M := (𝕱 x).2 (È.refl 𝕹); have L := (𝕯 y).2 (È.refl 𝕷)
  let o:= δ.2 λ z 𝕶 𝕵 ↦ 𝕸 (((𝕱 z).1 𝕶).t ((𝕯 z).1 𝕵).s)
  let 𝕲 := ὴ h i j g C 𝕴 ⟨x, M⟩ 𝖂 E
  let 𝕰 := ὴ h i j g C 𝕳 ⟨y, L⟩ 𝖁 m
  have hN {Q : Φ V} (hQ : Q ⊆ W) (hQne : Q.O) (hQC : ∀ v ∈ Q, ∀ w ∈ W, B.a v w → w ∈ Q)
      {z : V} (hz : z ∈ W) (hzQ : z ∉ Q) : 4 ≤ #(á B K Q) := by
    simpa using ὁ j (T := ∅) hQ hQne (by simp)
      (λ v 𝖄 w 𝖃 𝖀 ↦ α (hQC v 𝖄 w 𝖃 𝖀)) hzQ (Ś z) (λ Z ↦ χ.1 hz (ß.1 Z).1)
  let 𝖈 := hN 𝕴 ⟨x, M⟩ E 𝕷 (λ 𝖅 ↦ δ.1 o 𝖅 L)
  let 𝖇 := hN 𝕳 ⟨y, L⟩ m 𝕹 (δ.1 o M)
  let ⟨a₁, 𝕿, a₂, 𝕾, 𝖀⟩ := ĭ.1 (by omega : 1 < #(á B K X))
  let 𝕪 : 1 < #(á B K Y \ {a₁, a₂}) :=by grind
  let ⟨𝖊, 𝕽, 𝖉, 𝕼, 𝖆⟩ := ĭ.1 𝕪
  let ⟨𝕮, 𝖎, 𝕨, 𝕩⟩ := ß.1 𝕿
  let ⟨𝕭, 𝖍, 𝕧, J⟩ := ß.1 𝕾
  let ⟨𝕬, 𝖌, 𝕥, 𝕦⟩ := ß.1 (ζ.1 𝕽).1
  let ⟨𝕫, 𝖋, 𝕤, I⟩ := ß.1 (ζ.1 𝕼).1
  let U : (⟨a₁, 𝕮⟩ : (K : ς V)) ≠ ⟨a₂, 𝕭⟩ := λ e ↦ 𝖀 (ω ĸ e)
  let R : (⟨𝖊, 𝕬⟩ : (K : ς V)) ≠ ⟨𝖉, 𝕫⟩ := λ e ↦ 𝖆 (ω ĸ e)
  rcases 𝓚 C.conn U R with ⟨p, q, 𝕻, 𝕺, N⟩ | ⟨p, q, 𝕻, 𝕺, N⟩
  exacts [ὥ h i g C 𝕴 𝕳 o 𝕲 𝕰 E m 𝕨 𝕧 𝕥 𝕤 𝕩.s J 𝕦 I.s U R 𝕻 𝕺 N,ὥ h i g C 𝕴 𝕳 o 𝕲 𝕰 E m 𝕨 𝕧 𝕤 𝕥 𝕩.s J I 𝕦.s U R.s 𝕻 𝕺 N]
lemma 𝒱 (h : ĩ) (m : ğ B) (E : Þ B 4) (g : ∀ v, 5 ≤ B.d v)
    (J : 3 ∉ B.cL) (o : 4 ∉ B.cL) : False := by
  let 𝕶 := Ą.1 m
  let 𝕨 : ∀ n ∈ ({3, 4, 5, 10} : Φ ℕ), n ∉ B.cL := λ n 𝕵 ↦ by
    simp only [κ, σ] at 𝕵
    rcases 𝕵 with rfl | rfl | rfl | rfl
    · exact J
    · exact o
    · exact λ U ↦ 𝕶 5 U (by simp)
    · exact λ U ↦ 𝕶 10 U (by simp)
  let ⟨K, hK, 𝕤, 𝕲, 𝕺, x, y, 𝕦, p, 𝕹, 𝕧⟩ :=
    Dt.š V B (λ v ↦ by have := g v; omega) (λ T 𝕽 ↦ E.2 T (by omega)) 𝕨
  let W := Kᶜ
  let 𝕴 : Þ (B.I (K : ς V)) 2 := ᾊ K hK λ v _ ↦ Ὶ (by
    let R := 𝕤 {v} (by simp)
    let 𝕻 : (K : ς V) \ (({v} : Φ V) : ς V) = (K.D v : ς V) := by ext w; simp [and_comm]
    rwa [𝕻] at R)
  let Y : ∀ v ∈ K, #(K.filter (B.a v)) ≤ 3 := λ v R ↦ by
    have := 𝕲 v R; rwa [show B.N v ∩ K = K.filter (B.a v) by ext w; simp [and_comm]] at this
  let Q : ∀ v ∈ W, #(K.filter (B.a v)) ≤ 1 := λ v R ↦ by
    have := 𝕺 v (χ.1 R); rwa [show B.N v ∩ K = K.filter (B.a v) by ext w; simp [and_comm]] at this
  let C : Ϧ B K := ⟨𝕴, Q⟩
  let M : ∀ v ∈ K, ∃ w ∈ W, B.a v w := λ v R ↦ by
    let 𝕸 := ᾵ (B := B) K v; have := g v; have := Y v R
    exact (ξ.1 (by change 0 < #(Kᶜ.filter (B.a v)); omega)).imp λ _ Z ↦ φ.1 Z
  let ⟨u, 𝕱, 𝕪⟩ := M x.1 x.2
  let ⟨v, R, 𝕩⟩ := M y.1 y.2
  let 𝕰 : u ≠ v := by rintro rfl; exact ὾ C 𝕱 x.2 y.2 (λ e ↦ 𝕦 (ψ e)) 𝕪.s 𝕩.s
  let 𝕳 := ὴ h m E g C subset_rfl ⟨u, 𝕱⟩ (𝒟 h m E g C) (λ _ _ _ Z _ ↦ Z)
  let ⟨s, d, 𝕸, 𝕲, 𝕼⟩ := ϰ h 𝕱 R 𝕰 𝕳 (λ w Z _ _ ↦ ϛ g (Q w Z) (λ _ U _ ↦ U))
  choose q hq hlen hsup using 𝕼
  let 𝕥 : ∀ z ∈ W, z ∉ K := λ _ ↦ χ.1
  let 𝕫 (i : ä 3) : Ľ B x.1 y.1 (Â x.1 (Â y.1 (W : ς V))) :=
    (Ľ.mk (q i) (hq i) (hsup i)).attach 𝕪 𝕩.s (λ U ↦ 𝕥 _ U x.2) (λ U ↦ 𝕥 _ U y.2) (λ e ↦ 𝕦 (ψ e))
  let 𝕬 (i : ä 3) : Ľ B x.1 y.1 (K : ς V) := ϯ (p i) (𝕹 i)
  have hF i : (𝕬 i).walk.L = (p i).L := ἓ _ _
  have hGp i : (𝕫 i).walk.L = s + i.1 * d + 2 := by simp only [𝕫, Ľ.attach, ἔ, Ū, hlen]
  refine ῝ m (λ i ↦ (𝕬 i).walk) (λ j ↦ (𝕫 j).walk) (λ i ↦ (𝕬 i).ĉ) (λ j ↦ (𝕫 j).ĉ) ?_ ?_ ?_ ?_
  · intro i j z 𝕷 Z
    rcases (𝕫 j).ê z Z with 𝕮 | 𝕭 | 𝕯
    · exact α 𝕮
    · exact β 𝕭
    · exact (𝕥 z 𝕯 ((𝕬 i).ê z 𝕷)).e
  · intro i j; rw [hGp]; omega
  · simpa only [hF] using 𝕧
  · simpa only [hGp] using Ῑ 𝕲 s 2
end Host
end DeanK5
end M6
section M8
namespace DeanK5
open SimpleGraph
def ø {V : Type} [Τ V] [Δ V] (G : Γ V)
    [Θ G.a] (x y : V) (z : Ξ V) (q : ℕ):=
  1≤ q∧ą G x y ∧
  (∃ v,v≠x∧v≠y∧z≠Ö v) ∧
  (∀ v,v≠x→ v≠y→ z≠Ö v→ q+1≤ G.d v)
def ć (N : ℕ):=
  ∀ (V : Type) [Τ V] [Δ V] (G : Γ V)
    [Θ G.a] (x y : V) (z : Ξ V) (q : ℕ),
    q≤ 4→ Fintype.card V+#G.E < N →
    ø G x y z q→ Ô G x y q
def ň (q N : ℕ):=
  ∀ (V : Type) [Τ V] [Δ V] (G : Γ V) [Θ G.a]
    (x y : V) (z : Ξ V),Fintype.card V+#G.E < N →
    ø G x y z q→ Ô G x y q
lemma ň.mono {q N M : ℕ} (h : ň q N) (g : M≤ N) : ň q M:=λ V _ _ G _ x y z i j↦h V G x y z (by omega) j
lemma ć.toAt {N q : ℕ} (h : ć N) (g : q≤ 4) : ň q N:=λ V _ _ G _ x y z i j↦h V G x y z q g i j
variable {V W : Type}
lemma ά [Τ V] [Δ V] {G : Γ V} [Θ G.a]
    {x y : V} {z : Ξ V} {q : ℕ} (h : ø G x y z q) : ø G y x z q :=
  ⟨h.1,ἡ h.2.1,h.2.2.1.imp λ _ g↦⟨g.2.1,g.1,g.2.2⟩,
    λ v m j i↦h.2.2.2 v j m i⟩
namespace Cb
section Generic
variable {G : Γ V}
lemma ᾉ {H : Γ W} [Τ G.edgeSet] [Τ H.edgeSet]
    (f : W→ V) (h : Ŭ f) (g : ∀ a b,H.a a b→ G.a (f a) (f b)) :
    #H.E≤ #G.E:=by
  refine Ἑ (Sym2.map f) (λ e i↦?_)
    (Sym2.map.injective h).injOn
  revert i
  refine Sym2.ind (λ a b↦?_) e
  intro i
  simp at i ⊢
  exact g a b i
lemma ĵ {H : Γ W} [Τ G.edgeSet] [Τ H.edgeSet]
    (π : V→ W) (h : ∀ a b,H.a a b→ ∃ u v,G.a u v∧π u=a∧π v=b) :
    #H.E≤ #G.E:=by
  refine le_trans (μ λ e g↦?_)
    (Finset.card_image_le (s:=G.E) (f:=Sym2.map π))
  revert g
  refine Sym2.ind (λ a b↦?_) e
  intro g
  rw [mem_edgeFinset,mem_edgeSet] at g
  obtain ⟨u,v,i,rfl,rfl⟩:=h a b g
  exact ϑ.2 ⟨s(u,v),by rwa [mem_edgeFinset,mem_edgeSet],rfl⟩
lemma Ň [Τ V] [Δ V] [Θ G.a] {A K : Φ V} {Z : Φ (A : ς V)}
    (g : ∀ k∈K,k∉A) (i : ∀ v : (A : ς V),v∈Z→ ∃ k∈K,G.a v.1 k) :
    #(Ķ (G.I (A : ς V)) Z).E≤ #G.E:=by
  apply ĵ (λ v↦if h : v∈A then Ö ⟨v,h⟩ else ę)
  rintro (_|a) (_|b) h
  · exact (Ė h).e
  · let ⟨k,j,m⟩:=i b h;exact ⟨k,b.1,m.s,dif_neg (g k j),dif_pos b.2⟩
  · let ⟨k,j,o⟩:=i a h;exact ⟨a.1,k,o,dif_pos a.2,dif_neg (g k j)⟩
  · exact ⟨a.1,b.1,h,dif_pos a.2,dif_pos b.2⟩
lemma ᾃ {H : Γ W} {w : W} [Τ (G.neighborSet v)]
 [Τ (H.neighborSet w)] (g : V→ W) (j : ∀ u,G.a v u→ H.a w (g u))
 (i : ∀ u₁ u₂,G.a v u₁→ G.a v u₂→ g u₁=g u₂→ u₁=u₂) :
    G.d v≤ H.d w:=by
  rw [← Λ,← Λ]
  refine Ἑ g (λ u z↦?_) (λ u₁ o u₂ m h↦?_)
  · simp at z ⊢
    exact j u z
  · simp at o m
    exact i u₁ u₂ o m h
lemma ῇ [Δ V] (s : Φ V) (i : u∈s)
 (g : ∀ w,G.a u w→ w∈s) [Τ (G.neighborSet u)]
 [Τ ((G.I (s : ς V)).neighborSet ⟨u,i⟩)] :
    G.d u≤ (G.I (s : ς V)).d ⟨u,i⟩ :=
  ᾃ (λ w↦if h : w∈s then ⟨w,h⟩ else ⟨u,i⟩)
    (λ w j↦by simp [dif_pos (g w j)];exact j)
    (λ o m E z h↦by
      simp [dif_pos (g o E),dif_pos (g m z),Subtype.mk.injEq] at h
      exact h)
lemma ᾳ {a b v : V} [Τ (G.neighborSet v)]
    [Τ ((ı G a b).neighborSet v)] (i : v≠a) (g : v≠b) :
    G.d v≤ (ı G a b).d v :=
  ᾃ id (λ w j↦by
    simp only [ı,sdiff_adj,edge_adj,id]
    refine ⟨j,?_⟩
    rintro ⟨⟨h,-⟩|⟨h,-⟩,-⟩
    exacts [i h,g h]) (λ _ _ _ _ h↦h)
lemma ΐ {a b : V} [Τ G.edgeSet] [Τ (ı G a b).edgeSet]
    (h : G.a a b) : (ı G a b).E.card < #G.E:=by
  refine Finset.card_lt_card (edgeFinset_ssubset_edgeFinset.2
    (lt_of_le_of_ne sdiff_le λ g↦?_))
  let i : (ı G a b).a a b:=by rw [g];exact h
  simp [ı,edge_adj,h.ne] at i
lemma 𝓉 [Τ V] [Δ V] (g : G≤ H)
 (h : Þ G k) : Þ H k:=by
  let ⟨j,i⟩:=Í.1 h
  exact Í.2 ⟨j,λ S m↦(i S m).ì g⟩
lemma Ý [Τ V] {s : Φ V} {a : V} (h : a∉s) :
    #s < Fintype.card V:=by
  rw [← ś]
  exact Finset.card_lt_card ⟨Finset.subset_univ _,λ g↦h (g (Ħ a))⟩
lemma Ğ {ι : W→ V} (hι : Ŭ ι) (z : Ξ V) :
    ∃ z' : Ξ W,∀ w,z'=Ö w↔z=Ö (ι w):=by
  by_cases h : ∃ w,z=Ö (ι w)
  · let ⟨j,i⟩:=h
    refine ⟨Ö j,λ w↦⟨λ g↦?_,λ g↦?_⟩⟩
    · rwa [ř g] at i
    · rw [i,Option.some.injEq] at g
      rw [hι g]
  · exact ⟨ę,λ w↦⟨λ g↦Ĝ g (by simp),λ g↦Ĝ ⟨w,g⟩ h⟩⟩
lemma ü {o : Ξ W} {a : W} : o.map some=Ö (Ö a)↔o=Ö a:=by
  cases o <;> simp
lemma 𝒞 [Τ V] [Δ V] (z : Ξ V) (a b c : V)
    (h : 4 < Fintype.card V) : ∃ v,v≠a∧v≠b∧v≠c∧z≠Ö v:=by
  let i : ∀ s : Φ V,#s≤ 4→ ∃ v,v∉s:=λ s j↦by
    obtain ⟨v,-,g⟩:=ŀ (s:=s) (t:=Υ)
      (by rw [ś];omega)
    exact ⟨v,g⟩
  cases z with
  | none =>
    let ⟨v,g⟩:=i {a,b,c} (Finset.card_le_three.t (by omega))
    simp at g
    exact ⟨v,g.1,g.2.1,g.2.2,by simp⟩
  | some w =>
    let ⟨v,g⟩:=i {a,b,c,w} Finset.card_le_four
    simp at g
    exact ⟨v,g.1,g.2.1,g.2.2.1,λ h↦g.2.2.2 (ř h).s⟩
lemma ἞ {a b u w : V} (h : (G ⊔ edge a b).a u w)
    (g : ¬ (u=a∧w=b∨u=b∧w=a)) : G.a u w:=by grind
lemma Ā [Τ V] [Δ V] (hK : Þ G 2) (u b : V) :
    ∃ w,G.a u w∧w≠b:=by
  let h:=ϸ hK u
  rw [← Λ] at h
  let ⟨w,i,g⟩:=ě (by omega : 1 < #(G.N u)) b
  exact ⟨w,(γ _ _ _).1 i,g⟩
lemma ϙ [Τ V] [Δ V] (hK : Þ G 2) {w r u : V} {R : Φ V}
    (j : r∈R) (i : u∉R) (h : r≠w) (g : u≠w) :
    ∃ c∈R,∃ d,d∉R∧d≠w∧G.a c d:=by
  let ⟨p,m⟩:=(Ð.1 hK).2 w r (by simp [h]) u (by simp [g])
  let ⟨d,o,E,z⟩:=p.exists_boundary_dart (R : ς V) j i
  exact ⟨d.fst,E,d.snd,z,
    ν (m _ (p.dart_snd_mem_support_of_mem_darts o)),d.adj⟩
lemma Ἃ (t : Φ V) {u : V} (g : u∈t) :
    ∃ R⊆t,u∈R∧(∀ a∈R,∀ d,G.a a d→ d∈R∨d∉t)∧à G R:=by
  let ⟨R,o,j,J,E⟩:=ſ (G:=G) t g
  let i : ∀ a∈R,∀ d,G.a a d→ d∈R∨d∉t:=λ a w d L↦by
    by_cases m : d∈t
    · grind
    · exact β m
  refine ⟨R,o,j,i,ł u λ v z↦?_⟩
  let ⟨p,I⟩:=E v z
  exact ⟨p,Ŋ (D:=(·∉t)) i p j λ a w h↦h (I a w)⟩
lemma ΢ [Δ V] {D : Φ V} {t c : V} (i : à G D) (g : c∈D)
    (h : G.a t c) : à G (Â t D):=by
  refine ł t λ v j↦?_
  rcases κ.1 j with rfl|j
  · exact È.refl (θ _ _)
  · exact (È.adj (θ _ _) (η g) h).t
      ((i c g v j).mono (Ἳ _ _))
lemma ċ {C : Φ V} {y c : V} (j : à G C) (i : y∈C) (m : c∈C)
    (g : c≠y) : ∃ w∈C,G.a y w:=by
  let ⟨p,o⟩:=j y i c m
  cases p with
  | nil=>exact Ĝ rfl g
  | cons h p=>exact ⟨_,o _ (by simp),h⟩
lemma ϕ {x y : V} {P₁ P₂ : G.W x y} (j : P₁.P) (h : P₂.P)
    (g : 2≤ P₁.L) (m : P₂.L=P₁.L+1∨P₂.L=P₁.L+2) :
    Ô G x y 2:=by
  refine ⟨P₁.L,P₂.L - P₁.L,g,by omega,λ i↦?_⟩
  rcases Ō i with rfl|rfl
  · grind
  · grind
end Generic
section Calls
variable {G : Γ V}
def Ű (G : Γ V) (s : Φ V) (x y : V) (q : ℕ):=
  ∃ a d,2≤ a∧(d=1∨d=2) ∧
    ∀ i : ä q,∃ p : G.W x y,p.P∧p.L=a+i.1*d∧∀ v∈p.S,v∈s
lemma ῎ (h : Ű G s x y q) :
    Ô G x y q:=by
  let ⟨a,d,m,j,o⟩:=h
  exact ⟨a,d,m,j,λ i↦(o i).e λ p g↦⟨p,g.1,g.2.1⟩⟩
lemma ἟ {s : Φ V} {x r y : V} {q : ℕ} (h : Ű G s x r q) (Q : G.W r y)
    (j : Q.P) (g : ∀ a∈Q.S,a∈s→ a=r) : Ô G x y q:=by
  let ⟨a,d,R,J,N⟩:=h
  refine ⟨a+Q.L,d,by omega,J,λ i↦?_⟩
  let ⟨p,E,I,z⟩:=N i
  obtain ⟨m,o,-⟩:=ŝ E j λ b M w↦g b w (z b M)
  exact ⟨p.p Q,m,by rw [o,I];ring⟩
lemma ô {q N : ℕ} (J : ň q N) [Τ V] [Δ V] [Θ G.a]
    (s : Φ V) {x r : V} (m : x∈s) (o : r∈s) (z : Ξ V) (L : 1≤ q)
    (M : ą (G.I (s : ς V)) ⟨x,m⟩ ⟨r,o⟩) (Q : #s+#G.E < N)
    (j : ∀ u∈s,u≠x→ u≠r→ z≠Ö u →
      q+1≤ G.d u∧∀ w,G.a u w→ w∈s)
    (g : ∃ u∈s,u≠x∧u≠r∧z≠Ö u) : Ű G s x r q:=by
  let ⟨𝕧,𝕦⟩:=Ğ (W:=↥(s : ς V)) ū z
  let 𝕤 : Ὣ (s : ς V)+(G.I (s : ς V)).E.card < N:=by
    let 𝕵 : Ὣ (s : ς V)=#s:=by simp
    let 𝕴:=ᾉ (G:=G) (H:=G.I (s : ς V)) ĸ
      ū λ _ _ h↦h
    omega
  let R : ∃ u : (s : ς V),u≠⟨x,m⟩∧u≠⟨r,o⟩∧𝕧≠Ö u:=by
    let ⟨u,𝕮,Y,Z,U⟩:=g
    exact ⟨⟨u,𝕮⟩,λ h↦Y (ω ĸ h),λ h↦Z (ω ĸ h),
      λ h↦U ((𝕦 _).1 h)⟩
  let 𝕥 : ∀ u : (s : ς V),u≠⟨x,m⟩→ u≠⟨r,o⟩→ 𝕧≠Ö u →
      q+1≤ (G.I (s : ς V)).d u:=by
    intro u Y Z U
    let ⟨𝕪,𝕫⟩:=j u.1 u.2 (λ h↦Y (ψ h)) (λ h↦Z (ψ h))
      (λ h↦U ((𝕦 u).2 h))
    exact 𝕪.t (ῇ s u.2 𝕫)
  let ⟨a,d,𝕲,𝕪,𝕳⟩ :=
    J _ (G.I (s : ς V)) ⟨x,m⟩ ⟨r,o⟩ 𝕧 𝕤 ⟨L,M,R,𝕥⟩
  refine ⟨a,d,𝕲,𝕪,λ i↦?_⟩
  let ⟨p,𝕰,𝕱⟩:=𝕳 i
  obtain ⟨𝕬,𝕨,𝕩,-,𝕯⟩:=Ϟ (G:=G) (s : ς V) 𝕰
  exact ⟨𝕬,𝕨,𝕩.t 𝕱,λ v 𝕭↦𝕯 v 𝕭⟩
lemma ġ [Τ V] [Δ V] {A : Φ V} (Z : Φ (A : ς V)) {r : V}
    (i : r∈A) (m : 2≤ #A) (o : à G A)
    (j : ∀ w∈A,∀ v∈A.erase w,∃ c∈A.erase w,
      (c=r∨∃ h : c∈A,(⟨c,h⟩ : (A : ς V))∈Z)∧È G (A.erase w) c v) :
    ą (Ķ (G.I (A : ς V)) Z) ę (Ö ⟨r,i⟩):=by
  let ⟨g,E⟩ : ∃ g : V→ Ξ (A : ς V),∀ w (h : w∈A),g w=Ö ⟨w,h⟩ :=
    ⟨λ w↦if h : w∈A then Ö ⟨w,h⟩ else ę,λ w h↦dif_pos h⟩
  let z : ∀ (t : Φ V) (T : Φ (Ξ (A : ς V))) (u v : V),t⊆A →
      (∀ a∈t,g a∈T)→ È G t u v →
      È (Ķ (G.I (A : ς V)) Z ⊔ edge ę (Ö ⟨r,i⟩)) T (g u) (g v) :=
    λ t T u v M Q h↦h.proj g (λ a L b 𝕪 𝕦↦β (α (by
      rw [E a (M L),E b (M 𝕪)];exact 𝕦))) Q
  let J : Fintype.card (A : ς V)=#A:=by simp
  refine ⟨by simp,Ð.2 ⟨by rw [Fintype.card_option,J];omega,λ w↦?_⟩⟩
  cases w with
  | none =>
    refine ł (Ö ⟨r,i⟩) λ v U↦?_
    obtain ⟨v,rfl⟩:=Option.ne_none_iff_exists'.1 (ν U)
    let h:=z A (Υ.D ę) r v.1 subset_rfl (λ a L↦by simp [E a L])
      (o r i v.1 v.2)
    rwa [E r i,E v.1 v.2] at h
  | some w =>
    refine ł ę λ v U↦?_
    cases v with
    | none=>exact È.refl (by simp)
    | some v =>
      let R:=ε.2
        ⟨λ h↦ν U (ω Ö (ψ h)),v.2⟩
      let ⟨c,𝕨,Y,𝕤⟩:=j w.1 w.2 v.1 R
      let J:=ο 𝕨
      let Q : ∀ a∈A.D w.1,g a∈Υ.D (Ö w):=λ a L↦by
        rw [E a (ο L)]
        refine ε.2 ⟨λ h↦ν L ?_,Ħ _⟩
        exact ω ĸ (ř h)
      let 𝕧:=z _ _ c v.1 (ú _ _) Q 𝕤
      rw [E v.1 v.2] at 𝕧
      let N:=Q c 𝕨
      rw [E c J] at 𝕧 N
      refine È.t (È.adj (by simp) N ?_) 𝕧
      rcases Y with 𝕩|⟨h,𝕥⟩
      · grind
      · exact α 𝕥
lemma ὡ {q N : ℕ} (𝕤 : ň q N) [Τ V] [Δ V] [Θ G.a]
    (A K : Φ V) {r : V} (Y : r∈A) (z : Ξ V) (𝕥 : 1≤ q)
    (U : ∀ k∈K,k∉A) (𝕦 : à G A) (j : 2≤ #A)
    (Q : ∀ w∈A,∀ R⊆A.erase w,R.O →
      (∀ c∈R,∀ d∈A.erase w,G.a c d→ d∈R)→ ∃ c∈R,c=r∨∃ k∈K,G.a c k)
    (𝕧 : #A+1+#G.E < N)
    (M : ∀ u∈A,u≠r→ z≠Ö u→ q+1≤ G.d u ∧
      (∀ w,G.a u w→ w∈A∨w∈K)∧∀ k₁∈K,∀ k₂∈K,G.a u k₁→ G.a u k₂→ k₁=k₂)
    (J : ∃ u∈A,u≠r∧z≠Ö u) :
    ∃ a d,2≤ a∧(d=1∨d=2)∧∀ i : ä q,∃ k∈K,∃ p : G.W k r,
      p.P∧p.L=a+i.1*d∧∀ v∈p.S.tail,v∈A:=by
  let Z : Φ (A : ς V):=Υ.F λ a↦∃ k∈K,G.a a.1 k
  let 𝕸 (a : (A : ς V)) : a∈Z↔∃ k∈K,G.a a.1 k:=by simp [Z]
  let g (w : V) : Ξ (A : ς V):=if h : w∈A then Ö ⟨w,h⟩ else ę
  let 𝕪:=ġ (G:=G) Z Y j 𝕦 λ w 𝕱 v 𝕶↦by
    let ⟨R,𝕯,𝕺,𝕵,𝖄⟩:=ſ (G:=G) (A.D w) 𝕶
    let ⟨c,𝕴,𝖃⟩:=Q w 𝕱 R 𝕯 ⟨v,𝕺⟩ 𝕵
    exact ⟨c,𝕯 𝕴,𝖃.imp_right λ ⟨k,𝕷,𝕮⟩↦⟨ο (𝕯 𝕴),(𝕸 _).2 ⟨k,𝕷,𝕮⟩⟩,(𝖄 c 𝕴).s⟩
  let ⟨𝕹,𝕰⟩:=Ğ (W:=↥(A : ς V)) ū z
  let 𝕫 : Fintype.card (Ξ (A : ς V))+#(Ķ (G.I (A : ς V)) Z).E < N:=by
    have:=Ň U λ b h↦(𝕸 b).1 h;simp;omega
  let 𝕨 : ∃ o : Ξ (A : ς V),o≠ę∧o≠Ö ⟨r,Y⟩∧𝕹.map some≠Ö o:=
    let ⟨u,𝖊,𝕼,𝕻⟩:=J;⟨Ö ⟨u,𝖊⟩,by simp,λ h↦𝕼 (by simpa using h),λ h↦𝕻 ((𝕰 _).1 (ü.1 h))⟩
  let 𝕬 : ∀ o : Ξ (A : ς V),o≠ę→ o≠Ö ⟨r,Y⟩→ 𝕹.map some≠Ö o →
      q+1≤ (Ķ (G.I (A : ς V)) Z).d o:=by
    rintro (_|u) 𝕿 𝕾 𝕽
    · exact Ĝ rfl 𝕿
    · let ⟨𝖂,𝕭,𝕩⟩:=M u.1 u.2 (λ h↦𝕾 (ω Ö (ψ h))) λ h↦𝕽 (ü.2 ((𝕰 u).2 h))
      refine 𝖂.t (ᾃ g (λ w 𝕱↦?_) λ 𝖆 𝖅 𝖈 𝖇 h↦?_)
      · dsimp [g];split_ifs with hwA
        · exact 𝕱
        · exact (𝕸 u).2 ⟨w,(𝕭 w 𝕱).l hwA,𝕱⟩
      · dsimp [g] at h;split_ifs at h with h₁A h₂A h₂A <;> try simp at h
        · simpa using h
        · exact 𝕩 𝖆 ((𝕭 𝖆 𝖈).l h₁A) 𝖅 ((𝕭 𝖅 𝖇).l h₂A) 𝖈 𝖇
  let ⟨a,d,𝖎,𝖂,𝖏⟩:=𝕤 _ (Ķ (G.I (A : ς V)) Z) ę (Ö ⟨r,Y⟩) (𝕹.map some) 𝕫 ⟨𝕥,𝕪,𝕨,𝕬⟩
  refine ⟨a,d,𝖎,𝖂,λ i↦?_⟩
  let ⟨p,𝖋,𝖍⟩:=𝖏 i
  obtain ⟨c,𝕴,m,𝖌,𝖀,-⟩:=Ἣ 𝖋
  let ⟨k,𝕷,𝕮⟩:=(𝕸 c).1 𝕴
  obtain ⟨𝖉,𝖁,𝕳,-,𝕲⟩:=Ϟ (G:=G) (A : ς V) 𝖌
  exact ⟨k,𝕷,Ĥ 𝕮.s 𝖉,(Ż _ _).2 ⟨𝖁,λ h↦U k 𝕷 (𝕲 k h)⟩,by rw [Ū,𝕳,← 𝖀,𝖍],λ v 𝕶↦by rw [ŉ,List.tail_cons] at 𝕶;exact 𝕲 v 𝕶⟩
lemma ῀ [Τ V] [Δ V] (hK : Þ G 2) {R : Φ V} 
 (g : x≠v) (i : x∉R) (j : v∉R)
 (m : ∀ c∈R,∀ w,G.a c w→ w∈R∨w=x∨w=v) (o : 2 < Rᶜ.card) :
    ą (G.I ((Rᶜ : Φ V) : ς V)) ⟨x,χ.2 i⟩
      ⟨v,χ.2 j⟩:=by
  obtain ⟨-,𝕧⟩:=Ð.1 hK
  refine Ε g o (λ w 𝕩↦?_) _ _
  let ⟨ρ,hρR,hρw,hρxv⟩ : ∃ ρ,ρ∉R∧ρ≠w∧(ρ=x∨ρ=v):=by
    by_cases h : w=x
    exacts [⟨v,j,λ Z↦g (h ▸ Z).s,β rfl⟩,⟨x,i,Ġ h,α rfl⟩]
  let J : ∀ b,(b=x∨b=v)→ ρ=b∨(G ⊔ edge x v).a ρ b:=λ b 𝕨↦by
    by_cases h : ρ=b
    · exact α h
    · refine β (β ?_)
      rw [edge_adj]
      refine ⟨?_,h⟩
      rcases hρxv with h1|h1 <;> rcases 𝕨 with N|N
      · exact Ĝ (h1.t N.s) h
      · exact α ⟨h1,N⟩
      · exact β ⟨h1,N⟩
      · exact Ĝ (h1.t N.s) h
  intro u 𝕥 𝕤 M
  let 𝕦 : ∀ a,a∈Rᶜ.D w→ a∈Υ.D w:=λ a Y ↦
    ε.2 ⟨ν Y,Ħ a⟩
  let h:=(𝕧 w u (𝕦 u 𝕥) 𝕤 (𝕦 𝕤 M)).proj (H:=G ⊔ edge x v) (t:=Rᶜ.D w)
    (λ a↦if a∈R then ρ else a) (λ a _ b _ L↦?_) (λ a Y↦?_)
  · let U : u∉R:=χ.1 (ο 𝕥)
    let Q:=χ.1 (ο M)
    simp [if_neg U,if_neg Q] at h
    exact h
  · by_cases E : a∈R <;> by_cases z : b∈R
    · left
      simp [E,z]
    · rw [if_pos E,if_neg z]
      exact J b ((m a E b L).l z)
    · rw [if_neg E,if_pos z]
      exact (J a ((m b z a L.s).l E)).imp Eq.s λ h↦h.s
    · rw [if_neg E,if_neg z]
      exact β (α L)
  · split_ifs with Z
    exacts [ε.2 ⟨hρw,χ.2 hρR⟩,ε.2 ⟨ν Y,χ.2 Z⟩]
end Calls
section Normalise
variable [Τ V] [Δ V] {G : Γ V} [Θ G.a] {x y : V}
  {z : Ξ V} {q : ℕ}
lemma ᾿ (h : ň q (Fintype.card V+#G.E))
    (g : ø G x y z q) (i : ¬ Ô G x y q) : ¬ G.a x y:=by
  intro j
  let w:=ΐ (G:=G) j
  exact i (ῄ (sdiff_le:ı G x y≤ G)
    (h V (ı G x y) x y z (by omega) ⟨g.1,ă.2 g.2.1,g.2.2.1,
      λ v o m I↦(g.2.2.2 v o m I).t (ᾳ o m)⟩))
lemma Ὅ {N : ℕ} (𝕦 : ň q N) (𝕨 : 1≤ q) {b : V} {g o : Φ V}
    (J : ∀ v,v≠x→ v≠y→ z≠Ö v→ q+1≤ G.d v)
    (R : x∈g) (j : y∈o) (Q : b∉o) (i : ý g o)
    (M : ∀ c∈g,∀ w,G.a c w→ w∈g∨w=b)
    (L : ∀ c∈o,∀ w,G.a c w→ w∈o∨w=b) (𝕥 : à G o)
    (m : G.C)
    (𝕤 : ∀ h₁ h₂,ą (G.I ((Â b g : Φ V) : ς V)) ⟨x,h₁⟩ ⟨b,h₂⟩)
    (𝕩 : #(Â b g)+#G.E < N) {v : V} (𝕧 : v∈g) (Y : v≠x)
    (Z : v≠b) (U : z≠Ö v) : Ô G x y q:=by
  let 𝕬 : x∈Â b g:=η R
  let 𝕫 : b∈Â b g:=θ b g
  let 𝕪 : ∀ u∈Â b g,u≠x→ u≠b→ z≠Ö u →
      q+1≤ G.d u∧∀ w,G.a u w→ w∈Â b g:=λ u 𝕷 𝕱 𝕲 𝕰↦by
    let 𝕭:=(κ.1 𝕷).l 𝕲
    refine ⟨J u 𝕱 (λ h↦δ.1 i 𝕭 (h ▸ j)) 𝕰,
      λ w 𝕯↦?_⟩
    rcases M u 𝕭 w 𝕯 with h|h
    exacts [η h,h ▸ 𝕫]
  let 𝕺:=ô 𝕦 (Â b g) 𝕬 𝕫 z 𝕨 (𝕤 𝕬 𝕫) 𝕩 𝕪
    ⟨v,η 𝕧,Y,Z,U⟩
  let ⟨c,𝕳,𝕻,𝕴,𝕮⟩:=𝔁 m ⟨y,j⟩
    ⟨b,Ŀ b⟩ (Finset.disjoint_singleton_right.2 Q)
    λ c 𝕳 w 𝕯↦(L c 𝕳 w 𝕯).imp_right σ.2
  rw [σ.1 𝕴] at 𝕮
  let ⟨p,𝕸⟩:=΢ 𝕥 𝕳 𝕮.s b (θ _ _) y
    (η j)
  refine ἟ 𝕺 p.bypass p.bypass_isPath λ a 𝕹 𝕵↦?_
  rcases κ.1 (𝕸 a (p.support_bypass_subset_support 𝕹)) with h|h
  · exact h
  · rcases κ.1 𝕵 with 𝕶|𝕶
    exacts [𝕶,Ĝ h (δ.1 i 𝕶)]
lemma Ὓ (i : ň q (Fintype.card V+#G.E))
    (g : ø G x y z q) (j : ¬ Ô G x y q) (m : 5≤ Fintype.card V) :
    Þ G 2:=by
  by_contra 𝕦
  let ⟨b,𝕲⟩:=ῗ (by omega) 𝕦
  let ⟨𝕮,𝕭,𝕵,𝕴,M,L,𝕥,𝕤,o,Z,J,I,𝕬,𝕫,𝕪,𝕩⟩ :=
    ῍ g.2.1 𝕲
  let ⟨v,U,R,N,Q⟩:=𝒞 z x y b (by omega)
  let w:=𝓤 g.2.1
  let 𝕧 : y∉Â b 𝕵:=by
    rw [κ,not_or]
    exact ⟨Ġ 𝕭,λ h↦δ.1 o h L⟩
  let 𝕨 : x∉Â b 𝕴:=by
    rw [κ,not_or]
    exact ⟨Ġ 𝕮,λ h↦Š.1 o h M⟩
  let 𝕯:=Ý 𝕧
  let 𝕦:=Ý 𝕨
  rcases Z v N with Y|Y
  · exact j (Ὅ i g.1 g.2.2.2 M L 𝕤 o J I 𝕫 w
      (𝕪.l λ h↦U (σ.1 (h ▸ Y))) (by omega) Y U N
      Q)
  · exact j (ϵ (Ὅ i g.1 (λ u 𝕯 𝕦 𝕳↦g.2.2.2 u 𝕦 𝕯 𝕳) L M
      𝕥 o.s I J 𝕬 w
      (λ 𝕱 𝕰↦ἡ
        ((𝕩.l λ h↦R (σ.1 (h ▸ Y))) 𝕰 𝕱))
      (by omega) Y R N Q))
end Normalise
lemma ῵ {q N : ℕ} (g : ň q N) (i : 1≤ q) (n : ℕ) :
    ∀ (W : Type) [Τ W] [Δ W] (H : Γ W) [Θ H.a]
      (x e y : W),Fintype.card W≤ n→ Fintype.card W+#H.E < N →
      ą H x e→ y≠x→ y≠e→ ¬ H.a x y →
      (∀ v,v≠x→ v≠y→ v≠e→ q+1≤ H.d v) →
      (∃ v,v≠x∧v≠y∧v≠e)→ Ô H x y q:=by
  induction n with
  | zero =>
    intro W _ _ H _ x e y 𝖑
    exact Ĝ (Fintype.card_pos_iff.2 ⟨x⟩) (by omega)
  | succ n ihn =>
    intro W _ _ H _ x e y 𝖑 𝖔 𝕻 o 𝖀 𝕪 J 𝕱
    by_cases 𝕺 : ą H x y
    · exact g W H x y (Ö e) 𝖔 ⟨i,𝕺,
        𝕱.imp λ v ⟨𝕾,𝕽,𝖎⟩↦⟨𝕾,𝕽,λ h↦𝖎 (ř h).s⟩,
        λ v 𝕾 𝕽 𝖎↦J v 𝕾 𝕽 λ h↦𝖎 (h ▸ rfl)⟩
    let ⟨c,𝕹⟩:=ῗ 𝕻.2.1 λ h↦𝕺 ⟨o.s,h⟩
    let 𝖍 : ἅ H c:=by
      let ⟨u,v,Q,𝖄,𝖇⟩:=𝕹
      exact ⟨u,v,Q,𝖄,λ p↦by simpa using 𝖇 (p.mapLe le_sup_left)⟩
    obtain ⟨𝖐,𝖌,j,𝖘,Y,𝖋,𝕦,𝕧,𝕮,𝕥,M,-,𝖈,𝖉,𝕶,-⟩ :=
      ῍ 𝕻 𝖍
    let m : ∀ C : Φ W,c∉C→ C⊆Υ.D c:=λ C 𝖕 b 𝖒 ↦
      ε.2 ⟨λ h↦𝖕 (h ▸ 𝖒),Ħ b⟩
    let 𝕯 : y∉𝖘:=by
      intro 𝖏
      let ⟨u,v,Q,𝖄,𝖇⟩:=𝕹
      let 𝕵 : ∀ a,a≠c→ È (H ⊔ edge x y) (Υ.D c) a x:=λ a 𝖓↦by
        rcases 𝕥 a 𝖓 with h|h
        · exact ((𝖈 a h x Y).mono (m _ 𝕦)).ì le_sup_left
        · refine (((𝖉 a h y 𝖏).mono (m _ 𝕧)).ì le_sup_left).t ?_
          exact È.adj (m _ 𝕧 𝖏) (m _ 𝕦 Y) (β (by simp [edge_adj,o]))
      let ⟨p,𝖆⟩:=(𝕵 u Q).t (𝕵 v 𝖄).s
      exact ò c _ (𝖆 c (𝖇 p))
    let 𝕤 : e∉j:=λ h↦δ.1 𝕮 h 𝖋
    let 𝖊 : e∉Â c j:=by simp [Ġ 𝖌,𝕤]
    let 𝕼:=Ý 𝖊
    let L : c∈Â c j:=θ c j
    let V : x∈Â c j:=η Y
    let 𝕸 : ∀ u∈Â c j,u≠c→ ∀ w,H.a u w→ w∈Â c j :=
      λ u Q 𝕬 w 𝕳↦by
        rcases M u ((κ.1 Q).l 𝕬) w 𝕳 with h|h
        exacts [η h,h ▸ L]
    let 𝕷 : ∀ u∈Â c j,u≠c→ u≠e:=λ u Q 𝕬 h ↦
      𝕤 (h ▸ (κ.1 Q).l 𝕬)
    let 𝕭 : #(Â c j)+#H.E < N:=by omega
    by_cases 𝕨 : y=c
    · subst 𝕨
      let ⟨w,𝕳,𝖁⟩:=Ā 𝕻.2 x e
      let U : H.a x w:=἞ 𝕳 (by rintro (⟨-,h⟩|⟨h,-⟩);exacts [𝖁 h,𝕻.1 h])
      let 𝕰 : w≠y:=λ h↦𝕪 (h ▸ U)
      let Z : w∈j:=(M x Y w U).r 𝕰
      let z:=𝕶.l λ h↦H.ne_of_adj U
        (σ.1 (h ▸ Z)).s
      exact ῎ (ô g (Â y j) V L ę i (z V L) 𝕭
        (λ u Q 𝖅 𝕫 _↦⟨J u 𝖅 𝕫 (𝕷 u Q 𝕫),𝕸 u Q 𝕫⟩)
        ⟨w,η Z,(H.ne_of_adj U).s,𝕰,by simp⟩)
    · let 𝕩 : y∈j:=(𝕥 y 𝕨).r 𝕯
      let 𝕿 : y∈Â c j:=η 𝕩
      let ⟨w,𝕳,𝕲⟩:=Ā 𝕻.2 y c
      let R : H.a y w:=἞ 𝕳 (by rintro (⟨h,-⟩|⟨h,-⟩);exacts [o h,𝖀 h])
      let Z : w∈j:=(M y 𝕩 w R).r 𝕲
      let z:=𝕶.l λ h↦o (σ.1 (h ▸ 𝕩))
      let 𝕾 : Fintype.card ((Â c j : Φ W) : ς W)=#(Â c j):=by
        simp
      let 𝕽:=ᾉ (G:=H)
        (H:=H.I ((Â c j : Φ W) : ς W)) ĸ
        ū λ _ _ h↦h
      let 𝖖:=ihn _ (H.I ((Â c j : Φ W) : ς W)) ⟨x,V⟩ ⟨c,L⟩ ⟨y,𝕿⟩
        (by omega) (by omega)
        (z V L) (λ h↦o (ω ĸ h))
        (λ h↦𝕨 (ω ĸ h)) 𝕪
        (λ v 𝖃 𝖂 𝕴↦(J v.1 (λ h↦𝖃 (ψ h))
          (λ h↦𝖂 (ψ h)) (𝕷 v.1 v.2 λ h↦𝕴 (ψ h))).t
          (ῇ _ v.2 (𝕸 v.1 v.2 λ h↦𝕴 (ψ h))))
        ⟨⟨w,η Z⟩,
          λ h↦𝕪 (by
            let 𝖗 : w=x:=ω ĸ h
            rw [𝖗] at R
            exact R.s),
          λ h↦H.ne_of_adj R (ω ĸ h).s,
          λ h↦𝕲 (ω ĸ h)⟩
      exact ᾄ (Embedding.induce (G:=H) _).toHom
        (Embedding.induce (G:=H) _).injective 𝖖
section Normalise2
variable [Τ V] [Δ V] {G : Γ V} [Θ G.a] {x y : V}
  {z : Ξ V} {q : ℕ}
lemma Ἢ (I : ň q (Fintype.card V+#G.E))
    (i : ø G x y z q) (J : ¬ Ô G x y q) (hK : Þ G 2) (o : ¬ G.a x y)
    {g : V} (w : z=Ö g) (m : g≠x) (j : g≠y) : ¬ G.a x g:=by
  intro R
  let Z : ą (ı G x g) x g :=
    ă.2 ⟨m.s,𝓉 le_sup_left hK⟩
  let Y:=ΐ (G:=G) R
  let M : ∀ v,v≠x→ v≠y→ v≠g→ q+1≤ (ı G x g).d v :=
    λ v Q U N↦(i.2.2.2 v Q U (by rw [w];exact λ h↦N (ř h).s)).t
      (ᾳ Q N)
  let L : ∃ v,v≠x∧v≠y∧v≠g:=by
    let ⟨v,Q,U,N⟩:=i.2.2.1
    exact ⟨v,Q,U,λ h↦N (by rw [w,h])⟩
  exact J (ῄ (sdiff_le:ı G x g≤ G)
    (῵ I i.1 _ V (ı G x g) x g y le_rfl (by omega) Z i.2.1.1.s
      j.s (λ h↦o ((sdiff_le:ı G x g≤ G) h)) M L))
end Normalise2
section Č
variable {G : Γ V} {x y : V}
lemma ῤ [Τ V] [Δ V] (hK : Þ G 2) (j : x≠y)
    (i : ¬ G.a x y) {a b : V} (m : G.a x a) (o : G.a x b) (g : G.a a b) : Ô G x y 2:=by
  let ⟨p,𝕥⟩:=(Ð.1 hK).2 x y (by simp [j.s]) a
    (by simp [(m.ne).s])
  let ⟨r,Z,Q,N,I,U⟩ :=
    Ϸ (λ t↦t=a∨t=b) p.bypass (α rfl)
  have 𝕤:=U p.bypass_isPath
  have E : x∉Q.S:=λ h ↦
    ò x _ (𝕥 x (p.support_bypass_subset_support (N x h)))
  have z : G.a x r:=by rcases Z with h|h <;> rw [h] <;> assumption
  let ⟨s,w,J,M⟩ : ∃ s,G.a x s∧G.a s r∧s∉Q.S:=by
    rcases Z with h|h
    · exact ⟨b,o,by rw [h];exact g.s,
        λ Y↦g.ne ((I b Y (β rfl)).t h).s⟩
    · exact ⟨a,m,by rw [h];exact g,
        λ Y↦g.ne ((I a Y (α rfl)).t h)⟩
  have 𝕦:=ϟ Q λ h↦i (by rw [h];exact z)
  refine ϕ (P₁:=Ĥ z Q.R)
    (P₂:=Ĥ w (Ĥ J Q.R)) ?_ ?_ (by simp [Walk.L,Walk.R] at *;omega) (α (by simp))
  · exact (Ż _ _).2 ⟨𝕤.R,by simpa using E⟩
  · refine (Ż _ _).2
      ⟨(Ż _ _).2 ⟨𝕤.R,by simpa using M⟩,?_⟩
    simp [E,w.ne]
lemma ὏ {P : G.W c y} (I : P.P) (m : G.a x t)
 (i : G.a x t') (o : G.a v t) (j : G.a v t') (z : G.a t c) (w : t≠t')
 (E : v≠x) (g : ∀ a∈P.S,a≠x∧a≠t∧a≠t'∧a≠v) :
    Ô G x y 2:=by
  let L : x∉P.S:=λ h↦(g x h).1 rfl
  let M : t∉P.S:=λ h↦(g t h).2.1 rfl
  let J : t'∉P.S:=λ h↦(g t' h).2.2.1 rfl
  let Q : v∉P.S:=λ h↦(g v h).2.2.2 rfl
  let N:=m.ne
  let V:=i.ne
  let U:=o.ne
  let R:=j.ne
  refine ϕ (P₁:=Ĥ m (Ĥ z P))
    (P₂:=Ĥ i (Ĥ j.s (Ĥ o (Ĥ z P)))) ?_ ?_
    (by simp) (β (by simp only [Ū]))
  · simp [I,L,M,N]
  · simp [I,L,M,J,Q,N,V,U,R.s,w.s,E.s]
end Č
section Small2
variable [Τ V] [Δ V] {G : Γ V} [Θ G.a] {x y : V}
  {z : Ξ V}
lemma ῡ (U : ň 2 (Fintype.card V+#G.E)) (Q : ø G x y z 2)
    (hK : Þ G 2) (M : ¬ G.a x y)
    (Y : ∀ zv,z=Ö zv→ zv≠x→ zv≠y→ ¬ G.a x zv) {v g i : V} (o : v≠x)
    (N : v≠y) (j : G.a x g) (L : G.a x i) (I : g≠i) (m : G.a v g)
    (J : G.a v i) : Ô G x y 2:=by
  let 𝕭 : ∀ t,G.a x t→ y≠t:=λ t 𝖃 h↦M (by rw [h];exact 𝖃)
  let 𝕶 : y∈({x,g,i,v} : Φ V)ᶜ:=by
    simp only [χ,κ,σ,not_or]
    exact ⟨Q.2.1.1.s,𝕭 g j,𝕭 i L,N.s⟩
  let ⟨R,𝖁,𝕫,𝕴,𝖀⟩:=Ἃ (G:=G) _ 𝕶
  let Z : ∀ b,(b=x∨b=g∨b=i∨b=v)→ b∉R:=λ b 𝖅 h↦by
    have:=χ.1 (𝖁 h)
    simp only [κ,σ] at this
    exact this 𝖅
  let 𝕳 : ∀ c∈R,∀ w,G.a c w→ w∈R∨w=x∨w=g∨w=i∨w=v :=
    λ c 𝕥 w 𝕯↦by
      rcases 𝕴 c 𝕥 w 𝕯 with h|h
      · exact α h
      · simp only [χ,not_not,κ,σ] at h
        exact β h
  let 𝕨 : ∀ c∈R,∃ P : G.W c y,P.P∧∀ a∈P.S,a∈R:=λ c 𝕥↦by
    let ⟨p,𝖄⟩:=𝖀 c 𝕥 y 𝕫
    exact ⟨p.bypass,p.bypass_isPath,λ a 𝕦↦𝖄 a (p.support_bypass_subset_support 𝕦)⟩
  by_cases 𝕩 : ∃ c∈R,G.a c g∨G.a c i
  · let ⟨c,𝕥,𝕽⟩:=𝕩
    let ⟨P,𝕵,𝕤⟩:=𝕨 c 𝕥
    let 𝕪 : ∀ a∈P.S,a≠x∧a≠g∧a≠i∧a≠v:=λ a 𝕦 ↦
      ⟨λ h↦Z a (α h) (𝕤 a 𝕦),λ h↦Z a (β (α h)) (𝕤 a 𝕦),
        λ h↦Z a (β (β (α h))) (𝕤 a 𝕦),
        λ h↦Z a (β (β (β h))) (𝕤 a 𝕦)⟩
    rcases 𝕽 with h|h
    · exact ὏ 𝕵 j L m J h.s I o 𝕪
    · exact ὏ 𝕵 L j J m h.s I.s o λ a 𝕦 ↦
        ⟨(𝕪 a 𝕦).1,(𝕪 a 𝕦).2.2.1,(𝕪 a 𝕦).2.1,(𝕪 a 𝕦).2.2.2⟩
  replace 𝕩 : ∀ c∈R,¬ G.a c g∧¬ G.a c i:=λ c 𝕥 ↦
    not_or.1 λ h↦𝕩 ⟨c,𝕥,h⟩
  let 𝕰 : ∀ c∈R,∀ w,G.a c w→ w∈R∨w=x∨w=v:=λ c 𝕥 w 𝕯↦by
    rcases 𝕳 c 𝕥 w 𝕯 with h|h|h|h|h
    · exact α h
    · exact β (α h)
    · exact Ĝ (h ▸ 𝕯) (𝕩 c 𝕥).1
    · exact Ĝ (h ▸ 𝕯) (𝕩 c 𝕥).2
    · exact β (β h)
  let 𝕮:=Z x (α rfl)
  let 𝕬:=Z v (β (β (β rfl)))
  let 𝕧:=Z g (β (α rfl))
  let 𝕾:=Finset.two_lt_card_iff.2 ⟨x,v,g,χ.2 𝕮,
    χ.2 𝕬,χ.2 𝕧,o.s,j.ne,
    m.ne⟩
  let 𝖆:=Ý (Finset.notMem_compl.2 𝕫)
  let 𝖇:=ô U Rᶜ (χ.2 𝕮) (χ.2 𝕬) z
    (by omega) (῀ hK o.s 𝕮 𝕬 𝕰 𝕾) (by omega)
    (λ u 𝖂 𝕲 𝕹 𝕸↦⟨Q.2.2.2 u 𝕲 (λ h↦χ.1 𝖂 (h ▸ 𝕫)) 𝕸,
      λ w 𝕯↦χ.2 λ 𝕷↦by
        rcases 𝕰 w 𝕷 u 𝕯.s with h|h|h
        · exact χ.1 𝖂 h
        · exact 𝕲 h
        · exact 𝕹 h⟩)
    ⟨g,χ.2 𝕧,(j.ne).s,(m.ne).s,
      λ h↦Y g h (j.ne).s (𝕭 g j).s j⟩
  let ⟨c,𝕥,d,𝕼,𝕺,𝕱⟩ :=
    ϙ hK 𝕫 𝕧 Q.2.1.1.s (j.ne).s
  let 𝕻 : d=v:=((𝕰 c 𝕥 d 𝕱).l 𝕼).l 𝕺
  rw [𝕻] at 𝕱
  let ⟨P,𝕵,𝕤⟩:=𝕨 c 𝕥
  refine ἟ 𝖇 (Ĥ 𝕱.s P)
    ((Ż _ _).2 ⟨𝕵,λ h↦𝕬 (𝕤 v h)⟩) λ a 𝕦 𝕿↦?_
  rw [ŉ,Ι] at 𝕦
  exact (𝕦).e (λ h↦h) (λ h↦Ĝ (𝕤 a h) (χ.1 𝕿))
lemma Ὺ (i : ø G x y z 2) (g : Fintype.card V=4) : Ô G x y 2:=by
  obtain ⟨-,⟨J,hK⟩,⟨u,hux,huy,huz⟩,hdeg⟩:=i
  let m : ∀ w,w≠u→ G.a u w:=by
    let 𝕤:=ĺ
      (λ w L↦ε.2
        ⟨(G.ne_of_adj ((γ _ _ _).1 L)).s,Ħ w⟩)
      (by
        rw [Ĉ (Ħ u),ś,g,
          Λ]
        have:=hdeg u hux huy huz
        omega)
    intro w L
    rw [← γ,𝕤]
    exact ε.2 ⟨L,Ħ w⟩
  obtain ⟨v,-,Z⟩:=ŀ (s:={x,y,u})
    (t:=Υ) (by rw [ś,g];exact Finset.card_le_three.trans_lt (by omega))
  simp at Z
  let ⟨E,o,I⟩:=Z
  let N : ∀ w,w=x∨w=y∨w=u∨w=v:=by
    let h : ({x,y,u,v} : Φ V)=Υ:=Finset.eq_univ_of_card _ (by
      rw [g,τ (by simp [J,Ġ hux,Ġ E]),
        τ (by simp [Ġ huy,Ġ o]),
        ϩ (Ġ I)])
    intro w
    let L:=Ħ w
    rw [← h] at L
    simpa using L
  let ⟨w,L,Y⟩:=Ā hK v u
  let j:=἞ L (by rintro (⟨h,-⟩|⟨h,-⟩);exacts [E h,o h])
  let Q:=(m x (Ġ hux)).s
  let M:=m y (Ġ huy)
  let R:=m v I
  let U : (Ĥ Q (Ĥ M ώ)).P:=by
    simp [J,Ġ hux,huy]
  rcases N w with h|h|h|h
  · rw [h] at j
    refine ϕ U (P₂:=Ĥ j.s (Ĥ R.s (Ĥ M ώ)))
      ?_ (by simp) (α (by simp))
    simp [J,Ġ hux,huy,o,I,Ġ E]
  · rw [h] at j
    refine ϕ U (P₂:=Ĥ Q (Ĥ R (Ĥ j ώ)))
      ?_ (by simp) (α (by simp))
    simp [J,Ġ hux,huy,o,Ġ I,Ġ E]
  exacts [Ĝ h Y,Ĝ (h ▸ j) (G.irrefl)]
lemma ὇ (I : ň 2 (Fintype.card V+#G.E)) (L : ø G x y z 2)
    (o : ¬ Ô G x y 2) (hK : Þ G 2) (g : ¬ G.a x y)
    (J : ∀ zv,z=Ö zv→ zv≠x→ zv≠y→ ¬ G.a x zv∧¬ G.a y zv)
    (j : G.d x≤ G.d y) : False:=by
  let 𝕳:=L.2.1.1;let 𝕤:=L.2.2.2
  let 𝖚 (a b : V) (𝖏 : G.a x a) (hb : G.a x b) (hab : G.a a b) := o (ῤ hK 𝕳 g 𝖏 hb hab)
  let 𝖈 (v t₁ t₂ : V) (hvx : v≠x) (hvy : v≠y) (𝖑 : G.a x t₁) (𝖐 : G.a x t₂) (hv₁ : G.a v t₁) (hv₂ : G.a v t₂) : t₁=t₂:=
    by_contra λ ak↦o (ῡ I L hK g (λ zv h 𝕵 b4↦(J zv h 𝕵 b4).1) hvx hvy 𝖑 𝖐 ak hv₁ hv₂)
  let T:=G.N x
  let a5 : #T=G.d x:=Λ _ _
  let bb : 2≤ #T:=by rw [a5];exact ϸ hK x
  let 𝕷 : x∉T:=λ h↦G.irrefl ((G.m _ _).1 h)
  let 𝖁 : y∉T:=λ h↦g ((G.m _ _).1 h)
  let 𝕩 (t : V) (ht : t∈T) : t≠x∧t≠y:=⟨λ h↦𝕷 (h ▸ ht),λ h↦𝖁 (h ▸ ht)⟩
  let al (t : V) (ht : t∈T) (h : z=Ö t) := (J t h (𝕩 t ht).1 (𝕩 t ht).2).1 ((G.m _ _).1 ht)
  let 𝕼 : #(Â x T)=#T+1:=τ 𝕷;let b9:=ϐ (Â x T)
  let am : y∈(Â x T)ᶜ:=by simp [Â,𝕳.s,𝖁]
  let ⟨C,ad,𝕮,ac,ab⟩:=Ἃ (G:=G) _ am
  let Z (c : V) (𝕫 : c∈C) : c≠x∧c∉T:=by simpa [Â] using ad 𝕫
  let 𝕦 (c : V) (𝕫 : c∈C) (w : V) (M : G.a c w) : w∈C∨w∈T:=by
    rcases ac c 𝕫 w M with h|h
    · exact α h
    · rw [χ,not_not,κ] at h;exact h.e (λ h↦Ĝ ((G.m _ _).2 (h ▸ M).s) (Z c 𝕫).2) β
  by_cases aa : C={y}
  · let a7 (w : V) (M : G.a y w) : w∈T:=(𝕦 y 𝕮 w M).l λ h↦M.ne (by simpa [aa] using h : w=y).s
    let a8 : G.N y=T:=ĺ (λ w M↦a7 w ((G.m _ _).1 M)) (by rw [a5,Λ];exact j)
    let az (t : V) (ht : t∈T) : G.a y t:=(G.m _ _).1 (a8 ▸ ht)
    let ⟨𝖎,𝕸⟩:=ξ.1 (by omega : 0 < #T)
    let ⟨𝕭,𝖖,𝕰⟩:=ŀ (s:={x,y}) (t:=G.N 𝖎) (by rw [Λ];have:=𝕤 𝖎 (𝕩 𝖎 𝕸).1 (𝕩 𝖎 𝕸).2 (al 𝖎 𝕸);exact ϓ.trans_lt (by omega))
    rw [γ] at 𝖖;simp at 𝕰
    let 𝖕 : 𝕭∉T:=λ h↦𝖚 𝖎 𝕭 ((G.m _ _).1 𝕸) ((G.m _ _).1 h) 𝖖
    let U:=(Â y (Â x T))ᶜ
    let 𝕴 (w : V) : w∈U↔w≠y∧w≠x∧w∉T:=by simp [U,Â]
    let 𝕧 : 𝕭∈U:=(𝕴 𝕭).2 ⟨𝕰.2,𝕰.1,𝖕⟩
    let a4 (w : V) (M : w∈U) (t : V) (𝕯 : G.a w t) : t∈U∨t∈T:=by
      by_cases 𝖇 : t∈U
      · exact α 𝖇
      · right;rw [𝕴] at 𝖇 M;by_contra 𝕲
        by_cases 𝖘 : t=y
        · exact M.2.2 (a7 w (𝖘 ▸ 𝕯).s)
        · by_cases 𝖙 : t=x
          exacts [M.2.2 ((G.m _ _).2 (𝖙 ▸ 𝕯).s),𝖇 ⟨𝖘,𝖙,𝕲⟩]
    let ⟨u₁,𝖔,𝖓⟩ : ∃ u∈U,z≠Ö u:=by
      by_contra 𝖝
      let 𝖞 (u : V) (𝖆 : u∈U) : z=Ö u:=by_contra λ h↦𝖝 ⟨u,𝖆,h⟩
      let a0 (w : V) (M : G.a 𝕭 w) : w∈T:=(a4 𝕭 𝕧 w M).e (λ h↦Ĝ (ř ((𝖞 w h).s.t (𝖞 𝕭 𝕧))) M.ne.s) id
      let ⟨w₁,𝖄,w₂,𝖃,b3⟩:=ĭ.1 (by rw [Λ];have:=ϸ hK 𝕭;omega : 1 < #(G.N 𝕭))
      rw [γ] at 𝖄 𝖃
      exact b3 (𝖈 𝕭 w₁ w₂ ((𝕴 𝕭).1 𝕧).2.1 ((𝕴 𝕭).1 𝕧).1 ((G.m _ _).1 (a0 w₁ 𝖄)) ((G.m _ _).1 (a0 w₂ 𝖃)) 𝖄 𝖃)
    let ⟨D,𝖍,Q,a9,b1⟩:=Ἃ (G:=G) U 𝖔
    let Y (d : V) (𝖀 : d∈D) : d≠y∧d≠x∧d∉T:=(𝕴 d).1 (𝖍 𝖀)
    let 𝕥 (d : V) (𝖀 : d∈D) (w : V) (M : G.a d w) : w∈D∨w∈T:=(a9 d 𝖀 w M).imp_right λ h↦(a4 d (𝖍 𝖀) w M).l h
    let 𝖂 : x∉D:=λ h↦(Y x h).2.1 rfl;let 𝖒 : y∉D:=λ h↦(Y y h).1 rfl
    obtain ⟨c,𝕫,t,𝕹,-,a2⟩:=ϙ hK Q 𝖒 (Y u₁ Q).2.1 𝕳.s
    let 𝕲:=(𝕥 c 𝕫 t a2).l 𝕹
    let af : #D+2 < Fintype.card V:=by
      have:=μ 𝖍;have:=ϐ (Â y (Â x T))
      have ba : #U=Fintype.card V - #(Â y (Â x T)):=ᾘ _
      have bc : #(Â y (Â x T))=#T+2:=by dsimp [Â];rw [τ (by simp [𝕳.s,𝖁]),𝕼]
      omega
    let ⟨a,d,𝖏,𝖀,hP⟩:=ὡ I (Â t D) (T.D t) (θ t D) z (by omega)
      (λ k 𝕺 av↦(κ.1 av).e (ν 𝕺) λ h↦(Y k h).2.2 (ο 𝕺))
      (΢ b1 𝕫 a2.s) (by rw [τ 𝕹];have:=ξ.2 ⟨u₁,Q⟩;omega)
      (λ w M R 𝕬 ⟨r,𝖜⟩ 𝕪↦by
        by_cases 𝖛 : t∈R
        · exact ⟨t,𝖛,α rfl⟩
        let a6 (a : V) (𝖏 : a∈R) : a∈D:=(κ.1 (ο (𝕬 𝖏))).l λ h↦𝖛 (h ▸ 𝖏)
        let an : x≠w:=λ h↦by rcases κ.1 (h ▸ M) with 𝕵|𝕵;exacts [𝕷 (𝕵 ▸ 𝕲),𝖂 𝕵]
        let ⟨c₁,𝕻,d₁,𝕿,𝕾,𝕨⟩:=ϙ hK 𝖜 (u:=x) (λ h↦𝖂 (a6 x h)) (ν (𝕬 𝖜)) an
        refine ⟨c₁,𝕻,β ⟨d₁,?_,𝕨⟩⟩
        rcases 𝕥 c₁ (a6 c₁ 𝕻) d₁ 𝕨 with h|h
        · exact Ĝ (𝕪 c₁ 𝕻 d₁ (ε.2 ⟨𝕾,η h⟩) 𝕨) 𝕿
        · exact ε.2 ⟨λ 𝕵↦𝕿 (𝕪 c₁ 𝕻 d₁ (ε.2 ⟨𝕾,𝕵 ▸ θ t D⟩) 𝕨),h⟩)
      (by rw [τ 𝕹];omega)
      (λ u 𝖆 ao 𝖅↦by
        let 𝕱:=(κ.1 𝖆).l ao
        refine ⟨𝕤 u (Y u 𝕱).2.1 (Y u 𝕱).1 𝖅,λ w M↦?_,
          λ k₁ 𝖊 k₂ 𝖉 𝖑 𝖐↦𝖈 u k₁ k₂ (Y u 𝕱).2.1 (Y u 𝕱).1 ((G.m _ _).1 (ο 𝖊)) ((G.m _ _).1 (ο 𝖉)) 𝖑 𝖐⟩
        rcases 𝕥 u 𝕱 w M with h|h
        · exact α (η h)
        · by_cases 𝕯 : w=t
          exacts [α (𝕯 ▸ θ t D),β (ε.2 ⟨𝕯,h⟩)])
      ⟨u₁,η Q,λ h↦𝕹 (h ▸ Q),𝖓⟩
    refine o ⟨a+2,d,by omega,𝖀,λ i↦?_⟩
    let ⟨k,𝕺,p,hp,hl,hs⟩:=hP i;let 𝖟:=ο 𝕺
    let 𝕽 (b : V) (hb : b=x∨b=y) (h : b∈p.S) : False:=by
      rw [← ἷ,Ι] at h
      let a3 : b∉T:=by rcases hb with rfl|rfl <;> assumption
      rcases h with rfl|h
      · exact a3 𝖟
      · rcases κ.1 (hs b h) with rfl|𝕵
        · exact a3 𝕲
        · rcases hb with rfl|rfl
          exacts [𝖂 𝕵,𝖒 𝕵]
    exact ⟨Ĥ ((G.m _ _).1 𝖟) (p.c (az t 𝕲).s),
      (Ż _ _).2 ⟨hp.c (𝕽 y (β rfl)) _,by rw [ἵ,ᾗ,𝓓,not_or];exact ⟨𝕽 x (α rfl),𝕳⟩⟩,
      by rw [Ū,ἔ,hl];omega⟩
  let ⟨c₀,ay,a1⟩ : ∃ c∈C,c≠y:=by by_contra h;exact aa (Ὤ.2 ⟨𝕮,λ c 𝕫↦by_contra λ e↦h ⟨c,𝕫,e⟩⟩)
  let ⟨c,𝕫,𝕶⟩:=ċ ab 𝕮 ay a1
  let b2:=μ ad;rw [ᾘ] at b2
  let ⟨a,d,𝖏,𝖀,hP⟩:=ὡ I C T 𝕮 z (by omega) (λ k 𝕺 au↦(Z k au).2 𝕺) ab
    (ĭ.2 ⟨y,𝕮,c,𝕫,𝕶.ne⟩)
    (λ w M R 𝕬 ⟨r,𝖜⟩ 𝕪↦by
      let ⟨c',𝖌,d',ax,aw,𝖋⟩:=ϙ hK 𝖜 (u:=x) (λ h↦(Z x (ο (𝕬 h))).1 rfl) (ν (𝕬 𝖜)) (Z w M).1.s
      exact ⟨c',𝖌,β ⟨d',(𝕦 c' (ο (𝕬 𝖌)) d' 𝖋).e (λ h↦Ĝ (𝕪 c' 𝖌 d' (ε.2 ⟨aw,h⟩) 𝖋) ax) id,𝖋⟩⟩)
    (by omega)
    (λ u 𝖆 𝖗 𝖅↦⟨𝕤 u (Z u 𝖆).1 𝖗 𝖅,𝕦 u 𝖆,
      λ k₁ 𝖊 k₂ 𝖉 𝖑 𝖐↦𝖈 u k₁ k₂ (Z u 𝖆).1 𝖗 ((G.m _ _).1 𝖊) ((G.m _ _).1 𝖉) 𝖑 𝖐⟩)
    ⟨c,𝕫,𝕶.ne.s,λ h↦(J c h (Z c 𝕫).1 𝕶.ne.s).2 𝕶⟩
  refine o ⟨a+1,d,by omega,𝖀,λ i↦?_⟩
  let ⟨k,𝕺,p,hp,hl,hs⟩:=hP i
  exact ⟨Ĥ ((G.m _ _).1 𝕺) p,(Ż _ _).2 ⟨hp,by rw [← ἷ,Ι,not_or];exact ⟨λ h↦𝕷 (h ▸ 𝕺),λ h↦(Z x (hs x h)).1 rfl⟩⟩,by rw [Ū,hl];omega⟩
end Small2
lemma Ύ : ∀ N,ň 2 N:=by
  intro N
  induction N with
  | zero =>
    intro V _ _ G _ x y z h
    exact Ĝ h (Nat.not_lt_zero _)
  | succ n ihn =>
    intro V _ _ G _ x y z 𝕦 w
    let I : ň 2 (Fintype.card V+#G.E):=ihn.mono (by omega)
    by_contra J
    let ⟨u,Z,Y,U⟩:=w.2.2.1
    let 𝕧 : 4≤ Fintype.card V:=by
      have:=w.2.2.2 u Z Y U
      have:G.d u<Fintype.card _:=G.degree_lt_card_verts u
      omega
    rcases Nat.lt_or_ge (Fintype.card V) 5 with 𝕥|𝕥
    · exact J (Ὺ w (by omega))
    let i:=᾿ I w J
    let hK:=Ὓ I w J 𝕥
    let R:=ά w
    let Q : ¬ Ô G y x 2:=λ h↦J (ϵ h)
    let M : ∀ g,z=Ö g→ g≠x→ g≠y→ ¬ G.a x g :=
      λ g o m j↦Ἢ I w J hK i o m j
    let L : ∀ g,z=Ö g→ g≠x→ g≠y→ ¬ G.a y g :=
      λ g o m j↦Ἢ I R Q hK (λ h↦i h.s) o j m
    rcases le_total (G.d x) (G.d y) with 𝕤|𝕤
    · exact ὇ I w J hK i (λ g o m j↦⟨M g o m j,L g o m j⟩) 𝕤
    · exact ὇ I R Q hK (λ h↦i h.s)
        (λ g o m j↦⟨L g o j m,M g o j m⟩) 𝕤
end Cb
section Exported
open Cb
variable [Τ V] [Δ V] {G : Γ V} [Θ G.a] {x y : V}
  {z : Ξ V} {q : ℕ}
lemma ῟ (h : ø G x y z 1) : Ô G x y 1:=by
  obtain ⟨-,⟨m,hK⟩,-,-⟩:=h
  let ⟨t,w,j⟩:=Ā hK x y
  let g:=἞ w (by rintro (⟨-,h⟩|⟨h,-⟩);exacts [j h,m h])
  let ⟨p,E⟩:=Ϲ (α (ò x _))
    ((Ð.1 hK).2 x t (by simp [(g.ne).s]) y (by simp [m.s]))
  let o:=λ I ↦
    ò x _ (E x (p.support_bypass_subset_support I))
  let J:=ϟ p.bypass j
  refine ⟨p.bypass.L+1,1,by omega,α rfl,λ i↦⟨Ĥ g p.bypass,
    (Ż _ _).2 ⟨p.bypass_isPath,o⟩,?_⟩⟩
  have:=i.2
  rw [Ū]
  omega
lemma ῠ (h : ø G x y z 2) : Ô G x y 2 :=
  Ύ _ V G x y z (Nat.lt_succ_self _) h
lemma ŧ (_ih : ć (Fintype.card V+#G.E))
    (i : ø G x y z q) (j : q≤ 4) (g : ¬ Ô G x y q) : 3≤ q:=by
  by_contra h
  rcases (by have:=i.1;omega : q=1∨q=2) with rfl|rfl
  exacts [g (῟ i),g (ῠ i)]
lemma 𝓔 (j : ć (Fintype.card V+#G.E))
    (g : ø G x y z q) (i : q≤ 4) (h : ¬ Ô G x y q) :
    5≤ Fintype.card V:=by
  let I:=ŧ j g i h
  let ⟨v,w,o,m⟩:=g.2.2.1
  have:=g.2.2.2 v w o m
  have:G.d v<Fintype.card _:=G.degree_lt_card_verts v
  omega
lemma ϋ (j : ć (Fintype.card V+#G.E))
    (h : ø G x y z q) (i : q≤ 4) (g : ¬ Ô G x y q) : ¬ G.a x y :=
  ᾿ (j.toAt i) h g
lemma Ŧ (j : ć (Fintype.card V+#G.E))
    (h : ø G x y z q) (i : q≤ 4) (g : ¬ Ô G x y q) : Þ G 2 :=
  Ὓ (j.toAt i) h g (𝓔 j h i g)
lemma ῌ (_ih : ć (Fintype.card V+#G.E))
    (i : ø G x y z q) (_hq4 : q≤ 4) (g : ¬ Ô G x y q) :
    ø G y x z q∧¬ Ô G y x q :=
  ⟨ά i,λ h↦g (ϵ h)⟩
lemma ᾍ (m : ć (Fintype.card V+#G.E))
    (h : ø G x y z q) (i : q≤ 4) (g : ¬ Ô G x y q) (j : V)
    (I : z=Ö j) (w : j≠x) (o : j≠y) : ¬ G.a x j :=
  Ἢ (m.toAt i) h g (Ŧ m h i g)
    (ϋ m h i g) I w o
lemma Ἦ (o : ć (Fintype.card V+#G.E))
    (i : ø G x y z q) (j : q≤ 4) (g : ¬ Ô G x y q) (m : V)
    (J : z=Ö m) (I : m≠x) (w : m≠y) : ¬ G.a y m :=
  Ἢ (o.toAt j) (ά i) (λ h↦g (ϵ h))
    (Ŧ o i j g) (λ h↦ϋ o i j g h.s)
    J w I
end Exported
end DeanK5
end M8
section M9
namespace DeanK5
open SimpleGraph
variable {V : Type}
inductive ľ
  | t1
  | t2
  | t3
  deriving DecidableEq
def ľ.rank : ľ→ ℕ
  | .t1=>1
  | .t2=>2
  | .t3=>3
def ï (G : Γ V) (A : Φ V):=
  ∀ a∈A,∀ b∈A,a≠b→ G.a a b
def í (G : Γ V) (A : Φ V):=
  ∀ a∈A,∀ b∈A,¬ G.a a b
def 𝔈 (G : Γ V) (x : V) : ľ→ Φ V→ Φ V→ Prop
  | .t1,S,T=>S=∅∧2≤ #T∧(∀ t∈T,G.a x t)∧ï G T
  | .t2,S,T=>#S=2∧2≤ #T∧(∀ s∈S,G.a x s)∧í G S ∧
      ï G T∧∀ s∈S,∀ t∈T,G.a s t
  | .t3,S,T=>#S+1≤ #T∧2≤ #T∧(∀ t∈T,G.a x t)∧í G S ∧
      í G T∧∀ s∈S,∀ t∈T,G.a s t
structure Æ (G : Γ V) (x y : V) where
  Ç : ľ
  S : Φ V
  T : Φ V
  Ü : x≠y
  Ò : x∉S
  Ë : x∉T
  Ø : y∉S
  Î : y∉T
  â : ý S T
  ď : 𝔈 G x Ç S T
namespace Æ
variable {G : Γ V} {x y : V}
def Á [Δ V] (H : Æ G x y) : Φ V:=Â x (H.S∪H.T)
def Ó (H : Æ G x y) : ℕ :=
  match H.Ç with
  | .t1=>#H.T - 1
  | .t2=>#H.T
  | .t3=>#H.S
lemma shape1 (H : Æ G x y) (g : H.Ç=.t1) :
    H.S=∅∧2≤ #H.T∧(∀ t∈H.T,G.a x t)∧ï G H.T:=by
  let h:=H.ď
  rwa [g] at h
lemma shape2 (H : Æ G x y) (g : H.Ç=.t2) :
    #H.S=2∧2≤ #H.T∧(∀ s∈H.S,G.a x s)∧í G H.S ∧
      ï G H.T∧∀ s∈H.S,∀ t∈H.T,G.a s t:=by
  let h:=H.ď
  rwa [g] at h
lemma shape3 (H : Æ G x y) (g : H.Ç=.t3) :
    #H.S+1≤ #H.T∧2≤ #H.T∧(∀ t∈H.T,G.a x t)∧í G H.S ∧
      í G H.T∧∀ s∈H.S,∀ t∈H.T,G.a s t:=by
  let h:=H.ď
  rwa [g] at h
lemma ell_t1 (H : Æ G x y) (g : H.Ç=.t1) : H.Ó=#H.T - 1:=by
  unfold Ó
  rw [g]
lemma ell_t2 (H : Æ G x y) (g : H.Ç=.t2) : H.Ó=#H.T:=by
  unfold Ó
  rw [g]
lemma ell_t3 (H : Æ G x y) (g : H.Ç=.t3) : H.Ó=#H.S:=by
  unfold Ó
  rw [g]
lemma ell_le_card [Τ V] (H : Æ G x y) : H.Ó≤ Fintype.card V:=by
  let h:=ϐ H.S
  let g:=ϐ H.T
  unfold Ó
  split <;> omega
lemma ç (H : Æ G x y) : 2≤ #H.T:=by
  cases hk : H.Ç
  exacts [(H.shape1 hk).2.1,(H.shape2 hk).2.1,(H.shape3 hk).2.1]
section Verts
variable [Δ V]
lemma Å (H : Æ G x y) : x∈H.Á:=θ _ _
lemma É (H : Æ G x y) : H.S⊆H.Á:=λ _ h ↦
  η (Ĺ _ h)
lemma Ä (H : Æ G x y) : H.T⊆H.Á:=λ _ h ↦
  η (Ŏ _ h)
lemma Õ (H : Æ G x y) : y∉H.Á:=by
  simp only [Á,κ,υ,not_or]
  exact ⟨H.Ü.s,H.Ø,H.Î⟩
lemma Ì {H : Æ G x y} {v : V} : v∈H.Á↔v=x∨v∈H.S∨v∈H.T:=by
  simp [Á]
end Verts
end Æ
section Constructors
variable {G : Γ V} {x y : V}
lemma ï.mono {A B : Φ V} (h : ï G B) (g : A⊆B) : ï G A :=
  λ a j b i↦h a (g j) b (g i)
lemma í.mono {A B : Φ V} (h : í G B) (g : A⊆B) : í G A :=
  λ a j b i↦h a (g j) b (g i)
lemma ᾼ {A B : Φ V} (h : ∀ a∈A,∀ b∈B,G.a a b) : ý A B :=
  δ.2 λ a i g↦G.irrefl (h a i a g)
lemma ë {A : Φ V} {a b : V} (i : a∈A) (g : b∉A) : a≠b :=
  λ h↦g (h ▸ i)
def Æ.mk1 (hxy : x≠y) (T : Φ V) (hT : 2≤ #T) (hxT : ∀ t∈T,G.a x t)
    (hK : ï G T) (hyT : y∉T) : Æ G x y where
  Ç:=.t1
  S:=∅
  T:=T
  Ü:=hxy
  Ò:=Ś x
  Ë:=λ h↦G.irrefl (hxT x h)
  Ø:=Ś y
  Î:=hyT
  â:=Finset.disjoint_empty_left T
  ď:=⟨rfl,hT,hxT,hK⟩
def Æ.mk2 (hxy : x≠y) (S T : Φ V) (hS : #S=2) (hT : 2≤ #T)
    (hxS : ∀ s∈S,G.a x s) (hIS : í G S) (hKT : ï G T)
    (hST : ∀ s∈S,∀ t∈T,G.a s t) (hxT : x∉T) (hyS : y∉S) (hyT : y∉T) :
    Æ G x y where
  Ç:=.t2
  S:=S
  T:=T
  Ü:=hxy
  Ò:=λ h↦G.irrefl (hxS x h)
  Ë:=hxT
  Ø:=hyS
  Î:=hyT
  â:=ᾼ hST
  ď:=⟨hS,hT,hxS,hIS,hKT,hST⟩
def Æ.mk3 (hxy : x≠y) (S T : Φ V) (hc : #S+1≤ #T) (hT : 2≤ #T)
    (hxT : ∀ t∈T,G.a x t) (hIS : í G S) (hIT : í G T)
    (hST : ∀ s∈S,∀ t∈T,G.a s t) (hxS : x∉S) (hyS : y∉S) (hyT : y∉T) :
    Æ G x y where
  Ç:=.t3
  S:=S
  T:=T
  Ü:=hxy
  Ò:=hxS
  Ë:=λ h↦G.irrefl (hxT x h)
  Ø:=hyS
  Î:=hyT
  â:=ᾼ hST
  ď:=⟨hc,hT,hxT,hIS,hIT,hST⟩
@[simp] theorem Æ.mk1_kind {g : x≠y} {T : Φ V} {hT hxT hK hyT} :
    (Æ.mk1 (G:=G) g T hT hxT hK hyT).Ç=.t1:=rfl
@[simp] theorem Æ.mk2_kind {g : x≠y} {S T : Φ V} {hS hT hxS hIS hKT hST hxT hyS hyT} :
    (Æ.mk2 (G:=G) g S T hS hT hxS hIS hKT hST hxT hyS hyT).Ç=.t2:=rfl
@[simp] theorem Æ.mk3_kind {g : x≠y} {S T : Φ V} {hc hT hxT hIS hIT hST hxS hyS hyT} :
    (Æ.mk3 (G:=G) g S T hc hT hxT hIS hIT hST hxS hyS hyT).Ç=.t3:=rfl
lemma Æ.mk1_ell {g : x≠y} {T : Φ V} {hT hxT hK hyT} :
    (Æ.mk1 (G:=G) g T hT hxT hK hyT).Ó=#T - 1:=rfl
lemma Æ.mk2_ell {g : x≠y} {S T : Φ V} {hS hT hxS hIS hKT hST hxT hyS hyT} :
    (Æ.mk2 (G:=G) g S T hS hT hxS hIS hKT hST hxT hyS hyT).Ó=#T:=rfl
lemma Æ.mk3_ell {g : x≠y} {S T : Φ V} {hc hT hxT hIS hIT hST hxS hyS hyT} :
    (Æ.mk3 (G:=G) g S T hc hT hxT hIS hIT hST hxS hyS hyT).Ó=#S:=rfl
lemma Æ.mk3_T {g : x≠y} {S T : Φ V} {hc hT hxT hIS hIT hST hxS hyS hyT} :
    (Æ.mk3 (G:=G) g S T hc hT hxT hIS hIT hST hxS hyS hyT).T=T:=rfl
def Æ.sub3 (H : Æ G x y) (hk : H.Ç=.t3) (S' T' : Φ V) (hS : S'⊆H.S)
    (hT : T'⊆H.T) (hc : #S'+1≤ #T') (h2 : 2≤ #T') : Æ G x y :=
  have h:=H.shape3 hk
  Æ.mk3 H.Ü S' T' hc h2 (λ t ht↦h.2.2.1 t (hT ht)) (h.2.2.2.1.mono hS)
    (h.2.2.2.2.1.mono hT) (λ s hs t ht↦h.2.2.2.2.2 s (hS hs) t (hT ht))
    (λ h'↦H.Ò (hS h')) (λ h'↦H.Ø (hS h'))
    (λ h'↦H.Î (hT h'))
variable [Δ V]
lemma ń {P : V→ Prop} {a : V} {A : Φ V} (g : P a) (h : ∀ c∈A,P c) : ∀ c∈Â a A,P c:=by grind
lemma ŗ {P : V→ Prop} {a b : V} (h : P a) (g : P b) :
    ∀ c∈({a,b} : Φ V),P c :=by grind
lemma ù {a c : V} {A : Φ V} (h : c≠a) (g : c∉A) : c∉Â a A:=by simp [h,g]
lemma Α {a b c : V} (h : c≠a) (g : c≠b) : c∉({a,b} : Φ V):=by
  simp [h,g]
lemma ί {a b : V} (h : G.a a b) : ï G {a,b} :=
  ŗ (ŗ (λ g↦Ĝ rfl g) λ _↦h)
    (ŗ (λ _↦h.s) λ g↦Ĝ rfl g)
lemma 𝒠 {a b : V} (h : ¬ G.a a b) : í G {a,b} :=
  ŗ (ŗ (G.irrefl) h) (ŗ (λ g↦h g.s) G.irrefl)
lemma í.insert {A : Φ V} {a : V} (i : í G A) (g : ∀ c∈A,¬ G.a a c) :
    í G (Â a A) :=
  ń (ń G.irrefl g)
    λ c j↦ń (λ h↦g c j h.s) (i c j)
end Constructors
section PathsIn
variable {G : Γ V}
def Û (G : Γ V) (A : Φ V) (u v : V) (n : ℕ):=
  ∃ p : G.W u v,p.P∧p.L=n∧∀ c∈p.S,c∈A
lemma Û.mono {A B : Φ V} {u v : V} {n : ℕ} (h : Û G A u v n) (g : A⊆B) :
    Û G B u v n:=by
  let ⟨p,j,m,i⟩:=h
  exact ⟨p,j,m,λ c o↦g (i c o)⟩
lemma Û.len {A : Φ V} {u v : V} {n m : ℕ} (h : Û G A u v n) (e : n=m) :
    Û G A u v m :=
  e ▸ h
lemma Û.nil {A : Φ V} {u : V} (g : u∈A) : Û G A u u 0 :=
  ⟨ώ,Walk.IsPath.nil,rfl,λ c h↦by
    dsimp [Walk.S,ώ] at h; rw [𝓓] at h
    exact h ▸ g⟩
variable [Δ V]
lemma Û.cons {A : Φ V} {u w v : V} {n : ℕ} (h : G.a u w) (g : Û G A w v n)
    (i : u∉A) : Û G (Â u A) u v (n+1):=by
  let ⟨p,g,z,m⟩:=g
  refine ⟨Ĥ h p,(Ż h p).2 ⟨g,λ o↦i (m u o)⟩,
    by rw [Ū,z],λ c j↦?_⟩
  rw [ŉ,Ι] at j
  rcases j with rfl|j
  exacts [θ _ _,η (m c j)]
lemma Û.c {A : Φ V} {u w v : V} {n : ℕ} (g : Û G A u w n)
    (h : G.a w v) (i : v∉A) : Û G (Â v A) u v (n+1):=by
  let ⟨p,g,z,m⟩:=g
  refine ⟨p.c h,g.c (λ o↦i (m v o)) h,by rw [ἔ,z],
    λ c j↦?_⟩
  rw [ἵ,ᾗ,𝓓] at j
  rcases j with j|rfl
  exacts [η (m c j),θ _ _]
lemma Û.edge {u v : V} (h : G.a u v) : Û G {u,v} u v 1 :=
  (Û.nil (Ŀ v)).cons h (by simpa using h.ne)
lemma ï.insert {K : Φ V} {a : V} (hK : ï G K) (g : ∀ t∈K,G.a a t) :
    ï G (Â a K):=by
  intro u j v h i
  rw [κ] at j h
  rcases j with rfl|j <;> rcases h with rfl|h
  · exact Ĝ rfl i
  · exact g v h
  · exact (g u j).s
  · exact hK u j v h i
lemma Ο : ∀ (j : ℕ) (K : Φ V),ï G K→ ∀ u∈K,∀ v∈K,u≠v →
    1≤ j→ j+1≤ #K→ Û G K u v j
  | 0,_,_,_,_,_,_,_,h,_=>Ĝ h (by norm_num)
  | 1,K,hK,u,hu,v,hv,huv,_,_ =>
    (Û.edge (hK u hu v hv huv)).mono (by
      intro c hc
      rw [κ,σ] at hc
      rcases hc with rfl|rfl
      exacts [hu,hv])
  | j+2,K,hK,u,hu,v,hv,huv,_,hc=>by
    have ⟨w,hw,hwuv⟩:=ŀ (s:={u,v}) (t:=K)
      (lt_of_le_of_lt ϓ (by omega))
    simp at hwuv
    let g:=Ο (j+1) (K.D u) (hK.mono (ú u K)) w
      (ε.2 ⟨hwuv.1,hw⟩) v (ε.2 ⟨huv.s,hv⟩) hwuv.2
      (by omega) (by rw [Ĉ hu];omega)
    refine ((g.cons (hK u hu w hw (Ġ hwuv.1)) (ò u K)).mono ?_).len rfl
    dsimp [Â]; rw [Finset.insert_erase hu]
lemma ἣ : ∀ (m : ℕ) (A B : Φ V),(∀ a∈A,∀ b∈B,G.a b a) →
    ∀ a∈A,∀ b∈B,m+1≤ #A→ m+1≤ #B→ Û G (A∪B) b a (2*m+1)
  | 0,A,B,hAB,a,ha,b,hb,_,_ =>
    (Û.edge (hAB a ha b hb)).mono (by
      intro c hc
      rw [κ,σ] at hc
      rcases hc with rfl|rfl
      exacts [Ŏ _ hb,Ĺ _ ha])
  | m+1,A,B,hAB,a,ha,b,hb,hA,hB=>by
    have ⟨a',ha',ha'a⟩:=ě (by omega : 1 < #A) a
    let ⟨j,i,g⟩:=ě (by omega : 1 < #B) b
    let o:=ἣ m (A.D a') (B.D b) (λ c hc d w ↦
      hAB c (ο hc) d (ο w)) a
      (ε.2 ⟨ha'a.s,ha⟩) j (ε.2 ⟨g,i⟩)
      (by rw [Ĉ ha'];omega) (by rw [Ĉ hb];omega)
    let E : a'∉A.D a'∪B.D b:=by
      rw [υ,not_or]
      exact ⟨ò a' A,
        λ h↦G.irrefl (hAB a' ha' a' (ο h))⟩
    let z : b∉Â a' (A.D a'∪B.D b):=by
      rw [κ,υ,not_or,not_or]
      refine ⟨λ h↦?_,λ h↦G.irrefl (hAB b (ο h) b hb),
        ò b B⟩
      subst h
      exact G.irrefl (hAB _ ha' _ hb)
    refine (((o.cons (hAB a' ha' j i).s E).cons (hAB a' ha' b hb) z).mono ?_).len
      (by ring)
    intro c hc
    simp at hc
    rcases hc with rfl|rfl|⟨-,hc⟩|⟨-,hc⟩
    · exact Ŏ _ hb
    · exact Ĺ _ ha'
    · exact Ĺ _ hc
    · exact Ŏ _ hc
lemma 𝓝 (m : ℕ) {A B : Φ V} (j : ∀ a∈A,∀ b∈B,G.a b a)
    {b g : V} (w : b∈B) (i : g∈B) (o : b≠g) (z : m+1≤ #A)
    (E : m+2≤ #B) : Û G (A∪B) b g (2*m+2):=by
  let ⟨a,J⟩:=ξ.1 (by omega : 0 < #A)
  let L:=ἣ m A (B.D g) (λ c I d M ↦
    j c I d (ο M)) a J b (ε.2 ⟨o,w⟩) z
    (by rw [Ĉ i];omega)
  let N : g∉A∪B.D g:=by
    rw [υ,not_or]
    exact ⟨λ h↦G.irrefl (j g h g i),ò g B⟩
  refine ((L.c (j a J g i).s N).mono ?_).len rfl
  intro c I
  simp at I
  rcases I with rfl|I|⟨-,I⟩
  · exact Ŏ _ i
  · exact Ĺ _ I
  · exact Ŏ _ I
end PathsIn
section CorePaths
variable {G : Γ V} [Δ V] {x y : V}
lemma Æ.subset_verts {H : Æ G x y} 
 (h : ∀ c∈A,c=x∨c∈H.S∨c∈H.T) : A⊆H.Á :=
  λ c g↦Æ.Ì.2 (h c g)
lemma ᾨ (H : Æ G x y) (i : H.Ç=.t1) {t : V} (g : t∈H.T) :
    ∀ j∈Finset.Icc 1 (H.Ó+1),Û G H.Á x t j:=by
  intro j o
  rw [Ĵ,H.ell_t1 i] at o
  let ⟨w,E,m,hK⟩:=H.shape1 i
  refine (Ο j _ (hK.insert m) x (θ _ _) t
    (η g) (λ h↦H.Ë (h ▸ g)) o.1 ?_).mono ?_
  · rw [τ H.Ë]
    omega
  · intro c z
    rwa [Æ.Á,w,἗]
lemma ὼ (H : Æ G x y) (h : H.Ç=.t2) {t : V} (g : t∈H.T) :
    ∀ j∈Finset.Icc 2 (H.Ó+2),Û G H.Á x t j:=by
  intro j 𝕦
  rw [Ĵ,H.ell_t2 h] at 𝕦
  obtain ⟨𝕨,𝕧,m,-,Z,I⟩:=H.shape2 h
  let ⟨w,i,J,o,U⟩:=ĭ.1 (by omega : 1 < #H.S)
  let Q : J∉H.T:=δ.1 H.â o
  let z : w∉Â J H.T:=by
    rw [κ,not_or]
    exact ⟨U,δ.1 H.â i⟩
  let L : x∉Â w (Â J H.T):=by
    simp
    exact ⟨(m w i).ne,(m J o).ne,H.Ë⟩
  let E : Â x (Â w (Â J H.T))⊆H.Á:=Æ.subset_verts λ c R↦by
    simp only [κ] at R
    rcases R with rfl|rfl|rfl|R
    exacts [α rfl,β (α i),β (α o),β (β R)]
  rcases Nat.lt_or_ge j 3 with Y|Y
  · exact ((((Û.nil (η g)).cons (I w i t g) z).cons
      (m w i) L).mono E).len (by omega)
  · let ⟨𝕤,N,M⟩:=ě (by omega : 1 < #H.T) t
    let 𝕥:=Ο (j - 2) _ (Z.insert (I J o)) 𝕤 (η N)
      t (η g) M (by omega)
      (by rw [τ Q];omega)
    exact (((𝕥.cons (I w i 𝕤 N) z).cons (m w i) L).mono E).len (by omega)
lemma Ἡ (H : Æ G x y) (i : H.Ç=.t2) {s : V} (g : s∈H.S) :
    ∀ j∈Â 1 (Finset.Icc 3 (H.Ó+2)),Û G H.Á x s j:=by
  intro j R
  obtain ⟨𝕥,𝕤,o,-,U,N⟩:=H.shape2 i
  rw [κ,Ĵ,H.ell_t2 i] at R
  rcases R with rfl|R
  · refine (Û.edge (o s g)).mono (Æ.subset_verts λ c z↦?_)
    rw [κ,σ] at z
    rcases z with rfl|rfl
    exacts [α rfl,β (α g)]
  let ⟨E,m,L⟩:=ě (by omega : 1 < #H.S) s
  let ⟨Y,w⟩:=ξ.1 (by omega : 0 < #H.T)
  let J : s∉H.T:=δ.1 H.â g
  let M : E∉Â s H.T:=by
    rw [κ,not_or]
    exact ⟨L,δ.1 H.â m⟩
  let Q : x∉Â E (Â s H.T):=by
    simp
    exact ⟨(o E m).ne,(o s g).ne,H.Ë⟩
  let I : Â x (Â E (Â s H.T))⊆H.Á:=Æ.subset_verts λ c z↦by
    simp only [κ] at z
    rcases z with rfl|rfl|rfl|z
    exacts [α rfl,β (α m),β (α g),β (β z)]
  let Z:=Ο (j - 2) _ (U.insert (N s g)) Y (η w) s
    (θ _ _) (λ h↦J (h ▸ w)) (by omega)
    (by rw [τ J];omega)
  exact (((Z.cons (N E m Y w) M).cons (o E m) Q).mono I).len (by omega)
lemma 𝔂 (H : Æ G x y) (h : H.Ç=.t3) {A : Φ V}
    (m : A⊆H.T) (g : H.Ó+1≤ #A) {t : V} (j : t∈A) (i : ä (H.Ó+1)) :
    Û G (Â x (H.S∪A)) x t (1+2*i.1):=by
  obtain ⟨-,-,w,-,-,E⟩:=H.shape3 h
  let I:=i.isLt
  let o : ∀ a∈A,∀ b∈Â x H.S,G.a b a:=by grind
  let J : #(Â x H.S)=H.Ó+1:=by
    rw [τ H.Ò,H.ell_t3 h]
  refine ((ἣ i.1 A _ o t j x (θ _ _) (by omega)
    (by omega)).mono ?_).len (by ring)
  intro c z
  simp at z ⊢
  tauto
lemma ώ (H : Æ G x y) (g : H.Ç=.t3) {t : V} (h : t∈H.T) :
    ∀ i : ä (H.Ó+1),Û G H.Á x t (1+2*i.1):=λ i ↦
  𝔂 H g subset_rfl (by have:=(H.shape3 g).1;rw [H.ell_t3 g];omega) h i
lemma Ά (H : Æ G x y) (o : H.Ç=.t3) {s j : V} (m : s∈H.S)
    (g : j∈H.T) : ∀ i : ä H.Ó,Û G (H.Á.erase j) x s (2+2*i.1):=by
  intro i
  obtain ⟨I,-,L,-,-,N⟩:=H.shape3 o
  let M:=H.ell_t3 o
  let Q:=i.isLt
  let J : ∀ a∈H.T.erase j,∀ b∈Â x H.S,G.a b a:=by grind
  let R : #(Â x H.S)=H.Ó+1:=by
    rw [τ H.Ò,M]
  let U:=Ĉ g
  refine ((𝓝 i.1 J (θ x H.S)
    (η m) (λ h↦H.Ò (h ▸ m)) (by omega)
    (by omega)).mono ?_).len (by ring)
  intro c I
  rw [ε]
  simp only [υ,κ,ε] at I
  rcases I with ⟨z,E⟩|rfl|w
  · exact ⟨z,H.Ä E⟩
  · exact ⟨λ h↦H.Ë (h ▸ g),H.Å⟩
  · exact ⟨λ h↦δ.1 H.â w (h ▸ g),H.É w⟩
lemma 𝒨 (H : Æ G x y) {t : V} (g : t∈H.T) :
    ∃ a d,1≤ a∧(d=1∨d=2) ∧
      ∀ i : ä (H.Ó+1),Û G H.Á x t (a+i.1*d):=by
  cases hk : H.Ç
  · refine ⟨1,1,le_rfl,α rfl,λ i↦?_⟩
    exact ᾨ H hk g _ (Ĵ.2 ⟨by omega,by omega⟩)
  · refine ⟨2,1,by omega,α rfl,λ i↦?_⟩
    let i.isLt:=i.isLt
    exact ὼ H hk g _ (Ĵ.2 ⟨by omega,by omega⟩)
  · exact ⟨1,2,le_rfl,β rfl,λ i↦(ώ H hk g i).len (by omega)⟩
lemma 𝒧 (H : Æ G x y) {s : V} (g : s∈H.S) :
    ∃ a d,2≤ a∧(d=1∨d=2) ∧
      ∀ i : ä H.Ó,Û G H.Á x s (a+i.1*d):=by
  cases hk : H.Ç
  · rw [(H.shape1 hk).1] at g
    exact Ĝ g (Ś s)
  · refine ⟨3,1,by omega,α rfl,λ i↦?_⟩
    let m:=i.isLt
    exact Ἡ H hk g _
      (η (Ĵ.2 ⟨by omega,by omega⟩))
  · let ⟨j,h⟩:=ξ.1 (by have:=H.ç;omega : 0 < #H.T)
    exact ⟨2,2,le_rfl,β rfl,λ i ↦
      ((Ά H hk g h i).mono (ú _ _)).len (by omega)⟩
end CorePaths
section Fact3
variable {G : Γ V} {x y : V}
lemma ῒ {A : Φ V} {r : V} {n a d : ℕ} (h : d=1∨d=2)
    (o : ∀ i : ä n,Û G A x r (a+i.1*d)) {Q : G.W r y} (m : Q.P)
    (g : ∀ c∈Q.S,c∈A→ c=r) (j : 2≤ a+Q.L) : Ô G x y n:=by
  refine ⟨a+Q.L,d,j,h,λ i↦?_⟩
  let ⟨p,I,J,E⟩:=o i
  obtain ⟨N,M,-⟩:=ŝ I m λ c z w↦g c w (E c z)
  exact ⟨p.p Q,N,by rw [M,J];ring⟩
variable [Δ V]
lemma ὲ (H : Æ G x y) {q : ℕ} (i : ¬ Ô G x y q) {r : V}
    (h : r∈H.T) {Q : G.W r y} (m : Q.P) (g : ∀ c∈Q.S,c∈H.Á→ c=r)
    (j : 1≤ Q.L) : H.Ó+2≤ q:=by
  by_contra o
  let ⟨a,d,E,w,z⟩:=𝒨 H h
  exact i (ϊ (by omega) (ῒ w z m g (by omega)))
lemma Ό (H : Æ G x y) {q : ℕ} (i : ¬ Ô G x y q) {r : V}
    (h : r∈H.S) {Q : G.W r y} (m : Q.P) (g : ∀ c∈Q.S,c∈H.Á→ c=r)
    (j : 1≤ Q.L) : H.Ó+1≤ q:=by
  by_contra o
  let ⟨a,d,E,w,z⟩:=𝒧 H h
  exact i (ϊ (by omega) (ῒ w z m g (by omega)))
variable [Τ V]
lemma 𝒩 {A : Φ V} (j : È G Aᶜ y c) (i : t∈A)
 (g : G.a c t) :
    ∃ Q : G.W t y,Q.P∧(∀ v∈Q.S,v∈A→ v=t)∧1≤ Q.L:=by
  let ⟨w,E⟩:=j
  obtain ⟨p,J,z,-⟩:=ᾡ w
  let o : ∀ v∈p.R.S,v∉A:=λ v m ↦
    χ.1 (E v (z (by simpa using m)))
  refine ⟨Ĥ g.s p.R,
    (Ż _ _).2 ⟨J.R,λ h↦o t h i⟩,λ v m I↦?_,
    by simp⟩
  rw [ŉ,Ι] at m
  rcases m with rfl|m
  · rfl
  · grind
lemma ὤ (o : Þ G 2) {A : Φ V} (j : x∈A) (i : y∉A)
 (m : u∈A) (g : u≠x) :
    ∃ r∈A,r≠x∧∃ Q : G.W r y,Q.P∧(∀ v∈Q.S,v∈A→ v=r) ∧
      1≤ Q.L:=by
  obtain ⟨-,𝕦⟩:=Ð.1 o
  let z : y≠x:=λ h↦i (h ▸ j)
  let ⟨w,Z⟩:=𝕦 x y (by simp [z]) u (by simp [g])
  obtain ⟨p,𝕥,U,-⟩:=ᾡ w
  let ⟨r,Y,q,J,N,M⟩:=Ϸ (G:=G) (·∈A) p m
  let I : r≠x:=λ h ↦
    ò x _ (h ▸ Z r (U (J r q.end_mem_support)))
  refine ⟨r,Y,I,q.R,(M 𝕥).R,
    λ v 𝕤 E↦N v (by simpa using 𝕤) E,?_⟩
  have:=ϟ q (λ h↦i (h ▸ Y))
  rw [ᾕ]
  omega
lemma Ὸ (i : Þ G 2) (H : Æ G x y) 
 (g : ¬ Ô G x y q) : H.Ó+1≤ q:=by
  let ⟨t,w⟩:=ξ.1 (by have:=H.ç;omega : 0 < #H.T)
  let ⟨r,E,o,Q,z,m,j⟩:=ὤ i H.Å H.Õ
    (H.Ä w) (λ h↦H.Ë (h ▸ w))
  rcases Æ.Ì.1 E with h|h|h
  · exact Ĝ h o
  · exact Ό H g h z m j
  · have:=ὲ H g h z m j
    omega
lemma ᾂ (H : Æ G x y) {q : ℕ} (i : ¬ Ô G x y q) {c t : V}
    (j : È G H.Áᶜ y c) (h : t∈H.T) (g : G.a c t) : H.Ó+2≤ q:=by
  let ⟨Q,w,o,m⟩:=𝒩 j (H.Ä h) g
  exact ὲ H i h w o m
lemma ᾱ (j : Þ G 2) (H : Æ G x y) (i : H.Ç=.t1) {q : ℕ}
    (g : ¬ Ô G x y q) : H.Ó+2≤ q:=by
  let ⟨t,z⟩:=ξ.1 (by have:=H.ç;omega : 0 < #H.T)
  let ⟨r,E,m,Q,I,w,o⟩:=ὤ j H.Å H.Õ
    (H.Ä z) (λ h↦H.Ë (h ▸ z))
  rcases Æ.Ì.1 E with h|h|h
  · exact Ĝ h m
  · rw [(H.shape1 i).1] at h
    exact Ĝ h (Ś r)
  · exact ὲ H g h I w o
end Fact3
section Selection
def Ἕ [Τ V] (G : Γ V) [Θ G.a] (z : Ξ V) (a b : V):=
  G.d a≤ G.d b ∧
    (G.d a=G.d b→ ∀ w,z=Ö w→ G.dist a w≤ G.dist b w)
variable {G : Γ V} {x y : V}
def Ņ (H : Æ G x y):=
  (∀ H' : Æ G x y,H.Ç.rank≤ H'.Ç.rank) ∧
    ∀ H' : Æ G x y,H'.Ç=H.Ç →
      H'.Ó≤ H.Ó∧(H'.Ó=H.Ó→ H'.T.card≤ #H.T)
def Ĭ [Τ V] (G : Γ V) [Θ G.a] (x y : V) (z : Ξ V)
    (H : Æ G x y):=
  Ņ H∧(∀ H' : Æ G y x,H.Ç.rank≤ H'.Ç.rank) ∧
    ∀ H' : Æ G y x,H'.Ç.rank=H.Ç.rank→ Ἕ G z x y
lemma Ņ.ell_ge {H : Æ G x y} (i : Ņ H) (g : Æ G x y)
    (h : g.Ç=H.Ç) : g.Ó≤ H.Ó :=
  (i.2 g h).1
lemma Ņ.rank_ge {H : Æ G x y} (i : Ņ H) {k : ľ}
    (h : H.Ç=k) (g : Æ G x y) : k.rank≤ g.Ç.rank :=
  h ▸ i.1 g
lemma Ὲ {P : ℕ→ Prop} (B : ℕ) (h : ∃ n,P n) (g : ∀ n,P n→ n≤ B) :
    ∃ n,P n∧∀ m,P m→ m≤ n:=by
  let ⟨n,i⟩:=h
  exact ⟨Nat.findGreatest P B,Nat.findGreatest_spec (g n i) i,
    λ m j↦Nat.le_findGreatest (g m j) j⟩
lemma 𝓧 [Τ V] (k : ľ) (h : ∃ H : Æ G x y,H.Ç=k) :
    ∃ H : Æ G x y,H.Ç=k∧∀ H' : Æ G x y,H'.Ç=k →
      H'.Ó≤ H.Ó∧(H'.Ó=H.Ó→ H'.T.card≤ #H.T):=by
  let ⟨m,⟨J,w,o⟩,hmax⟩ :=
    Ὲ (P:=λ m↦∃ H : Æ G x y,H.Ç=k∧H.Ó=m)
      (Ὣ V) (h.e λ H I↦⟨H.Ó,H,I,rfl⟩)
      (λ m ⟨H,_,i⟩↦i ▸ H.ell_le_card)
  let ⟨n,⟨H,z,i,j⟩,hnmax⟩ :=
    Ὲ (P:=λ n↦∃ H : Æ G x y,H.Ç=k∧H.Ó=m∧#H.T=n)
      (Ὣ V) ⟨_,J,w,o,rfl⟩ (λ n ⟨H,_,_,j⟩↦j ▸ ϐ _)
  refine ⟨H,z,λ H' g↦⟨?_,λ E↦?_⟩⟩
  · rw [i]
    exact hmax _ ⟨H',g,rfl⟩
  · rw [j]
    exact hnmax _ ⟨H',g,E.t i,rfl⟩
variable [Τ V] [Θ G.a]
lemma 𝓋 (z : Ξ V) (a b : V) : Ἕ G z a b∨Ἕ G z b a:=by
  rcases lt_trichotomy (G.d a) (G.d b) with h|h|h
  · exact α ⟨h.le,λ e↦Ĝ e h.ne⟩
  · cases z with
    | none=>exact α ⟨h.le,λ _ w hw=>by cases hw⟩
    | some w =>
      rcases le_total (G.dist a w) (G.dist b w) with i|i
      exacts [α ⟨h.le,λ _ j g↦by cases g;exact i⟩,β ⟨h.ge,λ _ j g↦by cases g;exact i⟩]
  · exact β ⟨h.le,λ e↦Ĝ e h.ne⟩
lemma έ [Δ V] (j : Þ G 2) (i : x≠y) (g : ¬ G.a x y) :
    Ψ (Æ G x y):=by
  by_cases h : ∃ t∈G.N x,∃ z∈G.N x,G.a t z
  · let ⟨t,w,z,o,m⟩:=h
    rw [γ] at w o
    exact ⟨Æ.mk1 i {t,z} (ϩ m.ne).ge (ŗ w o)
      (ί m) (Α (λ h↦g (h ▸ w)) (λ h↦g (h ▸ o)))⟩
  · simp only [not_exists,not_and] at h
    let E:=ϸ j x
    rw [← Λ] at E
    exact ⟨Æ.mk3 i ∅ (G.N x) (by rw [ϫ];omega) E
      (λ t w↦(γ _ _ _).1 w) (λ a L↦Ĝ L (Ś a))
      h (λ s J↦Ĝ J (Ś s)) (Ś x)
      (Ś y) (λ I↦g ((γ _ _ _).1 I))⟩
lemma ἧ (z : Ξ V) (h : ℕ) (o : ∀ H : Æ G x y,h≤ H.Ç.rank)
    (m : ∀ H : Æ G y x,h≤ H.Ç.rank) (j : Æ G x y) (i : j.Ç.rank=h)
    (g : ∀ H' : Æ G y x,H'.Ç.rank=h→ Ἕ G z x y) :
    ∃ H : Æ G x y,Ĭ G x y z H:=by
  let ⟨H,L,w⟩:=𝓧 j.Ç ⟨j,rfl⟩
  let E : H.Ç.rank=h:=by rw [L,i]
  refine ⟨H,⟨λ H'↦E ▸ o H',λ H' I↦w H' (I.t L)⟩,λ H'↦E ▸ m H',
    λ H' J↦g H' (J.t E)⟩
lemma 𝓨 [Δ V] (j : Þ G 2) (i : x≠y) (g : ¬ G.a x y)
    (z : Ξ V) :
    (∃ H : Æ G x y,Ĭ G x y z H) ∨
      ∃ H : Æ G y x,Ĭ G y x z H:=by
  let ⟨U⟩:=έ j i g
  let w : ∃ r,(∃ H : Æ G x y,H.Ç.rank=r)∨∃ H : Æ G y x,H.Ç.rank=r :=
    ⟨_,α ⟨U,rfl⟩⟩
  let o : ∀ H : Æ G x y,Nat.find w≤ H.Ç.rank:=λ H ↦
    Nat.find_min' w (α ⟨H,rfl⟩)
  let m : ∀ H : Æ G y x,Nat.find w≤ H.Ç.rank:=λ H ↦
    Nat.find_min' w (β ⟨H,rfl⟩)
  by_cases L : ∃ H : Æ G y x,H.Ç.rank=Nat.find w
  · let ⟨R,J⟩:=L
    by_cases Q : ∃ H : Æ G x y,H.Ç.rank=Nat.find w
    · let ⟨M,E⟩:=Q
      rcases 𝓋 (G:=G) z x y with h|h
      exacts [α (ἧ z _ o m M E λ _ _↦h),β (ἧ z _ m o R J λ _ _↦h)]
    · exact β (ἧ z _ m o R J λ N I↦Ĝ ⟨N,I⟩ Q)
  · let ⟨M,E⟩:=(Nat.find_spec w).r L
    exact α (ἧ z _ o m M E λ N I↦Ĝ ⟨N,I⟩ L)
end Selection
section Claim33
variable {G : Γ V} {x y : V}
lemma Ἤ [Θ G.a] {T : Φ V} 
 (h : 0 < #(T.filter (G.a v))) : ∃ t∈T,G.a v t:=by
  let ⟨t,g⟩:=ξ.1 h
  exact ⟨t,(φ.1 g).1,(φ.1 g).2⟩
variable [Δ V]
lemma Ρ (h : ∀ H' : Æ G x y,2≤ H'.Ç.rank) (i : x≠y) {v t : V}
    (j : G.a x v) (m : G.a x t) (g : G.a v t) (o : v≠y) (w : t≠y) : False :=
  Ĝ (h (Æ.mk1 i {v,t} (ϩ g.ne).ge (ŗ j m)
    (ί g) (Α o.s w.s))) (by simp [ľ.rank])
lemma 𝓄 (m : ∀ H' : Æ G x y,3≤ H'.Ç.rank) (z : x≠y)
    {v s h g : V} (Z : h≠g) (j : ¬ G.a h g) (w : G.a x h) (o : G.a x g)
    (L : G.a v h) (J : G.a v g) (Q : G.a s h) (N : G.a s g) (i : G.a v s)
    (E : x≠v) (I : x≠s) (M : v≠y) (R : s≠y) (Y : h≠y) (U : g≠y) :
    False :=
  Ĝ (m (Æ.mk2 z {h,g} {v,s} (ϩ Z)
    (ϩ i.ne).ge (ŗ w o) (𝒠 j) (ί i)
    (ŗ (ŗ L.s Q.s) (ŗ J.s N.s))
    (Α E I) (Α Y.s U.s) (Α M.s R.s)))
    (by simp [ľ.rank])
variable [Θ G.a]
lemma ή (g : ∀ H' : Æ G x y,3≤ H'.Ç.rank) {H : Æ G x y}
    (j : H.Ç=.t3) {v : V} (i : v∉H.Á) (h : v≠y)
    (m : 2≤ #(H.T.filter (G.a v))) : ∀ s∈H.S,¬ G.a v s:=by
  intro s I J
  obtain ⟨-,-,z,-,L,E⟩:=H.shape3 j
  let ⟨Q,w,N,o,M⟩:=ĭ.1 (by omega :
    1 < #(H.T.filter (G.a v)))
  rw [φ] at w o
  exact 𝓄 g H.Ü M (L _ w.1 _ o.1) (z _ w.1) (z _ o.1)
    w.2 o.2 (E s I _ w.1) (E s I _ o.1) J (ë H.Å i)
    (ë I H.Ò).s h (ë I H.Ø)
    (ë w.1 H.Î) (ë o.1 H.Î)
variable [Τ V]
lemma ὰ (H : Æ G x y) (v : V) :
    #(G.N v∩H.Á) ≤
      (if G.a v x then 1 else 0)+#(H.S.filter (G.a v))+#(H.T.filter (G.a v)):=by
  let e : G.N v∩H.Á=(Â x (H.S∪H.T)).filter (G.a v):=by
    ext c
    simp [Æ.Á,and_comm]
  rw [e,Finset.filter_insert,Finset.filter_union]
  have:=Ἐ (H.S.filter (G.a v)) (H.T.filter (G.a v))
  split_ifs
  · grind
  · omega
lemma ᾫ {H : Æ G x y} (g : H.Ç=.t3) 
 (j : G.a v x→ ∀ t∈H.T,¬ G.a v t)
 (i : 2≤ #(H.T.filter (G.a v))→ ∀ s∈H.S,¬ G.a v s)
 (m : #(H.T.filter (G.a v))≤ #H.S+1)
 (h : G.a v x→ ¬ ∀ s∈H.S,G.a v s) :
    #(G.N v∩H.Á)≤ H.Ó+1 ∧
      (#(G.N v∩H.Á)=H.Ó+1→ ¬ G.a v x ∧
        (#(H.S.filter (G.a v))=0∧#(H.T.filter (G.a v))=H.Ó+1 ∨
          #(H.T.filter (G.a v))=1∧#(H.S.filter (G.a v))=H.Ó)):=by
  let M:=H.ell_t3 g
  let I:=ὰ H v
  let z:=ϒ H.S (G.a v)
  by_cases o : G.a v x
  · rw [if_pos o,Finset.card_filter_eq_zero_iff.2 (j o)] at I
    let J : #(H.S.filter (G.a v)) < #H.S :=
      lt_of_le_of_ne z λ w↦h o (Finset.card_filter_eq_iff.1 w)
    exact ⟨by omega,λ w↦Ĝ w (by omega)⟩
  · rw [if_neg o] at I
    by_cases E : 2≤ #(H.T.filter (G.a v))
    · let L:=Finset.card_filter_eq_zero_iff.2 (i E)
      exact ⟨by omega,λ w↦⟨o,α ⟨L,by omega⟩⟩⟩
    · exact ⟨by omega,λ w↦⟨o,β ⟨by omega,by omega⟩⟩⟩
lemma 𝒻 {H : Æ G x y} (m : Ņ H) (i : H.Ç=.t1) {v : V}
    (j : v∉H.Á) (g : v≠y) :
    #(G.N v∩H.Á)≤ H.Ó+1 ∧
      (#(G.N v∩H.Á)=H.Ó+1→ ∃ t∈H.T,G.a v t):=by
  let ⟨M,U,E,hK⟩:=H.shape1 i
  let Q:=H.ell_t1 i
  let I:=ὰ H v
  rw [M,Finset.filter_empty,ϫ] at I
  let w : v∉H.T:=λ h↦j (H.Ä h)
  let L:=ϒ H.T (G.a v)
  refine ⟨?_,λ R↦Ἤ ?_⟩
  · by_contra J
    let o : G.a v x:=by grind
    rw [if_pos o] at I
    let z : ∀ t∈H.T,G.a v t:=Finset.card_filter_eq_iff.1 (by omega)
    have:=m.ell_ge (Æ.mk1 H.Ü (Â v H.T)
      (by rw [τ w];omega) (ń o.s E)
      (hK.insert z) (ù g.s H.Î)) (by simp [i])
    rw [Æ.mk1_ell,τ w] at this
    omega
  · split_ifs at I <;> omega
lemma 𝒼 {H : Æ G x y} (m : Ņ H) (i : H.Ç=.t2) {v : V}
    (j : v∉H.Á) (g : v≠y) :
    #(G.N v∩H.Á)≤ H.Ó+1 ∧
      (#(G.N v∩H.Á)=H.Ó+1→ ∃ t∈H.T,G.a v t):=by
  let ⟨Q,𝕩,E,U,R,M⟩:=H.shape2 i
  let 𝕧:=H.ell_t2 i
  let 𝕤:=ὰ H v
  let I : v∉H.T:=λ h↦j (H.Ä h)
  let 𝕦:=ϒ H.S (G.a v)
  let 𝕥:=ϒ H.T (G.a v)
  let Y : G.a v x→ #(H.S.F (G.a v))=0:=λ o ↦
    Finset.card_filter_eq_zero_iff.2 λ s J L↦Ρ (m.rank_ge i) H.Ü
      o.s (E s J) L g (ë J H.Ø)
  refine ⟨?_,λ 𝕨↦Ἤ ?_⟩
  · by_contra Z
    by_cases o : G.a v x
    · grind
    rw [if_neg o] at 𝕤
    let z : ∀ s∈H.S,G.a v s:=Finset.card_filter_eq_iff.1 (by omega)
    let w : ∀ t∈H.T,G.a v t:=Finset.card_filter_eq_iff.1 (by omega)
    have:=m.ell_ge (Æ.mk2 H.Ü H.S (Â v H.T) Q
      (by rw [τ I];omega) E U (R.insert w)
      (λ s J↦ń (z s J).s (M s J))
      (ù (ë H.Å j) H.Ë) H.Ø
      (ù g.s H.Î)) (by simp [i])
    rw [Æ.mk2_ell,τ I] at this
    omega
  · by_contra 𝕪
    by_cases o : G.a v x
    · grind
    · grind
lemma 𝒽 {H : Æ G x y} (m : Ņ H) (i : H.Ç=.t3) {v : V}
    (j : v∉H.Á) (g : v≠y) :
    #(G.N v∩H.Á)≤ H.Ó+1 ∧
      (#(G.N v∩H.Á)=H.Ó+1→ ¬ G.a v x ∧
        (#(H.S.filter (G.a v))=0∧#(H.T.filter (G.a v))=H.Ó+1 ∨
          #(H.T.filter (G.a v))=1∧#(H.S.filter (G.a v))=H.Ó)):=by
  let ⟨𝕧,𝕨,E,R,Q,M⟩:=H.shape3 i
  let z : ∀ Z : Æ G x y,3≤ Z.Ç.rank:=m.rank_ge i
  let J : v∉H.S:=λ h↦j (H.É h)
  let I : v∉H.T:=λ h↦j (H.Ä h)
  let 𝕥 : G.a v x→ ∀ t∈H.T,¬ G.a v t:=λ o t w Y ↦
    Ρ (λ Z↦le_trans (by omega) (z Z)) H.Ü o.s (E t w) Y
      g (ë w H.Î)
  let 𝕤:=ή z i j g
  refine ᾫ i 𝕥 𝕤 ?_ ?_
  · by_contra 𝕦
    have:=m.ell_ge (Æ.mk3 H.Ü (Â v H.S) (H.T.filter (G.a v))
      (by rw [τ J];omega) (by omega)
      (λ t w↦E t (φ.1 w).1) (R.insert (𝕤 (by omega)))
      (Q.mono (œ _ _))
      (ń (λ t w↦(φ.1 w).2)
        λ s U t w↦M s U t (φ.1 w).1)
      (ù (ë H.Å j) H.Ò) (ù g.s H.Ø)
      (λ h↦H.Î (φ.1 h).1)) (by simp [i])
    rw [Æ.mk3_ell,τ J,H.ell_t3 i] at this
    omega
  · intro o L
    have:=m.2 (Æ.mk3 H.Ü H.S (Â v H.T)
      (by rw [τ I];omega)
      (by rw [τ I];omega) (ń o.s E)
      R (Q.insert (𝕥 o)) (λ s U↦ń (L s U).s (M s U))
      H.Ò H.Ø (ù g.s H.Î)) (by simp [i])
    rw [Æ.mk3_ell,Æ.mk3_T,τ I,H.ell_t3 i] at this
    have:=this.2 rfl
    omega
lemma ύ {H : Æ G x y} (j : Ņ H) (i : v∉H.Á)
 (g : v≠y) :
    #(G.N v∩H.Á)≤ H.Ó+1 ∧
      (#(G.N v∩H.Á)=H.Ó+1→ ∃ t∈H.T,G.a v t):=by
  cases hk : H.Ç
  · exact 𝒻 j hk i g
  · exact 𝒼 j hk i g
  · let ⟨w,o⟩:=𝒽 j hk i g
    refine ⟨w,λ m↦Ἤ ?_⟩
    rcases (o m).2 with ⟨-,h⟩|⟨h,-⟩ <;> omega
end Claim33
section Flat
variable {G : Γ V} {x y : V} [Δ V]
def Ď (H Hf : Æ G x y) (t₀ : V):=
  H.Ç=.t3∧t₀∈H.T∧Hf.Ç=.t3∧Hf.T=H.T.erase t₀ ∧
    ((#H.T=#H.S+1∧∃ s₀∈H.S,Hf.S=H.S.erase s₀) ∨
      (#H.S+2≤ #H.T∧Hf.S=H.S))
lemma Ώ (H : Æ G x y) (h : H.Ç=.t3) (g : t₀∈H.T)
 (i : 3≤ #H.T) : ∃ Hf : Æ G x y,Ď H Hf t₀:=by
  let E:=(H.shape3 h).1
  let o:=Ĉ g
  by_cases z : #H.T=#H.S+1
  · let ⟨m,j⟩:=ξ.1 (by omega : 0 < #H.S)
    let w:=Ĉ j
    exact ⟨H.sub3 h (H.S.erase m) (H.T.erase t₀) (ú _ _)
      (ú _ _) (by omega) (by omega),h,g,rfl,rfl,
      α ⟨z,m,j,rfl⟩⟩
  · exact ⟨H.sub3 h H.S (H.T.erase t₀) subset_rfl (ú _ _) (by omega)
      (by omega),h,g,rfl,rfl,β ⟨by omega,rfl⟩⟩
lemma Ď.S_subset {H g : Æ G x y} (h : Ď H g t₀) :
    g.S⊆H.S:=by
  rcases h.2.2.2.2 with ⟨-,j,-,i⟩|⟨-,i⟩
  · grind
  · exact i.subset
lemma Ď.T_subset {H g : Æ G x y} (h : Ď H g t₀) :
    g.T⊆H.T:=by
  rw [h.2.2.2.1]
  exact ú _ _
lemma Ď.verts_subset {H h : Æ G x y} (g : Ď H h t₀) :
    h.Á⊆H.Á :=
  Finset.insert_subset_insert x (Finset.union_subset_union g.S_subset g.T_subset)
lemma Ď.Į {H j : Æ G x y} {i : V} (g : Ď H j i) :
    i∉j.Á:=by
  rw [Æ.Ì,g.2.2.2.1]
  rintro (h|h|h)
  · exact H.Ë (h ▸ g.2.1)
  · exact δ.1 H.â (g.S_subset h) g.2.1
  · exact ò i _ h
lemma Ď.Ó {H g : Æ G x y} {h : V} (i : Ď H g h) :
    #g.T+1=#H.T∧((#H.T=H.Ó+1∧g.Ó+1=H.Ó) ∨
      (H.Ó+2≤ #H.T∧g.Ó=H.Ó)):=by
  let ⟨I,j,m,o,w⟩:=i
  let M:=ξ.2 ⟨h,j⟩
  rw [H.ell_t3 I,g.ell_t3 m,o,Ĉ j]
  refine ⟨by omega,?_⟩
  rcases w with ⟨z,L,E,J⟩|⟨z,J⟩
  · grind
  · grind
variable [Τ V] [Θ G.a]
def ό (z : Ξ V) (H : Æ G x y) (t₀ : V):=
  H.Ç=.t3∧3≤ #H.T∧(∀ c,È G H.Áᶜ y c→ c=y) ∧
    G.N x=H.T∧G.N y=H.T∧t₀∈H.T ∧
    ∃ d d₀,È G H.Áᶜ d d₀∧G.a d₀ t₀∧d≠y∧z≠Ö d
lemma 𝓷 
 (g : ό z H t₀) : ∃ Hf : Æ G x y,Ď H Hf t₀ :=
  Ώ H g.1 g.2.2.2.2.2.1 g.2.1
lemma 𝓀 {H g : Æ G x y} {w : V} (E : Ņ H)
    (o : G.N x=H.T) (z : Ď H g w) {v : V} (j : v∉g.Á)
    (i : v≠y) (m : v≠w) :
    #(G.N v∩g.Á)≤ g.Ó+1 ∧
      (#(G.N v∩g.Á)=g.Ó+1→ ∃ t∈g.T,G.a v t):=by
  let I:=z.T_subset
  let ⟨Z,𝕧,U,Y,𝕩⟩:=z
  let ⟨𝕳,𝕶,𝕥,𝕭,𝕬,𝕫⟩:=H.shape3 Z
  let R : ∀ H' : Æ G x y,3≤ H'.Ç.rank:=E.rank_ge Z
  let L : ¬ G.a v x:=by
    intro h
    let 𝕦 : v∈H.T:=by
      rw [← o]
      exact (γ _ _ _).2 h.s
    refine j (g.Ä ?_)
    rw [Y]
    exact ε.2 ⟨m,𝕦⟩
  let 𝕯:=ή R U j i
  let 𝕴:=ϒ g.T (G.a v)
  let 𝕵 : #g.T=#H.T - 1:=by rw [Y,Ĉ 𝕧]
  let 𝕷 : #(g.T.filter (G.a v))≤ #g.S+1:=by
    rcases 𝕩 with ⟨𝕪,𝕸,𝕰,𝕤⟩|⟨𝕪,𝕤⟩
    · grind
    · by_contra 𝕨
      rw [𝕤] at 𝕨
      let M:=λ h↦j (g.É (by rw [𝕤];exact h))
      let 𝕮 : ∀ s∈H.S,¬ G.a v s:=by
        rw [← 𝕤]
        exact 𝕯 (by omega)
      have:=E.ell_ge (Æ.mk3 H.Ü (Â v H.S) (g.T.filter (G.a v))
        (by rw [τ M];omega) (by omega)
        (λ t Q↦𝕥 t (I (φ.1 Q).1)) (𝕭.insert 𝕮)
        (𝕬.mono ((œ _ _).t I))
        (ń (λ t Q↦(φ.1 Q).2) λ s 𝕱 t Q ↦
          𝕫 s 𝕱 t (I (φ.1 Q).1))
        (ù (ë g.Å j) H.Ò)
        (ù i.s H.Ø)
        (λ h↦H.Î (I (φ.1 h).1))) (by simp [Z])
      rw [Æ.mk3_ell,τ M,H.ell_t3 Z] at this
      omega
  let J:=ᾫ U (λ h↦Ĝ h L) 𝕯 𝕷 (λ h↦Ĝ h L)
  refine ⟨J.1,λ 𝕲↦Ἤ ?_⟩
  rcases (J.2 𝕲).2 with ⟨-,h⟩|⟨h,-⟩ <;> omega
lemma 𝓮 {z : Ξ V} {H i : Æ G x y} {g : V}
    (m : ό z H g) (o : Ď H i g) (j : ∀ w,z=Ö w→ ¬ G.a y w) :
    ∃ a b,a≠b∧a≠y∧b≠y∧z≠Ö a∧z≠Ö b ∧
      È G i.Áᶜ y a∧È G i.Áᶜ y b:=by
  obtain ⟨-,-,-,-,Y,L,d,Z,U,N,R,Q⟩:=m
  let E:=Finset.compl_subset_compl.2 o.verts_subset
  let J:=χ.2 o.Į
  let I : G.a y g:=by
    rwa [← γ,Y]
  let M : È G i.Áᶜ y g :=
    È.adj (χ.2 i.Õ) J I
  refine ⟨g,d,ë (H.Ä L) (χ.1 U.left_mem),
    ë L H.Î,R,λ h↦j g h I,Q,M,?_⟩
  exact (M.t (È.adj J (E U.right_mem) N.s)).t (U.mono E).s
end Flat
end DeanK5
end M9
section M10
namespace DeanK5
open SimpleGraph
variable {V : Type}
section Components
variable [Δ V] {G : Γ V} {Y : Φ V} {u v : V}
noncomputable def ĕ (G : Γ V) (Y : Φ V) (u : V) : Φ V:=by
  classical
  exact Y.filter (È G Y u)
omit [Δ V] in
lemma Ù : v∈ĕ G Y u↔È G Y u v:=by
  unfold ĕ
  exact φ.t ⟨And.right,λ h↦⟨h.right_mem,h⟩⟩
omit [Δ V] in
lemma ϝ : ĕ G Y u⊆Y :=
  λ _ h↦(Ù.1 h).right_mem
lemma ὸ {a : V} (g : u∈ĕ G Y v) (i : G.a u a) :
    a∈ĕ G Y v∨a∉Y:=by
  by_cases h : a∈Y
  · exact α (Ù.2 ((Ù.1 g).t
      (È.adj (ϝ g) h i)))
  · exact β h
lemma ἤ : à G (ĕ G Y u):=by
  apply ł u
  intro a j
  let ⟨p,i⟩:=Ù.1 j
  exact ⟨p,Ŋ (D:=(·∉Y)) (λ _ h _ g↦ὸ h g) p (Ù.2 (È.refl (i u p.start_mem_support)))
    (λ b h g↦g (i b h))⟩
end Components
variable [Τ V] [Δ V] {G : Γ V} [Θ G.a] {x y : V} {z : Ξ V} {q : ℕ}
namespace Cr
lemma Ï {A : Φ V} {v : V} : v∈Aᶜ↔v∉A :=
  χ
lemma 𝓬 {H : Æ G x y}
    (g : ¬ G.a x y) (h : ĕ G H.Áᶜ y={y}) :
    G.N y⊆H.S∪H.T:=by
  intro v z
  let i:=(G.m y v).1 z
  let o : v∈H.Á:=by
    by_contra E
    let w:=Ù.2 (È.adj (Ï.2 H.Õ)
      (Ï.2 E) i)
    rw [h,σ] at w
    exact i.ne w.s
  exact υ.2 ((Æ.Ì.1 o).l
    (λ j↦g (j ▸ i.s)))
omit [Δ V] in
lemma 𝓆 (H : Æ G x y) (æ : Ĭ G x y z H)
    (J : Æ G y x) (i : J.Ç=H.Ç) {B : Φ V}
    (g : G.N y⊆B) (h : B⊆G.N x) :
    G.N x=B∧G.N y=B:=by
  let j:=(æ.2.2 J (ω ľ.rank i)).1
  rw [← Λ,← Λ] at j
  exact ⟨(ĺ h (j.t (μ g))).s,
    ĺ g ((μ h).t j)⟩
lemma ŕ (hK : Þ G 2) (g : ¬ G.a x y)
    (H : Æ G x y) (æ : Ĭ G x y z H)
    (i : ĕ G H.Áᶜ y={y}) :
    (H.Ç=.t2→ G.N x=H.S∧G.N y=H.S) ∧
    (H.Ç=.t1∨H.Ç=.t3→ G.N x=H.T∧G.N y=H.T):=by
  let j:=𝓬 g i
  let 𝕸 : 2≤ #(G.N y):=by
    rw [Λ]
    exact ϸ hK y
  let 𝕥:=λ h↦g ((G.m y x).1 h).s
  let Y:=λ v↦(G.m y v).1
  let L : ∀ J : Æ G y x,H.Ç.rank≤ J.Ç.rank:=æ.2.1
  let o : ∀ (J : Æ G y x),J.Ç=H.Ç→ ∀ B,
      G.N y⊆B→ (∀ v∈B,G.a x v) →
      G.N x=B∧G.N y=B :=
    λ J E B 𝕺 𝕹↦𝓆 H æ J E 𝕺 λ v Q ↦
      (G.m x v).2 (𝕹 v Q)
  constructor
  · intro E
    let ⟨V,𝕴,𝕫,𝕤,U,R⟩:=H.shape2 E
    let 𝕦 : G.N y⊆H.S:=by
      intro v Q
      rcases υ.1 (j Q) with 𝕵|𝕧
      · exact 𝕵
      let ⟨w,𝕯,𝕬⟩:=ě (by omega : 1 < #(G.N y)) v
      let 𝕰:=(υ.1 (j 𝕯)).e
        (λ 𝕮↦(R w 𝕮 v 𝕧).s) (λ 𝕭↦U v 𝕧 w 𝕭 𝕬.s)
      exact (Ρ (λ J↦by simpa [E,ľ.rank] using L J)
        H.Ü.s (Y v Q) (Y w 𝕯) 𝕰
        (ë Q 𝕥) (ë 𝕯 𝕥)).e
    let 𝕻:=ĺ 𝕦 (by omega)
    let J:=Æ.mk2 H.Ü.s H.S H.T V 𝕴
      (λ s h↦Y s (𝕻 ▸ h)) 𝕤 U R H.Î H.Ò H.Ë
    exact o J E.s H.S 𝕦 𝕫
  · rintro (E|E)
    · obtain ⟨V,-,M,U⟩:=H.shape1 E
      rw [V,἗] at j
      let J:=Æ.mk1 H.Ü.s (G.N y) 𝕸 Y (U.mono j) 𝕥
      exact o J E.s H.T j M
    · obtain ⟨𝕼,-,M,𝕤,𝕷,R⟩:=H.shape3 E
      let 𝕨 : ∀ J : Æ G y x,2≤ J.Ç.rank:=λ J ↦
        le_trans (by simp [E,ľ.rank]) (L J)
      let I : G.N y⊆H.S∨G.N y⊆H.T:=by
        by_cases V : G.N y⊆H.S
        · exact α V
        · right
          let ⟨t,Z,𝕳⟩:=Finset.not_subset.1 V
          let 𝕲:=(υ.1 (j Z)).l 𝕳
          intro v Q
          refine (υ.1 (j Q)).l λ 𝕱↦?_
          exact Ρ 𝕨 H.Ü.s (Y v Q) (Y t Z) (R v 𝕱 t 𝕲)
            (ë Q 𝕥) (ë Z 𝕥)
      let 𝕩:=I.e 𝕤.mono 𝕷.mono
      let J:=Æ.mk3 H.Ü.s ∅ (G.N y) (by rw [ϫ];omega) 𝕸 Y
        (by simp [í]) 𝕩 (by simp) (by simp) (by simp) 𝕥
      let 𝕪:=(æ.2.2 J (ω ľ.rank E.s)).1
      let 𝕶 : #H.T≤ #(G.N y):=by
        rw [Λ]
        exact (μ (show H.T⊆G.N x from λ t 𝕴 ↦
          (G.m x t).2 (M t 𝕴))).t (by simpa using 𝕪)
      exact o J E.s H.T (I.l λ V↦by
        have:=μ V
        omega) M
end Cr
section Reduction
lemma ϻ (j : ć (Fintype.card V+#G.E))
 (h : ø G x y z q) (i : q≤ 4) (g : ¬ Ô G x y q)
 (æ : Ĭ G x y z H)
 (m : ĕ G (Υ\H.Á) y={y}) :
    (H.Ç=.t2→ G.N x=H.S∧G.N y=H.S) ∧
    (H.Ç=.t1∨H.Ç=.t3→ G.N x=H.T∧G.N y=H.T) :=
  Cr.ŕ (Ŧ j h i g)
    (ϋ j h i g) H æ m
end Reduction
namespace Cr
open Cb
omit [Τ V] [Δ V] [Θ G.a] in
lemma ὘ {A B : Φ V} {s t u : V} {m n : ℕ}
    (i : Û G A s t m) (h : Û G B t u n)
    (g : ∀ v∈A,v∈B→ v=t) : ∃ p : G.W s u,p.P∧p.L=m+n:=by
  let ⟨p,N,z,w⟩:=i
  let ⟨r,M,o,j⟩:=h
  let E:=ŝ N M (λ v J I↦g v (w v J) (j v I))
  exact ⟨p.p r,E.1,by rw [E.2.1,z,o]⟩
omit [Τ V] [Δ V] [Θ G.a] in
lemma 𝒬 {A : Φ V} {p n a b e d : ℕ}
    (h : 1≤ p) (m : 1≤ n) (g : 2≤ a+b)
    (o : e=1∨e=2) (w : d=1∨d=2)
    (z : ∀ j : ä n,∃ t,∃ B,Û G B t y (b+j.1*d) ∧
      (∀ i : ä p,Û G A x t (a+i.1*e))∧∀ v∈A,v∈B→ v=t) :
    Ô G x y (p+n - 1):=by
  let ⟨c,f,M,L,E⟩:=ᾅ h m o w a b
  refine ⟨c,f,g.t M,L,λ k↦?_⟩
  let ⟨i,j,I⟩:=E k
  let ⟨t,B,N,Q,J⟩:=z j
  rw [← I]
  exact ὘ (Q i) N J
omit [Θ G.a] in
lemma ᾧ {H : Æ G x y} {d : V}
    {D : Φ V} (g : D=ĕ G H.Áᶜ d) :
    ∀ v∈D,∀ w,G.a v w→ w∈D∨w∈H.Á:=by
  subst D
  intro v j w i
  exact (ὸ j i).imp_right (λ h↦by simpa using h)
lemma 𝒷 (hK : Þ G 2) {A D : Φ V} {v : V}
    (j : v∉D) (i : v∉A) (o : D.O)
    (g : ∀ c∈D,∀ w,G.a c w→ w∈D∨w∈A) :
    ∃ t∈A,∃ c∈D,G.a c t:=by
  have L:=𝓲 hK o (Finset.singleton_nonempty v)
    (Finset.disjoint_singleton_right.2 j) (by
      intro c z w Q h
      have M:=σ.1 Q
      subst w
      exact (g c z v h).e j i)
  let ⟨t,R⟩:=ξ.1 (by omega : 0 <
    #((D.biUnion λ c↦G.N c)\D))
  let ⟨I,E⟩:=ζ.1 R
  let ⟨c,z,J⟩:=Finset.mem_biUnion.1 I
  have h:=(G.m c t).1 J
  exact ⟨t,(g c z t h).l E,c,z,h⟩
lemma ῔ {A : Φ V} (g : x≠y) (j : x∉A) (i : y∉A) :
    #A+2≤ Fintype.card V:=by
  let h:=ϐ (Â x (Â y A))
  rw [τ (ù g j),τ i] at h
  omega
lemma ῆ (𝕭 : ć (Fintype.card V+#G.E))
    (L : ø G x y z q) (𝕮 : q≤ 4) (hK : Þ G 2)
    {D B : Φ V} {t c : V} {loss : ℕ}
    (𝕯 : à G D) (Y : x∉D) (Q : y∉D)
    (𝕨 : x∉B) (𝕧 : y∉B) (𝕦 : ý D B)
    (𝕩 : t∈B) (𝕬 : c∈D) (𝕫 : G.a c t)
    (𝕥 : ∀ v∈D,∀ w,G.a v w→ w∈D∨w∈B)
    (𝕤 : ∃ v∈D,z≠Ö v) (𝕪 : loss < q)
    (j : ∀ v∈D,#(G.N v∩B.erase t)≤ loss+1) :
    ∃ a d,2≤ a∧(d=1∨d=2)∧∀ i : ä (q - loss),∃ k∈B.erase t,
      Û G (Â k (Â t D)) k t (a+i.1*d):=by
  let A:=Â t D
  let K:=B.D t
  let 𝖉:=Š.1 𝕦 𝕩
  let 𝖀 : t∈A:=θ _ _
  let 𝕵 (k : V) (𝕰 : k∈K) : k∉A:=ù (ν 𝕰) (Š.1 𝕦 (ο 𝕰))
  let hA : à G A:=΢ 𝕯 𝕬 𝕫.s
  let 𝖃 : 2≤ #A:=by rw [show #A=#D+1 from τ 𝖉];exact Nat.succ_le_succ (ξ.2 ⟨c,𝕬⟩)
  let 𝕻 : x∉A:=ù (λ h↦𝕨 (h ▸ 𝕩)) Y
  let 𝖒 : y∉A:=ù (λ h↦𝕧 (h ▸ 𝕩)) Q
  have:=῔ L.2.1.1 𝕻 𝖒
  let Z : Φ (A : ς V):=Υ.F λ v↦∃ k∈K,G.a v.1 k
  let 𝖏 (v : (A : ς V)) : v∈Z↔∃ k∈K,G.a v.1 k:=by simp [Z]
  let J:=Ķ (G.I (A : ς V)) Z;let r : (A : ς V):=⟨t,𝖀⟩
  let 𝖁 : ą J ę (Ö r) := ġ Z 𝖀 𝖃 hA λ w 𝕱 v 𝕽↦by
    let ⟨R,𝕴,𝖕,𝖎,𝖞⟩:=ſ (G:=G) (A.D w) 𝕽
    by_cases 𝕿 : t∈R
    · exact ⟨t,𝕴 𝕿,α rfl,(𝖞 t 𝕿).s⟩
    let ⟨u,𝖅,k,𝖜,𝖛,𝕾⟩:=ϙ hK 𝖕 (λ hx↦𝕻 (ο (𝕴 hx))) (ν 𝕽) (λ h↦𝕻 (h ▸ 𝕱))
    let 𝖖:=(κ.1 (ο (𝕴 𝖅))).l λ h↦𝕿 (h ▸ 𝖅)
    let 𝖌 : k∉A:=λ 𝕰↦𝖜 (𝖎 u 𝖅 k (ε.2 ⟨𝖛,𝕰⟩) 𝕾)
    exact ⟨u,𝕴 𝖅,β ⟨ο (𝕴 𝖅),(𝖏 _).2 ⟨k,ε.2 ⟨λ h↦𝖌 (h ▸ 𝖀),(𝕥 u 𝖖 k 𝕾).l λ 𝕰↦𝖌 (η 𝕰)⟩,𝕾⟩⟩,(𝖞 u 𝖅).s⟩
  let g (v : V) : Ξ (A : ς V):=if h : v∈A then Ö ⟨v,h⟩ else ę
  let 𝖂 : Fintype.card (Ξ (A : ς V))+#J.E < Fintype.card V+#G.E:=by
    have : #J.E≤ #G.E:=Ň 𝕵 λ b h↦(𝖏 b).1 h;simp;omega
  let ⟨𝖐,𝖇⟩:=Ğ (W:=↥(A : ς V)) ū z
  let 𝖈 : ∃ o : Ξ (A : ς V),o≠ę∧o≠Ö r∧𝖐.map some≠Ö o:=
    let ⟨v,𝕽,𝖑⟩:=𝕤;⟨Ö ⟨v,η 𝕽⟩,by simp,λ h↦𝖉 ((show v=t from ω ĸ (ř h)) ▸ 𝕽),λ h↦𝖑 ((𝖇 _).1 (ü.1 h))⟩
  let 𝖍 : ∀ o : Ξ (A : ς V),o≠ę→ o≠Ö r→ 𝖐.map some≠Ö o→ q - loss+1≤ J.d o:=by
    rintro (_|v) ho hr 𝖑
    · exact (ho rfl).e
    · let 𝕷:=(κ.1 v.2).l λ h↦hr (ω Ö (ψ h))
      have:=L.2.2.2 v.1 (ë 𝕷 Y) (ë 𝕷 Q) λ h↦𝖑 (ü.2 ((𝖇 v).2 h))
      let U:=G.N v.1
      have 𝖊:=Finset.card_sdiff_add_card_inter U K;have : #U=G.d v.1:=Λ G v.1;have : #(U∩K)≤ loss+1:=j _ 𝕷
      let 𝕳 (w : V) (𝕱 : w∈U\K) : w∈A:=(𝕥 _ 𝕷 w ((G.m _ _).1 (ζ.1 𝕱).1)).e η λ h↦κ.2 (α (by_contra λ h'↦(ζ.1 𝕱).2 (ε.2 ⟨h',h⟩)))
      let 𝕲 (M : Φ V) (hMU : M⊆U) (hone : ∀ a∈M,∀ b∈M,a∈K→ b∈K→ a=b) : #M≤ J.d (Ö v):=by
        rw [← Λ];apply Ἑ g
        · intro w 𝕱;rw [Ϗ] at 𝕱 ⊢;rw [γ]
          let 𝖓:=(G.m _ _).1 (hMU 𝕱)
          by_cases 𝕼 : w∈K
          · rw [show g w=ę from dif_neg (𝕵 w 𝕼)];exact (𝖏 v).2 ⟨w,𝕼,𝖓⟩
          · rwa [show g w=Ö ⟨w,𝕳 w (ζ.2 ⟨hMU 𝕱,𝕼⟩)⟩ from dif_pos _]
        · intro a 𝕶 b 𝖆 𝕸;rw [Ϗ] at 𝕶 𝖆
          by_cases 𝕺 : a∈K <;> by_cases 𝕹 : b∈K
          · exact hone a 𝕶 b 𝖆 𝕺 𝕹
          · rw [show g a=ę from dif_neg (𝕵 a 𝕺),show g b=Ö ⟨b,𝕳 b (ζ.2 ⟨hMU 𝖆,𝕹⟩)⟩ from dif_pos _] at 𝕸;simp at 𝕸
          · rw [show g a=Ö ⟨a,𝕳 a (ζ.2 ⟨hMU 𝕶,𝕺⟩)⟩ from dif_pos _,show g b=ę from dif_neg (𝕵 b 𝕹)] at 𝕸;simp at 𝕸
          · rw [show g a=Ö ⟨a,𝕳 a (ζ.2 ⟨hMU 𝕶,𝕺⟩)⟩ from dif_pos _,show g b=Ö ⟨b,𝕳 b (ζ.2 ⟨hMU 𝖆,𝕹⟩)⟩ from dif_pos _] at 𝕸;simpa using 𝕸
      by_cases 𝕸 : (U∩K).O
      · let ⟨w,𝕱⟩:=𝕸
        let 𝕰:=𝕲 (Â w (U\K)) (Ń.2 ⟨(Ĳ.1 𝕱).1,ἕ⟩) λ a 𝕶 b 𝖆 𝖄 𝖝↦((κ.1 𝕶).r λ h↦(ζ.1 h).2 𝖄).t ((κ.1 𝖆).r λ h↦(ζ.1 h).2 𝖝).s
        rw [τ (λ h↦(ζ.1 h).2 (Ĳ.1 𝕱).2)] at 𝕰;dsimp [Ö] at 𝕰;omega
      · let 𝕰:=𝕲 (U\K) ἕ λ a 𝕶 _ _ 𝖄 _↦((ζ.1 𝕶).2 𝖄).e
        rw [Ŵ.1 𝕸,ϫ] at 𝖊;dsimp [Ö] at 𝕰;omega
  let ⟨a,d,𝕶,hd,hP⟩:=𝕭 _ J ę (Ö r) (𝖐.map some) (q - loss) (by omega) 𝖂 ⟨by omega,𝖁,𝖈,𝖍⟩
  refine ⟨a,d,𝕶,hd,λ i↦?_⟩
  let ⟨p,hp,𝖗⟩:=hP i;obtain ⟨v,𝕽,m,hm,𝖙,-⟩:=Ἣ hp;let ⟨k,𝕰,𝖔⟩:=(𝖏 v).1 𝕽
  obtain ⟨𝖟,𝖚,𝖋,-,𝖘⟩:=Ϟ (G:=G) (A : ς V) hm
  exact ⟨k,𝕰,(Û.cons 𝖔.s ⟨𝖟,𝖚,rfl,𝖘⟩ (𝕵 k 𝕰)).len (by rw [𝖋,← 𝖙,𝖗])⟩
omit [Τ V] [Θ G.a] in
lemma 𝓈 (H : Æ G x y) (g : H.Ç=.t1∨H.Ç=.t3)
    {t : V} (j : t∈H.T) (m : ℕ) (w : m≤ H.Ó) (o : m+2≤ #H.T) :
    ∃ e,(e=1∨e=2)∧∀ k∈H.T.erase t,∀ i : ä (m+1),
      Û G (H.Á.erase t) x k (1+i.1*e):=by
  let I : x≠t:=λ h↦H.Ë (h ▸ j)
  let N:=Ĉ j
  rcases g with g|g
  · obtain ⟨-,-,J,Q⟩:=H.shape1 g
    refine ⟨1,α rfl,λ k E i↦?_⟩
    let M:=ο E
    refine (Ο _ _ ((Q.mono (ú t H.T)).insert
      (λ v z↦J v (ο z))) x (θ _ _)
      k (η E) (λ h↦H.Ë (h ▸ M)) (by omega) ?_).mono ?_
    · rw [τ (λ h↦H.Ë (ο h))]
      have:=i.isLt
      omega
    · intro v z
      rcases κ.1 z with rfl|z
      · exact ε.2 ⟨I,H.Å⟩
      · exact ε.2 ⟨ν z,
          H.Ä (ο z)⟩
  · obtain ⟨-,-,J,-,-,R⟩:=H.shape3 g
    let Y : #(Â x H.S)=H.Ó+1:=by
      rw [τ H.Ò,H.ell_t3 g]
    let L : ∀ k∈H.T.erase t,∀ v∈Â x H.S,G.a v k:=by grind
    refine ⟨2,β rfl,λ k E i↦?_⟩
    let U:=i.isLt
    refine ((ἣ i.1 _ _ L k E x (θ _ _)
      (by omega) (by omega)).mono ?_).len (by ring)
    intro v z
    rcases υ.1 z with z|z
    · exact ε.2 ⟨ν z,
        H.Ä (ο z)⟩
    rcases κ.1 z with rfl|z
    · exact ε.2 ⟨I,H.Å⟩
    · exact ε.2 ⟨ë z (Š.1 H.â j),
        H.É z⟩
lemma ż (Q : ć (Fintype.card V+#G.E))
    (o : ø G x y z q) (J : q≤ 4) (g : ¬ Ô G x y q)
    {H : Æ G x y} (U : H.Ç=.t1∨H.Ç=.t3)
    {D : Φ V} {b : V} (M : D=ĕ G H.Áᶜ b) (I : y∉D)
    (i : ∃ v∈D,z≠Ö v)
    (Y : ∀ v∈D,¬ G.a v x) (R : ∀ t∈H.T,G.a y t)
    (L : ∀ v∈D,#(G.N v∩H.Á)≤ H.Ó+1) :
    ∃ v∈D,∃ s∈H.S,G.a v s:=by
  by_contra! 𝕯
  let hK:=Ŧ Q o J g
  let Z : ∀ v∈D,∀ w,G.a v w→ w∈D∨w∈H.T:=by
    intro v 𝕤 w 𝕦
    refine (ᾧ M v 𝕤 w 𝕦).imp_right λ 𝕩↦?_
    rcases Æ.Ì.1 𝕩 with rfl|𝕶|𝕧
    · exact (Y v 𝕤 𝕦).e
    · exact (𝕯 v 𝕤 w 𝕶 𝕦).e
    · exact 𝕧
  let 𝕰 : D.O:=i.imp λ _ h↦h.1
  let ⟨t,𝕧,c,𝕼,𝕲⟩:=𝒷 hK I H.Î 𝕰 Z
  let 𝕥 : D⊆H.Áᶜ:=M ▸ ϝ
  let 𝕮 : x∉D:=λ h↦Ï.1 (𝕥 h) H.Å
  let 𝕬 : ý D H.T:=δ.2 λ v 𝕤 𝕩 ↦
    Ï.1 (𝕥 𝕤) (H.Ä 𝕩)
  let 𝕴:=ᾂ H g (È.refl (Ï.2 H.Õ)) 𝕧 (R t 𝕧)
  let 𝕳 : H.Ó+1≤ #H.T:=by
    rcases U with h|h
    · rw [H.ell_t1 h]
      have:=H.ç
      omega
    · rw [H.ell_t3 h]
      exact (H.shape3 h).1
  let m:=min H.Ó (#H.T - 2)
  let 𝕸 : m≤ H.Ó:=min_le_left _ _
  let 𝕱 : m+2≤ #H.T:=by
    let h:=min_le_right H.Ó (#H.T - 2)
    have:=H.ç
    omega
  let 𝕨 : ∀ v∈D,#(G.N v∩H.T.D t)≤ m+1:=by
    intro v 𝕤
    let 𝕵:=(μ (ŭ :
      G.N v∩H.T.D t⊆H.T.D t))
    rw [Ĉ 𝕧] at 𝕵
    let 𝕿:=(μ (Finset.inter_subset_inter
      (subset_rfl:G.N v⊆G.N v)
      ((ú t H.T).t H.Ä))).t (L v 𝕤)
    by_cases 𝖀 : H.Ó≤ #H.T - 2
    · grind
    · let 𝕹 : #H.T - 2≤ H.Ó:=by omega
      let 𝖂:=H.ç
      rw [show m=#H.T - 2 by grind]
      omega
  let ⟨a,d,𝖁,𝕻,𝕽⟩:=ῆ Q o J hK (M ▸ ἤ)
    𝕮 I H.Ë H.Î 𝕬 𝕧 𝕼 𝕲 Z i (by omega:m < q) 𝕨
  let ⟨e,𝕺,𝕾⟩:=𝓈 H U 𝕧 m 𝕸 𝕱
  let 𝕪 : Ô G x y ((m+1)+(q - m) - 1):=by
    apply 𝒬 (A:=H.Á.D t) (a:=1) (b:=a+1) (e:=e) (d:=d)
      (by omega) (by omega) (by omega) 𝕺 𝕻
    intro j
    let ⟨k,𝕫,𝕷⟩:=𝕽 j
    let 𝕭 : y∉Â k (Â t D):=ù
      (ë (ο 𝕫) H.Î).s
      (ù (ë 𝕧 H.Î).s I)
    refine ⟨k,_,(𝕷.c (R t 𝕧).s 𝕭).len (by ring),𝕾 k 𝕫,?_⟩
    intro v 𝕤 𝕩
    simp only [κ] at 𝕩
    rcases 𝕩 with rfl|rfl|rfl|𝕩
    · exact (H.Õ (ο 𝕤)).e
    · rfl
    · exact (ò _ _ 𝕤).e
    · exact (Ï.1 (𝕥 𝕩) (ο 𝕤)).e
  exact g (ϊ (by omega) 𝕪)
end Cr
section Attachments
lemma 𝓹 (w : ć (Fintype.card V+#G.E))
    (h : ø G x y z q) (j : q≤ 4) (g : ¬ Ô G x y q)
    {H : Æ G x y} (æ : Ĭ G x y z H)
    (L : ĕ G (Υ\H.Á) y={y})
    (I : H.Ç=.t1∨H.Ç=.t3)
    {D : Φ V} {b : V} (J : D=ĕ G (Υ\H.Á) b)
    (i : y∉D) (o : ∃ v∈D,z≠Ö v) :
    ∃ v∈D,∃ s∈H.S,G.a v s:=by
  let ⟨Y,U⟩:=(ϻ w h j g æ L).2 I
  let M:=J ▸ ϝ
  apply Cr.ż w h j g I J i o
  · intro v Q R
    have : v∈G.N x:=(G.m _ _).2 R.s
    rw [Y] at this
    exact Cr.Ï.1 (M Q) (H.Ä this)
  · intro t Z
    exact (G.m _ _).1 (U.s ▸ Z)
  · intro v Q
    exact (ύ æ.1 (Cr.Ï.1 (M Q))
      (ë Q i)).1
end Attachments
namespace Cr
open Cb
lemma ῃ (M : ć (Fintype.card V+#G.E))
    (g : ø G x y z q) (L : q≤ 4) (hK : Þ G 2)
    {s t : V} (o : s≠t)
    (J : G.N x={s,t}) (I : G.N y={s,t})
    (j : ∃ v,v≠x∧v≠y∧v≠s∧v≠t∧z≠Ö v) :
    Ô G x y q:=by
  let R : Φ V:={x,y}
  let A:=Rᶜ
  let 𝕤 : G.a x s:=(G.m _ _).1 (J.s ▸ θ _ _)
  let 𝕫 : G.a x t:=(G.m _ _).1 (J.s ▸ η
    (Ŀ _))
  let 𝕪 : G.a y s:=(G.m _ _).1 (I.s ▸ θ _ _)
  let Z : G.a y t:=(G.m _ _).1 (I.s ▸ η
    (Ŀ _))
  let U : x∉A:=by simp [A,R]
  let Q : y∉A:=by simp [A,R]
  let 𝕶 : s∈A:=by simp [A,R,𝕤.ne.s,𝕪.ne.s]
  let 𝕴 : t∈A:=by simp [A,R,𝕫.ne.s,Z.ne.s]
  let ⟨v,𝕮,𝕭,𝕦,𝕥,𝕬⟩:=j
  let 𝕸 : v∈A:=by simp [A,R,𝕮,𝕭]
  let Y : 2 < #A:=by
    let 𝕧 : ({v,s,t} : Φ V)⊆A:=Ń.2
      ⟨𝕸,Ń.2 ⟨𝕶,ĳ.2 𝕴⟩⟩
    let h:=μ 𝕧
    rw [τ (Α 𝕦 𝕥),ϩ o] at h
    omega
  let 𝕨 : ∀ c∈R,∀ w,G.a c w→ w∈R∨w=s∨w=t:=by
    intro c 𝕽 w 𝕩
    right
    let 𝕻 : G.N c={s,t}:=by
      rcases (by simpa [R] using 𝕽:c=x∨c=y) with rfl|rfl
      exacts [J,I]
    let h:=(G.m c w).2 𝕩
    simpa [𝕻] using h
  let 𝕵:=῔ g.2.1.1 U Q
  let ⟨a,d,𝕿,𝕼,𝕾⟩:=ô (M.toAt L) A 𝕶 𝕴 z g.1 (῀ hK o (Ï.1 𝕶) (Ï.1 𝕴) 𝕨 Y) (by omega)
    (λ u 𝕳 𝕲 𝕱 𝕯↦⟨g.2.2.2 u (ë 𝕳 U)
      (ë 𝕳 Q) 𝕯,λ w 𝕰↦by
        apply Ï.2
        intro 𝕹
        rcases (𝕨 w 𝕹 u 𝕰.s).l (Ï.1 𝕳) with h|h
        exacts [𝕲 h,𝕱 h]⟩) ⟨v,𝕸,𝕦,𝕥,𝕬⟩
  refine ⟨a+2,d,by omega,𝕼,λ i↦?_⟩
  let 𝕷 : Û G A s t (a+i.1*d):=𝕾 i
  let h:=((𝕷.cons 𝕤 U).c Z.s (ù g.2.1.1.s Q)).len
    (show (a+i.1*d)+1+1=(a+2)+i.1*d by ring)
  obtain ⟨p,𝕷,𝕺,-⟩:=h
  exact ⟨p,𝕷,𝕺⟩
omit [Θ G.a] in
lemma ῑ {H : Æ G x y}
    (i : ĕ G H.Áᶜ y={y}) {v : V} (g : v≠y) :
    y∉ĕ G H.Áᶜ v:=by
  intro h
  let j:=Ù.2 (Ù.1 h).s
  rw [i,σ] at j
  exact g j
lemma Ἧ (m : ć (Fintype.card V+#G.E))
    (i : ø G x y z q) (j : q≤ 4) (g : ¬ Ô G x y q) :
    ∀ v,z=Ö v→ ¬ G.a y v:=by
  intro v w h
  by_cases o : v=x
  exacts [ϋ m i j g (o ▸ h.s),Ἦ m i j g v w o h.ne.s h]
lemma 𝓴 (J : ć (Fintype.card V+#G.E))
    (j : ø G x y z q) (o : q≤ 4) (g : ¬ Ô G x y q)
    {H : Æ G x y} (æ : Ĭ G x y z H)
    (L : ĕ G H.Áᶜ y={y}) (I : H.Ç=.t1) : False:=by
  let ⟨𝕺,𝖀,𝕧,𝕬⟩:=H.shape1 I
  obtain ⟨-,𝕻⟩:=(ϻ J j o g æ L).2 (α I)
  let Z : ∀ t∈H.T,G.a y t:=λ t M↦(G.m _ _).1 (𝕻.s ▸ M)
  let 𝕰 : ∀ t∈H.T,z≠Ö t:=λ t M 𝕱 ↦
    Ἧ J j o g t 𝕱 (Z t M)
  let Y : ∀ v,v∉H.Á→ v≠y→ z=Ö v:=by
    intro v 𝕮 𝕳
    by_contra 𝕱
    obtain ⟨-,-,s,𝕯,-⟩:=𝓹 J j o g æ L (α I)
      (b:=v) rfl (ῑ L 𝕳)
      ⟨v,Ù.2 (È.refl (Ï.2 𝕮)),𝕱⟩
    simp [𝕺] at 𝕯
  let R:=ᾱ (Ŧ J j o g) H I g
  rw [H.ell_t1 I] at R
  let ⟨s,𝕯,t,M,𝕴⟩:=ĭ.1 (by omega : 1 < #H.T)
  let U : ∀ t∈H.T,q+1≤ G.d t:=λ t M ↦
    j.2.2.2 t (ë M H.Ë) (ë M H.Î) (𝕰 t M)
  let 𝕹:=(U t M).trans_lt (degree_lt_card_verts (G:=G) t)
  let Q : #(Â y H.Á)=#H.T+2:=by
    rw [τ H.Õ,Æ.Á,𝕺,἗,
      τ H.Ë]
  obtain ⟨r,-,𝕸⟩:=ŀ
    (s:=Â y H.Á) (t:=Υ) (by rw [ś,Q];omega)
  let ⟨𝕩,𝕥⟩:=not_or.1 (λ h↦𝕸 (κ.2 h))
  let 𝕫 : (Υ : Φ V)=Â r (Â y H.Á):=by
    refine Finset.eq_univ_of_forall (λ v=>?_) |>.s
    by_cases h : v∈Â y H.Á
    · exact η h
    · let 𝕮:=not_or.1 (λ 𝕷↦h (κ.2 𝕷))
      exact κ.2 (α (ř ((Y v 𝕮.2 𝕮.1).s.t (Y r 𝕥 𝕩))))
  let 𝕭 : Fintype.card V=#H.T+3:=by
    rw [← ś,𝕫,τ 𝕸,Q]
  let 𝕾 : #H.T=q - 1:=by omega
  let 𝕪 : r∉H.T:=λ h↦𝕥 (H.Ä h)
  let 𝕤 : ∀ t∈H.T,G.a r t:=by
    intro t M
    let 𝕨 : G.N t⊆Υ.D t:=λ w 𝕼↦ε.2 ⟨((G.m _ _).1 𝕼).ne.s,Ħ _⟩
    let 𝕵 : #(Υ.D t)≤ #(G.N t):=by
      rw [Ĉ (Ħ t),ś,Λ]
      have:=U t M
      omega
    have:=ĺ 𝕨 𝕵
    exact ((G.m t r).1 (this.s ▸ ε.2
      ⟨ë M 𝕪 |>.s,Ħ r⟩)).s
  apply g
  refine ⟨2,1,le_rfl,α rfl,λ i↦?_⟩
  let 𝕿:=i.isLt
  by_cases h : i.1+1≤ #H.T
  · let 𝕦:=Ο (i.1+1) _ (𝕬.insert 𝕧) x (θ _ _)
      t (η M) (λ 𝕷↦H.Ë (𝕷 ▸ M))
      (by omega) (by rw [τ H.Ë];omega)
    obtain ⟨p,𝕦,𝕶,-⟩:=(𝕦.c (Z t M).s
      (ù H.Ü.s H.Î)).len (by omega:i.1+1+1=2+i.1*1)
    exact ⟨p,𝕦,𝕶⟩
  · let 𝕦:=Ο #H.T _ (𝕬.insert 𝕤)
      s (η 𝕯) t (η M) 𝕴 (by omega)
      (by rw [τ 𝕪])
    let 𝕲 : x≠r:=λ 𝕽↦𝕥 (𝕽 ▸ H.Å)
    obtain ⟨p,𝕦,𝕶,-⟩:=((𝕦.cons (𝕧 s 𝕯) (ù 𝕲 H.Ë)).c
      (Z t M).s (ù H.Ü.s (ù (Ġ 𝕩) H.Î))).len
        (by omega:#H.T+1+1=2+i.1*1)
    exact ⟨p,𝕦,𝕶⟩
lemma 𝓵 (j : ć (Fintype.card V+#G.E))
    (h : ø G x y z q) (i : q≤ 4) (g : ¬ Ô G x y q)
    {H : Æ G x y} (æ : Ĭ G x y z H)
    (o : ĕ G H.Áᶜ y={y}) (m : H.Ç=.t2) : False:=by
  obtain ⟨Y,𝕥,-,-,-,-⟩:=H.shape2 m
  let ⟨s,t,L,w⟩:=Finset.card_eq_two.1 Y
  let ⟨N,M⟩:=(ϻ j h i g æ o).1 m
  rw [w] at N M
  let ⟨a,𝕤,b,Z,U⟩:=ĭ.1 (by omega : 1 < #H.T)
  let R : ∃ v∈H.T,z≠Ö v:=by grind
  let ⟨v,J,I⟩:=R
  let Q:=Š.1 H.â J
  exact g (ῃ j h i (Ŧ j h i g) L N M
    ⟨v,ë J H.Ë,ë J H.Î,
      (ë (w.s ▸ θ _ _) Q).s,(ë (w.s ▸ η (Ŀ _)) Q).s,I⟩)
lemma 𝒰 (R : ć (Fintype.card V+#G.E))
    (j : ø G x y z q) (J : q≤ 4) (hK : Þ G 2)
    {H : Æ G x y} (U : H.Ç=.t3) (𝕤 : #H.S≤ 2)
    (Q : ∀ t∈H.T,G.a y t)
    {D : Φ V} (Z : à G D) (g : D⊆H.Áᶜ) (o : y∉D)
    (I : ∃ v∈D,z≠Ö v)
    (M : ∀ v∈D,∀ w,G.a v w→ w∈D∨w∈H.S)
    {s c : V} (m : s∈H.S) (Y : c∈D) (L : G.a c s) : Ô G x y q:=by
  obtain ⟨-,𝖃,𝕨,-,-,𝕯⟩:=H.shape3 U
  let ⟨𝕲,𝕦,𝕰,𝕥,𝕼⟩:=ĭ.1 (by omega : 1 < #H.T)
  let 𝕮:=δ.2 λ _ 𝕱 𝕽 ↦
    Ï.1 (g 𝕱) (H.É 𝕽)
  let 𝕫:=λ h↦Ï.1 (g h) H.Å
  let ⟨a,d,𝖂,𝕿,𝖀⟩:=ῆ R j J hK Z 𝕫 o
    H.Ò H.Ø 𝕮 m Y L M I (loss:=0) (j.1:0 < q)
    (λ v _↦by
      let h:=μ (ŭ :
        G.N v∩H.S.erase s⊆H.S.erase s)
      rw [Ĉ m] at h
      omega)
  refine ⟨a+4,d,by omega,𝕿,λ i↦?_⟩
  let ⟨k,𝕻,𝕺⟩:=𝖀 ⟨i.1,by simp⟩
  let 𝕧:=ο 𝕻
  let 𝕪:=(ë 𝕧 H.Ò).s
  let 𝕵:=(ë m H.Ò).s
  let 𝕴:=(𝕨 𝕲 𝕦).ne
  let 𝕶:=λ h↦Ï.1 (g h) (H.Ä 𝕥)
  let 𝕬:=Š.1 H.â 𝕥
  let 𝕷:=ù
    (ë 𝕧 𝕬).s (ù (ë m 𝕬).s 𝕶)
  let 𝕳:=ù (Q 𝕰 𝕥).ne
    (ù (ë 𝕧 H.Ø).s
      (ù (ë m H.Ø).s o))
  let 𝕹:=(Û.edge (𝕯 k 𝕧 𝕲 𝕦).s).cons (𝕨 𝕲 𝕦) (Α 𝕴 𝕪)
  let 𝕸:=(𝕺.c (𝕯 s m 𝕰 𝕥) 𝕷).c (Q 𝕰 𝕥).s 𝕳
  let 𝖁:=὘ 𝕹 𝕸 (λ v 𝕱 𝕩↦by
    simp at 𝕱 𝕩
    rcases 𝕱 with h|h|h
    · subst v
      exact (𝕩.e (λ h↦H.Ü h) λ h↦h.e (𝕨 𝕰 𝕥).ne
        (λ h↦h.e 𝕪 (λ h↦h.e 𝕵 𝕫))).e
    · subst v
      let 𝕭:=Š.1 H.â 𝕦
      exact (𝕩.e (ë 𝕦 H.Î) λ h↦h.e 𝕼
        (λ h↦h.e (ë 𝕧 𝕭).s (λ h ↦
          h.e (ë m 𝕭).s
          (λ h↦Ï.1 (g h) (H.Ä 𝕦))))).e
    · exact h)
  let ⟨p,𝕺,𝕾⟩:=𝖁
  exact ⟨p,𝕺,𝕾.t (by ring)⟩
end Cr
open Cr in
lemma 𝓻
    (I : ć (Fintype.card V+#G.E))
    (i : ø G x y z q) (j : q≤ 4) (g : ¬ Ô G x y q)
    {H : Æ G x y} (æ : Ĭ G x y z H)
    (L : ĕ G (Υ\H.Á) y={y}) (o : H.Ç=.t3) :
    ∃ t∈H.T,∃ v w,È G H.Áᶜ v w∧G.a w t∧v≠y∧z≠Ö v:=by
  let ⟨𝖍,𝖌⟩:=(ϻ I i j g æ L).2 (β o)
  let ⟨𝖏,𝖉,𝖄,𝖀,𝕿,𝖊⟩:=H.shape3 o
  let 𝕭 : ∀ t∈H.T,G.a y t:=λ t M↦(G.m _ _).1 (𝖌.s ▸ M)
  let 𝖂 : ∀ t∈H.T,z≠Ö t:=λ t M Z ↦
    Ἧ I i j g t Z (𝕭 t M)
  let Y : ∀ t∈H.T,q+1≤ G.d t:=λ t M ↦
    i.2.2.2 t (ë M H.Ë) (ë M H.Î) (𝖂 t M)
  let ⟨t,M⟩:=ξ.1 (by omega : 0 < #H.T)
  let 𝕬:=ᾂ H g (È.refl (Ï.2 H.Õ)) M (𝕭 t M)
  rw [H.ell_t3 o] at 𝕬
  by_contra 𝕴
  let B:=Â x (Â y H.S)
  let 𝖐 : #B=#H.S+2:=by
    change #(Â x (Â y H.S))=_
    rw [τ (ù H.Ü H.Ò),
      τ H.Ø]
  let 𝕫 : ∀ t∈H.T,∀ v,G.a t v→ v∉B→ v∉H.Á∧z=Ö v:=by
    intro u 𝖎 v 𝕹 𝕤
    let 𝕮 : v≠x:=λ e↦𝕤 (e ▸ θ _ _)
    let Q : v≠y:=λ e↦𝕤 (e ▸ η (θ _ _))
    let 𝕰 : v∉H.S:=λ h↦𝕤 (η (η h))
    let 𝕯 : v∉H.T:=λ h↦𝕿 u 𝖎 v h 𝕹
    let 𝕧 : v∉H.Á:=λ h ↦
      (Æ.Ì.1 h).e 𝕮 (λ h↦h.e 𝕰 𝕯)
    exact ⟨𝕧,Classical.byContradiction λ Z ↦
      𝕴 ⟨u,𝖎,v,v,È.refl (Ï.2 𝕧),𝕹.s,Q,Z⟩⟩
  let 𝖇 : #B < #(G.N t):=by
    rw [𝖐,Λ]
    exact lt_of_le_of_lt 𝕬 (Nat.lt_of_succ_le (Y t M))
  let ⟨r,𝖓,𝕳⟩:=ŀ 𝖇
  let ⟨U,Z⟩:=𝕫 t M r ((G.m _ _).1 𝖓) 𝕳
  let 𝕲 : r≠y:=λ h↦𝕳 (h ▸ η (θ _ _))
  let 𝕺 : r≠x:=ë H.Å U |>.s
  let 𝖁 : #(Â r B)=#H.S+3:=by
    rw [τ 𝕳,𝖐]
  let 𝕼 : ∀ t∈H.T,G.N t=Â r B:=by
    intro t M
    apply ĺ
    · intro v 𝕤
      by_cases 𝕸 : v∈B
      · exact η 𝕸
      · let h:=(𝕫 t M v ((G.m _ _).1 𝕤) 𝕸).2
        exact κ.2 (α (ř (h.s.t Z)))
    · rw [𝖁,Λ]
      have:=Y t M
      omega
  let 𝕨 : ∀ t∈H.T,G.a r t:=λ t M ↦
    ((G.m t r).1 ((𝕼 t M).s ▸ θ _ _)).s
  let 𝕶 : 0 < #H.S:=by
    let 𝕽:=Y t M
    rw [← Λ,𝕼 t M,𝖁] at 𝕽
    have:=ŧ I i j g
    omega
  let 𝕻 : ∀ s∈H.S,¬ G.a r s:=by
    apply ή (æ.1.rank_ge o) o U 𝕲
    rwa [Finset.filter_true_of_mem 𝕨]
  let 𝖋 : G.N r=H.T:=by
    ext v
    rw [γ]
    refine ⟨λ h↦?_,𝕨 v⟩
    by_cases 𝕤 : v∈H.Á
    · rcases Æ.Ì.1 𝕤 with rfl|𝕥|M
      · exact (ᾍ I i j g r Z 𝕺 𝕲 h.s).e
      · exact (𝕻 v 𝕥 h).e
      · exact M
    · let Q : v≠y:=λ e ↦
        Ἧ I i j g r Z (e ▸ h.s)
      let 𝕦 : z≠Ö v:=λ e↦h.ne (ř (Z.s.t e))
      exact (𝕴 ⟨t,M,v,r,È.adj (Ï.2 𝕤) (Ï.2 U) h.s,
        𝕨 t M,Q,𝕦⟩).e
  let 𝕾 : #H.T=#H.S+1:=by
    by_contra 𝖈
    let 𝕪 : r∉H.S:=λ h↦U (H.É h)
    let J:=Æ.mk3 H.Ü (Â r H.S) H.T
      (by rw [τ 𝕪];omega) 𝖉 𝖄
      (𝖀.insert 𝕻) 𝕿 (ń 𝕨 𝖊)
      (ù 𝕺.s H.Ò) (ù 𝕲.s H.Ø) H.Î
    let h:=æ.1.ell_ge J o.s
    change #(Â r H.S)≤ H.Ó at h
    rw [τ 𝕪,H.ell_t3 o] at h
    omega
  let ⟨s,𝕥⟩:=ξ.1 𝕶
  let 𝕱 : z≠Ö s:=λ h↦U (ř (Z.s.t h) ▸ H.É 𝕥)
  let 𝖔:=i.2.2.2 s (ë 𝕥 H.Ò)
    (ë 𝕥 H.Ø) 𝕱
  let ⟨v,𝕤,𝕯⟩:=ŀ
    (s:=H.T) (t:=G.N s) (by rw [Λ];omega)
  let R:=(G.m _ _).1 𝕤
  let 𝕮 : v≠x:=λ h↦(δ.1 H.â 𝕥)
    (𝖍 ▸ (G.m x s).2 (h ▸ R.s))
  let Q : v≠y:=λ h↦(δ.1 H.â 𝕥)
    (𝖌 ▸ (G.m y s).2 (h ▸ R.s))
  let 𝕦 : z≠Ö v:=λ h↦(δ.1 H.â 𝕥)
    (𝖋 ▸ (G.m r s).2 (ř (Z.s.t h) ▸ R.s))
  let 𝕧 : v∉H.Á:=λ h↦(Æ.Ì.1 h).e 𝕮
    (λ h↦h.e (λ 𝕰↦𝖀 s 𝕥 v 𝕰 R) 𝕯)
  let D:=ĕ G H.Áᶜ v
  let 𝕷 : v∈D:=Ù.2 (È.refl (Ï.2 𝕧))
  let 𝖃 : y∉D:=ῑ L Q
  let 𝕩 : ∀ d∈D,∀ w,G.a d w→ w∈D∨w∈H.S:=by
    intro d 𝕽 w 𝕵
    refine (ᾧ (D:=D) rfl d 𝕽 w 𝕵).imp_right λ 𝖒↦?_
    rcases Æ.Ì.1 𝖒 with 𝖑|𝖆|𝖅
    · subst w
      let Y : d∈H.T:=𝖍 ▸ (G.m x d).2 𝕵.s
      exact (Ï.1 (ϝ 𝕽) (H.Ä Y)).e
    exacts [𝖆,(𝕴 ⟨w,𝖅,v,d,Ù.1 𝕽,𝕵,Q,𝕦⟩).e]
  exact g (𝒰 I i j (Ŧ I i j g) o (by omega) 𝕭 ἤ ϝ
    𝖃 ⟨v,𝕷,𝕦⟩ 𝕩 𝕥 𝕷 R.s)
open Cr in
lemma 𝓺
    (m : ć (Fintype.card V+#G.E))
    (i : ø G x y z q) (j : q≤ 4) (g : ¬ Ô G x y q)
    {H : Æ G x y} (æ : Ĭ G x y z H)
    (o : ĕ G (Υ\H.Á) y={y}) : ∃ t,ό z H t:=by
  cases hk : H.Ç
  · exact (𝓴 m i j g æ o hk).e
  · exact (𝓵 m i j g æ o hk).e
  · let ⟨t,Y,v,w,M,R,L,J⟩:=𝓻 m i j g æ o hk
    let ⟨Q,N⟩:=(ϻ m i j g æ o).2 (β hk)
    by_cases 𝕥 : 3≤ #H.T
    · refine ⟨t,hk,𝕥,λ c 𝕤↦?_,Q,N,Y,v,w,M,R,L,J⟩
      let h : c∈ĕ G (Υ\H.Á) y:=Ù.2 𝕤
      rwa [o,σ] at h
    · let ⟨𝕧,𝕦,Z,U⟩:=Finset.card_eq_two.1 (by have:=H.ç;omega : #H.T=2)
      rw [U] at Q N
      let I:=Ï.1 M.left_mem
      exact (g (ῃ m i j (Ŧ m i j g) Z Q N
        ⟨v,(ë H.Å I).s,L,
          (ë (H.Ä (U.s ▸ θ _ _)) I).s,
          (ë (H.Ä (U.s ▸ η (Ŀ _))) I).s,J⟩)).e
structure ā [Τ V] [Δ V] (G : Γ V) [Θ G.a]
    (x y : V) (z : Ξ V) where
  ñ : Æ G x y
  æ : Ĭ G x y z ñ
  À : Æ G x y
  ó : Ξ V
  ħ : match ó with
    | none=>À=ñ∧ĕ G (Υ\ñ.Á) y≠{y}
    | some t=>Ď ñ À t∧ό z ñ t
  hK : Þ G 2
  C : Φ V
  İ : C=ĕ G (Υ\À.Á) y
  Ĕ : ∃ v∈C,v≠y∧z≠Ö v
  ÿ : ∀ v∉À.Á,v≠y→ ó≠Ö v →
    #(G.N v∩À.Á)≤ À.Ó+1 ∧
      (#(G.N v∩À.Á)=À.Ó+1→ ∃ t∈À.T,G.a v t)
  ē : ∀ t,ó=Ö t→ 2≤ #(C.filter (λ v↦v≠y∧z≠Ö v))
namespace ā
open Cr
lemma h_ell_le (W : ā G x y z) (g : ¬ Ô G x y q) :
    W.À.Ó≤ q - 1:=by
  have:=Ὸ W.hK W.À g
  omega
lemma h_ell_le_tight (W : ā G x y z) (g : ¬ Ô G x y q)
    (h : W.À.Ç=.t1∨∃ v∈W.C,∃ t∈W.À.T,G.a v t) :
    W.À.Ó≤ q - 2:=by
  let w : W.À.Ó+2≤ q:=by
    rcases h with o|⟨v,j,t,m,i⟩
    · exact ᾱ W.hK W.À o g
    · rw [W.İ] at j
      exact ᾂ W.À g (Ù.1 j) m i
  omega
end ā
namespace Cr
lemma ĝ (m : ć (Fintype.card V+#G.E))
    (i : ø G x y z q) (j : q≤ 4) (g : ¬ Ô G x y q)
    {H : Æ G x y} (æ : Ĭ G x y z H) : Ψ (ā G x y z):=by
  let hK:=Ŧ m i j g
  let L:=Ἧ m i j g
  by_cases 𝕨 : ĕ G H.Áᶜ y={y}
  · let ⟨t,I⟩:=𝓺 m i j g æ 𝕨
    let ⟨𝕩,Z⟩:=𝓷 I
    let C:=ĕ G 𝕩.Áᶜ y
    let ⟨a,b,𝕧,R,𝕦,Q,𝕥,𝕭,𝕬⟩:=𝓮 I Z L
    let U : a∈C:=Ù.2 𝕭
    let J : 2≤ #(C.F (λ v↦v≠y∧z≠Ö v)) :=
      Nat.succ_le_of_lt (ĭ.2
        ⟨a,φ.2 ⟨U,R,Q⟩,b,φ.2 ⟨(Ù.2 𝕬),𝕦,𝕥⟩,𝕧⟩)
    exact ⟨{ ñ:=H
             æ:=æ
             À:=𝕩
             ó:=Ö t
             ħ:=⟨Z,I⟩
             hK:=hK
             C:=C
             İ:=rfl
             Ĕ:=⟨a,U,R,Q⟩
             ÿ:=λ v N o Y↦𝓀 æ.1 I.2.2.2.1 Z N o
               (λ h↦Y (ω Ö h.s))
             ē:=λ _ _↦J }⟩
  · let C:=ĕ G H.Áᶜ y
    let 𝕪 : y∈C:=Ù.2 (È.refl (Ï.2 H.Õ))
    let 𝕤 : ∃ v∈C,v≠y:=by grind
    let ⟨v,N,o⟩:=𝕤
    let ⟨w,𝕫,M⟩:=Cb.ċ ἤ 𝕪 N o
    exact ⟨{ ñ:=H
             æ:=æ
             À:=H
             ó:=ę
             ħ:=⟨rfl,𝕨⟩
             hK:=hK
             C:=C
             İ:=rfl
             Ĕ:=⟨w,𝕫,M.ne.s,λ h↦L w h M⟩
             ÿ:=λ _ N o _↦ύ æ.1 N o
             ē:=λ _ h↦by cases h }⟩
end Cr
lemma 𝓩
    (j : ć (Fintype.card V+#G.E))
    (h : ø G x y z q) (i : q≤ 4) (g : ¬ Ô G x y q) :
    Ψ (ā G x y z)∨Ψ (ā G y x z):=by
  rcases 𝓨 (Ŧ j h i g) h.2.1.1
    (ϋ j h i g) z with ⟨H,hH⟩|⟨H,hH⟩
  · exact α (Cr.ĝ j h i g hH)
  · let ⟨m,o⟩:=ῌ j h i g
    exact β (Cr.ĝ j m i o hH)
end DeanK5
end M10
section M11
namespace DeanK5
open SimpleGraph
variable {V : Type} [Τ V] [Δ V] {G : Γ V} [Θ G.a]
  {x y : V} {z : Ξ V} {q : ℕ}
namespace Fa
open Cb
omit [Τ V] [Θ G.a] in
lemma Ų {A B : Φ V} {p n a b d e : ℕ}
    (o : 1≤ p) (w : 1≤ n) (g : 2≤ a+b)
    (E : d=1∨d=2) (z : e=1∨e=2)
    (h : ∀ j : ä n,∃ t,Û G (Â t B) t y (b+j.1*e) ∧
      ∀ i : ä p,Û G A x t (a+i.1*d)) (m : ý A B) :
    Ô G x y (p+n - 1):=by
  let ⟨c,f,𝕦,𝕥,𝕤⟩:=ᾅ o w E z a b
  refine ⟨c,f,g.t 𝕦,𝕥,λ k↦?_⟩
  let ⟨i,j,N⟩:=𝕤 k
  let ⟨t,⟨Q,𝕧,L,I⟩,R⟩:=h j
  let ⟨P,R,M,J⟩:=R i
  let U:=ŝ R 𝕧 λ v Z Y ↦
    (κ.1 (I v Y)).r (δ.1 m (J v Z))
  exact ⟨P.p Q,U.1,by rw [U.2.1,M,L,N]⟩
lemma î (W : ā G x y z) {v : V} (g : v∈W.C) :
    v∉W.À.Á :=
  (ζ.1 (ϝ (W.İ ▸ g))).2
lemma ī (W : ā G x y z) : y∈W.C:=by
  rw [W.İ]
  exact Ù.2 (È.refl (ζ.2 ⟨Ħ _,W.À.Õ⟩))
lemma ã (W : ā G x y z) : à G W.C :=
  W.İ.s ▸ ἤ
lemma Ŝ (W : ā G x y z) {v w : V} (g : v∈W.C) (h : G.a v w) :
    w∈W.C∨w∈W.À.Á:=by
  rw [W.İ] at g ⊢
  exact (ὸ g h).imp_right λ h↦by simpa using h
lemma Ã {C : Φ V} {u v : V} :
    v∈G.N u∩C↔G.a u v∧v∈C:=by
  rw [Ĳ,γ]
lemma Ζ (W : ā G x y z) {v : V} (g : v∈W.C) : v≠x :=
  (ë W.À.Å (î W g)).s
lemma ϳ (W : ā G x y z) (g : v∈W.C) :
    G.d v=#(G.N v∩W.C)+#(G.N v∩W.À.Á):=by
  let m : ý (G.N v∩W.C) (G.N v∩W.À.Á) :=
    δ.2 λ _ h o ↦
      î W (Ĳ.1 h).2 (Ĳ.1 o).2
  let j : (G.N v∩W.C)∪(G.N v∩W.À.Á) =
      G.N v:=by
    ext w
    simp
    exact ⟨λ h↦h.e And.left And.left,
      λ h↦(Ŝ W g h).e (λ i↦α ⟨h,i⟩) (λ i↦β ⟨h,i⟩)⟩
  rw [← Λ,← ŷ m,j]
lemma ᾰ (W : ā G x y z) {u v : V} (h : u∈W.C) (g : v∈W.C) :
    ∃ n,Û G W.C u v n:=by
  let ⟨P,j⟩:=ã W u h v g
  exact ⟨_,P.bypass,P.bypass_isPath,rfl,λ a i↦j a (P.support_bypass_subset_support i)⟩
omit [Θ G.a] in
lemma 𝓘 {D : Φ V} {s : V} (hK : Þ G 2)
    (g : x≠s) (i : x∈Dᶜ) (j : s∈Dᶜ) (m : 2 < Dᶜ.card)
    (h : ∀ v∈D,∀ w,G.a v w→ w∈D∨w=x∨w=s) :
    ą (G.I (Dᶜ : Φ V)) ⟨x,i⟩ ⟨s,j⟩:=by
  refine Ε g m (λ w _ u Z v Y↦?_) i j
  let r:=if w=x then s else x
  let 𝕤 : r∈Dᶜ.D w:=by
    by_cases R : w=x
    · simpa [r,R,g.s] using j
    · simpa [r,R,Ġ R] using i
  let f:=λ a : V↦if a∈D then r else a
  have o (a : V) (N : a∈Dᶜ.D w) : f a=a :=
    if_neg (χ.1 (ο N))
  have E (a : V) (N : a∈D) (b : V) (U : b∉D) (hbw : b≠w) (J : G.a a b) :
      f a=f b∨(G ⊔ edge x s).a (f a) (f b):=by
    simp [f,if_pos N,if_neg U]
    rcases (h a N b J).l U with rfl|rfl
    · exact α (if_neg (Ġ hbw))
    · by_cases R : w=x
      · exact α (if_pos R)
      · exact β (β (by simp [r,R,edge_adj,g]))
  let L:=(Ð.1 hK).2 w u (by simp [ν Z]) v
    (by simp [ν Y])
  let Q : È (G ⊔ edge x s) (Dᶜ.D w) (f u) (f v):=by
    apply L.proj f
    · intro a N b U J
      by_cases z : a∈D <;> by_cases M : b∈D
      · exact α (by simp [f,z,M])
      · exact E a z b M (ν U) J
      · exact (E b M a z (ν N) J.s).e
          (α ∘ Eq.s) (β ∘ Adj.s)
      · simpa [f,z,M] using
          (β (α J) : a=b∨(G ⊔ edge x s).a a b)
    · intro a N
      by_cases z : a∈D
      · simpa [f,z] using 𝕤
      · simp [f,z,ν N]
  rwa [o u Z,o v Y] at Q
end Fa
open Fa Cb in
lemma 𝓶 (m : ć (Fintype.card V+#G.E))
    (g : ø G x y z q) (j : q≤ 4) (i : ¬ Ô G x y q)
    (W : ā G x y z) (o : #W.À.S=1) :
    ∃ v∈W.C,∃ t∈W.À.T,G.a v t:=by
  by_contra 𝕻
  let ⟨s,𝕴⟩:=Finset.card_eq_one.1 o
  have M:=𝕴.s ▸ Ŀ s
  have 𝕧 : x≠s:=λ e↦W.À.Ò (e ▸ M)
  have I : W.À.Á⊆W.Cᶜ:=λ v U ↦
    χ.2 λ Y↦î W Y U
  have 𝕨:=I W.À.Å
  have N:=I (W.À.É M)
  have J (v : V) (U : v∈W.C) (w : V) (h : G.a v w) :
      w∈W.C∨w=x∨w=s:=by
    refine (Ŝ W U h).imp_right λ R↦?_
    rw [Æ.Ì,𝕴,σ] at R
    exact R.e α λ R↦β (R.r λ L↦𝕻 ⟨v,U,w,L,h⟩)
  have 𝕺:=W.À.ç
  have 𝕰 : W.À.T⊆W.Cᶜ:=λ _ L↦I (W.À.Ä L)
  have Y : 2 < W.Cᶜ.card:=by
    have 𝕮:=μ (Ę 𝕨 𝕰)
    rw [τ W.À.Ë] at 𝕮
    omega
  have 𝕭:=Ý (s:=W.Cᶜ) (Finset.notMem_compl.2 (ī W))
  let ⟨𝕵,𝕥,𝕿,𝕶,𝕷⟩:=ĭ.1 (by omega : 1 < #W.À.T)
  have L (t : V) (L : t∈W.À.T) : t≠x∧t≠s :=
    ⟨ë L W.À.Ë,λ e↦δ.1 W.À.â M (e ▸ L)⟩
  have Z : ∃ t∈W.Cᶜ,t≠x∧t≠s∧z≠Ö t:=by
    by_cases 𝕳 : z=Ö 𝕵
    · grind
    · grind
  have 𝕾:=ô (m.toAt j) W.Cᶜ 𝕨 N z g.1
    (𝓘 W.hK 𝕧 𝕨 N Y J) (by omega) (λ u 𝕲 𝕤 𝕬 𝕪 ↦
      ⟨g.2.2.2 u 𝕤 (ë (ī W) (χ.1 𝕲)).s 𝕪,
        λ w 𝕫↦χ.2 λ R ↦
          ((J w R u 𝕫.s).l (χ.1 𝕲)).e 𝕤 𝕬⟩) Z
  let ⟨c,Y,d,𝕹,𝕯,𝕦⟩:=ϙ W.hK (ī W)
    (î W · (W.À.Ä 𝕥))
    (λ e↦î W (ī W) (e ▸ W.À.Å))
    (L _ 𝕥).1
  have 𝕸:=((J c Y d 𝕦).l 𝕹).l 𝕯
  subst d
  let ⟨n,𝕽⟩:=ᾰ W Y (ī W)
  obtain ⟨Q,𝕼,-,𝕱⟩:=𝕽.cons 𝕦.s (χ.1 N)
  exact i (἟ 𝕾 Q 𝕼 λ v U 𝕩 ↦
    (κ.1 (𝕱 v U)).r (χ.1 𝕩))
namespace Fa
omit [Τ V] [Θ G.a] in
lemma Ὗ (H : Æ G x y) :
    ∃ a d,1≤ a∧(d=1∨d=2) ∧
      ∀ t∈H.T,∀ i : ä (H.Ó+1),Û G H.Á x t (a+i.1*d):=by
  cases hk : H.Ç
  · refine ⟨1,1,le_rfl,α rfl,λ t g i↦ᾨ H hk g _ ?_⟩
    exact Ĵ.2 ⟨by omega,by have:=i.isLt;omega⟩
  · refine ⟨2,1,by omega,α rfl,λ t g i↦ὼ H hk g _ ?_⟩
    exact Ĵ.2 ⟨by omega,by have:=i.isLt;omega⟩
  · exact ⟨1,2,le_rfl,β rfl,λ t g i↦(ώ H hk g i).len (by ring)⟩
omit [Τ V] [Θ G.a] in
lemma ὞ (H : Æ G x y) :
    ∃ a d,2≤ a∧(d=1∨d=2) ∧
      ∀ s∈H.S,∀ i : ä H.Ó,Û G H.Á x s (a+i.1*d):=by
  cases hk : H.Ç
  · refine ⟨2,1,le_rfl,α rfl,λ s g _↦?_⟩
    rw [(H.shape1 hk).1] at g
    exact (Ś s g).e
  · refine ⟨3,1,by omega,α rfl,λ s g i↦Ἡ H hk g _ ?_⟩
    exact η (Ĵ.2 ⟨by omega,by have:=i.isLt;omega⟩)
  · let ⟨t,h⟩:=ξ.1 (by have:=H.ç;omega : 0 < #H.T)
    exact ⟨2,2,le_rfl,β rfl,λ s g i ↦
      ((Ά H hk g h i).mono (ú _ _)).len (by ring)⟩
lemma Ἆ (W : ā G x y z) {n b e : ℕ} (g : 1≤ n) (m : 1≤ b)
    (i : e=1∨e=2)
    (h : ∀ j : ä n,∃ t∈W.À.T,Û G (Â t W.C) t y (b+j.1*e)) :
    Ô G x y (W.À.Ó+1+n - 1):=by
  let ⟨a,d,M,E,L⟩:=Ὗ W.À
  exact Ų (by omega) g (by omega) E i
    (λ j↦(h j).imp λ t ⟨w,J⟩↦⟨J,L t w⟩)
    (δ.2 λ _ o I↦î W I o)
lemma ὎ (W : ā G x y z) {n b e : ℕ} (i : 1≤ n) (g : 1≤ W.À.Ó)
    (m : e=1∨e=2)
    (h : ∀ j : ä n,∃ s∈W.À.S,Û G (Â s W.C) s y (b+j.1*e)) :
    Ô G x y (W.À.Ó+n - 1):=by
  let ⟨a,d,M,E,L⟩:=὞ W.À
  exact Ų g i (by omega) E m
    (λ j↦(h j).imp λ s ⟨w,J⟩↦⟨J,L s w⟩)
    (δ.2 λ _ o I↦î W I o)
lemma ἐ (W : ā G x y z) (g : W.ó=Ö t) :
    Ď W.ñ W.À t∧ό z W.ñ t:=by
  simpa [g] using W.ħ
lemma ὃ (W : ā G x y z) (g : W.ó=Ö t) :
    G.N y∩W.C={t}:=by
  let ⟨i,o⟩:=ἐ W g
  let h:=o.2.2.2.2.1
  ext v
  rw [Ĳ,σ,h]
  constructor
  · rintro ⟨E,m⟩
    by_contra w
    apply î W m
    exact W.À.Ä (i.2.2.2.1.s ▸ ε.2 ⟨w,E⟩)
  · rintro rfl
    let j:=(γ _ _ _).1 (h.s ▸ i.2.1)
    exact ⟨i.2.1,W.İ.s ▸ Ù.2 (È.adj
      (by simp [W.À.Õ]) (by simp [i.Į]) j)⟩
lemma ΅ (W : ā G x y z) {t s : V} (i : W.ó=Ö t)
    (g : s∈W.ñ.S) (j : W.À.S=W.ñ.S.erase s) :
    3≤ #(G.N t∩W.C):=by
  let ⟨M,I⟩:=ἐ W i
  let E:=Ã.1
    ((ὃ W i).s ▸ Ŀ t)
  let R : s∉W.À.Á:=by
    rw [Æ.Ì,j]
    exact λ h↦h.e (ë g W.ñ.Ò) λ h ↦
      h.e (ò _ _) (λ h↦δ.1 W.ñ.â g (M.T_subset h))
  obtain ⟨d,Q,Z,U,Y,-⟩:=I.2.2.2.2.2.2
  let o : Q∉W.ñ.Á:=χ.1 Z.right_mem
  let L : Q≠y:=λ e↦Y (I.2.2.1 d (e ▸ Z.s))
  have w (v : V) (hv : G.a t v) (hvH : v∉W.À.Á) :
      v∈G.N t∩W.C :=
    Ã.2 ⟨hv,(Ŝ W E.2 hv).r hvH⟩
  let J : ({y,s,Q} : Φ V)⊆G.N t∩W.C :=
    Ę (w y E.1.s W.À.Õ) (Ę (w s ((W.ñ.shape3 M.1).2.2.2.2.2 s g t M.2.1).s R)
      (ĳ.2 (w Q U.s (λ h↦o (M.verts_subset h)))))
  let m:=μ J
  rw [τ (Α
    (ë g W.ñ.Ø).s L.s),ϩ (ë (W.ñ.É g) o)] at m
  exact m
lemma ᾣ (I : ć (Fintype.card V+#G.E))
    (m : ø G x y z q) (w : q≤ 4) (i : ¬ Ô G x y q)
    (W : ā G x y z) {b g : V} (J : z=Ö g) (j : g∈W.C) (o : g≠y)
    (h : G.N g∩W.C={b})
    (L : ∀ t∈W.À.T,¬ G.a g t) : ∃ s∈W.À.S,G.a g s:=by
  let ⟨v,M,Q⟩:=Cb.Ā W.hK g b
  let U:=λ R↦Q (σ.1 (h ▸
    Ã.2 ⟨M,R⟩))
  rcases Æ.Ì.1 ((Ŝ W j M).l U) with rfl|Z|Y
  · exact (ᾍ I m w i g J (Ζ W j) o M.s).e
  · exact ⟨v,Z,M⟩
  · exact (L v Y M).e
omit [Τ V] [Θ G.a] in
lemma Ὧ {A D : Φ V} {c v : V} (g : c∉D) (j : v∉D)
    (m : ∀ a∈D,∀ w∈A,G.a a w→ w∈D∨w=c)
    {P : G.W c v} (i : P.P) (o : ∀ a∈P.S,a∈A) :
    ∀ a∈P.S,a∉D:=by
  cases P with
  | nil=>simpa using g
  | cons h Q =>
    rw [Ż] at i
    intro a I E
    rw [ŉ,Ι] at I
    rcases I with rfl|I
    · exact g E
    · apply j
      apply Ŋ (D:=λ w↦w∉A∨w=c)
        (λ u M w L↦by
          by_cases J : w∈A
          · exact (m u M w J L).imp_right β
          · exact β (α J)) (Q.dropUntil a I) E _ _ (Walk.end_mem_support _)
      intro w J
      let z:=Q.support_dropUntil_subset_support I J
      exact λ e↦e.e (λ e↦e (o w (by simp [z]))) (λ e↦i.2 (e ▸ z))
lemma ` (W : ā G x y z) {b h : V} (E : b∈W.C)
    (j : h∈W.C) (m : b≠y) (i : h≠y) (g : G.N h∩W.C={b})
    (o : #(G.N b∩W.C)=2) :
    ∃ c∈W.C,∃ n,G.a b h∧G.a b c∧c≠h ∧
      G.N b∩W.C={h,c}∧Û G ((W.C.erase h).erase b) c y n:=by
  let L:=(Ã.1 (g.s ▸ Ŀ b)).1
  let ⟨c,𝕧,J⟩:=ě (by omega : 1 < #(G.N b∩W.C)) h
  let 𝕦:=ĺ
    (Ę (Ã.2 ⟨L.s,j⟩) (ĳ.2 𝕧))
    (by rw [o,ϩ J.s])
  let ⟨Q,M⟩:=Ã.1 𝕧
  let ⟨n,P,𝕨,𝕩,R⟩:=ᾰ W M (ī W)
  have 𝕤 (a : V) (U : a∈P.S) : a∉({b,h} : Φ V) :=
    Ὧ (by simp [Q.ne.s,J]) (by simp [m.s,i.s])
      (λ u Z w 𝕥 I↦by
        rcases κ.1 Z with rfl|Z
        · let Y:=κ.1 (𝕦.s ▸ Ã.2 ⟨I,𝕥⟩)
          exact Y.e (λ e↦α (by simp [e])) (λ e↦β (σ.1 e))
        · rw [σ.1 Z] at I
          let e:=σ.1 (g ▸ Ã.2 ⟨I,𝕥⟩)
          exact α (by simp [e])) 𝕨 R a U
  exact ⟨c,M,n,L.s,Q,J,𝕦.s,P,𝕨,𝕩,
    λ a U↦by simpa [and_assoc] using And.intro (𝕤 a U) (R a U)⟩
lemma ᾁ (W : ā G x y z) {b : V}
    (h : ∀ v∈W.C,v=y∨v=b∨z=Ö v) :
    #(W.C.filter (λ v↦v≠y∧z≠Ö v))≤ 1:=by
  simpa using (μ (t:={b}) λ v m↦by
    let ⟨j,i,g⟩:=φ.1 m
    exact σ.2 ((h v j).l i |>.r g) :
      #(W.C.F (λ v↦v≠y∧z≠Ö v))≤ #({b} : Φ V))
lemma Ὦ (W : ā G x y z)
    (h : #(W.C.filter (λ v↦v≠y∧z≠Ö v))≤ 1) :
    W.ó=ę∧W.À=W.ñ:=by
  cases hf : W.ó with
  | none=>exact ⟨rfl,(by simpa [hf] using W.ħ:W.À=W.ñ∧_).1⟩
  | some t =>
    have:=W.ē t hf
    omega
lemma 𝓯 (W : ā G x y z) {b i c : V}
    (o : z=Ö i) (j : i≠y)
    (m : G.N i∩W.C={b})
    (g : G.N b∩W.C={i,c}) : W.ó≠Ö b:=by
  intro U
  have Y:=ὃ W U
  have L:=(Ã.1 (Y.s ▸ Ŀ b)).1
  have 𝕥 : c=y:=by
    have h:=κ.1 (g ▸ Ã.2 ⟨L.s,ī W⟩)
    exact (σ.1 (h.l j.s)).s
  subst c
  have E : W.C⊆{y,b,i}:=by
    intro v M
    let ⟨P,𝕤⟩:=ã W y (ī W) v M
    refine Ŋ (D:=λ w↦w∉W.C) (λ a J w Q↦?_)
      P (θ _ _) (λ a J h↦h (𝕤 a J)) v P.end_mem_support
    by_cases R : w∈W.C
    · left
      have h:=Ã.2 ⟨Q,R⟩
      simp at J
      rcases J with rfl|rfl|rfl <;>
        simp_all only [κ,σ] <;> tauto
    · exact β R
  have I (v : V) (M : v∈W.C) : v=y∨v=b∨z=Ö v:=by
    have Z : v=y∨v=b∨v=i:=by simpa using E M
    rcases Z with rfl|rfl|rfl <;> simp [o]
  simp [(Ὦ W (ᾁ W I)).1] at U
lemma 𝓞 (W : ā G x y z) {b c : V}
    (m : b∈W.C) (i : b≠y) (j : G.a b c) (g : W.ó≠Ö b)
    (o : #(G.N b∩W.À.Á)=W.À.Ó+1)
    (w : #(G.N c∩W.C) < 3) : W.ó≠Ö c:=by
  intro Q
  let ⟨E,_⟩:=ἐ W Q
  rcases E.2.2.2.2 with ⟨_,s,U,M⟩|⟨_,M⟩
  · have:=΅ W Q U M
    omega
  let R : b∉W.ñ.Á:=by
    intro L
    apply î W m
    rcases Æ.Ì.1 L with rfl|L|L
    · exact W.À.Å
    · exact W.À.É (M.s ▸ L)
    · exact W.À.Ä (E.2.2.2.1.s ▸
        ε.2 ⟨λ e↦g (e ▸ Q),L⟩)
  let Y:=(ύ W.æ.1 R i).1
  let J : Â c (G.N b∩W.À.Á)⊆G.N b∩W.ñ.Á :=
    Ę (Ã.2 ⟨j,(W.ñ.Ä E.2.1)⟩)
      (λ _ h↦Ĳ.2 ⟨(Ĳ.1 h).1,E.verts_subset (Ĳ.1 h).2⟩)
  let I:=μ J
  rw [τ (λ h↦E.Į (Ĳ.1 h).2),o] at I
  rw [W.ñ.ell_t3 E.1,← M,← W.À.ell_t3 E.2.2.1] at Y
  omega
end Fa
open Fa in
lemma Ῐ (U : ć (Fintype.card V+#G.E))
    (o : ø G x y z q) (M : q≤ 4) (g : ¬ Ô G x y q)
    (W : ā G x y z) {b I : V} (Q : z=Ö I) (w : I∈W.C)
    (J : I≠y) (m : b∈W.C) (L : b≠y)
    (i : G.N I∩W.C={b}) (R : #(G.N b∩W.C)=2) :
    W.À.Ó=q - 2 ∧
    #(G.N b∩W.À.Á)=W.À.Ó+1 ∧
    (∃ t∈W.À.T,G.a b t)∧(∃ s∈W.À.S,G.a I s) ∧
    (∀ t∈W.À.T,¬ G.a I t) ∧
    ∃ c∈W.C,c≠I∧G.N b∩W.C={I,c} ∧
      (∀ t∈W.À.T,¬ G.a c t)∧(c≠y→ 3≤ #(G.N c∩W.C)):=by
  let 𝖑:=ŧ U o M g
  let ⟨c,𝕧,n,𝕩,𝕷,𝕴,𝕦,𝖇⟩:=` W m w L J i R
  let Z:=𝓯 W Q J i 𝕦
  let 𝖐:=o.2.2.2 b (Ζ W m) L λ h↦𝕩.ne (ř (h.s.t Q))
  let 𝕼:=ϳ W m
  rw [R] at 𝕼
  let ⟨𝕶,𝕿⟩:=W.ÿ b (î W m) L Z
  let 𝖈:=𝖇.cons 𝕷 (ò _ _)
  let 𝕺:=𝖈.mono (Ę m ((ú _ _).t (ú _ _)))
  let 𝕸:=((𝖈.cons 𝕩.s (by simp [𝕩.ne.s])).mono
    (Ę w (Ę m
      ((ú _ _).t (ú _ _))))).len (by omega : n+1+1=n+2)
  let 𝕭 : ∃ t∈W.À.T,G.a b t:=by
    by_contra 𝖏
    let 𝖌:=W.h_ell_le g
    let 𝖋 : #(G.N b∩W.À.Á) < W.À.Ó+1 :=
      lt_of_le_of_ne 𝕶 (λ e↦𝖏 (𝕿 e))
    have 𝕰 (v : V) (𝕬 : v∈W.C) (t : V) (𝕥 : t∈W.À.T) : ¬ G.a v t :=
      λ h↦by have:=W.h_ell_le_tight g (β ⟨v,𝕬,t,𝕥,h⟩);omega
    let ⟨𝖉,𝕮,𝕽⟩:=ᾣ U o M g W Q w J i (𝕰 I w)
    let ⟨s,𝕼,𝖂⟩ : ∃ s∈W.À.S,G.a b s:=by
      by_contra 𝖊
      let 𝖎:=μ (s:=G.N b∩W.À.Á) (t:={x})
        (λ v 𝕬↦by
          let ⟨𝕬,𝕾⟩:=Ĳ.1 𝕬
          let 𝖆:=(γ _ _ _).1 𝕬
          exact σ.2 ((Æ.Ì.1 𝕾).r λ h ↦
            h.e (λ h↦𝖊 ⟨v,h,𝖆⟩) (λ h↦𝕰 b m v h 𝖆)))
      simp at 𝖎
      omega
    apply g (ϊ (by omega : q≤ W.À.Ó+2 - 1) ?_)
    apply ὎ W (b:=n+2) (e:=1) (by omega) (by omega) (α rfl)
    intro j
    rcases Ō j with rfl|rfl
    · exact ⟨s,𝕼,(𝕺.cons 𝖂.s (λ h↦î W h (W.À.É 𝕼))).len
        (by simp)⟩
    · exact ⟨𝖉,𝕮,(𝕸.cons 𝕽.s (λ h↦î W h (W.À.É 𝕮))).len
        (by simp)⟩
  let ⟨𝕫,𝕤,𝕪⟩:=𝕭
  let 𝕻:=W.h_ell_le_tight g (β ⟨b,m,𝕫,𝕤,𝕪⟩)
  let 𝕲 : W.À.Ó=q - 2:=by omega
  let 𝖃 : #(G.N b∩W.À.Á)=W.À.Ó+1:=by omega
  have Y (t : V) (𝕥 : t∈W.À.T) : t∉W.C :=
    λ h↦î W h (W.À.Ä 𝕥)
  let 𝕹:=𝕺.cons 𝕪.s (Y 𝕫 𝕤)
  have 𝕯 (t : V) (𝕥 : t∈W.À.T) (hzt : G.a I t) : False:=by
    apply g (ϊ (by omega : q≤ W.À.Ó+1+2 - 1) ?_)
    apply Ἆ W (b:=n+2) (e:=1) (by omega) (by omega) (α rfl)
    intro j
    rcases Ō j with rfl|rfl
    exacts [⟨𝕫,𝕤,𝕹.len (by simp)⟩,⟨t,𝕥,(𝕸.cons hzt.s (Y t 𝕥)).len (by simp)⟩]
  have 𝕱 (t : V) (𝕥 : t∈W.À.T) (𝕨 : G.a c t) : False:=by
    apply g (ϊ (by omega : q≤ W.À.Ó+1+2 - 1) ?_)
    apply Ἆ W (b:=n+1) (e:=1) (by omega) (by omega) (α rfl)
    intro j
    rcases Ō j with rfl|rfl
    exacts [⟨t,𝕥,((𝖇.mono ((ú _ _).t (ú _ _))).cons 𝕨.s (Y t 𝕥)).len (by simp)⟩,⟨𝕫,𝕤,𝕹.len (by simp)⟩]
  refine ⟨𝕲,𝖃,⟨𝕫,𝕤,𝕪⟩,ᾣ U o M g W Q w J i 𝕯,
    𝕯,c,𝕧,𝕴,𝕦,𝕱,λ 𝕵↦?_⟩
  by_contra 𝖍
  let 𝖀:=𝓞 W m L 𝕷 Z 𝖃 (by omega)
  let ⟨𝖅,𝖁⟩:=W.ÿ c (î W 𝕧) 𝕵 𝖀
  let 𝖄 : #(G.N c∩W.À.Á)≠W.À.Ó+1 :=
    λ e↦(𝖁 e).e λ t ⟨𝕥,𝕨⟩↦𝕱 t 𝕥 𝕨
  let 𝕳 : z≠Ö c:=λ e↦𝕴 (ř (e.s.t Q))
  have:=o.2.2.2 c (Ζ W 𝕧) 𝕵 𝕳
  have:=ϳ W 𝕧
  omega
namespace Fa
lemma Ὄ (m : ø G x y z q) (g : ¬ Ô G x y q)
    (w : 2≤ q) (W : ā G x y z) {b : V} (j : b≠y) (o : z≠Ö b)
    (h : b∈W.C) (i : W.C⊆{y,b}) : False:=by
  let I:=(Ὦ W (ᾁ W λ v J↦by simpa using
    (Or.imp_right α (by simpa using i J:v=y∨v=b) :
      v=y∨v=b∨z=Ö v))).1
  let E:=W.ÿ b (î W h) j (by simp [I])
  let U:=W.h_ell_le g
  let 𝕤 : #(G.N b∩W.C)≤ 1:=by
    simpa using (μ (t:={y}) λ v J↦by
      let ⟨J,L⟩:=Ĳ.1 J
      let R : v=y∨v=b:=by simpa using i L
      exact σ.2 (R.r (γ G b v |>.1 J |>.ne.s)))
  let Z:=m.2.2.2 b (Ζ W h) j o
  let Y:=ϳ W h
  let ⟨t,Q,M⟩:=E.2 (by have:=E.1;omega)
  have:=W.h_ell_le_tight g (β ⟨b,h,t,Q,M⟩)
  have:=E.1
  omega
lemma 𝓊 (W : ā G x y z) {b g : V}
    (j : W.C={y,b,g}) (o : b≠y) (w : g≠y) (m : b≠g)
    (i : ¬ G.a y g) :
    G.a b y∧G.a b g ∧
      G.N g∩W.C={b}∧G.N b∩W.C={g,y}:=by
  let Q : b∈W.C:=by simp [j]
  let R : g∈W.C:=by simp [j]
  let ⟨u,L,J⟩:=Cb.ċ (ã W) (ī W) Q o
  let M : G.a b y:=by
    let U : u=y∨u=b∨u=g:=by simpa [j] using L
    rcases U with rfl|rfl|rfl
    · exact (J.ne rfl).e
    · exact J.s
    · exact (i J).e
  let ⟨u,L,I⟩:=Cb.ċ (ã W) R Q m
  let E : G.a b g:=by
    let U : u=y∨u=b∨u=g:=by simpa [j] using L
    rcases U with rfl|rfl|rfl
    · exact (i I.s).e
    · exact I.s
    · exact (I.ne rfl).e
  refine ⟨M,E,?_,?_⟩ <;> ext v <;>
    simp only [j,Ĳ,γ,κ,σ]
  · constructor
    · rintro ⟨h,(rfl|rfl|rfl)⟩
      · exact (i h.s).e
      · rfl
      · exact (h.ne rfl).e
    · rintro rfl
      exact ⟨E.s,β (α rfl)⟩
  · constructor
    · rintro ⟨h,(rfl|rfl|rfl)⟩ <;> simp_all
    · rintro (rfl|rfl) <;> simp_all
lemma 𝓌 (W : ā G x y z)
    (j : ¬ Ô G x y q) (J : W.À.Ç=.t2) (N : W.À.Ó=q - 2)
    {b o t s : V} (M : b∈W.C) (I : o∈W.C)
    (Q : t∈W.À.T) (R : s∈W.À.S)
    (L : G.a b t) (E : G.a o s) (m : G.a b o) (g : G.a b y)
    (w : o≠y) : False:=by
  let 𝕪 : 2≤ W.À.Ó:=by rw [W.À.ell_t2 J];exact W.À.ç
  let 𝕤:=î W M
  let 𝕧:=î W I
  let Z:=W.À.Õ
  let 𝕨:=Ἡ W.À J R (W.À.Ó+2)
    (η (Ĵ.2 ⟨by omega,le_rfl⟩))
  let U:=((𝕨.c E.s 𝕧).c m.s (by simp [m.ne,𝕤])).c g
    (by simp [g.ne.s,w.s,Z])
  refine j ⟨4,1,by omega,α rfl,λ i↦?_⟩
  let 𝕩:=i.isLt
  by_cases h : i.1≤ W.À.Ó
  · let 𝕥:=ὼ W.À J Q (2+i.1) (Ĵ.2 ⟨by omega,by omega⟩)
    let ⟨P,Y,𝕦,_⟩:=(𝕥.c L.s 𝕤).c g (by simp [g.ne.s,Z])
    exact ⟨P,Y,by omega⟩
  · let ⟨P,Y,𝕦,_⟩:=U
    exact ⟨P,Y,by omega⟩
end Fa
open Fa in
lemma Ί (m : ć (Fintype.card V+#G.E))
    (i : ø G x y z q) (j : q≤ 4) (g : ¬ Ô G x y q)
    (W : ā G x y z) : ¬ ∃ b zv,z=Ö zv∧W.C={y,b,zv}:=by
  rintro ⟨b,zv,U,𝕵⟩
  let ⟨w,𝕭,R,𝕧⟩:=W.Ĕ
  have 𝕶 : w=y∨w=b∨w=zv:=by simpa [𝕵] using 𝕭
  have 𝖃:=(𝕶.l R).r (λ e↦𝕧 (e ▸ U))
  subst w
  have 𝕺 : b≠zv:=λ e↦𝕧 (e ▸ U)
  by_cases o : zv=y
  · apply Ὄ i g (Nat.le_of_succ_le (ŧ m i j g)) W R 𝕧 𝕭
    intro v 𝕴
    grind
  have 𝕦 : zv∈W.C:=by simp [𝕵]
  have 𝕥:=Ζ W 𝕦
  have 𝕫:=Ἦ m i j g zv U 𝕥 o
  let ⟨𝕲,𝕤,𝕨,J⟩:=𝓊 W 𝕵 R o 𝕺 𝕫
  let ⟨𝕱,_,⟨t,𝕮,𝕻⟩,⟨s,𝕯,hzs⟩,hnz,c,_,hcz,hc,hnc,_⟩ :=
    Ῐ m i j g W U 𝕦 o 𝕭 R 𝕨
      (by rw [J,ϩ o])
  have 𝖆 : c=y:=by
    have 𝖁 : c∈({zv,y} : Φ V):=J ▸ hc.s ▸ η
      (Ŀ c)
    grind
  subst c
  have Z : W.À.Ç=.t3:=by
    cases Z : W.À.Ç
    · rw [(W.À.shape1 Z).1] at 𝕯
      exact (Ś _ 𝕯).e
    · exact (𝓌 W g Z 𝕱 𝕭 𝕦 𝕮 𝕯 𝕻 hzs 𝕤 𝕲 o).e
    · rfl
  have Y : ∀ v∈W.C,v=y∨v=b∨z=Ö v:=by
    intro v 𝕴
    have 𝖁 : v=y∨v=b∨v=zv:=by simpa [𝕵] using 𝕴
    rcases 𝖁 with rfl|rfl|rfl <;> simp [U]
  have æ:=((Ὦ W (ᾁ W Y)).2).s ▸ W.æ
  have 𝕬:=ϋ m i j g
  let ⟨H⟩:=έ W.hK W.À.Ü.s (λ h↦𝕬 h.s)
  have 𝕿:=æ.2.1 H
  have 𝕸 : H.Ç.rank=W.À.Ç.rank:=by
    rw [Z] at 𝕿 ⊢
    cases hk' : H.Ç <;> simp [hk',ľ.rank] at 𝕿 ⊢
  let ⟨𝖂,𝕩⟩:=æ.2.2 H 𝕸
  have 𝕼 : G.N y⊆Â b W.À.S:=by
    intro v 𝕴
    have I:=(γ _ _ _).1 𝕴
    rcases Ŝ W (ī W) I with 𝖉|𝖈
    · rcases Y v 𝖉 with rfl|rfl|𝕷
      · exact (I.ne rfl).e
      · exact θ _ _
      · exact (𝕫 (ř (𝕷.s.t U) ▸ I)).e
    · rcases Æ.Ì.1 𝖈 with rfl|𝕯|𝕮
      · exact (𝕬 I.s).e
      · exact η 𝕯
      · exact (hnc v 𝕮 I).e
  have 𝖇 : G.d y≤ W.À.Ó+1:=by
    have h:=μ 𝕼
    rw [Λ,τ
      (λ h↦î W 𝕭 (W.À.É h)),← W.À.ell_t3 Z] at h
    omega
  have 𝕳 : W.À.T⊆G.N x:=λ t 𝕮 ↦
    (γ _ _ _).2 ((W.À.shape3 Z).2.2.1 t 𝕮)
  have 𝕪:=μ 𝕳
  rw [Λ] at 𝕪
  have 𝕾:=(W.À.shape3 Z).1
  rw [← W.À.ell_t3 Z] at 𝕾
  have 𝕽:=ĺ 𝕳 (by rw [Λ];omega)
  have 𝖅:=𝕩 (by omega) zv U
  have 𝕹:=G.dist_le (Ĥ 𝕲.s (Ĥ 𝕤 ώ))
  have 𝖄 : G.dist x zv≤ 2:=by simpa using 𝖅.t 𝕹
  have Q:=ἰ W.hK
  have 𝖀:=Q.one_lt_dist_of_ne_of_not_adj 𝕥.s (ᾍ m i j g zv U 𝕥 o)
  let ⟨P,𝖊⟩:=Q.exists_walk_length_eq_dist x zv
  have M : P.L=2:=by dsimp [Walk.L]; omega
  cases P with
  | nil=>simp at M
  | cons h P =>
    cases P with
    | nil=>simp at M
    | cons h' P =>
      have 𝕰 : P.L=0:=by simpa using M
      cases P with
      | nil=>exact hnz _ (𝕽 ▸ (γ _ _ _).2 h) h'.s
      | cons _ _=>simp at 𝕰
open Fa in
lemma 𝓽 (m : ć (Fintype.card V+#G.E))
    (i : ø G x y z q) (j : q≤ 4) (g : ¬ Ô G x y q)
    (W : ā G x y z) : 2≤ #(W.C.filter (λ v↦v≠y∧z≠Ö v)):=by
  by_contra h
  let ⟨b,R,I,w⟩:=W.Ĕ
  have o (v : V) (L : v∈W.C) : v=y∨v=b∨z=Ö v:=by
    by_contra! Q
    let U : 1 < #(W.C.filter (λ v↦v≠y∧z≠Ö v)) :=
      ĭ.2 ⟨v,φ.2 ⟨L,Q.1,Q.2.2⟩,
      b,φ.2 ⟨R,I,w⟩,Q.2.1⟩
    omega
  by_cases J : ∃ M∈W.C,z=Ö M
  · let ⟨M,N,J⟩:=J
    apply Ί m i j g W
    refine ⟨b,M,J,Finset.Subset.antisymm (λ v L↦?_)
      (Ę (ī W) (Ę R (ĳ.2 N)))⟩
    rcases o v L with rfl|rfl|e
    · simp
    · simp
    · simp [ř (e.s.t J)]
  · apply Ὄ i g (Nat.le_of_succ_le (ŧ m i j g)) W I w R
    intro v L
    grind
end DeanK5
end M11
section M12
namespace DeanK5
open SimpleGraph
variable {V : Type} [Τ V] [Δ V] {G : Γ V} [Θ G.a]
  {x y : V} {z : Ξ V} {q : ℕ}
def ė (G : Γ V) (C : Φ V) (v : V):=
  v∈C∧¬ à G (C.erase v)
structure Ĩ (G : Γ V) (C B : Φ V) : Prop where
  subset : B⊆C
  card : 2≤ #B
  ã : à G B
  é : ∀ v∈B,à G (B.erase v)
  į : ∀ v∈C,v∉B→ ∃ c∈B,∀ w∈B,¬ È G (C.erase c) v w
def ᾓ (G : Γ V) (C B : Φ V) (v : V):=
  ∃ u∈C,u∉B∧G.a v u
structure ķ (G : Γ V) (C : Φ V) (y : V) (z : Ξ V)
    (B : Φ V) (b : V) : Prop where
  Ñ : Ĩ G C B
  è : b∈B
  ð : È G (C\B.erase b) b y
  đ : ∃ e : Ξ V,
    (∀ v∈B.erase b,(ė G C v∨v=y∨z=Ö v)→ e=Ö v) ∧
      ∃ v∈B.erase b,e≠Ö v
namespace Fb
open Cb Fa
omit [Τ V] [Θ G.a] in
lemma Χ {A : Φ V} {u v : V} (h : È G A u v) :
    ∃ n,Û G A u v n:=by
  let ⟨p,i⟩:=h
  exact ⟨_,p.bypass,p.bypass_isPath,rfl,λ w g↦i w (p.support_bypass_subset_support g)⟩
omit [Τ V] [Δ V] [Θ G.a] in
lemma Ν {A : Φ V} {u v : V} (h : È G A u v) (g : u≠v) :
    ∃ a∈A,G.a u a:=by
  let ⟨p,i⟩:=h
  cases p with
  | nil=>exact (g rfl).e
  | cons had p=>exact ⟨_,i _ (by simp),had⟩
omit [Τ V] [Θ G.a] in
lemma Ϝ {A B : Φ V} {u v : V} (h : È G A u v) (g : v∈B) :
    ∃ a∈B,È G (A\B.erase a) u a:=by
  let ⟨p,o⟩:=h
  obtain ⟨a,w,r,i,m,-⟩:=Ϸ (·∈B) p g
  exact ⟨a,w,r,λ t j↦ζ.2
    ⟨o t (i t j),λ h↦(ν h) (m t j (ο h))⟩⟩
omit [Τ V] [Θ G.a] in
lemma ἠ {A P : Φ V} 
 (_ : P⊆A.erase w) (g : ∀ c∈P,∀ d∈A.erase w,G.a c d→ d∈P)
 (j : u∈P) (i : v∉P) (r : È G (A.erase w) u v) : False:=by
  let ⟨p,m⟩:=r
  exact i (Ŋ (D:=λ d↦d∉A.D w)
    (λ c z d h↦or_iff_not_imp_right.2 λ o↦g c z d (not_not.1 o) h)
    p j (λ a E h↦h (m a E)) v p.end_mem_support)
omit [Τ V] [Θ G.a] in
lemma 𝒜 {A P : Φ V} (z : à G A) (m : w∈A)
 (j : P⊆A.erase w) (g : P.O)
 (i : ∀ c∈P,∀ d∈A.erase w,G.a c d→ d∈P) (o : à G P) :
    à G (Â w P):=by
  let ⟨v,M⟩:=g
  let ⟨c,J,r⟩:=Ϝ (z w m v (ο (j M))) M
  let ⟨a,I,E⟩:=Ν r.s (ν (j J))
  have N : a=w:=by
    by_contra h
    exact (ζ.1 I).2 (ε.2 ⟨E.ne.s,
      i c J a (ε.2 ⟨h,(ζ.1 I).1⟩) E⟩)
  subst a
  have L : È G (Â w P) w c :=
    È.adj (θ _ _) (η J) E.s
  refine ł w λ a I↦?_
  rcases κ.1 I with rfl|I
  exacts [È.refl (θ _ _),L.t ((o c J a I).mono (Ἳ _ _))]
omit [Τ V] [Θ G.a] in
lemma 𝒥 {A P B : Φ V} (z : w∈A)
 (o : P⊆A.erase w) (m : ∀ c∈P,∀ d∈A.erase w,G.a c d→ d∈P)
 (g : Ĩ G (Â w P) B) : Ĩ G A B:=by
  let 𝕤:=Ń.2
    ⟨z,o.t (ú _ _)⟩
  refine ⟨g.subset.t 𝕤,g.card,g.ã,g.é,?_⟩
  intro v 𝕵 𝕲
  let f : V→ V:=λ a↦if a∈P then a else w
  have 𝕥 (a : V) (Q : a∈Â w P) : f a=a:=by
    rcases κ.1 Q with rfl|Q
    · simp [f]
    · simp [f,Q]
  by_cases L : w∈B∧v∉P
  · refine ⟨w,L.1,λ a Q r↦?_⟩
    let Z:=(κ.1 (g.subset Q)).l (ν r.right_mem)
    exact ἠ o m Z L.2 r.s
  let 𝕭 : f v∉B:=by grind
  have Y (c : V) (𝕰 : c∈B)
      (𝕦 : ∀ a∈B,¬ È G ((Â w P).D c) (f v) a) :
      ∀ a∈B,¬ È G (A.D c) v a:=by
    intro a Q r
    by_cases 𝕯 : c=w
    · subst w
      let Z:=(κ.1 (g.subset Q)).l (ν r.right_mem)
      let ⟨p,𝕱⟩:=r.s
      let J:=Ŋ (D:=λ d↦d∉A.D c)
        (λ d N e 𝕮↦or_iff_not_imp_right.2 λ 𝕨↦m d N e (not_not.1 𝕨) 𝕮)
        p Z (λ d N 𝕨↦𝕨 (𝕱 d N))
      let 𝕧:=J _ p.end_mem_support
      apply 𝕦 a Q
      simp only [f,if_pos 𝕧]
      exact È.s ⟨p,λ d N↦ε.2
        ⟨ν (𝕱 d N),η (J d N)⟩⟩
    · let U:=r.proj (H:=G) (t:=(Â w P).D c) f
        (λ d N e 𝕮 M↦by
          let R : ∀ i∈P,∀ j∈A,j∉P→ G.a i j→ j=w :=
            λ i 𝕴 j 𝕳 𝕪 𝕫↦by
              by_contra 𝕩
              exact 𝕪 (m i 𝕴 j (ε.2 ⟨𝕩,𝕳⟩) 𝕫)
          by_cases E : d∈P <;> by_cases I : e∈P
          · exact β (by simpa [f,E,I] using M)
          · simpa [f,E,I,R d E e (ο 𝕮) I M] using
              (β M : d=e∨G.a d e)
          · simpa [f,E,I,R e I d (ο N) E M.s] using
              (β M : d=e∨G.a d e)
          · exact α (by simp [f,E,I]))
        (λ d N↦by
          by_cases E : d∈P
          · change (if d∈P then d else w)∈(Â w P).D c
            rw [if_pos E]
            exact ε.2 ⟨ν N,κ.2 (β E)⟩
          · change (if d∈P then d else w)∈(Â w P).D c
            rw [if_neg E]
            exact ε.2 ⟨Ġ 𝕯,θ w P⟩)
      exact 𝕦 a Q (𝕥 a (g.subset Q) ▸ U)
  let 𝕬 : f v∈Â w P:=by by_cases h : v∈P <;> simp [f,h]
  let ⟨c,𝕰,𝕦⟩:=g.į (f v) 𝕬 𝕭
  exact ⟨c,𝕰,Y c 𝕰 𝕦⟩
def ϱ (G : Γ V) (A M : Φ V):=
  ∃ B,Ĩ G A B∧∃ E,E⊆B∧#E≤ 2∧(B\E).O ∧
    ∀ v∈B,(v∈M∨ᾓ G A B v)→ v∈E
def Ŕ (G : Γ V) (A : Φ V) (w : V) (P : Φ V):=
  P⊆A.erase w∧P.O∧à G P ∧
    ∀ c∈P,∀ d∈A.erase w,G.a c d→ d∈P
omit [Τ V] [Θ G.a] in
lemma ϖ {A : Φ V} (g : v∈A.erase w) :
    ∃ P,v∈P∧Ŕ G A w P:=by
  let ⟨P,N,j,o,i⟩:=ſ (G:=G) _ g
  refine ⟨P,j,N,⟨v,j⟩,λ a M b L↦?_,o⟩
  have m (u : V) (hu : u∈P) : È G P v u:=by
    let ⟨p,E⟩:=i u hu
    exact ⟨p,Ŋ (D:=λ d↦d∉A.D w)
      (λ c J d h↦or_iff_not_imp_right.2 λ z↦o c J d (not_not.1 z) h)
      p j (λ d I z↦z (E d I))⟩
  exact (m a M).s.t (m b L)
omit [Τ V] [Θ G.a] in
lemma ό {A P Q : Φ V} 
 (i : Ŕ G A w P) (g : Ŕ G A w Q) (h : P≠Q) : ý P Q:=by
  refine δ.2 λ a E j↦h (Finset.Subset.antisymm ?_ ?_)
  · intro b z
    by_contra m
    exact ἠ g.1 g.2.2.2 j m ((i.2.2.1 a E b z).mono i.1)
  · intro b z
    by_contra o
    exact ἠ i.1 i.2.2.2 E o ((g.2.2.1 a j b z).mono g.1)
omit [Τ V] [Θ G.a] in
lemma ´ {A M P : Φ V} (i : w∈A)
 (g : Ŕ G A w P) (h : ϱ G (Â w P) (Â w (M∩P))) :
    ϱ G A M:=by
  let ⟨B,Q,E,L,U,I,Y⟩:=h
  refine ⟨B,𝒥 i g.1 g.2.2.2 Q,E,L,U,I,λ v N J↦?_⟩
  apply Y v N
  rcases κ.1 (Q.subset N) with rfl|j
  · exact α (θ _ _)
  rcases J with J|⟨u,R,z,o⟩
  · exact α (η (Ĳ.2 ⟨J,j⟩))
  · refine β ⟨u,?_,z,o⟩
    by_cases m : u=w
    exacts [m ▸ θ _ _,η (g.2.2.2 v j u (ε.2 ⟨m,R⟩) o)]
lemma Ᾰ {A P : Φ V} (g : Ŕ G A w P)
 (i : w∈A) (j : v∈P) :
    G.N v∩A=G.N v∩Â w P:=by
  ext a
  simp only [Ã,κ]
  refine and_congr_right λ z↦⟨λ o↦?_,λ h↦h.e (· ▸ i) λ h ↦
    ο (g.1 h)⟩
  by_cases m : a=w
  exacts [α m,β (g.2.2.2 v j a (ε.2 ⟨m,o⟩) z)]
lemma 𝓖 (A M : Φ V) (m : M⊆A) (o : #M≤ 2)
    (g : 2≤ #A) (i : à G A) (j : ¬ ϱ G A M) :
    #M=2∧∀ v∈A,#(G.N v∩A)=if v∈M then 1 else 2:=by
  induction A using Finset.strongInduction generalizing M with
  | H A ih =>
    by_cases 𝕩 : ∃ w∈A,¬ à G (A.D w)
    · let ⟨w,𝕭,𝖘⟩:=𝕩
      let ⟨R,𝕽,⟨u,𝕧⟩,⟨v,𝕥,hvR⟩,hRcl⟩:=ᾋ 𝖘
      obtain ⟨P,𝕮,𝕤⟩:=ϖ (𝕽 𝕧)
      obtain ⟨Q,𝕲,𝕫⟩:=ϖ 𝕥
      let 𝖎 : P≠Q:=by
        rintro rfl
        exact ἠ 𝕽 hRcl 𝕧 hvR ((𝕤.2.2.1 u 𝕮 v 𝕲).mono 𝕤.1)
      let J:=ό 𝕤 𝕫 𝖎
      have E (D : Φ V) (L : Ŕ G A w D) (e : ∃ a∈A.D w,a∉D) :
          Â w D ⊂ A:=by
        let ⟨a,Z,𝕦⟩:=e
        exact (Finset.ssubset_iff_of_subset (Ń.2 ⟨𝕭,L.1.t (ú _ _)⟩)).2 ⟨a,ο Z,
          λ h↦(κ.1 h).e (ν Z) 𝕦⟩
      have z (D : Φ V) (L : Ŕ G A w D) (hD' : Â w D ⊂ A)
          (hDc : #(M∩D)≤ 1) :
          #(M∩D)=1∧∀ a∈Â w D,
            #(G.N a∩Â w D)=if a∈Â w (M∩D) then 1 else 2:=by
        let 𝖖 : #(Â w (M∩D))=#(M∩D)+1 :=
          τ λ 𝕬 ↦
            ò w _ (L.1 (Ĳ.1 𝕬).2)
        let 𝖍 : #(Â w D)=#D+1 :=
          τ λ 𝕬↦ò w _ (L.1 𝕬)
        let 𝕼:=L.2.1.card_pos
        let ⟨𝖗,𝕯⟩:=ih (Â w D) hD' (Â w (M∩D))
          (Finset.insert_subset_insert w ŭ) (by omega) (by omega)
          (𝒜 i 𝕭 L.1 L.2.1 L.2.2.2 L.2.2.1)
          (λ h↦j (´ 𝕭 L h))
        exact ⟨by omega,𝕯⟩
      let 𝕺:=E P 𝕤 ⟨v,𝕥,Š.1 J 𝕲⟩
      let 𝕹:=E Q 𝕫 ⟨u,𝕽 𝕧,δ.1 J 𝕮⟩
      let 𝖏 : #(M∩P)+#(M∩Q)≤ #M:=by
        rw [← ŷ (Disjoint.mono ŭ
          ŭ J)]
        exact μ (Finset.union_subset Ἴ Ἴ)
      let 𝖅 : #(M∩P)≤ 1:=by
        by_contra h
        let 𝖔:=(z Q 𝕫 𝕹 (by omega)).1
        omega
      let 𝖃 : #(M∩Q)≤ 1:=by
        by_contra h
        let 𝖔:=(z P 𝕤 𝕺 (by omega)).1
        omega
      let ⟨𝖓,𝕴⟩:=z P 𝕤 𝕺 𝖅
      let ⟨𝖒,𝕳⟩:=z Q 𝕫 𝕹 𝖃
      let I : (M∩P)∪(M∩Q)=M:=by
        apply ĺ
          (Finset.union_subset Ἴ Ἴ)
        rw [ŷ (Disjoint.mono ŭ
          ŭ J)]
        omega
      let U : ∀ a∈A.D w,a∈P∨a∈Q:=by
        intro a Z
        by_contra h
        obtain ⟨D,𝕦,L⟩:=ϖ Z
        let 𝖈 : D≠P:=λ e↦h (α (e ▸ 𝕦))
        let 𝕷:=ό L 𝕤 𝖈
        let 𝕱 : M∩D=∅:=by
          apply Finset.eq_empty_iff_forall_notMem.2
          intro c g
          let ⟨𝖌,𝕸⟩:=Ĳ.1 g
          rcases υ.1 (I.s ▸ 𝖌) with 𝖋|𝖊
          exacts [δ.1 𝕷 𝕸 (Ĳ.1 𝖋).2,δ.1 (ό L 𝕫 (λ e↦h (β (e ▸ 𝕦)))) 𝕸 (Ĳ.1 𝖊).2]
        let 𝖕:=(z D L (E D L ⟨u,𝕽 𝕧,Š.1 𝕷 𝕮⟩)
          (by simp [𝕱])).1
        simp [𝕱] at 𝖕
      let 𝕿 : w∉M:=by
        rw [← I]
        simp [show w∉P from λ h↦ò _ _ (𝕤.1 h),
          show w∉Q from λ h↦ò _ _ (𝕫.1 h)]
      refine ⟨by omega,λ a Z↦?_⟩
      by_cases 𝕰 : a=w
      · subst a
        let 𝖇 : G.N w∩Â w P=G.N w∩P:=by
          ext c
          simp only [Ã,κ]
          exact and_congr_right λ Y↦or_iff_right Y.ne.s
        let 𝖆 : G.N w∩Â w Q=G.N w∩Q:=by
          ext c
          simp only [Ã,κ]
          exact and_congr_right λ Y↦or_iff_right Y.ne.s
        let 𝕧 : G.N w∩A =
            (G.N w∩P)∪(G.N w∩Q):=by
          ext c
          simp only [Ã,υ]
          exact ⟨λ ⟨Y,g⟩↦(U c (ε.2 ⟨Y.ne.s,g⟩)).imp
              (λ h↦⟨Y,h⟩) (λ h↦⟨Y,h⟩),
            λ h↦h.e (λ ⟨Y,h⟩↦⟨Y,ο (𝕤.1 h)⟩)
              (λ ⟨Y,h⟩↦⟨Y,ο (𝕫.1 h)⟩)⟩
        let 𝖑:=𝕴 w (θ _ _)
        let 𝖐:=𝕳 w (θ _ _)
        rw [𝖇,if_pos (θ _ _)] at 𝖑
        rw [𝖆,if_pos (θ _ _)] at 𝖐
        rw [𝕧,ŷ (Disjoint.mono ŭ
          ŭ J),𝖑,𝖐,if_neg 𝕿]
      · rcases U a (ε.2 ⟨𝕰,Z⟩) with 𝕼|𝖄
        · rw [Ᾰ 𝕤 𝕭 𝕼,𝕴 a (η 𝕼)]
          simp [𝕰,𝕼]
        · rw [Ᾰ 𝕫 𝕭 𝖄,𝕳 a (η 𝖄)]
          simp [𝕰,𝖄]
    · let 𝕶 : ∀ w∈A,à G (A.D w):=λ w 𝕭↦not_not.1 λ h↦𝕩 ⟨w,𝕭,h⟩
      let 𝕱 : A=M:=by
        apply Finset.Subset.antisymm ?_ m
        by_contra h
        exact j ⟨A,⟨subset_rfl,g,i,𝕶,λ _ 𝕥 𝖁↦(𝖁 𝕥).e⟩,
          M,m,o,Finset.sdiff_nonempty.2 h,λ v _ 𝕥↦𝕥.e id
            (λ ⟨u,𝕧,𝖂,_⟩↦(𝖂 𝕧).e)⟩
      let 𝕾 : #A=2:=by rw [𝕱] at g ⊢;omega
      refine ⟨𝕱 ▸ 𝕾,λ a Z↦?_⟩
      let ⟨v,𝕥,𝖀⟩:=ŀ
        (show #({a} : Φ V) < #A by simp [𝕾])
      let 𝕵 : v≠a:=by simpa using 𝖀
      let 𝕨 : A={a,v}:=(ĺ
        (Ń.2 ⟨Z,ĳ.2 𝕥⟩)
        (by rw [𝕾,ϩ (Ġ 𝕵)])).s
      let 𝕻 : G.a a v:=by
        let ⟨c,g,𝕪⟩:=Ν (i a Z v 𝕥) (Ġ 𝕵)
        let 𝖉 : c=v:=(by simpa [𝕨] using g:c=a∨c=v).l 𝕪.ne.s
        exact 𝖉 ▸ 𝕪
      let 𝖙 : G.N a∩A={v}:=by
        ext c
        simp [𝕨,𝕻]
      simp [𝖙,← 𝕱,Z]
omit [Τ V] [Θ G.a] in
lemma ᾆ {A B : Φ V} {u a : V}
    (i : È G (A\B.erase a) u a) (g : u≠a) : ᾓ G A B a:=by
  let ⟨d,m,j⟩:=Ν i.s (Ġ g)
  exact ⟨d,(ζ.1 m).1,λ h↦(ζ.1 m).2
    (ε.2 ⟨j.ne.s,h⟩),j⟩
omit [Τ V] [Θ G.a] in
lemma Ŷ {A B : Φ V} {a : V} (j : à G A)
    (g : Ĩ G A B) (i : a∈B) : ᾓ G A B a↔ė G A a:=by
  constructor
  · rintro ⟨v,L,m,N⟩
    let ⟨c,R,w⟩:=g.į v L m
    have I : c=a:=by
      by_contra h
      exact w a i (È.adj (ε.2 ⟨λ e↦m (e.s ▸ R),L⟩)
        (ε.2 ⟨Ġ h,g.subset i⟩) N.s)
    subst c
    refine ⟨g.subset i,λ Q↦?_⟩
    have E:=Finset.card_erase_add_one i
    let ⟨d,z⟩:=ξ.1 (show 0 < #(B.erase a) by have:=g.card;omega)
    exact w d (ο z)
      (Q v (ε.2 ⟨N.ne.s,L⟩) d
        (ε.2 ⟨ν z,g.subset (ο z)⟩))
  · intro J
    by_contra Y
    have Q:=g.é a i
    have o : B.erase a⊆A.erase a:=Finset.erase_subset_erase _ g.subset
    have E:=Finset.card_erase_add_one i
    let ⟨d,z⟩:=ξ.1 (show 0 < #(B.erase a) by have:=g.card;omega)
    apply J.2 (ł d λ v L↦?_)
    by_cases m : v∈B
    · exact (Q d z v (ε.2 ⟨ν L,m⟩)).mono o
    · let ⟨c,R,M⟩:=Ϝ
        (j v (ο L) d (g.subset (ο z)))
        (ο z)
      have I : c≠a:=λ e↦Y (e ▸ ᾆ M (λ f↦m (f.s ▸ R)))
      refine ((Q d z c (ε.2 ⟨I,R⟩)).mono o).t (M.s.mono ?_)
      exact λ u U↦ε.2 ⟨λ e↦(ζ.1 U).2
        (e.s ▸ ε.2 ⟨Ġ I,i⟩),(ζ.1 U).1⟩
omit [Τ V] [Θ G.a] in
lemma 𝒮 {A M : Φ V} (j : à G A) (m : y∈A)
    (i : ∀ v∈A,(v=y∨z=Ö v)→ v∈M) (g : ϱ G A M) :
    ∃ B b,ķ G A y z B b:=by
  let ⟨B,U,E,𝕨,𝕧,𝕤,o⟩:=g
  let ⟨u,N⟩:=𝕤
  let ⟨b,Y,𝕥⟩:=Ϝ
    (j y m u (U.subset (ζ.1 N).1)) (ζ.1 N).1
  let R : b∈E:=by
    by_cases Q : b=y
    exacts [o b Y (α (i b (U.subset Y) (α Q))),o b Y (β (ᾆ 𝕥 (Ġ Q)))]
  let 𝕩:=Finset.card_erase_add_one R
  let 𝕦 : #(E.erase b)≤ 1:=by omega
  let L : u∈B.erase b:=ε.2
    ⟨λ e↦(ζ.1 N).2 (e.s ▸ R),(ζ.1 N).1⟩
  refine ⟨B,b,U,Y,𝕥.s,?_⟩
  have I (v : V) (J : v∈B.erase b) (h : ė G A v∨v=y∨z=Ö v) :
      v∈E.erase b:=ε.2 ⟨ν J,
    o v (ο J) (h.e
      (λ h↦β ((Ŷ j U (ο J)).2 h))
      (λ h↦α (i v (U.subset (ο J)) h)))⟩
  by_cases h : (E.erase b).O
  · let ⟨v,J⟩:=h
    refine ⟨Ö v,λ w Z g↦ω Ö (Finset.card_le_one.1 𝕦 v J w (I w Z g)),
      u,L,λ e↦(ζ.1 N).2 (ř e ▸ ο J)⟩
  · exact ⟨ę,λ w Z g↦(h ⟨w,I w Z g⟩).e,u,L,by simp⟩
omit [Τ V] in
lemma ῳ (C : Φ V) (y : V) (z : Ξ V)
    [DecidablePred (λ v↦v=y∨z=Ö v)] :
    #(C.filter (λ v↦v=y∨z=Ö v))≤ 2:=by
  cases z with
  | none =>
    refine (μ (t:={y}) λ v i↦?_).t (by simp)
    simpa using (φ.1 i).2
  | some g =>
    exact (μ (t:={y,g}) λ v i↦by
      let h:=(φ.1 i).2
      simpa [Option.some.injEq,eq_comm (a:=g)] using h).t (by simpa using Ÿ y ({g} : Φ V))
lemma ᾈ {C : Φ V} {v b : V}
    (g : #(G.N v∩C)=1) (i : b∈C) (h : G.a v b) :
    G.N v∩C={b} :=
  (ĺ (ĳ.2 (Ã.2 ⟨h,i⟩))
    (by rw [g,Ϫ])).s
end Fb
open Fa Fb
variable (ἀ : ć (Fintype.card V+#G.E))
    (ἁ : ø G x y z q) (ἂ : q≤ 4) (ἃ : ¬ Ô G x y q)
    (W : ā G x y z)
include ἀ ἁ ἂ ἃ W in
lemma ἄ : ∃ B b,ķ G W.C y z B b:=by
  let M:=W.C.F (λ v↦v=y∨z=Ö v)
  have L:=ī W
  have 𝕥:=ã W
  by_cases 𝕯 : ϱ G W.C M
  · exact 𝒮 𝕥 L (λ v Q h↦φ.2 ⟨Q,h⟩) 𝕯
  let ⟨𝕫,w⟩:=𝓖 W.C M (œ _ _)
    (ῳ W.C y z) ((𝓽 ἀ ἁ ἂ ἃ W).t (ϒ W.C _)) 𝕥 𝕯
  let ⟨m,U,g,J⟩ : ∃ m,z=Ö m∧m∈W.C∧m≠y:=by
    have Y : y∈M:=φ.2 ⟨L,α rfl⟩
    let ⟨v,Q,𝕪⟩:=ŀ
      (show #({y} : Φ V) < #M by simp [𝕫])
    have Z : v≠y:=by simpa using 𝕪
    exact ⟨v,(φ.1 Q).2.l Z,(φ.1 Q).1,Z⟩
  have 𝕧 : m∈M:=φ.2 ⟨g,β U⟩
  let ⟨b,j,E⟩:=Ν (𝕥 m g y L) J
  have 𝕤 : b≠y:=λ e↦Ἦ ἀ ἁ ἂ ἃ m U
      (λ f↦î W g (f.s ▸ W.À.Å)) J (e ▸ E.s)
  have 𝕬 : b∉M:=λ h↦(φ.1 h).2.e 𝕤
    (λ e↦E.ne.s (ř (e.s.t U)))
  have R : #(G.N m∩W.C)=1:=by simpa [𝕧] using w m g
  have 𝕭 : #(G.N b∩W.C)=2:=by simpa [𝕬] using w b j
  obtain ⟨c,𝕸,𝕴,o,-,𝕶⟩ :=
    (Ῐ ἀ ἁ ἂ ἃ W U g J j 𝕤
      (ᾈ R j E) 𝕭).2.2.2.2.2
  have 𝕵:c=y:=by grind
  subst c
  have I : G.a b y:=Ã.1
    (o.s ▸ η (Ŀ y)) |>.1
  have Y : y∈M:=φ.2 ⟨L,α rfl⟩
  have 𝕩 : #(G.N y∩W.C)=1:=by simpa [Y] using w y L
  have 𝕨:=ᾈ 𝕩 j I.s
  have 𝕦:=ᾈ R j E
  exfalso
  apply Ί ἀ ἁ ἂ ἃ W
  refine ⟨b,m,U,Finset.Subset.antisymm ?_ (Ń.2
    ⟨L,Ń.2 ⟨j,ĳ.2 g⟩⟩)⟩
  intro a 𝕷
  let ⟨p,𝕱⟩:=𝕥 y L a 𝕷
  exact Ŋ (C:={y,b,m}) (D:=λ d↦d∉W.C)
    (λ v Q u 𝕮↦by
      apply or_iff_not_imp_right.2
      intro 𝕰
      have i:=Ã.2 ⟨𝕮,not_not.1 𝕰⟩
      simp at Q
      rcases Q with rfl|rfl|rfl
      · rw [𝕨] at i
        exact η (κ.2 (α (σ.1 i)))
      · rw [o] at i
        rcases κ.1 i with rfl|h
        · simp
        · rw [σ] at h
          exact h ▸ θ _ _
      · rw [𝕦] at i
        exact η (κ.2 (α (σ.1 i))))
    p (by simp) (λ d 𝕳 𝕲↦𝕲 (𝕱 d 𝕳)) a p.end_mem_support
namespace Fb
omit [Τ V] [Δ V] [Θ G.a] in
lemma ὢ {A D E : Φ V} {u v w : V} {m n : ℕ}
    (p : Û G A u v m) (r : Û G D v w n) (g : ∀ a∈A,a∈D→ a=v)
    (j : A⊆E) (i : D⊆E) :
    Û G E u w (m+n):=by
  let ⟨P,Q,L,I⟩:=p
  let ⟨R,N,J,z⟩:=r
  let h:=ŝ Q N λ a o M↦g a (I a o) (z a M)
  refine ⟨P.p R,h.1,by rw [h.2.1,L,J],λ a o↦?_⟩
  exact ((Ϩ _ _).1 o).e (λ o↦j (I a o))
    λ o↦i (z a o)
omit [Τ V] [Θ G.a] in
lemma ῅ {A B : Φ V} {b u : V} (g : ķ G A y z B b)
    (i : u∈B) (h : È G (A.erase b) y u) : False:=by
  let o:=λ E ↦
    (ζ.1 g.ð.right_mem).2 (ε.2 ⟨(ν h.left_mem),E⟩)
  let ⟨c,I,j⟩:=g.Ñ.į y (ο h.left_mem) o
  by_cases m : c=b
  · exact j u i (m.s ▸ h)
  · apply j b g.è
    exact g.ð.s.mono λ a w↦ε.2
      ⟨λ e↦(ζ.1 w).2 (e.s ▸ ε.2 ⟨m,I⟩),
        (ζ.1 w).1⟩
omit [Τ V] [Θ G.a] in
lemma Ϛ {C B : Φ V} {b v : V} {e : Ξ V}
    (j : ∀ u∈B.erase b,(ė G C u∨u=y∨z=Ö u)→ e=Ö u)
    (i : v∈B) (h : v≠b) (g : e≠Ö v) :
    ¬ ė G C v∧v≠y∧z≠Ö v:=by grind
lemma Ἅ (g : W.ó=Ö t) :
    ė G W.C t:=by
  let m : Ď W.ñ W.À t∧ό z W.ñ t:=by
    simpa only [g] using W.ħ
  let ⟨L,w⟩:=m
  let o : G.a y t:=by rw [← γ,w.2.2.2.2.1];exact L.2.1
  let i:=Ù.2 (È.adj
    (ζ.2 ⟨Ħ y,W.À.Õ⟩)
    (ζ.2 ⟨Ħ t,L.Į⟩) o)
  rw [← W.İ] at i
  refine ⟨i,λ R↦?_⟩
  let ⟨u,I,J,j⟩ : ∃ u∈W.C,u≠y∧u≠t:=by
    let h:=W.ē t g
    let ⟨u,I,j⟩:=ŀ
      (show #({t} : Φ V) < #(W.C.filter (λ v↦v≠y∧z≠Ö v)) by
        simp only [Ϫ];omega)
    exact ⟨u,(φ.1 I).1,(φ.1 I).2.1,by simpa using j⟩
  let ⟨a,N,Q⟩:=Ν (R y (ε.2 ⟨o.ne,ī W⟩)
    u (ε.2 ⟨j,I⟩)) (Ġ J)
  let M : a∈W.ñ.T:=by rwa [← w.2.2.2.2.1,γ]
  let E : a∈W.À.T:=by
    rw [L.2.2.2.1]
    exact ε.2 ⟨ν N,M⟩
  exact î W (ο N) (W.À.Ä E)
lemma 𝓠 {B : Φ V} {b v : V}
    (g : ķ G W.C y z B b) (i : v∈B) (j : ¬ ė G W.C v) :
    G.N v∩W.C=G.N v∩B:=by
  ext w
  simp only [Ã]
  refine and_congr_right λ E↦⟨λ m↦?_,λ h↦g.Ñ.subset h⟩
  by_contra o
  exact j ((Ŷ (ã W) g.Ñ i).1 ⟨w,m,o,E⟩)
lemma ᾥ {B : Φ V} (g : B⊆W.C) :
    #B+1 < Fintype.card V:=by
  let ⟨t,m⟩:=ξ.1 (by have:=W.À.ç;omega:0 < #W.À.T)
  let i : x∉B:=λ i↦î W (g i) W.À.Å
  let j : t∉Â x B:=λ h↦(κ.1 h).e
    (λ e↦W.À.Ë (e ▸ m)) (λ h↦î W (g h) (W.À.Ä m))
  simpa [τ i] using Cb.Ý j
lemma 𝒵 {B : Φ V} (v : (B : ς V)) :
    (G.I (B : ς V)).d v=#(G.N v.1∩B):=by
  rw [← Λ]
  refine Finset.card_bij (λ w _↦w.1) (λ w g↦?_) (λ _ _ _ _ h↦ψ h) ?_
  · simp_all
  · simp_all
end Fb
include ἀ W in
lemma Ἥ {B K : Φ V} {b : V} (j : ķ G W.C y z B b)
    (e : Ξ V) {n : ℕ} (Q : 1≤ n) (M : n≤ 4) (hK : ý K B)
    (g : ∃ u∈B.erase b,∃ k∈K,G.a u k)
    (o : ∃ u∈B.erase b,e≠Ö u)
    (L : ∀ v∈B.erase b,e≠Ö v→ n+1≤ #(G.N v∩B) +
      if (G.N v∩K).O then 1 else 0) :
    ∃ a d,2≤ a∧(d=1∨d=2) ∧
      ∀ i : ä n,∃ k∈K,Û G (Â k B) k b (a+i.1*d):=by
  let I:=G.I (B : ς V)
  let Z : Φ (B : ς V):=Υ.F λ v↦(G.N v.1∩K).O
  let 𝕯 (v : (B : ς V)) : v∈Z↔∃ k∈K,G.a v.1 k:=by simp [Z,Finset.Nonempty];grind
  let J:=Ķ I Z;let r : (B : ς V):=⟨b,j.è⟩
  let U : ą J ę (Ö r) := Cb.ġ Z j.è j.Ñ.card j.Ñ.ã λ w 𝕲 v R↦by
    by_cases 𝕥 : w=b
    · subst w;let ⟨u,𝕨,k,Y,𝕮⟩:=g
      exact ⟨u,𝕨,β ⟨ο 𝕨,(𝕯 _).2 ⟨k,Y,𝕮⟩⟩,j.Ñ.é b 𝕲 u 𝕨 v R⟩
    · let 𝕳:=ε.2 ⟨Ġ 𝕥,j.è⟩
      exact ⟨b,𝕳,α rfl,j.Ñ.é w 𝕲 b 𝕳 v R⟩
  have : #J.E≤ #G.E:=Cb.Ň (λ k Y↦δ.1 hK Y) (λ v h↦(𝕯 v).1 h)
  have:=ᾥ W j.Ñ.subset
  let ⟨𝕴,𝕤⟩:=Cb.Ğ (W:=(B : ς V)) ū e
  let 𝕶 : ø J ę (Ö r) (𝕴.map some) n:=⟨Q,U,
    let ⟨v,R,𝕷⟩:=o;⟨Ö ⟨v,ο R⟩,by simp,by simpa [r] using ν R,λ h↦𝕷 ((𝕤 _).1 (Cb.ü.1 h))⟩,
    by rintro (_|v) R 𝕦 𝕧
       · exact (R rfl).e
       · rw [show J.d (Ö v)=I.d v+if v∈Z then 1 else 0 from 𝔃 Z v,𝒵]
         rw [ite_congr (propext (show v∈Z↔(G.N v.1∩K).O by grind)) (λ _↦rfl) (λ _↦rfl)]
         exact L v.1 (ε.2 ⟨λ h↦𝕦 (ω Ö (ψ h)),v.2⟩) λ h↦𝕧 (Cb.ü.2 ((𝕤 _).2 h))⟩
  let ⟨a,d,𝕮,𝕸,𝕵⟩:=ἀ _ J ę (Ö r) (𝕴.map some) n M (by simp;omega) 𝕶
  refine ⟨a,d,𝕮,𝕸,λ i↦?_⟩
  let ⟨p,𝕪,𝕩⟩:=𝕵 i;obtain ⟨v,R,m,𝕫,𝕬,-⟩:=Ἣ 𝕪;let ⟨k,Y,𝕭⟩:=(𝕯 v).1 R
  obtain ⟨P,𝕹,𝕱,-,𝕰⟩:=Ϟ (G:=G) (B : ς V) 𝕫
  exact ⟨k,Y,(Û.cons 𝕭.s ⟨P,𝕹,𝕱,𝕰⟩ (δ.1 hK Y)).len (𝕬.s.t 𝕩)⟩
namespace Fb
omit [Τ V] [Θ G.a] in
lemma ϴ {B K A : Φ V}
    {b : V} (j : B⊆A)
    (g : ý K A) {n a d : ℕ}
    (o : ∀ i : ä n,∃ k∈K,Û G (Â k B) k b (a+i.1*d))
    (r : ℕ) (m : Û G (A\B.erase b) b y r) :
    ∀ i : ä n,∃ k∈K,Û G (Â k A) k y (a+r+i.1*d):=by
  intro i
  let ⟨k,E,J⟩:=o i
  refine ⟨k,E,(ὢ J m ?_ (Finset.insert_subset_insert k j)
    (ἕ.t (Ἳ _ _))).len (by omega)⟩
  intro v I w
  let z:=(κ.1 I).l
    (λ e↦δ.1 g E (e ▸ (ζ.1 w).1))
  exact Classical.byContradiction λ h↦(ζ.1 w).2 (ε.2 ⟨h,z⟩)
lemma Β :
    ý W.À.Á W.C :=
  δ.2 λ _ h g↦î W g h
lemma ὖ (g : v∈W.À.Á) :
    ∃ a,Û G W.À.Á x v a:=by
  rcases Æ.Ì.1 g with rfl|h|j
  · exact ⟨0,Û.nil W.À.Å⟩
  · let m : 0 < W.À.Ó:=by
      cases hk : W.À.Ç
      · rw [(W.À.shape1 hk).1] at h
        exact (Ś _ h).e
      · rw [W.À.ell_t2 hk];have:=W.À.ç;omega
      · rw [W.À.ell_t3 hk];exact ξ.2 ⟨v,h⟩
    obtain ⟨a,d,-,-,i⟩:=὞ W.À
    exact ⟨_,i v h ⟨0,m⟩⟩
  · obtain ⟨a,d,-,-,i⟩:=Ὗ W.À
    exact ⟨_,i v j ⟨0,by omega⟩⟩
lemma ὺ {B : Φ V} {b v : V}
    (h : ķ G W.C y z B b) (g : v∈B) (i : ¬ ė G W.C v) :
    G.d v=#(G.N v∩B)+#(G.N v∩W.À.Á):=by
  rw [ϳ W (h.Ñ.subset g),𝓠 W h g i]
lemma ᾴ (g : B⊆W.C)
 (hK : K⊆W.À.Á) : ý K B :=
  Disjoint.mono hK g (Β W)
include ἀ ἁ ἂ ἃ W in
lemma 𝓏 {B : Φ V} {b : V} (g : ķ G W.C y z B b) :
    ∀ u∈B.erase b,∀ t∈W.À.T,¬ G.a u t:=by
  intro u Z t 𝕤 h
  let ⟨e,𝕩,o⟩:=g.đ
  let 𝕦:=W.h_ell_le_tight ἃ
    (β ⟨u,g.Ñ.subset (ο Z),t,𝕤,h⟩)
  let J:=Disjoint.mono W.À.Ä subset_rfl (Β W)
  let 𝕮:=ἁ.1
  let ⟨a,d,𝕯,𝕫,𝕭⟩:=Ἥ ἀ W g e
    (n:=q - W.À.Ó) (by omega) (by omega) (Disjoint.mono_right g.Ñ.subset J)
    ⟨u,Z,t,𝕤,h⟩ o (λ v Y Q↦by
      let j:=ο Y
      let E:=g.Ñ.subset j
      let ⟨i,w,L⟩:=Ϛ 𝕩 j (ν Y) Q
      let m : W.ó≠Ö v:=λ h↦i (Ἅ W h)
      let 𝕪:=ἁ.2.2.2 v (λ e↦î W E (e.s ▸ W.À.Å)) w L
      let I:=ὺ W g j i
      let ⟨𝕥,R⟩:=W.ÿ v (î W E) w m
      split
      · omega
      · rename_i 𝕧
        let 𝕨 : #(G.N v∩W.À.Á)≠W.À.Ó+1:=by
          intro U
          let ⟨k,J,M⟩:=R U
          exact 𝕧 ⟨k,Ã.2 ⟨M,J⟩⟩
        omega)
  let ⟨r,𝕬⟩:=Χ g.ð
  let R:=Ἆ W (n:=q - W.À.Ó) (b:=a+r) (by omega) (by omega) 𝕫
    (ϴ g.Ñ.subset J 𝕭 r 𝕬)
  exact ἃ ((show W.À.Ó+1+(q - W.À.Ó) - 1=q by omega) ▸ R)
def Ω (G : Γ V) (B K : Φ V) (b : V)
    [DecidablePred (λ k↦∃ u∈B.erase b,G.a u k)] : Φ V :=
  K.filter λ k↦∃ u∈B.erase b,G.a u k
lemma 𝓡 {b : V} {P : Φ V}
    (i : b∈W.C) (g : Ŕ G W.C b P) :
    ∃ k∈W.À.Á,∃ u∈P,G.a k u:=by
  let ⟨v,z⟩:=g.2.1
  let I : x∉P:=λ h↦î W (ο (g.1 h)) W.À.Å
  let o : x≠b:=λ e↦î W i (e ▸ W.À.Å)
  let ⟨u,m,J⟩:=Ϝ ((Ð.1 W.hK).2 b x (by simpa using o)
    v (by simpa using ν (g.1 z))) z
  let ⟨k,E,j⟩:=Ν J.s (λ e↦I (e ▸ m))
  refine ⟨k,(Ŝ W (ο (g.1 m)) j).l ?_,u,m,j.s⟩
  exact λ h↦(λ w↦(ζ.1 E).2 (ε.2 ⟨j.ne.s,w⟩)) (g.2.2.2 u m k (ε.2
    ⟨ν (ζ.1 E).1,h⟩) j)
include ἀ ἁ ἂ ἃ W in
lemma 𝓰 {B : Φ V} {b : V} (g : ķ G W.C y z B b)
    (m : ∀ u∈B.erase b,∀ k∈W.À.Á,¬ G.a u k) : False:=by
  let ⟨e,𝖇,u,𝕳,𝕻⟩:=g.đ
  let I:=ο 𝕳
  let 𝕼:=ε.2 ⟨ν 𝕳,g.Ñ.subset I⟩
  obtain ⟨P,𝕫,U⟩:=ϖ 𝕼
  let 𝕯 : b∉P:=λ h↦ò _ _ (U.1 h)
  let 𝖁 : ∀ a∈P,∀ v∈W.C,G.a a v→ v∈P∨v=b:=λ a 𝕵 v o 𝖃↦by
    by_cases h : v=b
    exacts [β h,α (U.2.2.2 a 𝕵 v (ε.2 ⟨h,o⟩) 𝖃)]
  let ⟨r,R,𝖈,𝖄,𝕰⟩:=Χ g.ð
  let 𝕱 : ∀ a∈R.S,a∈W.C:=λ a 𝕵↦(ζ.1 (𝕰 a 𝕵)).1
  let ⟨k,𝕴,v,o,𝕿⟩:=𝓡 W (g.Ñ.subset g.è) U
  let 𝖍 : È G (Â k P) k u :=
    (È.adj (θ _ _) (η o) 𝕿).t
      ((U.2.2.1 v o u 𝕫).mono (Ἳ _ _))
  let ⟨c,𝕧,𝕤⟩:=Ϝ 𝖍 I
  let 𝖀 : k∉B:=λ h↦î W (g.Ñ.subset h) 𝕴
  let 𝕭 : c≠k:=λ h↦𝖀 (h ▸ 𝕧)
  let 𝖂:=(κ.1 (ζ.1 𝕤.right_mem).1).l 𝕭
  let M : c≠b:=λ h↦𝕯 (h ▸ 𝖂)
  let 𝕮 : e=Ö c:=by
    by_contra 𝕾
    obtain ⟨J,-,-⟩:=Ϛ 𝖇 𝕧 M 𝕾
    let ⟨w,L,𝕥⟩:=Ν 𝕤.s 𝕭
    rcases κ.1 (ζ.1 L).1 with rfl|𝕺
    · exact m c (ε.2 ⟨M,𝕧⟩) _ 𝕴 𝕥
    · exact J ((Ŷ (ã W) g.Ñ 𝕧).1
        ⟨w,ο (U.1 𝕺),(λ h↦(ζ.1 L).2 (ε.2 ⟨𝕥.ne.s,h⟩)),𝕥⟩)
  let 𝕪 : u≠c:=λ h↦𝕻 (h.s ▸ 𝕮)
  let 𝕦 : 2 < #B:=by
    let 𝖋 : ({u,c,b} : Φ V)⊆B:=Ń.2
      ⟨I,Ń.2 ⟨𝕧,ĳ.2 g.è⟩⟩
    let 𝖎:=μ 𝖋
    rw [τ (by simpa using And.intro 𝕪 (ν 𝕳)),
      ϩ M] at 𝖎
    omega
  let Z:=Ε M 𝕦
    (λ w L↦(g.Ñ.é w L).ì le_sup_left) 𝕧 g.è
  let ⟨a,d,𝕵,𝖏,N⟩:=Cb.ô (ἀ.toAt ἂ) B 𝕧 g.è ę ἁ.1
    Z (by have:=ᾥ W g.Ñ.subset;omega)
    (λ w L 𝕹 𝕨 _↦by
      let 𝕸 : e≠Ö w:=λ f↦𝕹 (ř (f.s.t 𝕮))
      let ⟨J,𝕷,𝕶⟩:=Ϛ 𝖇 L 𝕨 𝕸
      let 𝕩:=g.Ñ.subset L
      refine ⟨ἁ.2.2.2 w (λ e↦î W 𝕩 (e.s ▸ W.À.Å)) 𝕷 𝕶,
        λ v o↦?_⟩
      rcases Ŝ W 𝕩 o with Y|Y
      · by_contra h
        exact J ((Ŷ (ã W) g.Ñ L).1 ⟨v,Y,h,o⟩)
      · exact (m w (ε.2 ⟨𝕨,L⟩) v Y o).e)
    ⟨u,I,𝕪,ν 𝕳,by simp⟩
  let ⟨j,𝖑⟩:=Χ 𝕤
  let ⟨i,𝖒⟩:=ὖ W 𝕴
  let 𝖐 : Û G ((W.À.Á∪P)\B.D c) x c (i+j) :=
    ὢ 𝖒 𝖑 (λ v o h↦(κ.1 (ζ.1 h).1).r
      (λ h↦î W (ο (U.1 h)) o))
      (λ v o↦ζ.2 ⟨Ĺ _ o,
        λ h↦î W (g.Ñ.subset (ο h)) o⟩)
      (λ v o↦ζ.2 ⟨(κ.1 (ζ.1 o).1).e
        (λ e↦Ĺ _ (e.s ▸ 𝕴)) (Ŏ _),
        (ζ.1 o).2⟩)
  refine ἃ ⟨i+j+a+r,d,by omega,𝖏,λ l↦?_⟩
  let ⟨p,𝖌,𝕽,𝕬⟩:=N l
  let ⟨Q,𝖅,𝖆,𝕲⟩:=𝖐
  let 𝖊:=ŝ 𝖅 𝖌 λ v o E↦by
    by_contra h
    exact (ζ.1 (𝕲 v o)).2 (ε.2 ⟨h,𝕬 v E⟩)
  let 𝖉:=ŝ 𝖊.1 𝖈 λ v o E↦by
    rcases (Ϩ _ _).1 o with h|h
    · exact ((υ.1 (ζ.1 (𝕲 v h)).1).e
        (î W (𝕱 v E)) ((Ὧ 𝕯 (λ h↦῅ g I ((U.2.2.1 y h u 𝕫).mono U.1)) 𝖁 𝖈 𝕱) v E)).e
    · by_contra 𝕾
      exact (ζ.1 (𝕰 v E)).2 (ε.2 ⟨𝕾,𝕬 v h⟩)
  exact ⟨(Q.p p).p R,𝖉.1,by rw [𝖉.2.1,𝖊.2.1,𝖆,𝕽,𝖄];omega⟩
lemma 𝓜 {B : Φ V} {b : V}
    (m : ∀ u∈B.erase b,∀ t∈W.À.T,¬ G.a u t) {u k : V}
    (i : u∈B.erase b) (j : k∈W.À.Á) (g : G.a u k) :
    k=x∨k∈W.À.S :=
  (Æ.Ì.1 j).e α λ h↦β (h.r λ o↦m u i k o g)
include ἀ ἁ ἂ ἃ W in
lemma 𝓱 {B : Φ V} {b k : V} (m : ķ G W.C y z B b)
    (o : k∈W.À.Á) (E : ∃ u∈B.erase b,G.a u k)
    (g : ∀ u∈B.erase b,∀ w∈W.À.Á,G.a u w→ w=k) : False:=by
  let ⟨e,𝕪,M⟩:=m.đ
  let I : ({k} : Φ V)⊆W.À.Á:=ĳ.2 o
  let ⟨a,d,𝕭,𝕫,𝕯⟩:=Ἥ ἀ W m e ἁ.1 ἂ
    (ᾴ W m.Ñ.subset I) (by simpa using E) M (λ u 𝕦 𝕥↦by
      let J:=ο 𝕦
      let ⟨R,𝕤,Z⟩:=Ϛ 𝕪 J (ν 𝕦) 𝕥
      let 𝕧:=ἁ.2.2.2 u (λ e↦î W (m.Ñ.subset J) (e.s ▸ W.À.Å)) 𝕤 Z
      let Y:=ὺ W m J R
      let 𝕨 : G.N u∩W.À.Á⊆G.N u∩{k}:=by
        intro v Q
        let ⟨U,Q⟩:=Ã.1 Q
        exact Ã.2 ⟨U,σ.2 (g u 𝕦 v Q U)⟩
      split
      · let L:=(μ 𝕨).t (μ ŭ)
        simp only [Ϫ] at L
        omega
      · rename_i h
        let 𝕬:=μ 𝕨
        rw [Ŵ.1 h,ϫ] at 𝕬
        omega)
  let ⟨r,𝕮⟩:=Χ m.ð
  let ⟨i,𝕰⟩:=ὖ W o
  let 𝕩:=Ų (p:=1) (n:=q) (a:=i) (b:=a+r) (d:=1) (e:=d)
    le_rfl ἁ.1 (by omega) (α rfl) 𝕫 (λ j↦by
      let ⟨v,Q,h⟩:=(ϴ m.Ñ.subset (Disjoint.mono_left I (Β W)) 𝕯 r 𝕮) j
      obtain rfl:=σ.1 Q
      exact ⟨v,h,λ l↦by simpa [show l.1=0 by omega] using 𝕰⟩) (Β W)
  exact ἃ ((by omega:1+q - 1=q) ▸ 𝕩)
end Fb
include ἀ ἁ ἂ ἃ W in
lemma Ϣ {B : Φ V} {b : V} (g : ķ G W.C y z B b) :
    (∀ u∈B.erase b,∀ t∈W.À.T,¬ G.a u t) ∧
    (∀ u∈B.erase b,∀ k∈W.À.Á,G.a u k→ k=x∨k∈W.À.S) ∧
    2≤ #(Ω G B (Â x W.À.S) b):=by
  let J:=𝓏 ἀ ἁ ἂ ἃ W g
  let I:=λ u j k m i↦𝓜 W J (u:=u) (k:=k) j m i
  refine ⟨J,I,?_⟩
  let K:=Ω G B (Â x W.À.S) b
  have hm {k : V} : k∈K↔(k=x∨k∈W.À.S)∧∃ u∈B.D b,G.a u k:=by
    simp only [K,Ω,φ,κ]
  change 2≤ #K
  by_contra Q
  let M : #K≤ 1:=by omega
  by_cases o : K.O
  · let ⟨k,m⟩:=o
    let ⟨E,N⟩:=hm.1 m
    let w:=E.e (λ e↦e.s ▸ W.À.Å)
      (λ h↦W.À.É h)
    exact 𝓱 ἀ ἁ ἂ ἃ W g w N (λ u j v L i ↦
      Finset.card_le_one.1 M v (hm.2 ⟨I u j v L i,u,j,i⟩) k m)
  · exact 𝓰 ἀ ἁ ἂ ἃ W g (λ u j k m i ↦
      o ⟨k,hm.2 ⟨I u j k m i,u,j,i⟩⟩)
include ἀ ἁ ἂ ἃ W in
lemma 𝓥 : W.À.Ç≠.t1:=by
  intro g
  let ⟨B,b,i⟩:=ἄ ἀ ἁ ἂ ἃ W
  let h:=(Ϣ ἀ ἁ ἂ ἃ W i).2.2
  rw [(W.À.shape1 g).1] at h
  let m:=ϒ (Â x (∅ : Φ V)) (λ k↦∃ u∈B.erase b,G.a u k)
  let j : #(Â x (∅ : Φ V))=1:=by simp
  unfold Ω at h
  omega
namespace Fb
lemma Ἂ {B : Φ V} {b : V}
    (h : 2≤ #(Ω G B (Â x W.À.S) b)) :
    ∃ u∈B.erase b,∃ s∈W.À.S,G.a u s:=by
  by_contra o
  let g : Ω G B (Â x W.À.S) b⊆{x}:=by
    intro k i
    let ⟨i,u,m,j⟩:=φ.1 i
    exact σ.2 ((κ.1 i).r
      λ g↦o ⟨u,m,k,g,j⟩)
  let w:=μ g
  simp only [Ϫ] at w
  omega
lemma ᾜ {B : Φ V} {b v : V}
    (E : ķ G W.C y z B b) (m : v∈B.erase b) (g : ¬ ė G W.C v)
    (o : ∀ t∈W.À.T,¬ G.a v t) {loss : ℕ} (j : 1≤ loss)
    (i : #(G.N v∩W.À.Á)≤ loss+1) :
    G.d v≤ #(G.N v∩B) +
      (if (G.N v∩W.À.S).O then 1 else 0)+loss:=by
  rw [ὺ W E (ο m) g]
  split
  · omega
  · rename_i Q
    let M : G.N v∩W.À.Á⊆{x}:=by
      intro w J
      let ⟨I,J⟩:=Ã.1 J
      rcases Æ.Ì.1 J with h|h|h
      · exact σ.2 h
      · exact (Q ⟨w,Ã.2 ⟨I,h⟩⟩).e
      · exact (o w h I).e
    let L:=μ M
    simp only [Ϫ] at L
    omega
lemma ᾚ : W.À.Ç=W.ñ.Ç:=by
  cases h : W.ó with
  | none =>
    let g:=W.ħ
    simp [h] at g
    rw [g.1]
  | some v =>
    let g : Ď W.ñ W.À v∧ό z W.ñ v:=by
      simpa [h] using W.ħ
    exact g.1.2.2.1.t g.1.1.s
end Fb
include ἀ ἁ ἂ ἃ W in
lemma 𝓦 : W.À.Ç≠.t2:=by
  intro z
  let Y:=(ᾚ W).s.t z
  let M : ∀ H : Æ G x y,2≤ H.Ç.rank :=
    λ H↦(by decide:2≤ ľ.t2.rank).t (W.æ.1.rank_ge Y H)
  let ⟨B,b,w⟩:=ἄ ἀ ἁ ἂ ἃ W
  let ⟨𝕫,𝕦,𝕤⟩:=Ϣ ἀ ἁ ἂ ἃ W w
  let ⟨e,𝕧,I⟩:=w.đ
  let Z:=W.À.shape2 z
  let 𝕯:=ŧ ἀ ἁ ἂ ἃ
  let Q:=Disjoint.mono_left W.À.É (Β W)
  let ⟨a,d,𝕰,𝕩,𝕮⟩:=Ἥ ἀ W w e (n:=q - 1) (by omega)
    (by omega) (Disjoint.mono_right w.Ñ.subset Q) (Ἂ W 𝕤) I (λ v E U↦by
      let L:=ο E
      let V:=w.Ñ.subset L
      let ⟨𝕪,J,R⟩:=Ϛ 𝕧 L (ν E) U
      let 𝕨:=ἁ.2.2.2 v (λ e↦î W V (e.s ▸ W.À.Å)) J R
      let o : #(G.N v∩W.À.Á)≤ 1+1:=by
        by_cases 𝕥 : G.a x v
        · let g : G.N v∩W.À.Á⊆{x}:=by
            intro k h
            let ⟨m,h⟩:=Ã.1 h
            exact σ.2 ((𝕦 v E k h m).r λ z ↦
              Ρ M W.À.Ü 𝕥 (Z.2.2.1 k z) m J
                (λ e↦W.À.Ø (e ▸ z)))
          exact (μ g).t (by simp)
        · let g : G.N v∩W.À.Á⊆W.À.S:=by
            intro k h
            let ⟨m,h⟩:=Ã.1 h
            exact (𝕦 v E k h m).l λ e↦𝕥 (e ▸ m.s)
          exact (μ g).t (by omega)
      let h:=ᾜ W w E 𝕪 (𝕫 v E) le_rfl o
      omega)
  let ⟨r,𝕬⟩:=Χ w.ð
  let 𝕭:=ϴ w.Ñ.subset Q 𝕮 r 𝕬
  let h:=Ų (A:=W.À.Á) (B:=W.C) (p:=2) (n:=q - 1) (a:=1)
    (b:=a+r) (d:=2) (e:=d) (by omega) (by omega) (by omega) (β rfl) 𝕩
    (λ j↦by
      let ⟨s,Q,h⟩:=𝕭 j
      refine ⟨s,h,λ i↦Ἡ W.À z Q _ ?_⟩
      rcases Ō i with rfl|rfl
      · exact θ _ _
      · refine η (Ĵ.2 ⟨by decide,?_⟩)
        have:=W.À.ç
        rw [W.À.ell_t2 z]
        change 3≤ #W.À.T+2
        omega) (Β W)
  exact ἃ ((show 2+(q - 1) - 1=q by omega) ▸ h)
namespace Fb
include ἀ ἁ ἂ ἃ W in
lemma ὅ {B : Φ V} {b : V} (g : ķ G W.C y z B b)
    {loss : ℕ} (j : 1≤ loss) (o : loss < q) (m : W.À.Ó≤ loss+1) :
    ∃ a d,2≤ a∧(d=1∨d=2) ∧
      ∀ i : ä (q - loss),∃ s∈W.À.S,Û G (Â s B) s b (a+i.1*d):=by
  obtain ⟨𝕨,-,U⟩:=Ϣ ἀ ἁ ἂ ἃ W g
  let ⟨e,𝕦,E⟩:=g.đ
  refine Ἥ ἀ W g e (by omega) (by omega)
    (ᾴ W g.Ñ.subset W.À.É) (Ἂ W U) E ?_
  intro v M R
  let L:=ο M
  let J:=g.Ñ.subset L
  let ⟨Z,I,Q⟩:=Ϛ 𝕦 L (ν M) R
  let 𝕧:=ἁ.2.2.2 v (λ e↦î W J (e.s ▸ W.À.Å)) I Q
  let 𝕤:=λ h↦Z (Ἅ W h)
  let ⟨𝕥,Y⟩:=W.ÿ v (î W J) I 𝕤
  let w : #(G.N v∩W.À.Á)≤ W.À.Ó:=by grind
  let 𝕩:=ᾜ W g M Z (𝕨 v M) j (w.t m)
  omega
omit [Τ V] [Θ G.a] in
lemma ῼ {C B : Φ V} {b v : V} (g : ķ G C y z B b)
    (j : v∉B) (i : v≠y) (h : à G (C.erase v)) :
    ∃ r,Û G ((C.erase v)\B.erase b) b y r:=by
  let ⟨c,I,o⟩:=Ϝ
    (h y (ε.2 ⟨Ġ i,((ζ.1 g.ð.right_mem).1)⟩) b
      (ε.2 ⟨λ e↦j (e ▸ g.è),g.Ñ.subset g.è⟩)) g.è
  have E : c=b:=by
    by_contra w
    apply ῅ g I (o.mono ?_)
    exact λ u m↦ε.2 ⟨λ e↦(ζ.1 m).2
      (e.s ▸ ε.2 ⟨Ġ w,g.è⟩),
      ο (ζ.1 m).1⟩
  subst c
  exact Χ o.s
end Fb
include ἀ ἁ ἂ ἃ W in
lemma ἱ : W.À.Ç=.t3∧W.À.Ó=1:=by
  let m : W.À.Ç=.t3:=by
    cases h : W.À.Ç
    · exact ((𝓥 ἀ ἁ ἂ ἃ W) h).e
    · exact ((𝓦 ἀ ἁ ἂ ἃ W) h).e
    · rfl
  refine ⟨m,?_⟩
  let ⟨B,b,i⟩:=ἄ ἀ ἁ ἂ ἃ W
  let ⟨u,L,s,w,o⟩:=Ἂ W
    (Ϣ ἀ ἁ ἂ ἃ W i).2.2
  let g:=W.À.ell_t3 m ▸ ξ.2 ⟨s,w⟩
  let j:=W.h_ell_le ἃ
  by_contra z
  let ⟨a,d,M,E,J⟩:=ὅ ἀ ἁ ἂ ἃ W i
    (loss:=W.À.Ó - 1) (by omega) (by omega) (by omega)
  let ⟨r,I⟩:=Χ i.ð
  let h:=὎ W (n:=q - (W.À.Ó - 1)) (b:=a+r) (by omega) g E
    (ϴ i.Ñ.subset (Disjoint.mono_left W.À.É (Β W)) J r I)
  exact ἃ ((show W.À.Ó+(q - (W.À.Ó - 1)) - 1=q by omega) ▸ h)
namespace Fb
include ἀ ἁ ἂ ἃ W in
lemma ᾽ {v s : V} (z : v∈W.C) (m : v≠y)
    (g : ¬ ė G W.C v) (I : W.À.S={s}) (o : ∃ t∈W.À.T,G.a v t)
    (d : ℕ) (E : d=1∨d=2)
    (J : ∀ i : ä 2,Û G (Â v W.À.Á) x s (2+i.1*d)) : False:=by
  have 𝕭:=ŧ ἀ ἁ ἂ ἃ
  have 𝕥:=(ἱ ἀ ἁ ἂ ἃ W).2
  let ⟨B,b,N⟩:=ἄ ἀ ἁ ἂ ἃ W
  have L : v∉B:=by
    intro L
    by_cases U : v=b
    · subst v
      exact g ((Ŷ (ã W) N.Ñ N.è).1
        (ᾆ N.ð.s (Ġ m)))
    · let ⟨t,o,𝕤⟩:=o
      exact ((Ϣ ἀ ἁ ἂ ἃ W N).1) v (ε.2 ⟨U,L⟩) t o 𝕤
  let ⟨r,𝕫⟩:=ῼ N L m (by
    by_contra 𝕨
    exact g ⟨z,𝕨⟩)
  let ⟨a,e,𝕮,𝕪,𝕬⟩:=ὅ ἀ ἁ ἂ ἃ W N
    (loss:=1) le_rfl (by omega) (by omega)
  have Y : ý (Â v W.À.Á) (W.C.D v):=by
    refine δ.2 λ u R Q↦?_
    exact (κ.1 R).e (ν Q)
      (î W (ο Q))
  have M : B⊆W.C.D v:=λ u R ↦
    ε.2 ⟨λ e↦L (e ▸ R),N.Ñ.subset R⟩
  have Z : ý W.À.S (W.C.D v):=Disjoint.mono
    W.À.É (ú _ _) (Β W)
  have 𝕩:=Ų (p:=2) (n:=q - 1) (a:=2) (b:=a+r) (d:=d) (e:=e)
    (by omega) (by omega) (by omega) E 𝕪
    (λ j↦by
      let ⟨w,𝕧,h⟩:=(ϴ M Z 𝕬 r 𝕫) j
      have 𝕦 : w=s:=σ.1 (I ▸ 𝕧)
      subst w
      exact ⟨s,h,J⟩) Y
  exact ἃ ((show 2+(q - 1) - 1=q by omega) ▸ 𝕩)
end Fb
include ἀ ἁ ἂ ἃ W in
lemma 𝓾 (m : v∈W.C) (j : v≠y) (_hvz : z≠Ö v)
 (g : ¬ ė G W.C v) :
    #(G.N v∩W.À.T)≤ 1 ∧
      ((∃ s∈W.À.S,G.a v s)→ ∀ t∈W.À.T,¬ G.a v t):=by
  let ⟨𝕭,Z⟩:=ἱ ἀ ἁ ἂ ἃ W
  let ⟨s,𝕤⟩:=Finset.card_eq_one.1 ((W.À.ell_t3 𝕭).s.t Z)
  have I:=𝕤.s ▸ Ŀ s
  have o:=W.À.shape3 𝕭
  have Q:=î W m
  have two (t : V) (w : t∈W.À.T) : Û G (Â v W.À.Á) x s 2:=by
    have h:=(Û.edge (o.2.2.1 t w)).c (o.2.2.2.2.2 s I t w).s
      (by simp [show s≠x from λ e↦W.À.Ò (e ▸ I),
        show s≠t from λ e↦δ.1 W.À.â I (e.s ▸ w)])
    apply h.mono
    simp [Ń,W.À.Å,W.À.Ä w,
      W.À.É I]
  constructor
  · by_contra 𝕰
    let ⟨t,w,u,L,𝕯⟩:=ĭ.1 (show 1 < #(G.N v∩W.À.T) by omega)
    let ⟨E,w⟩:=Ã.1 w
    let ⟨J,L⟩:=Ã.1 L
    have 𝕨:=W.À.Ä w
    have 𝕧:=W.À.Ä L
    have M : v≠x:=λ e↦Q (e.s ▸ W.À.Å)
    have Y:=E.ne
    have 𝕫:=J.ne
    have 𝕬 : u≠x:=λ e↦W.À.Ë (e ▸ L)
    have U : s≠t:=λ e↦δ.1 W.À.â I (e.s ▸ w)
    have 𝕪 : s≠u:=λ e↦δ.1 W.À.â I (e.s ▸ L)
    have R : s≠x:=λ e↦W.À.Ò (e ▸ I)
    have 𝕩 : s≠v:=λ e↦Q (e ▸ W.À.É I)
    apply ᾽ ἀ ἁ ἂ ἃ W m j g 𝕤 ⟨t,w,E⟩ 2 (β rfl)
    intro i
    rcases Ō i with rfl|rfl
    · exact two t w
    · have p:=(Û.edge (o.2.2.1 t w)).c E.s (by simp [M,Y])
      have 𝕦:=p.c J (by grind)
      have 𝕥:=𝕦.c (o.2.2.2.2.2 s I u L).s (by simp [𝕪,𝕩,R,U])
      exact 𝕥.mono (by simp [Ń,𝕨,𝕧,W.À.Å,
        W.À.É I])
  · rintro ⟨u,L,J⟩ t w E
    have 𝕮 : u=s:=σ.1 (𝕤 ▸ L)
    subst u
    have M : v≠x:=λ e↦Q (e.s ▸ W.À.Å)
    have R : s≠x:=λ e↦W.À.Ò (e ▸ I)
    have U : s≠t:=λ e↦δ.1 W.À.â I (e.s ▸ w)
    apply ᾽ ἀ ἁ ἂ ἃ W m j g 𝕤 ⟨t,w,E⟩ 1 (α rfl)
    intro i
    rcases Ō i with rfl|rfl
    · exact two t w
    · have p:=(Û.edge (o.2.2.1 t w)).c E.s (by simp [M,E.ne])
      have 𝕦:=p.c J (by simp [J.ne.s,R,U])
      exact 𝕦.mono (by simp [Ń,W.À.Ä w,W.À.Å,
        W.À.É I])
include ἀ ἁ ἂ ἃ W in
lemma ῞ :
    (∃ s,W.À.S={s}) ∧
    ∀ v∈W.C,v≠y→ z≠Ö v→ ¬ ė G W.C v →
      #(G.N v∩W.À.Á)≤ 1:=by
  let ⟨M,I⟩:=ἱ ἀ ἁ ἂ ἃ W
  refine ⟨Finset.card_eq_one.1 ((W.À.ell_t3 M).s.t I),?_⟩
  intro v R g J U
  let ⟨Z,E⟩:=W.ÿ v (î W R) g (λ h↦U (Ἅ W h))
  by_contra Y
  let ⟨t,L,m⟩:=E (by omega)
  let ⟨𝕤,Q⟩:=𝓾 ἀ ἁ ἂ ἃ W R g J U
  let o : ∀ H : Æ G x y,2≤ H.Ç.rank :=
    λ H↦(by decide:2≤ ľ.t3.rank).t (W.æ.1.rank_ge ((ᾚ W).s.t M) H)
  let V : ¬ G.a v x:=λ h ↦
    Ρ o W.À.Ü h.s ((W.À.shape3 M).2.2.1 t L) m g
      (λ e↦W.À.Î (e ▸ L))
  let w : G.N v∩W.À.Á⊆G.N v∩W.À.T:=by
    intro u i
    let ⟨j,i⟩:=Ã.1 i
    rcases Æ.Ì.1 i with rfl|i|i
    · exact (V j).e
    · exact (Q ⟨u,i,j⟩ t L m).e
    · exact Ã.2 ⟨j,i⟩
  exact Y ((μ w).t 𝕤)
end DeanK5
end M12
section M13
namespace DeanK5
namespace Cf
open SimpleGraph Finset Cb Fa Fb
variable {V : Type} [Τ V] [Δ V]
  {G : Γ V} [Θ G.a]
  {x y : V} {z : Ξ V} {q : ℕ}
section Graph
variable {A B P : Φ V} {a b c v w : V}
omit [Τ V] [Δ V] [Θ G.a] in
lemma route (h : È G A a b) : ∃ n,Û G A a b n:=by
  let ⟨p,i⟩:=h
  exact ⟨_,p.bypass,p.bypass_isPath,rfl,λ t g↦i t (p.support_bypass_subset_support g)⟩
omit [Τ V] [Δ V] [Θ G.a] in
lemma Μ (h : È G A a b) (g : a≠b) : ∃ c∈A,G.a a c:=by
  let ⟨p,i⟩:=h
  cases p with
  | nil=>exact (g rfl).e
  | cons h p=>exact ⟨_,i _ (by simp),h⟩
omit [Τ V] [Δ V] [Θ G.a] in
lemma ž (g : ∀ a∈P,∀ b∈A,G.a a b→ b∈P)
    (i : a∈P) (h : È G A a b) : È G P a b:=by
  let ⟨p,z⟩:=h
  exact ⟨p,Ŋ (D:=(·∉A))
    (λ u w v m↦or_iff_not_imp_right.2 λ j↦g u w v (not_not.1 j) m)
    p i (λ v o j↦j (z v o))⟩
omit [Τ V] [Δ V] [Θ G.a] in
lemma ᾢ {H : Γ V} {f : V→ V}
    (h : È G A a b) (g : ∀ v∈A,f v∈B)
    (i : ∀ u∈A,∀ v∈A,G.a u v→ È H B (f u) (f v)) :
    È H B (f a) (f b):=by
  obtain ⟨p,j⟩:=h
  induction p with
  | nil=>exact È.refl (g _ (j _ (by simp)))
  | cons had p ih =>
    exact (i _ (j _ (by simp)) _ (j _ (by simp)) had).t (ih λ v m↦j v (by simp [m]))
omit [Τ V] [Δ V] [Θ G.a] in
lemma ὔ {D : Φ V} {m n : ℕ} (h : Û G A a b m)
    (o : Û G B b c n) (g : ∀ v∈A,v∈B→ v=b)
    (j : A⊆D) (i : B⊆D) : Û G D a c (m+n):=by
  let ⟨p,N,Q,J⟩:=h
  let ⟨r,M,I,z⟩:=o
  let L:=ŝ N M λ v w E↦g v (J v w) (z v E)
  refine ⟨p.p r,L.1,by rw [L.2.1,Q,I],λ v w↦?_⟩
  rw [ᾔ,ᾗ] at w
  exact w.e (λ w↦j (J v w)) (λ w↦i (z v (𝓒 w)))
omit [Τ V] [Δ V] [Θ G.a] in
lemma 𝒪 {D : Φ V} {n k : ℕ} (h : Ű G A a b n)
    (r : Û G B b c k) (g : ∀ v∈A,v∈B→ v=b)
    (m : A⊆D) (j : B⊆D) : Ű G D a c n:=by
  let ⟨l,d,z,o,w⟩:=h
  refine ⟨l+k,d,by omega,o,λ i↦?_⟩
  exact (ὔ (show Û G A a b (l+i.1*d) from w i) r g m j).len (by omega)
end Graph
section Blocks
variable {A B P : Φ V} {a b c v w : V}
omit [Τ V] [Θ G.a] in
lemma Ἔ (g : 2 < #B) (a b : V) :
    ∃ v∈B,v≠a∧v≠b:=by
  let ⟨v,i,h⟩:=ŀ
    (show #({a,b} : Φ V) < #B from (Ÿ _ _).trans_lt (by simpa using g))
  exact ⟨v,i,by simpa using h⟩
omit [Τ V] [Θ G.a] in
lemma ᾙ (z : à G A) (g : B⊆A) (j : b∈B) (o : 2≤ #B)
    (m : ∀ w∈B,à G (B.erase w))
    (i : ∀ u∈B.erase b,∀ v∈A,G.a u v→ v∈B) : Ĩ G A B:=by
  have L (u : V) (N : u∈B.D b) (v : V) (M : v∈A.D b) (h : È G (A.D b) u v) :
      v∈B.D b :=
    (ž (λ p 𝕨 t J h↦ε.2
      ⟨ν J,i p 𝕨 t (ο J) h⟩) N h).right_mem
  refine ⟨g,o,?_,m,λ v M Y↦⟨b,j,λ u N h↦?_⟩⟩
  · intro u N v M
    by_cases h : 2 < #B
    · let ⟨w,𝕦,U,R⟩:=Ἔ h u v
      exact (m w 𝕦 u (ε.2 ⟨U.s,N⟩)
        v (ε.2 ⟨R.s,M⟩)).mono (ú _ _)
    · let ⟨t,J,I⟩:=ě (by omega : 1 < #B) b
      let Q:=(ĺ
        (Ę j (ĳ.2 J))
        (by rw [card_pair I.s];omega)).s
      let ⟨r,𝕧,E⟩:=Μ (z t (g J) b (g j)) I
      let 𝕥:=i t (ε.2 ⟨I,J⟩) r 𝕧 E
      let 𝕤:=((by simpa [Q] using 𝕥 : r=b∨r=t)).r E.ne.s
      exact ł b (λ v M↦by
        let Z : v=b∨v=t:=by simpa [Q] using M
        rcases Z with rfl|rfl
        · exact È.refl j
        · exact (È.adj J j (𝕤 ▸ E)).s) u N v M
  · exact Y (ο (L u
      (ε.2 ⟨ν h.right_mem,N⟩) v h.left_mem h.s))
omit [Τ V] [Θ G.a] in
lemma ᾞ (z : à G A) (o : w∈A) (m : P⊆A.erase w)
    (i : P.O) (j : ∀ u∈P,∀ v∈A.erase w,G.a u v→ v∈P) :
    ∃ B b,Ĩ G A B∧b∈B∧B⊆Â w P∧B.erase b⊆P ∧
      ∀ u∈B.erase b,∀ v∈A,G.a u v→ v∈B:=by
  let J : Γ V :=
    { Adj:=λ u v↦G.a u v∧u∈A∧v∈A
      symm:=⟨λ _ _ h↦⟨h.1.s,h.2.2,h.2.1⟩⟩
      loopless:=⟨λ _ h↦G.irrefl h.1⟩ }
  let ⟨B,b,Y,N,R⟩:=ᾒ (G:=J) P w
    (λ h↦ò _ _ (m h)) i (λ u E v L↦by
      by_cases Q : v=w
      · exact β Q
      · exact α (j u E v (ε.2 ⟨Q,L.2.2⟩) L.1))
  let 𝕥:=(κ.1 R).e (· ▸ o)
    (λ h↦ο (m h))
  let U : B⊆A:=λ v L↦by
    by_cases h : v=b
    exacts [h.s ▸ 𝕥,ο (m (N (ε.2 ⟨h,L⟩)))]
  have 𝕧 (u : V) (E : u∈B.erase b) (v : V) (L : v∈A) (had : G.a u v) : v∈B :=
    Y.2.2.1 u (ο E) (ν E) v
      ⟨had,U (ο E),L⟩
  let 𝕦 : B⊆Â w P:=λ v L↦by
    by_cases h : v=b
    exacts [h.s ▸ R,η (N (ε.2 ⟨h,L⟩))]
  refine ⟨B,b,ᾙ z U Y.1 Y.2.1 (λ v L↦?_) 𝕧,Y.1,𝕦,N,𝕧⟩
  rcases Y.2.2.2 with 𝕩|hK
  · intro u E t Z
    let 𝕤:=card_erase_add_one L
    let e:=card_le_one.1 (by omega : #(B.erase v)≤ 1) u E t Z
    exact e ▸ È.refl (G:=G) E
  · intro u E t Z
    have M (u : V) (E : u∈B.erase v) :
        (⟨u,ο E⟩ : (B : ς V)) ∈
          Υ.erase (⟨v,L⟩ : (B : ς V)):=by
      apply ε.2
      exact ⟨λ h↦ν E (ω ĸ h),Ħ _⟩
    exact ((Ð.1 hK).2 ⟨v,L⟩ _ (M u E) _ (M t Z)).map
      (⟨ĸ,λ h↦h.1⟩ : J.I (B : ς V) →g G) (λ d 𝕨 ↦
        ε.2 ⟨λ e↦ν 𝕨 (ψ e),d.2⟩)
omit [Τ V] [Θ G.a] in
lemma ὣ (m : à G A) (j : b∈A) (h : v∈A)
    (g : v∉B.erase b) (i : ∀ u∈B.erase b,∀ v∈A,G.a u v→ v∈B) :
    È G (A\B.erase b) b v:=by
  let ⟨n,p,I,_,o⟩:=route (m b j v h)
  exact ⟨p,λ t z↦ζ.2 ⟨o t z,
    Ὧ (ò _ _) g (λ u E v h w↦by
      by_cases e : v=b
      · exact β e
      · exact α (ε.2 ⟨e,i u E v h w⟩)) I o t z⟩⟩
omit [Τ V] [Θ G.a] in
lemma 𝒭 (i : à G A) (h : Ĩ G A B)
    (g : ∀ u∈B.erase b,∀ v∈A,G.a u v→ v∈B) :
    ∀ u∈B.erase b,¬ ė G A u:=by
  intro u w j
  let ⟨v,z,m,o⟩:=(Ŷ i h (ο w)).2 j
  exact m (g u w v z o)
omit [Τ V] [Θ G.a] in
lemma ῖ (g : b∈B) (h : 2≤ #B) : (B.erase b).O:=by
  have:=card_erase_add_one g
  exact ξ.1 (by omega)
end Blocks
section Chain
variable {A B : Φ V} {a b c u v w : V}
omit [Τ V] [Θ G.a] in
def ϭ (G : Γ V) (A : Φ V) (a b : V):=
  ∀ w∈A,¬ à G (A.erase w)→ ∀ v∈A.erase w,
    È G (A.erase w) v a∨È G (A.erase w) v b
omit [Τ V] [Θ G.a] in
lemma ᾩ (h : ϭ G A a b) (i : w∈A)
    (g : ¬ à G (A.erase w)) : w≠a∧w≠b∧¬ È G (A.erase w) a b:=by
  have hno {r : V} (hr : ∀ v∈A.D w,È G (A.D w) v r) : False :=
    g (ł r λ v j↦(hr v j).s)
  refine ⟨λ e↦hno (r:=b) (λ v j↦(h w i g v j).l
    (λ r↦ν r.right_mem e.s)),λ e↦hno (r:=a) (λ v j ↦
    (h w i g v j).r (λ r↦ν r.right_mem e.s)),?_⟩
  exact λ r↦hno (r:=a) λ v j↦(h w i g v j).e id (λ h↦h.t r.s)
structure Œ (G : Γ V) (A : Φ V) (a b : V)
    (B : Φ V) (c : V) : Prop where
  Ñ : Ĩ G A B
  ņ : c∈B
  root : b∈B.erase c
  Ϙ : a∉B.erase c
  Ċ : ∀ u∈B.erase c,∀ v∈A,G.a u v→ v∈B
omit [Τ V] [Θ G.a] in
lemma ὐ (m : à G A) (i : a∈A) (j : b∈A) (g : a≠b)
    (h : ϭ G A a b) : ∃ B c,Œ G A a b B c:=by
  by_cases J : ∀ w∈A,à G (A.D w)
  · let 𝕤:=ĭ.2 ⟨a,i,b,j,g⟩
    exact ⟨A,a,⟨ᾙ m subset_rfl i (by omega) J
      (λ _ _ _ L _↦L),i,ε.2 ⟨g.s,j⟩,
      ò _ _,λ _ _ _ L _↦L⟩⟩
  push Not at J
  let ⟨w,𝕪,𝕯⟩:=J
  let ⟨Y,U,𝕭⟩:=ᾩ h 𝕪 𝕯
  let ⟨P,𝕨,𝕦,Z,𝕬⟩:=ſ (G:=G) (A.D w)
    (ε.2 ⟨U.s,j⟩)
  let ⟨B,c,R,I,𝕩,𝕰,𝕫⟩:=ᾞ m 𝕪 𝕨 ⟨b,𝕦⟩ Z
  let z : a∉B:=λ z↦(κ.1 (𝕩 z)).e Y.s
    (λ 𝕧↦𝕭 (𝕬 a 𝕧).s)
  let ⟨u,M⟩:=ῖ I R.card
  let N:=erase_subset_erase _ R.subset M
  let 𝕥:=R.subset I
  let o : ∀ u∈B.D c,∀ v∈A.D c,G.a u v→ v∈B.D c :=
    λ u M v L h↦ε.2 ⟨ν L,
      𝕫 u M v (ο L) h⟩
  let Q : ¬ à G (A.D c):=λ 𝕮↦z (ο
    (ž o M (𝕮 u N a (ε.2 ⟨λ e↦z (e.s ▸ I),i⟩))).right_mem)
  let E:=(h c 𝕥 Q u N).l
    (λ r↦z (ο (ž o M r).right_mem))
  exact ⟨B,c,⟨R,I,(ž o M E).right_mem,λ h↦z (ο h),𝕫⟩⟩
omit [Τ V] [Θ G.a] in
lemma ᾟ (i : b≠y) (m : b∈A)
    (g : ∀ v∈A,G.a y v→ v=b) (j : w≠b)
    (h : È G (A.erase w) u v) :
    È G ((A.erase y).erase w) (if u=y then b else u) (if v=y then b else v):=by
  let f (v : V):=if v=y then b else v
  have o (v : V) (E : v∈A.D w) : f v∈(A.D y).D w:=by
    by_cases I : v=y
    · exact ε.2 ⟨by simpa [f,I] using j.s,
        by simpa [f,I] using ε.2 ⟨i,m⟩⟩
    · exact ε.2 ⟨by simpa [f,I] using ν E,
        by simpa [f,I] using ε.2 ⟨I,ο E⟩⟩
  refine ᾢ (f:=f) h o ?_
  intro u M v E z
  by_cases L : u=y
  · subst u
    let e:=g v (ο E) z
    exact (by simp [f,e]:f y=f v) ▸ È.refl (G:=G) (o y M)
  by_cases J : v=y
  · subst v
    let e:=g u (ο M) z.s
    exact (by simp [f,e]:f y=f u) ▸ È.refl (G:=G) (o y E)
  exact È.adj (o u M) (o v E) (by simpa [f,L,J] using z)
omit [Τ V] [Θ G.a] in
lemma ἥ (m : b≠y) (E : b∈A)
    (g : ∀ v∈A,G.a y v→ v=b) (o : u≠y) (z : v≠y)
    (h : È G (A.erase w) u v) : È G ((A.erase y).erase w) u v:=by
  by_cases M : w=b
  · subst w
    exact ž (A:=A.D b) (P:=(A.D y).D b)
      (λ i L j J I↦ε.2 ⟨ν J,ε.2
        ⟨λ e↦ν L (g i (ο (ο L)) (e ▸ I.s)),
          ο J⟩⟩)
      (ε.2 ⟨ν h.left_mem,
        ε.2 ⟨o,ο h.left_mem⟩⟩) h
  · simpa [o,z] using ᾟ m E g M h
omit [Τ V] [Θ G.a] in
lemma 𝒝 (i : b≠y) (m : b∈A)
    (g : ∀ v∈A,G.a y v→ v=b) (h : ϭ G A a y) (j : a≠y) :
    ϭ G (A.erase y) a b:=by
  intro w U R
  let o : (A.D y).D w⊆A.D w:=erase_subset_erase _ (ú _ _)
  let L : ¬ à G (A.D w):=λ Y↦R λ v z u N ↦
    ἥ i m g (ν (ο z))
      (ν (ο N)) (Y v (o z) u (o N))
  let E:=h w (ο U) L
  let J : w≠b:=by
    rintro rfl
    apply R (ł a λ v z↦?_)
    rcases E v (o z) with I|I
    · exact (ἥ i m g (ν (ο z)) j I).s
    · let ⟨d,Q,M⟩:=Μ I.s (ν (ο z)).s
      exact (ν Q (g d (ο Q) M)).e
  intro v z
  rcases E v (o z) with I|I
  · exact α (ἥ i m g (ν (ο z)) j I)
  · exact β (by
      simpa [ν (ο z)] using ᾟ i m g J I)
omit [Τ V] [Θ G.a] in
lemma 𝓂 (j : b≠y) (m : b∈B) (i : Ĩ G (A.erase y) B)
    (g : ∀ v∈A,G.a y v→ v=b) : Ĩ G A B:=by
  refine ⟨i.subset.t (ú _ _),i.card,i.ã,i.é,?_⟩
  intro v L z
  by_cases h : v=y
  · subst v
    refine ⟨b,m,λ u o r↦?_⟩
    let ⟨d,I,E⟩:=Μ r (ν (i.subset o)).s
    exact ν I (g d (ο I) E)
  · let ⟨w,J,M⟩:=i.į v (ε.2 ⟨h,L⟩) z
    exact ⟨w,J,λ u o r↦M u o
      (ἥ j (ο (i.subset m)) g h (ν (i.subset o)) r)⟩
end Chain
section Counterexample
variable (ἀ : ć (Fintype.card V+#G.E))
    (ἁ : ø G x y z q) (ἂ : q≤ 4) (ἃ : ¬ Ô G x y q)
    (W : ā G x y z)
include W
lemma ἦ {v : V} (g : v∈W.C) : v≠x :=
  λ e↦î W g (e.s ▸ W.À.Å)
lemma ὒ (g : W.À.Ç=.t3) : W.ñ.Ç=.t3:=by
  let h:=W.ħ
  cases he : W.ó with
  | none=>rw [he] at h;exact h.1 ▸ g
  | some t=>rw [he] at h;exact h.1.1
include ἀ ἁ ἂ ἃ in
lemma Ἠ {B : Φ V} {b s : V} (g : W.À.S={s})
    (h : ķ G W.C y z B b) :
    (∀ u∈B.erase b,∀ t∈W.À.T,¬ G.a u t) ∧
    (∃ u∈B.erase b,G.a u x)∧(∃ u∈B.erase b,G.a u s):=by
  obtain ⟨j,-,i⟩:=Ϣ ἀ ἁ ἂ ἃ W h
  let K:=Ω G B (Â x W.À.S) b
  let hK : K=Â x W.À.S :=
    ĺ (œ _ _) (by
      rw [g]
      exact (Ÿ x {s}).t (by simpa using i))
  exact ⟨j,(φ.1 (hK.s ▸ θ x W.À.S : x∈K)).2,
    (φ.1 (hK.s ▸ η
      (g.s ▸ Ŀ s) : s∈K)).2⟩
include ἁ in
lemma ᾀ {v : V} (i : v∈W.C) (h : v≠y) (g : z≠Ö v) :
    q+1≤ G.d v :=
  ἁ.2.2.2 v (ἦ W i) h g
include ἀ ἁ ἂ ἃ in
lemma Ὁ {s g : V} (m : W.À.S={s}) (o : W.À.Ç=.t3)
    (E : z=Ö g) (j : g∈W.C) (i : g≠y) :
    ∃ v∈W.C.erase y,∃ t∈W.À.T,G.a v t:=by
  by_contra 𝕼
  let D:=W.C.D y
  let A:=Dᶜ
  let H:=G ⊔ edge x y
  let L : W.À.Á⊆A:=λ v M ↦
    χ.2 λ h↦î W (ο h) M
  let 𝕲:=L W.À.Å
  let 𝕶 : y∈A:=χ.2 (ò _ _)
  let 𝕤 : s∈W.À.S:=m.s ▸ Ŀ s
  let 𝕿:=L (W.À.É 𝕤)
  let Q : ∀ a∈D,∀ b,G.a a b→ b∉D→ b=x∨b=y∨b=s:=by
    intro a 𝕱 b 𝕥 Y
    rcases Ŝ W (ο 𝕱) 𝕥 with 𝕻|𝕰
    · exact β (α (by simpa [D,𝕻] using Y))
    · rw [Æ.Ì,m,σ] at 𝕰
      rcases 𝕰 with h|h|h
      · exact α h
      · exact β (β h)
      · exact (𝕼 ⟨a,𝕱,b,h,𝕥⟩).e
  let ⟨v,M,t,J,𝕩⟩:=𝓶 ἀ ἁ ἂ ἃ W (by simp [m])
  let 𝕵 : G.a y t:=by
    by_cases 𝕳 : v=y
    exacts [𝕳 ▸ 𝕩,(𝕼 ⟨v,ε.2 ⟨𝕳,M⟩,t,J,𝕩⟩).e]
  let 𝕴 : W.À.T⊆A:=λ _ J↦L (W.À.Ä J)
  let 𝕺 : ∀ t∈W.À.T,t≠s:=λ t J e ↦
    δ.1 W.À.â 𝕤 (e ▸ J)
  let 𝕹 : ∀ t∈W.À.T,t≠y:=λ _ J e↦W.À.Î (e ▸ J)
  let 𝕮 : ∀ t∈W.À.T,t≠x:=λ _ J e↦W.À.Ë (e ▸ J)
  let 𝕽 : 2 < #A:=by
    let h:=μ (Ę 𝕲 𝕴)
    rw [τ W.À.Ë] at h
    have:=W.À.ç
    omega
  have R (w : V) (_ : w∈A) : à H (A.D w):=by
    let r:=if x=w then y else x
    let 𝕯 : r∈A.D w:=by
      by_cases e : x=w
      · simpa [r,e] using (ε.2 ⟨λ h↦W.À.Ü (e.t h.s),𝕶⟩ : y∈A.D w)
      · simp [r,e,𝕲]
    have U (b : V) (Y : b∈A.D w) (𝕳 : b=x∨b=y∨b=s) :
        È H (A.D w) r b:=by
      rcases 𝕳 with rfl|rfl|rfl
      · let e:=ν Y
        simpa [r,e] using (È.refl (G:=H) Y)
      · by_cases e : x=w
        · simpa [r,e] using (È.refl (G:=H) Y)
        · exact È.adj (by simpa [r,e] using 𝕯) Y
            (by simp [H,r,e,edge_adj,W.À.Ü])
      · by_cases e : x=w
        · let 𝕭 : t∈A.D w:=ε.2 ⟨by simpa [← e] using 𝕮 t J,𝕴 J⟩
          exact (È.adj 𝕯 𝕭 (by simpa [r,e,H] using (α 𝕵 :
            G.a y t∨(edge x y).a y t))).t
            (È.adj 𝕭 Y (α ((W.À.shape3 o).2.2.2.2.2 b 𝕤 t J).s))
        · let ⟨u,Z,𝕷⟩:=ě
            (by have:=W.À.ç;omega : 1 < #W.À.T) w
          let 𝕬:=ε.2 ⟨𝕷,𝕴 Z⟩
          exact (È.adj 𝕯 𝕬 (by simpa [r,e,H] using (α
            ((W.À.shape3 o).2.2.1 u Z) : G.a x u∨(edge x y).a x u))).t
            (È.adj 𝕬 Y (α ((W.À.shape3 o).2.2.2.2.2 b 𝕤 u Z).s))
    let f (v : V):=if v∈D then r else v
    have I (v : V) (M : v∈Υ.D w) (h : v∉D) : v∈A.D w :=
      ε.2 ⟨ν M,χ.2 h⟩
    intro a 𝕱 b Y
    let 𝕥:=(Ð.1 W.hK).2 w a (by simp [ν 𝕱])
      b (by simp [ν Y])
    let h:=ᾢ (H:=H) (B:=A.D w) (f:=f) 𝕥
      (λ v M↦by
        by_cases h : v∈D
        · simpa [f,h] using 𝕯
        · simpa [f,h] using I v M h)
      (λ u Z v M N↦by
        by_cases 𝕧 : u∈D <;> by_cases 𝕦 : v∈D
        · simpa [f,𝕧,𝕦] using (È.refl (G:=H) 𝕯)
        · simpa [f,𝕧,𝕦] using U v (I v M 𝕦) (Q u 𝕧 v N 𝕦)
        · simpa [f,𝕧,𝕦] using (U u (I u Z 𝕧) (Q v 𝕦 u N.s 𝕧)).s
        · simpa [f,𝕧,𝕦] using È.adj (G:=H) (I u Z 𝕧) (I v M 𝕦) (α N))
    simpa [f,χ.1 (ο 𝕱),
      χ.1 (ο Y)] using h
  let 𝕨 : g∈D:=ε.2 ⟨i,j⟩
  let 𝕾:=Ý (s:=A) (notMem_compl.2 𝕨)
  apply ἃ (῎ (ô (ἀ.toAt ἂ) A 𝕲 𝕶 (Ö s) ἁ.1
    (Ε W.À.Ü 𝕽 R 𝕲 𝕶) (by omega) ?_
    ⟨t,𝕴 J,𝕮 t J,𝕹 t J,by simpa using (𝕺 t J).s⟩))
  intro u Z 𝕫 𝕪 𝕸
  refine ⟨ἁ.2.2.2 u 𝕫 𝕪 (λ e↦χ.1 Z ((ř (E.s.t e)) ▸ 𝕨)),λ v N↦χ.2 λ M↦?_⟩
  rcases Q v M u N.s (χ.1 Z) with h|h|h
  exacts [𝕫 h,𝕪 h,(λ e↦𝕸 (ω Ö e.s)) h]
omit W [Τ V] [Θ G.a] in
lemma 𝒯 {A : Φ V} {r b : V} (g : r∉A) (i : b∈A)
    (o : 2≤ #A) (j : à G A) (h : ∀ w∈A,à G (A.erase w))
    (m : ∃ u∈A.erase b,G.a u r) :
    ą (G.I (↑(Â r A) : ς V))
      ⟨r,θ _ _⟩ ⟨b,η i⟩:=by
  refine Ε (s:=Â r A) (x:=r) (y:=b) (λ e↦g (e.s ▸ i))
    (by rw [τ g];omega) (λ w M↦?_) _ _
  by_cases J : w=r
  · subst w
    simpa [erase_insert g] using j.ì (H:=G ⊔ edge r b) le_sup_left
  let L:=(h w ((κ.1 M).l J)).ì (H:=G ⊔ edge r b) le_sup_left
  rw [erase_insert_of_ne (Ġ J)]
  by_cases z : w=b
  · subst w
    let ⟨u,N,E⟩:=m
    exact ΢ L N (α E.s)
  · exact ΢ L (ε.2 ⟨Ġ z,i⟩)
      (β (by grind))
include ἀ ἁ ἂ ἃ in
lemma Ὂ {B : Φ V} {b s : V} (j : W.À.S={s})
    (g : ķ G W.C y z B b)
    (i : ∀ u∈B.erase b,¬ ė G W.C u)
    (E : y∉B.erase b) (o : ∀ u∈B.erase b,z≠Ö u) : False:=by
  let ⟨𝖌,𝕲,𝕬⟩:=Ἠ ἀ ἁ ἂ ἃ W j g
  have 𝖈:=ŧ ἀ ἁ ἂ ἃ
  have U:=j.s ▸ Ŀ s
  have Y (u : V) (L : u∈B.erase b) (v : V) (I : G.a u v) :
      v∈B∨v=x∨v=s:=by
    rcases Ŝ W (g.Ñ.subset (ο L)) I with J|J
    · exact α (by
        by_contra 𝖊
        exact i u L ((Ŷ (ã W) g.Ñ
          (ο L)).1 ⟨v,J,𝖊,I⟩))
    · rw [Æ.Ì,j,σ] at J
      exact β (J.imp_right (λ h↦h.r λ 𝕩↦𝖌 u L v 𝕩 I))
  have R (u : V) (L : u∈B.erase b) : q+1≤ G.d u :=
    ᾀ ἁ W (g.Ñ.subset (ο L)) (λ e↦E (e ▸ L)) (o u L)
  have 𝕱 : x∉B:=λ h↦î W (g.Ñ.subset h) W.À.Å
  have 𝕫 : s∉B:=λ h↦î W (g.Ñ.subset h) (W.À.É U)
  let ⟨u,L,𝕾⟩:=𝕲
  have 𝖓 : 2 < #B:=by
    have 𝕪 : G.N u⊆Â x (Â s (B.erase u)):=by
      intro v J
      have I:=(G.m _ _).1 J
      rcases Y u L v I with h|rfl|rfl
      · exact η (η (ε.2 ⟨I.ne.s,h⟩))
      · exact θ _ _
      · exact η (θ _ _)
    have 𝕯:=μ 𝕪
    rw [Λ] at 𝕯
    have 𝖐:=Ÿ x (Â s (B.erase u))
    have 𝖏:=Ÿ s (B.erase u)
    have 𝖎:=card_erase_add_one (ο L)
    have:=R u L; dsimp [Â] at *; omega
  let ⟨t,𝕩⟩:=ξ.1 (by have:=W.À.ç;omega:0 < #W.À.T)
  have 𝕥 : x≠s:=λ e↦W.À.Ò (e ▸ U)
  have 𝕿 : t≠x:=λ e↦W.À.Ë (e ▸ 𝕩)
  have 𝖀 : t≠s:=λ e↦δ.1 W.À.â U (e ▸ 𝕩)
  have 𝖁 : t∉B:=λ h↦î W (g.Ñ.subset h) (W.À.Ä 𝕩)
  obtain ⟨n,p,𝖉,-,𝖂⟩:=route g.ð
  have M (A : Φ V) (hBA : B⊆A) (hA : A⊆Â s B)
      (Z : à G A) (𝕤 : ∀ w∈A,à G (A.erase w)) (e : Ξ V)
      (hdeg' : ∀ u∈Â x A,u≠x→ u≠b→ e≠Ö u →
        q+1≤ G.d u∧∀ v,G.a u v→ v∈Â x A)
      (𝕧 : ∃ u∈B.erase b,e≠Ö u) : False:=by
    have 𝕦 : x∉A:=λ h↦(κ.1 (hA h)).e 𝕥 𝕱
    have 𝕯:=g.Ñ.card.t (μ hBA)
    have 𝕰 : ∃ u∈A.erase b,G.a u x:=by
      exact ⟨u,erase_subset_erase _ hBA L,𝕾⟩
    have 𝖑:=Ý (λ h ↦
      (κ.1 h).e 𝕿 (λ h↦(κ.1 (hA h)).e 𝖀 𝖁))
    let ⟨v,J,𝕹⟩:=𝕧
    have 𝖍:=ô (ἀ.toAt ἂ) (Â x A) (θ _ _)
      (η (hBA g.è)) e ἁ.1
      (𝒯 𝕦 (hBA g.è) 𝕯 Z 𝕤 𝕰) (by dsimp [Â] at *; omega) hdeg'
      ⟨v,η (hBA (ο J)),
        ἦ W (g.Ñ.subset (ο J)),
        ν J,𝕹⟩
    exact ἃ (἟ 𝖍 p 𝖉 λ v J 𝕸↦by
      have 𝖃:=ζ.1 (𝖂 v J)
      rcases κ.1 𝕸 with rfl|𝕽
      · exact (î W 𝖃.1 W.À.Å).e
      · rcases κ.1 (hA 𝕽) with rfl|Q
        · exact (î W 𝖃.1 (W.À.É U)).e
        · exact not_not.1 (λ h↦𝖃.2 (ε.2 ⟨h,Q⟩)))
  by_cases 𝖒 : 2≤ #(G.N s∩B)
  · have Z : à G (Â s B):=by
      let ⟨u,L,I⟩:=𝕬
      exact ΢ g.Ñ.ã (ο L) I.s
    have 𝕤 : ∀ w∈Â s B,à G ((Â s B).erase w):=by
      intro w 𝕧
      by_cases 𝖄 : w=s
      · subst w
        simpa [erase_insert 𝕫] using g.Ñ.ã
      · have 𝕴:=(κ.1 𝕧).l 𝖄
        let ⟨v,J,𝕶⟩:=ě (by omega :
          1 < #(G.N s∩B)) w
        let ⟨I,Q⟩:=Ã.1 J
        rw [erase_insert_of_ne (Ġ 𝖄)]
        exact ΢ (g.Ñ.é w 𝕴) (ε.2 ⟨𝕶,Q⟩) I
    refine M (Â s B) (subset_insert _ _) subset_rfl Z 𝕤 (Ö s) ?_
      ⟨u,L,by simpa using (ë (ο L) 𝕫).s⟩
    intro v J 𝕵 𝕺 𝕷
    have Q:=(κ.1 ((κ.1 J).l 𝕵)).l
      (λ e↦𝕷 (ω Ö e.s))
    have 𝕨:=ε.2 ⟨𝕺,Q⟩
    exact ⟨R v 𝕨,λ w I↦by
      rcases Y v 𝕨 w I with h|rfl|rfl
      · exact η (η h)
      · exact θ _ _
      · exact η (θ _ _)⟩
  · let ⟨v,J,𝕻⟩:=𝕬
    have 𝕼:=Ã.2 ⟨𝕻.s,ο J⟩
    have 𝕯:=card_erase_add_one g.è
    let ⟨w,𝕧,𝕳⟩:=ě (by omega : 1 < #(B.erase b)) v
    refine M B subset_rfl (subset_insert _ _) g.Ñ.ã g.Ñ.é
      (Ö v) ?_ ⟨w,𝕧,by simpa using 𝕳.s⟩
    intro a 𝖋 𝖅 𝖇 𝖆
    have 𝕭:=(κ.1 𝖋).l 𝖅
    have 𝕮:=ε.2 ⟨𝖇,𝕭⟩
    refine ⟨R a 𝕮,λ w I↦?_⟩
    rcases Y a 𝕮 w I with h|rfl|𝖄
    · exact η h
    · exact θ _ _
    · subst w
      exact (𝖆 (ω Ö (card_le_one.1 (by omega :
        #(G.N s∩B)≤ 1) v 𝕼 a (Ã.2 ⟨I.s,𝕭⟩)))).e
include ἀ ἁ ἂ ἃ in
lemma 𝒸 {s : V} (g : W.À.S={s}) (i : W.À.Ç=.t3) :
    ∃ v∈W.C,z=Ö v∧v≠y∧ϭ G W.C v y:=by
  let R:=ī W
  let 𝕨:=ã W
  let ⟨u,L,𝕤,𝕪⟩:=W.Ĕ
  let 𝕥 : ∃ w∈W.C,¬ à G (W.C.D w):=by
    by_contra! E
    let Q : ķ G W.C y z W.C y :=
      ⟨⟨subset_rfl,(ĭ.2 ⟨u,L,y,R,𝕤⟩),𝕨,E,λ _ j E↦(E j).e⟩,R,
       È.refl (ζ.2 ⟨R,ò _ _⟩),
       z,λ v j 𝕱↦(𝕱.l (λ h↦h.2 (E v h.1))).l (ν j),
       u,ε.2 ⟨𝕤,L⟩,𝕪⟩
    by_cases M : ∃ v∈W.C.D y,z=Ö v
    · let ⟨v,j,M⟩:=M
      let ⟨w,Z,t,𝕰,𝕭⟩:=Ὁ ἀ ἁ ἂ ἃ W g i M
        (ο j) (ν j)
      exact (Ἠ ἀ ἁ ἂ ἃ W g Q).1 w Z t 𝕰 𝕭
    · exact Ὂ ἀ ἁ ἂ ἃ W g Q (λ v _ h↦h.2 (E v h.1))
        (ò _ _) (λ v j e↦M ⟨v,j,e⟩)
  have m (w : V) (Z : w∈W.C) (a : V) (𝕧 : a∈W.C.D w) :
      È G (W.C.D w) a y∨∃ v,z=Ö v∧È G (W.C.D w) a v:=by
    by_contra E
    let ⟨P,𝕳,𝕮,𝕫,U⟩:=ſ (G:=G) _ 𝕧
    let ⟨B,b,Q,𝕬,_,𝕯,o⟩:=ᾞ 𝕨 Z 𝕳 ⟨a,𝕮⟩ 𝕫
    let N : y∉B.D b:=λ R↦E (α (U y (𝕯 R)))
    let Y : ∀ v∈B.D b,z≠Ö v :=
      λ v j e↦E (β ⟨v,e,U v (𝕯 j)⟩)
    let I:=𝒭 𝕨 Q o
    let ⟨v,j⟩:=ῖ 𝕬 Q.card
    let 𝕴 : ķ G W.C y z B b :=
      ⟨Q,𝕬,ὣ 𝕨 (Q.subset 𝕬) R N o,ę,
        λ u L e↦(e.e (I u L) (λ e ↦
          e.e (λ e↦N (e ▸ L)) (Y u L))).e,v,j,by simp⟩
    exact Ὂ ἀ ἁ ἂ ἃ W g 𝕴 I N Y
  let ⟨w,Z,𝕦⟩:=𝕥
  let J : ∃ a∈W.C.D w,¬ È G (W.C.D w) a y:=by
    by_contra! E
    exact 𝕦 (ł y λ a 𝕧↦(E a 𝕧).s)
  let ⟨a,𝕧,E⟩:=J
  let ⟨v,M,j⟩:=(m w Z a 𝕧).l E
  refine ⟨v,ο j.right_mem,M,λ e↦?_,?_⟩
  · exact E (e ▸ j)
  · intro c 𝕲 _ u L
    rcases m c 𝕲 u L with U|⟨𝕵,𝕩,U⟩
    exacts [β U,α ((ř (𝕩.s.t M)) ▸ U)]
omit W in
lemma 𝒾 {B : Φ V} (u : ↥(B : ς V)) :
    (G.I (B : ς V)).d u=#(G.N u.1∩B):=by
  rw [← Λ]
  refine card_bij (λ v _↦v.1) (λ v g↦?_) (λ _ _ _ _ h↦ψ h) ?_
  · simp_all
  · simp_all
include ἀ ἁ ἂ ἃ in
lemma ῦ {A B : Φ V} {a b v t : V} {k : ℕ}
    (𝕤 : W.À.Ç=.t3) (R : W.À.Ó=1)
    (Z : A⊆W.C) (E : y∈A→ y=b)
    (g : Ĩ G W.C B) (Y : 2 < #B)
    (Q : a∈B) (m : b∈B) (M : a≠b)
    (j : ∀ u∈B,u≠a→ u≠b→ u≠y∧z≠Ö u∧¬ ė G W.C u)
    (𝕥 : Û G ({b,y} : Φ V) b y k) (o : y∈B→ y=b)
    (𝕦 : È G (A\B.erase a) v a) (L : t∈W.À.T) (J : G.a v t) : False:=by
  let I:=G.I (B : ς V)
  let 𝖇 : ↥(B : ς V):=⟨a,Q⟩
  let 𝖆 : ↥(B : ς V):=⟨b,m⟩
  let 𝕬 : ą I 𝖇 𝖆:=Ε M Y
    (λ w 𝕼↦(g.é w 𝕼).ì le_sup_left) Q m
  let ⟨w,𝕼,𝕻,𝕺⟩:=Ἔ Y a b
  let 𝕮 : Fintype.card ↥(B : ς V)=#B:=by simp
  let 𝖘 : #B < Fintype.card V:=Ý
    (λ 𝖎↦î W (g.subset 𝖎) W.À.Å)
  let 𝖙:=ᾉ (G:=G) (H:=I) ĸ ū (λ _ _ h↦h)
  let 𝖐:=ŧ ἀ ἁ ἂ ἃ
  let 𝕹:=(῞ ἀ ἁ ἂ ἃ W).2
  let 𝖖 : ø I 𝖇 𝖆 ę (q - 1):=by
    refine ⟨by omega,𝕬,⟨⟨w,𝕼⟩,λ e↦𝕻 (ω ĸ e),
      λ e↦𝕺 (ω ĸ e),by simp⟩,?_⟩
    intro u 𝕾 𝕽 _
    let ⟨𝕲,𝕱,𝕨⟩:=j u.1 u.2 (λ e↦𝕾 (ψ e)) (λ e↦𝕽 (ψ e))
    let 𝕳 : G.N u.1∩W.C⊆G.N u.1∩B:=by
      intro p 𝖃
      let ⟨𝕶,𝖁⟩:=Ã.1 𝖃
      exact Ã.2 ⟨𝕶,by
        by_contra 𝖄
        exact 𝕨 ((Ŷ (ã W) g u.2).1 ⟨p,𝖁,𝖄,𝕶⟩)⟩
    let 𝖓:=μ 𝕳
    let 𝖈:=ᾀ ἁ W (g.subset u.2) 𝕲 𝕱
    let 𝕸:=ϳ W (g.subset u.2)
    let 𝖉:=𝕹 u.1 (g.subset u.2) 𝕲 𝕱 𝕨
    rw [𝒾]
    omega
  let ⟨l,d,𝖑,𝕫,𝖕⟩:=ἀ _ I 𝖇 𝖆 ę (q - 1) (by omega) (by rw [𝕮];omega) 𝖖
  let 𝕷 : Ű G B a b (q - 1):=⟨l,d,𝖑,𝕫,λ i↦by
    let ⟨p,𝖃,𝖀⟩:=𝖕 i
    obtain ⟨𝖌,𝖂,𝕴,-,𝖏⟩:=Ϟ (G:=G) (B : ς V) 𝖃
    exact ⟨𝖌,𝖂,𝕴.t 𝖀,λ u 𝕪↦𝖏 u 𝕪⟩⟩
  let 𝕯:=𝒪 𝕷 𝕥
    (λ u 𝕪 𝕩↦by
      rcases κ.1 𝕩 with h|h
      · exact h
      · let e:=σ.1 h
        exact e.t (o (e ▸ 𝕪)))
    (subset_insert y B) (Ę (η m)
      (ĳ.2 (θ _ _)))
  let ⟨𝖍,𝖗,𝕴,𝕧,𝖔⟩:=𝕯
  let ⟨n,𝖄⟩:=route 𝕦
  let 𝕿 : t∉A\B.D a:=λ h ↦
    î W (Z (ζ.1 h).1) (W.À.Ä L)
  let U:=W.À.Á∪(A\B.D a)
  let D:=(Â y B).D a
  let 𝕵 : ý U D:=δ.2 λ u 𝕪 𝕹↦by
    let 𝖊:=ο 𝕹
    rcases υ.1 𝕪 with h|h
    · exact î W ((κ.1 𝖊).e (· ▸ ī W) (λ h↦g.subset h)) h
    · let 𝖋:=ζ.1 h
      exact 𝖋.2 (ε.2 ⟨ν 𝕹,((κ.1 𝖊).e (λ e↦(e.t (E (e ▸ 𝖋.1))).s ▸ m) id)⟩)
  have 𝕰 (i : ä 2) : Û G U x a (1+(n+1)+i.1*2):=by
    let 𝖒:=ώ W.À 𝕤 L (Fin.cast (by omega : 2=W.À.Ó+1) i)
    let 𝖅 : Û G W.À.Á x t (1+2*i.1):=by simpa using 𝖒
    refine (ὔ 𝖅 (𝖄.cons J.s 𝕿) (λ u 𝕪 𝕩↦(κ.1 𝕩).r λ h ↦
      î W (Z (ζ.1 h).1) 𝕪) Ἲ ?_).len (by omega)
    exact Ę (Ĺ _ (W.À.Ä L)) Ἱ
  apply ἃ
  let 𝕭 : Ô G x y (2+(q - 1) - 1):=Ų (G:=G) (x:=x) (y:=y) (p:=2) (n:=q - 1)
    (a:=1+(n+1)) (d:=2) (b:=𝖍) (e:=𝖗) (by omega) (by omega)
    (by omega) (β rfl) 𝕧 (λ i↦⟨a,by
      rw [show Â a D=Â y B from insert_erase (η Q)]
      exact 𝖔 i,𝕰⟩) 𝕵
  exact ϊ (by omega) 𝕭
include ἀ ἁ ἂ ἃ in
lemma Ᾱ {s : V} {A B : Φ V} {M a b : V} {k : ℕ}
    (N : W.À.S={s}) (Q : W.À.Ç=.t3) (o : W.À.Ó=1)
    (E : z=Ö M) (J : A⊆W.C) (L : à G A) (m : y∈A→ y=b)
    (I : ∀ u∈A,u≠b→ ∀ v∈W.C,G.a u v→ v∈A)
    (i : Œ G A M b B a) (j : Ĩ G W.C B) (w : 2 < #B)
    (g : Û G ({b,y} : Φ V) b y k) :
    ∀ v∈A.erase b,∀ t∈W.À.T,¬ G.a v t:=by
  let 𝕨:=ο i.root
  let 𝕦:=λ h↦m (i.Ñ.subset h)
  have 𝕥 (u : V) (𝕧 : u∈B) (𝕤 : u≠a) (Z : u≠b) :
      u≠y∧z≠Ö u∧¬ ė G W.C u:=by
    refine ⟨λ h↦Z (h.t (𝕦 (h ▸ 𝕧))),λ h↦?_,λ h↦?_⟩
    · exact i.Ϙ ((ř (h.s.t E)) ▸ ε.2 ⟨𝕤,𝕧⟩)
    · let ⟨v,Y,U,R⟩:=(Ŷ (ã W) j 𝕧).2 h
      exact U (i.Ċ u (ε.2 ⟨𝕤,𝕧⟩) v (I u (i.Ñ.subset 𝕧) Z v Y R) R)
  let ⟨u,𝕧,𝕤,Z⟩:=Ἔ w a b
  let 𝕩 : ķ G W.C y z B b:=by
    refine ⟨j,𝕨,?_,Ö a,λ v Y 𝕭↦?_,u,ε.2 ⟨Z,𝕧⟩,
      λ e↦𝕤 (ř e).s⟩
    · obtain ⟨p,-,-,𝕬⟩:=g
      refine ⟨p,λ v Y↦?_⟩
      rcases κ.1 (𝕬 v Y) with rfl|h
      · exact ζ.2 ⟨j.subset 𝕨,ò _ _⟩
      · obtain rfl:=σ.1 h
        exact ζ.2 ⟨ī W,λ h ↦
          ν h (𝕦 (ο h))⟩
    · by_cases e : v=a
      · exact ω Ö e.s
      · let ⟨𝕫,E,w⟩:=𝕥 v (ο Y) e (ν Y)
        exact (𝕭.e w (λ h↦h.e 𝕫 E)).e
  intro v Y t 𝕪 R
  by_cases U : v∈B
  · exact (Ἠ ἀ ἁ ἂ ἃ W N 𝕩).1 v
      (ε.2 ⟨ν Y,U⟩) t 𝕪 R
  · exact ῦ ἀ ἁ ἂ ἃ W Q o J m j w i.ņ 𝕨 (ν i.root).s 𝕥 g 𝕦
      (ὣ L (i.Ñ.subset i.ņ) (ο Y)
        (λ h↦U (ο h)) i.Ċ).s 𝕪 R
omit W [Τ V] [Θ G.a] in
lemma ῂ {A B : Φ V} {i a b : V} (g : Œ G A i b B a)
    (j : #B≤ 2) : G.a b a∧∀ v∈A,G.a b v→ v=a:=by
  let E:=ο g.root
  let w:=ν g.root
  let z:=(ĺ
    (Ę g.ņ (ĳ.2 E))
    (by rw [card_pair w.s];exact j)).s
  have h (v : V) (o : v∈B) (m : G.a b v) : v=a :=
    (by simpa [z] using o:v=a∨v=b).r m.ne.s
  let ⟨v,o,m⟩:=Μ (g.Ñ.ã b E a g.ņ) w
  exact ⟨h v o m ▸ m,λ v o m↦h v (g.Ċ b g.root v o m) m⟩
omit W [Τ V] [Θ G.a] in
lemma ῏ {A B : Φ V} {b c : V} (i : Ĩ G A B)
    (g : b∈B) (h : ∀ v∈B,G.a b v→ v=c) : #B≤ 2:=by
  by_contra! j
  let ⟨v,L,o,E⟩:=Ἔ j b c
  let ⟨w,J,z⟩:=Μ (i.ã b g v L) o.s
  let m:=h w J z
  let ⟨d,M,I⟩:=Μ
    (i.é c (m ▸ J) b (ε.2 ⟨m ▸ z.ne,g⟩)
      v (ε.2 ⟨E,L⟩)) o.s
  exact ν M (h d (ο M) I)
include ἀ ἁ ἂ ἃ in
lemma ᾲ : False:=by
  let ⟨𝕫,𝕬⟩:=ἱ ἀ ἁ ἂ ἃ W;let ⟨s,𝕩⟩:=(῞ ἀ ἁ ἂ ἃ W).1
  let ⟨𝖉,𝕦,𝕳,R,o⟩:=𝒸 ἀ ἁ ἂ ἃ W 𝕩 𝕫
  let 𝖋:=Ὁ ἀ ἁ ἂ ἃ W 𝕩 𝕫 𝕳 𝕦 R
  let ⟨𝖔,b,𝕥⟩:=ὐ (ã W) 𝕦 (ī W) R o
  by_cases 𝖍 : 2 < #𝖔
  · let ⟨v,g,t,z,j⟩:=𝖋
    exact Ᾱ ἀ ἁ ἂ ἃ W 𝕩 𝕫 𝕬 𝕳 subset_rfl (ã W) (λ _↦rfl) (λ _ _ _ _ h _↦h) 𝕥 𝕥.Ñ 𝖍 (Û.nil (θ _ _)) v g t z j
  let ⟨U,i⟩:=ῂ 𝕥 (by omega)
  let L:=𝕥.Ñ.subset 𝕥.ņ;let 𝕧:=U.ne.s
  let 𝕻 : b≠𝖉:=λ e↦Ἦ ἀ ἁ ἂ ἃ 𝖉 𝕳 (ἦ W 𝕦) R (e ▸ U)
  let 𝕪:=ϋ ἀ ἁ ἂ ἃ
  let Y (J : Æ G y x) : 3≤ J.Ç.rank:=by simpa [ὒ W 𝕫,ľ.rank] using W.æ.2.1 J
  let ⟨J⟩:=έ W.hK W.À.Ü.s λ h↦𝕪 h.s
  let 𝖒 : J.Ç=.t3:=by have:=Y J;cases hj : J.Ç <;> simp_all [ľ.rank]
  let Q:=(W.æ.2.2 J (by rw [𝖒,ὒ W 𝕫])).1
  let ⟨B,r,E⟩:=ἄ ἀ ἁ ἂ ἃ W;let ⟨_,⟨u,𝕾,𝖅⟩,_⟩:=Ἠ ἀ ἁ ἂ ἃ W 𝕩 E
  let 𝕸 : u∉W.À.T:=λ h↦î W (E.Ñ.subset (ο 𝕾)) (W.À.Ä h)
  let 𝕵 : Â u W.À.T⊆G.N x:=Ę ((G.m _ _).2 𝖅.s) λ t z↦(G.m _ _).2 ((W.À.shape3 𝕫).2.2.1 t z)
  let 𝕺:=μ 𝕵;rw [τ 𝕸,Λ] at 𝕺;let 𝖑:=𝕺.t Q
  let 𝖊 (v : V) (h : G.a y v) : v=b∨v=s∨v∈W.À.T:=by
    rcases Ŝ W (ī W) h with g|g
    · exact α (i v g h)
    · rw [Æ.Ì,𝕩,σ] at g;exact β (g.l λ e↦𝕪 (e ▸ h.s))
  let M (v t : V) (g : v≠x) (z : t≠x) (h : G.a y v) (𝕿 : G.a y t) (h'' : G.a v t) : False:=
    Ρ (λ J↦(by simp : 2≤ 3).t (Y J)) W.À.Ü.s h 𝕿 h'' g z
  let 𝖁 : ¬ G.a y s:=λ h↦by
    let ⟨t,z,𝖀⟩ : ∃ t∈W.À.T,G.a y t:=by
      by_contra 𝖇
      have:=μ (λ v g↦κ.2 ((𝖊 v ((G.m _ _).1 g)).imp_right λ h↦σ.2 (h.r λ z↦𝖇 ⟨v,z,(G.m _ _).1 g⟩)) : G.N y⊆{b,s})
      rw [Λ] at this;have:=ϓ (a:=b) (b:=s);have:=W.À.ç;omega
    let 𝕹:=𝕩.s ▸ Ŀ s
    exact M s t (λ e↦W.À.Ò (e ▸ 𝕹)) (λ e↦W.À.Ë (e ▸ z)) h 𝖀 ((W.À.shape3 𝕫).2.2.2.2.2 s 𝕹 t z)
  let 𝕲 : b∉W.À.T:=λ h↦î W L (W.À.Ä h)
  let 𝕭 : G.N y=Â b W.À.T:=ĺ (λ v g↦κ.2 ((𝖊 v ((G.m _ _).1 g)).imp_right λ h↦h.l λ e↦𝖁 (e ▸ (G.m _ _).1 g))) (by rwa [τ 𝕲,Λ])
  let 𝕮 : G.d y=#W.À.T+1:=by rw [← Λ,𝕭,τ 𝕲]
  let 𝕤 (t : V) (z : t∈W.À.T) : ¬ G.a b t:=λ h↦M b t (ἦ W L) (λ e↦W.À.Ë (e ▸ z)) U ((G.m _ _).1 (𝕭.s ▸ η z)) h
  let 𝕽 : à G (W.C.D y):=by_contra λ 𝖇↦(ᾩ o (ī W) 𝖇).2.1 rfl
  let ⟨𝖓,c,I⟩:=ὐ 𝕽 (ε.2 ⟨R,𝕦⟩) (ε.2 ⟨𝕧,L⟩) 𝕻.s (𝒝 𝕧 L i o R)
  by_cases 𝖌 : 2 < #𝖓
  · let 𝕰:=Ᾱ ἀ ἁ ἂ ἃ W 𝕩 𝕫 𝕬 𝕳 (ú _ _) 𝕽 (λ h↦(ò _ _ h).e)
      (λ v g 𝖂 w 𝖎 j↦ε.2 ⟨λ e↦𝖂 (i v (ο g) (e ▸ j.s)),𝖎⟩) I (𝓂 𝕧 (ο I.root) I.Ñ i) 𝖌 (Û.edge U.s)
    let ⟨v,g,t,z,j⟩:=𝖋
    by_cases e : v=b
    exacts [𝕤 t z (e ▸ j),𝕰 v (ε.2 ⟨e,g⟩) t z j]
  let ⟨𝖈,Z⟩:=ῂ I (by omega)
  let 𝕯 : ė G W.C b:=⟨L,λ 𝖏↦by
    let ⟨v,g,j⟩:=Μ (𝖏 y (ε.2 ⟨U.ne,ī W⟩) c (ε.2 ⟨𝖈.ne.s,ο (I.Ñ.subset I.ņ)⟩)) (ν (I.Ñ.subset I.ņ)).s
    exact ν g (i v (ο g) j)⟩
  let 𝖆 : u≠b:=by
    rintro rfl;let ⟨e,𝖐,v,g,𝖄⟩:=E.đ
    have:=ĭ.2 ⟨u,𝕾,v,g,λ h↦𝖄 ((𝖐 u 𝕾 (α 𝕯)).t (ω Ö h))⟩
    have:=card_erase_add_one E.è
    have : #B≤ 2:=by
      by_cases 𝕴 : y∈B
      · exact ῏ E.Ñ 𝕴 λ v g↦i v (E.Ñ.subset g)
      · exact ῏ E.Ñ (ο 𝕾) λ v g↦Z v (ε.2 ⟨λ e↦𝕴 (e ▸ g),E.Ñ.subset g⟩)
    omega
  let 𝕼 : G.N x=Â u W.À.T:=(ĺ 𝕵 (by rw [τ 𝕸,Λ,← 𝕮];exact Q)).s
  let 𝕱 : ¬ G.a b x:=λ h↦by have 𝕿:=(G.m x b).2 h.s;rw [𝕼,κ] at 𝕿;exact 𝕿.e 𝖆.s 𝕲
  have:=ᾀ ἁ W L 𝕧 λ e↦𝕻 (ř (e.s.t 𝕳))
  have 𝕨:=μ (λ v g↦by
    let j:=(G.m _ _).1 g
    rcases Ŝ W L j with 𝖃|𝕷
    · by_cases 𝕶 : v=y
      · exact κ.2 (α 𝕶)
      · exact κ.2 (β (κ.2 (α (Z v (ε.2 ⟨𝕶,𝖃⟩) j))))
    · rw [Æ.Ì,𝕩,σ] at 𝕷;rcases 𝕷 with rfl|rfl|z
      · exact (𝕱 j).e
      · simp
      · exact (𝕤 v z j).e : G.N b⊆{y,c,s})
  rw [Λ] at 𝕨;have:=Ÿ y ({c,s} : Φ V);have:=ϓ (a:=c) (b:=s);have:=ŧ ἀ ἁ ἂ ἃ;omega
end Counterexample
lemma Κ (N : ℕ) : ć N:=by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro V _ _ G _ x y z q i E w
    by_contra m
    let g:=ih _ E
    rcases 𝓩 g w i m with ⟨⟨W⟩⟩|⟨⟨W⟩⟩
    · exact ᾲ g w i m W
    · let ⟨o,j⟩:=ῌ g w i m
      exact ᾲ g o i j W
end Cf
lemma ἒ : ĩ:=λ V _ _ G _ x y z q i g m h j↦Cf.Κ (Ὣ V+#G.E+1)
    V G x y z q g (Nat.lt_succ_self _) ⟨i,m,h,j⟩
end DeanK5
end M13
theorem OMA.solution : OMA.R_Arxiv_2605_02731_dean_conjecture_variants_five_R1.H3 := by
  intro V _ _ G hne hdeg hconn
  classical
  have hdeg' : ∀ v, 5 ≤ G.degree v := fun v => by
    have := hdeg v; rwa [← G.coe_neighborFinset, Set.ncard_coe_finset, G.card_neighborFinset_eq_degree] at this
  have hcard : 4 < Fintype.card V := by
    obtain ⟨v⟩ := hne; have := hdeg' v; have := G.degree_lt_card_verts v; omega
  have h4 : DeanK5.Þ G 4 := ⟨hcard, fun S hS => hconn S (by omega)⟩
  by_contra hno
  have hG : DeanK5.ğ G := fun v p hp hd => hno ⟨v, p, hp, hd⟩
  have h3 := DeanK5.ῴ DeanK5.ἒ hG h4 hdeg'
  have h4c := DeanK5.Ῠ DeanK5.ἒ hG h4 hdeg' h3
  exact DeanK5.𝒱 DeanK5.ἒ hG h4 hdeg' h3 h4c
