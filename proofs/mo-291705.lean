import OMAStatements.S_mo_291705

namespace MO291705

open Finset

noncomputable section



namespace Network

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]





/-- Degree in a loop-deleted quotient with arbitrary parallel edges. -/
def quotientDegree (G : Network V E) {L : Type*} [DecidableEq L] (label : V → L) (i : L) : ℕ :=
  (univ.filter (fun e => (label (G.src e)=i ∧ label (G.dst e)≠i) ∨
                          (label (G.dst e)=i ∧ label (G.src e)≠i))).card

theorem quotient_degree_eq_cut (G : Network V E) {L : Type*} [DecidableEq L] (label : V → L) (i : L) :
    G.quotientDegree label i = (G.cut (univ.filter (fun v => label v=i))).card := by
  unfold quotientDegree cut
  congr 1
  ext e
  simp only [mem_filter,mem_univ,true_and]
  tauto







theorem Trace.balanced {G : Network V E} {P F : Finset (Finset V)} {hist}
    (run : G.Trace P hist F) (w : Finset V → ℕ) (N : ℕ)
    (hunion : ∀ A B, w (A∪B)≤w A+w B)
    (hsmall : ∀ A∈P, 3*w A<N) (hlarge : ∃ A∈F, N≤3*w A) :
    ∃ Q∈hist, ∃ A∈Q, N≤3*w A ∧ 3*w A≤2*N := by
  classical
  induction run with
  | done P =>
    obtain ⟨A,hA,h⟩ := hlarge
    exact False.elim ((hsmall A hA).not_ge h)
  | @next P Q F hist merge run ih =>
    by_cases small : ∀ A∈Q, 3*w A<N
    · obtain ⟨q,hq,A,hA,wA⟩ := ih small hlarge
      exact ⟨q,List.mem_cons_of_mem _ hq,A,hA,wA⟩
    · push_neg at small
      obtain ⟨A,hA,ha⟩ := small
      obtain ⟨U,hU,W,hW,_,_,eq⟩ := merge
      have eqA : A=U∪W := by
        rw [eq,mem_insert] at hA
        rcases hA with h|h
        · exact h
        exact False.elim ((hsmall A (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))).not_ge ha)
      have hin : Q∈hist := by
        cases run with
        | done => simp
        | next => simp
      refine ⟨Q,List.mem_cons_of_mem _ hin,A,hA,ha,?_⟩
      rw [eqA]
      have := hunion U W
      have := hsmall U hU
      have := hsmall W hW
      omega

end Network
end
end MO291705

namespace MO291705

open Finset

noncomputable section

abbrev Site (r n : ℕ) := Fin (r+1) × Fin (n+1)

def mixedRows {r n : ℕ} (S : Finset (Site r n)) : Finset (Fin (r+1)) := by
  classical
  exact univ.filter (fun i => ∃ j k, (i,j)∈S ∧ (i,k)∉S)

def mixedCols {r n : ℕ} (S : Finset (Site r n)) : Finset (Fin (n+1)) := by
  classical
  exact univ.filter (fun j => ∃ i k, (i,j)∈S ∧ (k,j)∉S)

theorem mem_mixedRows {r n : ℕ} (S : Finset (Site r n)) (i : Fin (r+1)) :
    i∈mixedRows S ↔ ∃ j k, (i,j)∈S ∧ (i,k)∉S := by classical simp [mixedRows]

theorem mem_mixedCols {r n : ℕ} (S : Finset (Site r n)) (j : Fin (n+1)) :
    j∈mixedCols S ↔ ∃ i k, (i,j)∈S ∧ (k,j)∉S := by classical simp [mixedCols]

theorem transition {n : ℕ} (P : Fin (n+1) → Prop)
    (h₁ : ∃ i, P i) (h₂ : ∃ i, ¬P i) :
    ∃ i : Fin n, ¬(P i.castSucc ↔ P i.succ) := by
  classical
  by_contra! h
  have same (i : Fin (n+1)) : P 0 ↔ P i := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact ih.trans (h i)
  obtain ⟨a,ha⟩ := h₁
  obtain ⟨b,hb⟩ := h₂
  exact hb ((same b).mp ((same a).mpr ha))

end
end MO291705

namespace MO291705

open Finset
noncomputable section



@[simp] theorem next_cast {n : ℕ} (i : Fin n) : cycleNext i.castSucc=i.succ := by
  ext
  simp [cycleNext,i.isLt]

@[simp] theorem next_last (n : ℕ) : cycleNext (Fin.last n)=0 := by simp [cycleNext]

theorem outgoing {n : ℕ} (P : Fin (n+1) → Prop) (hn : ∃ i, P i) (hc : ∃ i, ¬P i) :
    ∃ i, P i ∧ ¬P (cycleNext i) := by
  classical
  by_contra! h
  have hzero : P 0 := by
    by_contra no
    have hend : ¬P (Fin.last n) := fun hp => no (by simpa using h _ hp)
    have neg (i : Fin (n+1)) : ¬P i := by
      induction i using Fin.reverseInduction with
      | last => exact hend
      | cast i ih => exact fun hi => ih (by simpa using h _ hi)
    obtain ⟨i,hi⟩ := hn
    exact neg i hi
  have all (i : Fin (n+1)) : P i := by
    induction i using Fin.induction with
    | zero => exact hzero
    | succ i ih => simpa using h _ ih
  obtain ⟨i,hi⟩ := hc
  exact hi (all i)

abbrev CylinderEdge (r n : ℕ) := Site r n ⊕ (Fin (n+1) × Fin r)

structure CylinderWitness {V E : Type*} (G : Network V E) (r n : ℕ) where
  site : Site r n ↪ V
  edge : CylinderEdge r n ↪ E
  horizontal (i : Fin (r+1)) (j : Fin (n+1)) :
    G.joins (edge (.inl (i,j))) (site (i,j)) (site (i,cycleNext j))
  vertical (j : Fin (n+1)) (i : Fin r) :
    G.joins (edge (.inr (j,i))) (site (i.castSucc,j)) (site (i.succ,j))

namespace CylinderWitness

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Network V E} {r n : ℕ} (g : CylinderWitness G r n)

def marked (A : Finset V) : Finset (Site r n) := univ.filter (fun p => g.site p∈A)

@[simp] theorem mem_marked (A : Finset V) (p : Site r n) : p∈g.marked A ↔ g.site p∈A := by
  simp [marked]

private theorem cut_of_mismatch {A : Finset V} {e : E} {u v : V}
    (join : G.joins e u v) (h : ¬(u∈A ↔ v∈A)) : e∈G.cut A := by
  simp only [Network.cut,mem_filter,mem_univ,true_and]
  rcases join with ⟨x,y⟩|⟨x,y⟩ <;> rw [x,y]
  · exact h
  · exact fun z => h z.symm

theorem mixed_le (A : Finset V) :
    2*(mixedRows (g.marked A)).card+(mixedCols (g.marked A)).card ≤ (G.cut A).card := by
  classical
  let S := g.marked A
  let R := {i // i∈mixedRows S}
  let C := {i // i∈mixedCols S}
  have up (i : R) : ∃ j, (i.1,j)∈S ∧ (i.1,cycleNext j)∉S := by
    obtain ⟨a,b,ha,hb⟩ := (mem_mixedRows ..).mp i.2
    exact outgoing (fun j => (i.1,j)∈S) ⟨a,ha⟩ ⟨b,hb⟩
  have down (i : R) : ∃ j, (i.1,j)∉S ∧ (i.1,cycleNext j)∈S := by
    obtain ⟨a,b,ha,hb⟩ := (mem_mixedRows ..).mp i.2
    simpa only [not_not] using outgoing (fun j => (i.1,j)∉S) ⟨b,hb⟩ ⟨a,by simpa using ha⟩
  have col (j : C) : ∃ i : Fin r, ¬((i.castSucc,j.1)∈S ↔ (i.succ,j.1)∈S) := by
    obtain ⟨a,b,ha,hb⟩ := (mem_mixedCols ..).mp j.2
    exact transition (fun i => (i,j.1)∈S) ⟨a,ha⟩ ⟨b,hb⟩
  let pick : (Bool × R) ⊕ C → CylinderEdge r n := Sum.elim
    (fun i => .inl (i.2.1,if i.1 then (up i.2).choose else (down i.2).choose))
    (fun j => .inr (j.1,(col j).choose))
  have diff (i : R) : (up i).choose ≠ (down i).choose := by
    intro h
    exact (down i).choose_spec.1 (h ▸ (up i).choose_spec.1)
  have ip : Function.Injective pick := by
    rintro (⟨b,i⟩|i) (⟨d,j⟩|j) h
    · have h₁ : i=j := Subtype.ext (congrArg Prod.fst (Sum.inl.inj h))
      subst j
      cases b <;> cases d <;> simp [pick] at h ⊢
      · exact diff i h.symm
      · exact diff i h
    · simp [pick] at h
    · simp [pick] at h
    · have h₁ : i=j := Subtype.ext (congrArg Prod.fst (Sum.inr.inj h))
      simp [h₁]
  have ok (v : (Bool × R) ⊕ C) : g.edge (pick v)∈G.cut A := by
    cases v with
    | inr j =>
      apply cut_of_mismatch (g.vertical j.1 (col j).choose)
      exact fun e => (col j).choose_spec ((g.mem_marked A _).trans (e.trans (g.mem_marked A _).symm))
    | inl p =>
      obtain ⟨b,i⟩ := p
      cases b
      · apply cut_of_mismatch (g.horizontal i.1 (down i).choose)
        have ⟨h₁,h₂⟩ := (down i).choose_spec
        exact fun e => h₁ ((g.mem_marked A _).mpr (e.mpr ((g.mem_marked A _).mp h₂)))
      · apply cut_of_mismatch (g.horizontal i.1 (up i).choose)
        have ⟨h₁,h₂⟩ := (up i).choose_spec
        exact fun e => h₂ ((g.mem_marked A _).mpr (e.mp ((g.mem_marked A _).mp h₁)))
  let f (v : (Bool × R) ⊕ C) : {e // e∈G.cut A} := ⟨g.edge (pick v),ok v⟩
  have fi : Function.Injective f := fun i j h => ip (g.edge.injective (congrArg Subtype.val h))
  simpa [R,C,S] using Fintype.card_le_of_injective f fi

end CylinderWitness
end
end MO291705

namespace MO291705

open Finset
noncomputable section

def Pure {r n : ℕ} (S : Finset (Site r n)) : Prop :=
  ∀ i j k, (i,j)∈S ↔ (i,k)∈S

theorem medium_pure {r n : ℕ} (height : n+1<2*(r+1)) (S : Finset (Site r n))
    (small : 2*(mixedRows S).card+(mixedCols S).card≤n+1)
    (hl : (n+1)^2<8*S.card) (hr : (n+1)^2<8*(Sᶜ).card) : Pure S := by
  classical
  by_contra bad
  have rp : 0<(mixedRows S).card := by
    by_contra! h
    have e : mixedRows S=∅ := card_eq_zero.mp (by omega)
    apply bad
    intro i j k
    by_contra! hd
    have hm : i∈mixedRows S := by
      apply (mem_mixedRows ..).mpr
      by_cases hi : (i,j)∈S
      · exact ⟨j,k,hi,by tauto⟩
      · exact ⟨k,j,by tauto,hi⟩
    simp [e] at hm
  obtain ⟨i,hi⟩ : ∃ i, i∉mixedRows S := by
    by_contra! h
    rw [eq_univ_of_forall h] at small
    simp only [card_univ,Fintype.card_fin] at small
    omega
  obtain ⟨j,hj⟩ : ∃ j, j∉mixedCols S := by
    by_contra! h
    rw [eq_univ_of_forall h] at small
    simp only [card_univ,Fintype.card_fin] at small
    omega
  have ri (j') : (i,j')∈S ↔ (i,j)∈S := by
    constructor <;> intro hm <;> by_contra hn
    · exact hi ((mem_mixedRows ..).mpr ⟨j',j,hm,hn⟩)
    · exact hi ((mem_mixedRows ..).mpr ⟨j,j',hm,hn⟩)
  have cj (i') : (i',j)∈S ↔ (i,j)∈S := by
    constructor <;> intro hm <;> by_contra hn
    · exact hj ((mem_mixedCols ..).mpr ⟨i',i,hm,hn⟩)
    · exact hj ((mem_mixedCols ..).mpr ⟨i,i',hm,hn⟩)
  have ar : (n+1)^2<8*((mixedRows S).card*(mixedCols S).card) := by
    by_cases h : (i,j)∈S
    · have sub : Sᶜ ⊆ (mixedRows S) ×ˢ (mixedCols S) := by
        rintro ⟨a,b⟩ hab
        have hn := mem_compl.mp hab
        exact mem_product.mpr ⟨(mem_mixedRows ..).mpr ⟨j,b,(cj a).mpr h,hn⟩,
          (mem_mixedCols ..).mpr ⟨i,a,(ri b).mpr h,hn⟩⟩
      have := card_le_card sub
      rw [card_product] at this
      omega
    · have sub : S ⊆ (mixedRows S) ×ˢ (mixedCols S) := by
        rintro ⟨a,b⟩ hab
        exact mem_product.mpr ⟨(mem_mixedRows ..).mpr ⟨b,j,hab,fun hm => h ((cj a).mp hm)⟩,
          (mem_mixedCols ..).mpr ⟨a,i,hab,fun hm => h ((ri b).mp hm)⟩⟩
      have := card_le_card sub
      rw [card_product] at this
      omega
  have hsq := Nat.mul_self_le_mul_self small
  have square : 8*((mixedRows S).card*(mixedCols S).card)≤
      (2*(mixedRows S).card+(mixedCols S).card)^2 := by
    zify
    nlinarith [sq_nonneg (2*((mixedRows S).card:ℤ)-((mixedCols S).card:ℤ))]
  nlinarith

namespace CylinderWitness

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Network V E} {r n : ℕ} (g : CylinderWitness G r n)

theorem pure_touches_end {A : Finset V} (hp : Pure (g.marked A)) (marked : (g.marked A).Nonempty)
    (hc : (G.cut A).card≤n+1) :
    g.site (0,0)∈A ∨ g.site (Fin.last r,0)∈A := by
  classical
  by_contra! no
  let P := fun i : Fin (r+1) => g.site (i,0)∈A
  have row (i j) : (g.site (i,j)∈A) ↔ P i :=
    (g.mem_marked A _).symm.trans ((hp i j 0).trans (g.mem_marked A _))
  have yes : ∃i, P i := by
    obtain ⟨⟨i,j⟩,h⟩ := marked
    exact ⟨i,(row i j).mp ((g.mem_marked A _).mp h)⟩
  have no0 : ¬P 0 := no.1
  have noL : ¬P (Fin.last r) := no.2
  obtain ⟨a,ha,ha'⟩ := outgoing P yes ⟨0,no0⟩
  obtain ⟨b,hb,hb'⟩ := outgoing (fun i => ¬P i) ⟨0,no0⟩ (by simpa using yes)
  have hb'' : P (cycleNext b) := by simpa only [not_not] using hb'
  have al : a≠Fin.last r := fun e => noL (e ▸ ha)
  have bl : b≠Fin.last r := by
    intro e
    rw [e,next_last] at hb''
    exact no0 hb''
  let u : Fin r := ⟨a.val,by have := a.isLt; have : a.val≠r := fun e => al (Fin.ext e); omega⟩
  let v : Fin r := ⟨b.val,by have := b.isLt; have : b.val≠r := fun e => bl (Fin.ext e); omega⟩
  have ue : u.castSucc=a := Fin.ext rfl
  have ve : v.castSucc=b := Fin.ext rfl
  have ue' : u.succ=cycleNext a := by rw [←ue,next_cast]
  have ve' : v.succ=cycleNext b := by rw [←ve,next_cast]
  have ne : u≠v := by
    rintro h
    exact hb ((ue.symm.trans ((congrArg Fin.castSucc h).trans ve)) ▸ ha)
  let pick (ij : Bool × Fin (n+1)) : Fin (n+1) × Fin r := (ij.2,if ij.1 then u else v)
  have hfun (ij : Bool × Fin (n+1)) : g.edge (.inr (pick ij))∈G.cut A := by
    rcases ij with ⟨i,j⟩
    have small {k : Fin r} (h : ¬(P k.castSucc↔P k.succ)) :
        g.edge (.inr (j,k))∈G.cut A := by
      simp only [Network.cut,mem_filter,mem_univ,true_and]
      have hh : ¬(g.site (k.castSucc,j)∈A ↔ g.site (k.succ,j)∈A) :=
        fun e => h ((row _ _).symm.trans (e.trans (row _ _)))
      rcases g.vertical j k with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂]
      · exact hh
      · exact fun e => hh e.symm
    cases i
    · exact small (k := v) (by rw [ve,ve']; tauto)
    · exact small (k := u) (by rw [ue,ue']; tauto)
  let f (ij : Bool × Fin (n+1)) : {e // e∈G.cut A} := ⟨g.edge (.inr (pick ij)),hfun ij⟩
  have hf : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨k,l⟩ he
    have h := Sum.inr.inj (g.edge.injective (congrArg Subtype.val he))
    have e : j=l := congrArg Prod.fst h
    subst l
    cases i <;> cases k <;> simp [pick,ne,Ne.symm ne] at h ⊢
  have h := Fintype.card_le_of_injective f hf
  simp at h
  omega

end CylinderWitness
end
end MO291705

namespace MO291705

open Finset
noncomputable section
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Network V E} {r n : ℕ}

theorem Network.Trace.firstHalf {P F : Finset (Finset V)} {hist}
    (run : G.Trace P hist F) (w : Finset V → ℕ) (N : ℕ)
    (hsmall : ∀ A∈P, 2*w A<N) (hlarge : ∃ A∈F, N≤2*w A) :
    ∃ P∈hist, ∃ Q∈hist, ∃ A∈P, ∃ B∈P, Disjoint A B ∧ A∪B∈Q ∧
      2*w A<N ∧ 2*w B<N ∧ N≤2*w (A∪B) := by
  classical
  induction run with
  | done P =>
    obtain ⟨A,hA,h⟩ := hlarge
    exact False.elim ((hsmall A hA).not_ge h)
  | @next P Q F hist merge run ih =>
    by_cases small : ∀ A∈Q, 2*w A<N
    · obtain ⟨p,hp,q,hq,rest⟩ := ih small hlarge
      exact ⟨p,List.mem_cons_of_mem _ hp,q,List.mem_cons_of_mem _ hq,rest⟩
    · push_neg at small
      obtain ⟨C,hC,hc⟩ := small
      obtain ⟨A,hA,B,hB,hd,_,eq⟩ := merge
      have eqC : C=A∪B := by
        rw [eq,mem_insert] at hC
        rcases hC with h|h
        · exact h
        exact False.elim ((hsmall C (mem_of_mem_erase (mem_of_mem_erase h))).not_ge hc)
      have hin : Q∈hist := by cases run <;> simp
      exact ⟨P,by simp,Q,List.mem_cons_of_mem _ hin,A,hA,B,hB,hd,eqC ▸ hC,
        hsmall A hA,hsmall B hB,eqC ▸ hc⟩

namespace CylinderWitness
variable (g : CylinderWitness G r n)

theorem no_three {A B : Finset V} (hd : Disjoint A B)
    (pA : Pure (g.marked A)) (pU : Pure (g.marked (A∪B)))
    (hA : (g.marked A).Nonempty) (hB : (g.marked B).Nonempty)
    (hC : (g.marked (A∪B)ᶜ).Nonempty)
    (cA : (G.cut A).card≤n+1) (cB : (G.cut B).card≤n+1) (cU : (G.cut (A∪B)).card≤n+1) :
    False := by
  classical
  have pa (i j k) := pA i j k
  have pu (i j k) := pU i j k
  simp only [mem_marked,mem_union] at pa pu
  have dis (v : V) : ¬(v∈A ∧ v∈B) := fun h => disjoint_left.mp hd h.1 h.2
  have pB : Pure (g.marked B) := by
    intro i j k
    simp only [mem_marked]
    have := pa i j k
    have := pu i j k
    have := dis (g.site (i,j))
    have := dis (g.site (i,k))
    tauto
  have pC : Pure (g.marked (A∪B)ᶜ) := by
    intro i j k
    simp only [mem_marked,mem_compl,mem_union]
    exact not_congr (pu i j k)
  have ce : G.cut (A∪B)ᶜ=G.cut (A∪B) := by
    ext e
    simp only [Network.cut,mem_filter,mem_univ,true_and,mem_compl]
    tauto
  have a := g.pure_touches_end pA hA cA
  have b := g.pure_touches_end pB hB cB
  have c := g.pure_touches_end pC hC (ce ▸ cU)
  simp only [mem_compl,mem_union] at c
  have := dis (g.site (0,0))
  have := dis (g.site (Fin.last r,0))
  tauto

include g in
/-- For a cylinder of circumference m and height exceeding m/2, every complete
edge-contraction sequence reaches degree strictly greater than m. -/
theorem strict_bottleneck (hn : 2≤n) (height : n+1<2*(r+1)) {hist}
    (run : G.Trace (Network.starting V) hist {univ}) :
    ∃ P∈hist, ∃ A∈P, n+1<(G.cut A).card := by
  classical
  by_contra! allSmall
  let w := fun A : Finset V => (g.marked A).card
  let N := (r+1)*(n+1)
  let square := (n+1)^2
  have total : square<2*N := by
    have mul := Nat.mul_lt_mul_of_pos_right height (Nat.succ_pos n)
    dsimp [square,N]
    nlinarith
  have nlarge : 2<N := by dsimp [N]; nlinarith
  have init (A : Finset V) (hA : A∈Network.starting V) : 2*w A<N := by
    obtain ⟨v,_,rfl⟩ := mem_image.mp hA
    have s : w {v}≤1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      apply g.site.injective
      simp only [mem_marked,mem_singleton] at hi hj
      exact hi.trans hj.symm
    omega
  have full : g.marked univ=univ := by ext; simp
  have wf : w univ=N := by simp [w,N,full,Site]
  have final : ∃ A∈({univ} : Finset (Finset V)), N≤2*w A := ⟨univ,by simp,by rw [wf]; omega⟩
  obtain ⟨P,hP,Q,hQ,A,hA,B,hB,hd,hU,sA,sB,lU⟩ := run.firstHalf w N init final
  have union (A B : Finset V) : g.marked (A∪B)=g.marked A∪g.marked B := by ext; simp
  have dis : Disjoint (g.marked A) (g.marked B) := by
    apply disjoint_left.mpr
    intro i hi hj
    exact disjoint_left.mp hd ((g.mem_marked _ _).mp hi) ((g.mem_marked _ _).mp hj)
  have add : w (A∪B)=w A+w B := by simp only [w,union,card_union_of_disjoint dis]
  have cm (D : Finset V) : ((g.marked D)ᶜ).card=N-w D := by
    simp [card_compl,N,w,Site]
  have p {D : Finset V} (cut : (G.cut D).card≤n+1) (a : square<8*w D) (b : square<8*(N-w D)) :
      Pure (g.marked D) := medium_pure height _ ((g.mixed_le D).trans cut) a (by rwa [cm])
  have ca := allSmall P hP A hA
  have cb := allSmall P hP B hB
  have cu := allSmall Q hQ (A∪B) hU
  have pa : (g.marked A).Nonempty := card_pos.mp (show 0<w A by omega)
  have pb : (g.marked B).Nonempty := card_pos.mp (show 0<w B by omega)
  have co : (g.marked (A∪B)ᶜ).Nonempty := by
    have e : g.marked (A∪B)ᶜ=(g.marked (A∪B))ᶜ := by ext; simp
    rw [e,←card_pos,cm]
    omega
  by_cases a : square<8*w A
  · have a' := p ca a (by omega)
    by_cases b : square<8*w B
    · have b' := p cb b (by omega)
      have u' : Pure (g.marked (A∪B)) := by
        intro i j l
        simp only [union,mem_union]
        exact or_congr (a' i j l) (b' i j l)
      exact g.no_three hd a' u' pa pb co ca cb cu
    · exact g.no_three hd a' (p cu (by omega) (by omega)) pa pb co ca cb cu
  · have b' := p cb (by omega) (by omega)
    have u' := p cu (by omega) (by omega)
    rw [union_comm A B] at u' co cu
    exact g.no_three hd.symm b' u' pb pa co cb ca cu

end CylinderWitness
end
end MO291705

namespace MO291705.Network

open Finset
noncomputable section
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : Network V E)



theorem valence_sum (A : Finset V) : ∑ a∈A, G.valence a =
    2*(univ.filter (fun e => G.src e∈A ∧ G.dst e∈A)).card+(G.cut A).card := by
  classical
  unfold valence cut
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.card_filter]
  rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> first | rfl | omega | tauto

theorem even_cut (h : ∀ a, Even (G.valence a)) (A : Finset V) : Even (G.cut A).card := by
  have he : Even (∑ a∈A, G.valence a) := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [sum_insert ha]; exact (h a).add ih
  obtain ⟨j,hj⟩ := he
  rw [G.valence_sum] at hj
  exact ⟨j-(univ.filter (fun e => G.src e∈A ∧ G.dst e∈A)).card,by omega⟩

end
end MO291705.Network

namespace MO291705.Network

open Finset
noncomputable section
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {G : Network V E}

theorem Trace.snoc {P Q R h} (run : G.Trace P h Q) (merge : G.MergeStep Q R) :
    G.Trace P (h++[R]) R := by
  induction run with
  | done => exact .next merge (.done _)
  | next step _ ih => exact .next step (ih merge)

def prefixSet (rank : V → ℕ) (k : ℕ) := univ.filter (fun v => rank v≤k)
def sweepState (rank : V → ℕ) (k : ℕ) : Finset (Finset V) :=
  insert (prefixSet rank k) ((univ.filter (fun v => k<rank v)).image (fun v => {v}))

@[simp] theorem mem_prefixSet (rank : V → ℕ) k v : v∈prefixSet rank k ↔ rank v≤k := by
  simp [prefixSet]

theorem mem_sweepState (rank : V → ℕ) k (A : Finset V) :
    A∈sweepState rank k ↔ A=prefixSet rank k ∨ ∃v, k<rank v ∧ {v}=A := by
  simp [sweepState]

theorem merge_of_adjacent {P : Finset (Finset V)} {A B : Finset V} (hA : A∈P) (hB : B∈P)
    (hd : Disjoint A B) (edge : ∃ e, (G.src e∈A ∧ G.dst e∈B) ∨ (G.src e∈B ∧ G.dst e∈A)) :
    G.MergeStep P (insert (A∪B) ((P.erase A).erase B)) := by
  obtain ⟨e,h|h⟩ := edge
  · exact ⟨A,hA,B,hB,hd,⟨e,h⟩,rfl⟩
  · refine ⟨B,hB,A,hA,hd.symm,⟨e,h⟩,?_⟩
    ext x
    simp only [union_comm A B,mem_insert,mem_erase]
    tauto

theorem sweep_next (rank : V → ℕ) (hir : Function.Injective rank) (anchor v : V)
    (h0 : rank anchor=0) {k : ℕ} (hv : rank v=k+1)
    (adj : ∃u, rank u<rank v ∧ ∃e, G.joins e u v) :
    G.MergeStep (sweepState rank k) (sweepState rank (k+1)) := by
  classical
  let A := prefixSet rank k
  let P := sweepState rank k
  have hA : A∈P := (mem_sweepState ..).mpr (Or.inl rfl)
  have hB : {v}∈P := (mem_sweepState ..).mpr (.inr ⟨v,by omega,rfl⟩)
  have hvA : v∉A := by simp [A,hv]
  have dis : Disjoint A {v} := disjoint_singleton_right.mpr hvA
  have eA : prefixSet rank (k+1)=A∪{v} := by
    ext u
    simp only [A,mem_prefixSet,mem_union,mem_singleton]
    constructor
    · intro h
      by_cases a : rank u≤k
      · exact Or.inl a
      · exact Or.inr (hir (by omega))
    · rintro (h|rfl) <;> omega
  have old (u : V) (h : k<rank u) : {u}≠A := by
    intro z
    have : u∈A := z ▸ mem_singleton_self _
    exact h.not_ge ((mem_prefixSet ..).mp this)
  have states : sweepState rank (k+1)=insert (A∪{v}) ((P.erase A).erase {v}) := by
    ext D
    simp only [mem_sweepState,mem_insert,mem_erase,eA]
    constructor
    · rintro (rfl|⟨u,hu,rfl⟩)
      · exact Or.inl rfl
      · right
        refine ⟨?_,old u (by omega),(mem_sweepState ..).mpr (.inr ⟨u,by omega,rfl⟩)⟩
        intro e
        have eu : u=v := Finset.singleton_inj.mp e
        subst u
        omega
    · rintro (e|⟨dV,dA,dP⟩)
      · exact Or.inl e
      · rcases (mem_sweepState ..).mp dP with h|⟨u,hu,rfl⟩
        · exact False.elim (dA h)
        · right
          refine ⟨u,?_,rfl⟩
          by_contra! h
          have eu : u=v := hir (by omega)
          exact dV (congrArg (fun x : V => ({x}:Finset V)) eu)
  rw [states]
  apply merge_of_adjacent hA hB dis
  obtain ⟨u,hu,e,⟨s,d⟩|⟨s,d⟩⟩ := adj
  · exact ⟨e,.inl ⟨s ▸ (mem_prefixSet ..).mpr (by omega),by simp [d]⟩⟩
  · exact ⟨e,.inr ⟨by simp [s],d ▸ (mem_prefixSet ..).mpr (by omega)⟩⟩

/-- A connected ordering whose prefixes and individual vertices have small cuts
gives a complete edge-contraction sequence respecting that same width. -/
theorem sweep_bound (rank : V → ℕ) (hir : Function.Injective rank) (anchor : V)
    (h0 : rank anchor=0) (T W : ℕ) (hT : ∀v,rank v≤T)
    (adj : ∀v, 0<rank v → ∃u,rank u<rank v ∧ ∃e,G.joins e u v)
    (prefixBound : ∀k, (G.cut (prefixSet rank k)).card≤W)
    (singleBound : ∀v, (G.cut {v}).card≤W) :
    ∃ hist, G.Trace (starting V) hist {univ} ∧ ∀P∈hist, ∀A∈P, (G.cut A).card≤W := by
  classical
  have start : sweepState rank 0=starting V := by
    have pf : prefixSet rank 0={anchor} := by
      ext v
      simp only [mem_prefixSet,Nat.le_zero,mem_singleton]
      exact ⟨fun h => hir (h.trans h0.symm),fun h => h ▸ h0⟩
    ext A
    rw [mem_sweepState,pf]
    simp only [starting,mem_image,mem_univ,true_and]
    constructor
    · rintro (rfl|⟨v,_,rfl⟩)
      · exact ⟨_,rfl⟩
      · exact ⟨_,rfl⟩
    · rintro ⟨v,rfl⟩
      by_cases h : 0<rank v
      · exact .inr ⟨v,h,rfl⟩
      · have e : v=anchor := hir (by omega)
        exact .inl (e ▸ rfl)
  have finish : sweepState rank T={univ} := by
    have pf : prefixSet rank T=univ := eq_univ_of_forall (fun v => (mem_prefixSet ..).mpr (hT v))
    ext A
    rw [mem_sweepState,pf,mem_singleton]
    exact ⟨fun h => h.elim id (fun ⟨v,h,_⟩ => False.elim (h.not_ge (hT v))),Or.inl⟩
  have safe (k A) (h : A∈sweepState rank k) : (G.cut A).card≤W := by
    rcases (mem_sweepState ..).mp h with rfl|⟨v,_,rfl⟩
    · exact prefixBound _
    · exact singleBound _
  have partialRun (k : ℕ) : ∃hist, G.Trace (starting V) hist (sweepState rank k) ∧
      ∀P∈hist, ∀A∈P, (G.cut A).card≤W := by
    induction k with
    | zero =>
      refine ⟨[sweepState rank 0],start ▸ .done _,?_⟩
      simpa using safe 0
    | succ k ih =>
      obtain ⟨hist,run,bound⟩ := ih
      by_cases existsV : ∃v, rank v=k+1
      · obtain ⟨v,hv⟩ := existsV
        have step := sweep_next rank hir anchor v h0 hv (adj v (by omega))
        refine ⟨hist++[sweepState rank (k+1)],run.snoc step,?_⟩
        intro P hP
        rcases List.mem_append.mp hP with h|h
        · exact bound P h
        · simp only [List.mem_singleton] at h
          subst P
          exact safe _
      · have eq : sweepState rank (k+1)=sweepState rank k := by
          have e (v : V) : rank v≠k+1 := fun h => existsV ⟨v,h⟩
          have p : prefixSet rank (k+1)=prefixSet rank k := by
            ext v
            simp only [mem_prefixSet]
            have := e v
            omega
          ext A
          simp only [mem_sweepState,p]
          have less (v : V) : k+1<rank v ↔ k<rank v := by have := e v; omega
          simp only [less]
        exact ⟨hist,eq ▸ run,bound⟩
  simpa only [finish] using partialRun T

end
end MO291705.Network

namespace MO291705.Capped
variable {k : ℕ × ℕ}

open Finset








def level : Vertex k → ℕ
  | .lower _ => 0
  | .wall i _ => i.val+1
  | .upper _ => height k+1

def col : Vertex k → ℕ
  | .lower j => j.val
  | .wall _ j => j.val
  | .upper j => j.val

def width : Vertex k → ℕ
  | .lower _ | .upper _ => half k
  | .wall _ _ => side k





@[simp] theorem level_pathVertex j (t : Fin (height k+2)) : level (pathVertex j t)=t.val := by
  unfold pathVertex
  split
  · simp_all [level]
  · split <;> simp only [level] <;> have := t.isLt <;> omega

theorem path_wall_at (j : Fin (side k)) (i : Fin (height k)) :
    pathVertex j ⟨i.val+1,by have := i.isLt; omega⟩=.wall i j := by
  have hi : i.val+1 ≤ height k := i.isLt
  simp [pathVertex,hi]

@[simp] theorem level_around (v : Vertex k) : level (around v)=level v := by cases v <;> rfl



def witness (k : ℕ × ℕ) : CylinderWitness (graph k) (rowPred k) (pred k) where
  site := ⟨fun ij => .wall ij.1 ij.2,by rintro ⟨i,j⟩ ⟨a,b⟩ h; simpa using h⟩
  edge := ⟨Sum.elim (fun ij => .inl (.wall ij.1 ij.2))
    (fun ji => .inr (ji.1,⟨ji.2.val+1,by have := ji.2.isLt; unfold height rowPred at *; omega⟩)),
    by
      rintro (⟨i,j⟩|⟨j,i⟩) (⟨a,b⟩|⟨b,a⟩) h <;> simp at h ⊢
      · exact h
      · exact ⟨h.1,Fin.ext h.2⟩⟩
  horizontal i j := Or.inl ⟨rfl,rfl⟩
  vertical j i := .inl ⟨path_wall_at j i.castSucc,path_wall_at j i.succ⟩

def rank (v : Vertex k) := level v*side k+col v

theorem col_lt (v : Vertex k) : col v<side k := by
  cases v with
  | lower j | upper j => have := j.isLt; simp [col,half,side] at *; omega
  | wall i j => exact j.isLt

theorem level_lt_rank {u v : Vertex k} (h : level u<level v) : rank u<rank v := by
  have hh := Nat.mul_le_mul_right (side k) (show level u+1≤level v from h)
  rw [Nat.add_mul,one_mul] at hh
  have := col_lt u
  unfold rank
  omega

theorem inj_of_coords {x y : Vertex k} (l : level x=level y) (j : col x=col y) : x=y := by
  cases x with
  | lower a => cases y <;> simp [level,col] at l j ⊢ <;> exact Fin.ext j
  | wall i b =>
    have hi := i.isLt
    cases y <;> simp [level,col] at l j ⊢ <;> first | exact ⟨Fin.ext l,Fin.ext j⟩ | omega
  | upper a =>
    cases y with
    | lower d => simp [level] at l
    | wall i b => have hi := i.isLt; simp [level] at l; omega
    | upper d => exact congrArg Vertex.upper (Fin.ext j)

theorem rank_inj : Function.Injective (rank (k:=k)) := by
  intro x y h
  have l : level x=level y := by
    rcases lt_trichotomy (level x) (level y) with a|a|a
    · exact False.elim ((level_lt_rank a).ne h)
    · exact a
    · exact False.elim ((level_lt_rank a).ne h.symm)
  apply inj_of_coords l
  simpa [rank,l] using h

end MO291705.Capped

namespace MO291705.Capped

open Finset
variable {k : ℕ × ℕ}

theorem around_step (v : Vertex k) :
    col (around v)=col v+1 ∨ col (around v)=0 ∧ col v+1=width v := by
  cases v with
  | lower j | upper j =>
    simp only [col,around,width,cycleNext]
    split <;> simp_all [half] <;> have := j.isLt <;> unfold half at * <;> omega
  | wall i j =>
    simp only [col,around,width,cycleNext]
    split <;> simp_all [side] <;> have := j.isLt <;> unfold side at * <;> omega

theorem equal_width {u v : Vertex k} (h : level u=level v) : width u=width v := by
  cases u <;> cases v <;> simp [level,width] at * <;>
    first | rename_i i _ _; have := i.isLt; omega
          | rename_i _ i _; have := i.isLt; omega
          | omega

theorem ring_cut_unique (t : ℕ) {x y : Vertex k}
    (hx : ¬(rank x≤t ↔ rank (around x)≤t)) (hy : ¬(rank y≤t ↔ rank (around y)≤t))
    (dir : rank x≤t ↔ rank y≤t) : x=y := by
  have impossible (x y : Vertex k) (hx : ¬(rank x≤t ↔ rank (around x)≤t))
      (hy : ¬(rank y≤t ↔ rank (around y)≤t)) (le : level x<level y) : False := by
    have a := level_lt_rank le
    have b : rank (around x)<rank y := level_lt_rank (by simpa using le)
    have c : rank x<rank (around y) := level_lt_rank (by simpa using le)
    have d : rank (around x)<rank (around y) := level_lt_rank (by simpa using le)
    omega
  have eq : level x=level y := by
    rcases lt_trichotomy (level x) (level y) with h|h|h
    · exact False.elim (impossible x y hx hy h)
    · exact h
    · exact False.elim (impossible y x hy hx h)
  have xx := around_step x
  have yy := around_step y
  have w := equal_width eq
  apply inj_of_coords eq
  simp only [rank,level_around,←eq] at hx hy dir
  omega

theorem path_strict (j : Fin (side k)) : StrictMono (fun t => rank (pathVertex j t)) := by
  intro a b h
  exact level_lt_rank (by simpa using h)

theorem path_cut_unique (t : ℕ) {j : Fin (side k)} {a b : Fin (height k+1)}
    (ha : ¬(rank (pathVertex j a.castSucc)≤t ↔ rank (pathVertex j a.succ)≤t))
    (hb : ¬(rank (pathVertex j b.castSucc)≤t ↔ rank (pathVertex j b.succ)≤t)) : a=b := by
  have impossible (a b : Fin (height k+1))
      (ha : ¬(rank (pathVertex j a.castSucc)≤t ↔ rank (pathVertex j a.succ)≤t))
      (hb : ¬(rank (pathVertex j b.castSucc)≤t ↔ rank (pathVertex j b.succ)≤t)) (h : a<b) : False := by
    have p := path_strict j (show a.castSucc<a.succ from Fin.castSucc_lt_succ)
    have q := path_strict j (show b.castSucc<b.succ from Fin.castSucc_lt_succ)
    have r := (path_strict j).monotone (show a.succ≤b.castSucc from h)
    dsimp at p q r
    omega
  rcases lt_trichotomy a b with h|h|h
  · exact False.elim (impossible a b ha hb h)
  · exact h
  · exact False.elim (impossible b a hb ha h)

theorem prefix_bound (t : ℕ) : ((graph k).cut (Network.prefixSet rank t)).card ≤ side k+2 := by
  classical
  let C := (graph k).cut (Network.prefixSet rank t)
  let code : Edge k → Fin (side k) ⊕ Bool :=
    Sum.elim (fun v => .inr (decide (rank v≤t))) (fun p => .inl p.1)
  have cr {e : Edge k} (h : e∈C) :
      ¬(rank ((graph k).src e)≤t ↔ rank ((graph k).dst e)≤t) := by
    simpa [C,Network.cut] using h
  have inj : Function.Injective (fun e : {e // e∈C} => code e.1) := by
    rintro ⟨(x|⟨j,a⟩),hx⟩ ⟨(y|⟨l,b⟩),hy⟩ h <;> simp [code] at h ⊢
    · exact ring_cut_unique (x:=x) (y:=y) t (cr hx) (cr hy) h
    · obtain rfl := h
      exact ⟨rfl,path_cut_unique (j:=j) (a:=a) (b:=b) t (cr hx) (cr hy)⟩
  simpa [C] using Fintype.card_le_of_injective (fun e : {e // e∈C} => code e.1) inj

end MO291705.Capped

namespace MO291705.Capped
open Finset
variable {k : ℕ × ℕ}

def cyclePrev {n : ℕ} (j : Fin (n+1)) : Fin (n+1) :=
  if j.val=0 then Fin.last n else ⟨j.val-1,by have := j.isLt; omega⟩

@[simp] theorem next_prev {n : ℕ} (j : Fin (n+1)) : cycleNext (cyclePrev j)=j := by
  by_cases h : j.val=0
  · rw [cyclePrev,if_pos h,next_last]
    exact Fin.ext h.symm
  · apply Fin.ext
    have lt := j.isLt
    simp only [cyclePrev,if_neg h,cycleNext]
    split <;> simp_all <;> omega

@[simp] theorem prev_next {n : ℕ} (j : Fin (n+1)) : cyclePrev (cycleNext j)=j := by
  apply Fin.ext
  have := j.isLt
  simp only [cyclePrev,cycleNext]
  split <;> split <;> simp_all <;> omega

def back : Vertex k → Vertex k
  | .lower j => .lower (cyclePrev j)
  | .wall i j => .wall i (cyclePrev j)
  | .upper j => .upper (cyclePrev j)

@[simp] theorem around_back (v : Vertex k) : around (back v)=v := by cases v <;> simp [around,back]
@[simp] theorem back_around (v : Vertex k) : back (around v)=v := by cases v <;> simp [around,back]

theorem next_ne {n : ℕ} (hn : 0<n) (j : Fin (n+1)) : cycleNext j≠j := by
  intro eq
  have e := congrArg Fin.val eq
  unfold cycleNext at e
  split at e <;> simp at e <;> omega

theorem around_ne (v : Vertex k) : around v≠v := by
  cases v <;> simp [around,next_ne (n:=k.1+2) (by omega),next_ne (n:=pred k) (by unfold pred; omega)]

theorem loopless (e : Edge k) : (graph k).src e≠(graph k).dst e := by
  rcases e with v|⟨j,a⟩
  · exact (around_ne v).symm
  · intro h
    have := congrArg level h
    simp [graph] at this

def evenCol (p : Fin (half k)) : Fin (side k) := ⟨2*p.val,by have := p.isLt; unfold side half at *; omega⟩
def oddCol (p : Fin (half k)) : Fin (side k) := ⟨2*p.val+1,by have := p.isLt; unfold side half at *; omega⟩

def ports : Vertex k → (Fin (side k) × Fin (height k+1)) × (Fin (side k) × Fin (height k+1))
  | .lower p => ((evenCol p,0),(oddCol p,0))
  | .wall i j => ((j,i.castSucc),(j,i.succ))
  | .upper p => ((evenCol p,Fin.last _),(oddCol p,Fin.last _))

theorem mem_lower (j : Fin (side k)) (t : Fin (height k+2)) (p : Fin (half k)) :
    pathVertex j t=.lower p ↔ t.val=0 ∧ j.val/2=p.val := by
  unfold pathVertex
  split
  · simp_all [pair,Fin.ext_iff,-Fin.val_eq_zero_iff]
  · split <;> simp_all [pair,Fin.ext_iff,-Fin.val_eq_zero_iff]

theorem mem_upper (j : Fin (side k)) (t : Fin (height k+2)) (p : Fin (half k)) :
    pathVertex j t=.upper p ↔ t.val=height k+1 ∧ j.val/2=p.val := by
  have := t.isLt
  unfold pathVertex
  split
  · simp_all [pair,Fin.ext_iff,-Fin.val_eq_zero_iff]
  · split <;> simp_all [pair,Fin.ext_iff,-Fin.val_eq_zero_iff] <;> omega

theorem mem_wall (j : Fin (side k)) (t : Fin (height k+2)) (i : Fin (height k)) (c : Fin (side k)) :
    pathVertex j t=.wall i c ↔ t.val=i.val+1 ∧ j=c := by
  have := i.isLt
  unfold pathVertex
  split
  · simp_all [Fin.ext_iff,-Fin.val_eq_zero_iff]
  · split <;> simp_all [Fin.ext_iff,-Fin.val_eq_zero_iff] <;> omega

theorem vertical_iff (v : Vertex k) (e : Fin (side k) × Fin (height k+1)) :
    (graph k).src (.inr e)=v ∨ (graph k).dst (.inr e)=v ↔ e=(ports v).1 ∨ e=(ports v).2 := by
  rcases e with ⟨j,t⟩
  have lt := t.isLt
  cases v <;> simp [graph,mem_lower,mem_upper,mem_wall,ports,evenCol,oddCol,Fin.ext_iff,-Fin.val_eq_zero_iff] <;> omega

theorem cut_single (v : Vertex k) : ((graph k).cut {v}).card=4 := by
  classical
  have backNe : v≠back v := by
    intro h
    exact around_ne v ((congrArg around h).trans (around_back v))
  have portsNe : (ports v).1≠(ports v).2 := by
    cases v <;> simp [ports,evenCol,oddCol,Fin.ext_iff]
  have eq : (graph k).cut {v}={.inl v,.inl (back v),.inr (ports v).1,.inr (ports v).2} := by
    ext e
    have n := loopless e
    simp only [Network.cut,mem_filter,mem_univ,true_and,mem_singleton,mem_insert]
    have iff : (¬((graph k).src e=v ↔ (graph k).dst e=v)) ↔
        (graph k).src e=v ∨ (graph k).dst e=v := by
      by_cases hs : (graph k).src e=v <;> by_cases ht : (graph k).dst e=v <;> simp_all
    rw [iff]
    cases e with
    | inl x =>
      simp only [graph,Sum.elim_inl,id_eq,Sum.inl.injEq,Sum.inl_ne_inr,false_or,or_false]
      have eq : around x=v ↔ x=back v := ⟨fun h => by simpa using congrArg back h,fun h => by simp [h]⟩
      tauto
    | inr p => simpa using vertical_iff v p
  simp [eq,backNe,portsNe]

theorem regular (v : Vertex k) : (graph k).valence v=4 := by
  have empty : univ.filter (fun e : Edge k => (graph k).src e∈({v}:Finset _) ∧ (graph k).dst e∈({v}:Finset _))=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    exact fun h => loopless e (h.1.trans h.2.symm)
  have h := (graph k).valence_sum {v}
  rw [empty] at h
  simpa [cut_single] using h

theorem lower_bound {hist} (run : (graph k).Trace (Network.starting _) hist {univ}) :
    ∃P∈hist, ∃A∈P, side k+2≤((graph k).cut A).card := by
  obtain ⟨P,hP,A,hA,h⟩ := (witness k).strict_bottleneck (by unfold pred; omega) (by unfold rowPred pred; omega) run
  obtain ⟨q,hq⟩ := (graph k).even_cut (fun v => by rw [regular]; decide) A
  refine ⟨P,hP,A,hA,?_⟩
  unfold pred side at *
  omega

end MO291705.Capped

namespace MO291705.Capped

variable {k : ℕ × ℕ}

theorem next_twice_ne {n : ℕ} (hn : 2≤n) (j : Fin (n+1)) : cycleNext (cycleNext j)≠j := by
  intro eq
  have e := congrArg Fin.val eq
  by_cases a : j.val<n
  · have u : cycleNext j=⟨j.val+1,by omega⟩ := dif_pos a
    rw [u] at e
    unfold cycleNext at e
    split at e <;> simp at * <;> omega
  · have u : cycleNext j=0 := dif_neg a
    rw [u] at e
    have pos : 0<n := by omega
    have nz : cycleNext (0:Fin (n+1))=⟨1,by omega⟩ := dif_pos (show (0:Fin (n+1)).val<n from pos)
    rw [nz] at e
    change 1=j.val at e
    have := j.isLt
    omega

theorem around_twice_ne (v : Vertex k) : around (around v)≠v := by
  cases v <;> simp [around,next_twice_ne (n:=k.1+2) (by omega),next_twice_ne (n:=pred k) (by unfold pred; omega)]

theorem vertical_injective {p q : Fin (side k) × Fin (height k+1)}
    (hs : (graph k).src (.inr p)=(graph k).src (.inr q))
    (hd : (graph k).dst (.inr p)=(graph k).dst (.inr q)) : p=q := by
  rcases p with ⟨j,a⟩
  rcases q with ⟨l,b⟩
  have levelEq := congrArg level hs
  change level (pathVertex j a.castSucc)=level (pathVertex l b.castSucc) at levelEq
  simp only [level_pathVertex,Fin.val_castSucc] at levelEq
  have eqab := Fin.ext levelEq
  subst b
  have eq : j=l := by
    by_cases ha : a.val=0
    · have az : a=0 := Fin.ext ha
      subst a
      change pathVertex j ⟨0+1,_⟩=pathVertex l ⟨0+1,_⟩ at hd
      have z (j : Fin (side k)) : pathVertex j ⟨0+1,by unfold height rowPred; omega⟩=.wall 0 j := by
        simpa only [Fin.val_zero] using path_wall_at j (0:Fin (height k))
      rw [z,z] at hd
      simpa using hd
    · let i : Fin (height k) := ⟨a.val-1,by have := a.isLt; omega⟩
      have eq : a.val=i.val+1 := by dsimp [i]; omega
      have ae : a.castSucc=(⟨i.val+1,by have := i.isLt; omega⟩:Fin (height k+2)) := Fin.ext eq
      change pathVertex j a.castSucc=pathVertex l a.castSucc at hs
      rw [ae,path_wall_at,path_wall_at] at hs
      simpa using hs
  simp [eq]

/-- The undirected input has no parallel edge labels, in either orientation. -/
theorem edge_unique {e f : Edge k} (h : (graph k).joins e ((graph k).src f) ((graph k).dst f)) : e=f := by
  cases e with
  | inl v =>
    cases f with
    | inl w =>
      rcases h with ⟨s,_⟩|⟨s,d⟩
      · exact congrArg Sum.inl s
      · change v=around w at s
        change around v=w at d
        exact False.elim (around_twice_ne w (s ▸ d))
    | inr p =>
      rcases h with ⟨s,d⟩|⟨s,d⟩ <;> have a := congrArg level s <;> have b := congrArg level d <;>
        simp [graph] at a b <;> omega
  | inr p =>
    cases f with
    | inl w =>
      rcases h with ⟨s,d⟩|⟨s,d⟩ <;> have a := congrArg level s <;> have b := congrArg level d <;>
        simp [graph] at a b <;> omega
    | inr q =>
      rcases h with ⟨s,d⟩|⟨s,d⟩
      · exact congrArg Sum.inr (vertical_injective s d)
      · have a := congrArg level s
        have b := congrArg level d
        simp [graph] at a b
        omega

end MO291705.Capped

namespace MO291705.Capped
variable {k : ℕ × ℕ}







theorem project_onto : Function.Surjective (project (k:=k)) := by
  intro v
  cases v with
  | lower p => exact ⟨(0,evenCol p),(mem_lower ..).mpr ⟨rfl,by simp [evenCol]⟩⟩
  | wall i j => exact ⟨(_,j),path_wall_at j i⟩
  | upper p => exact ⟨(Fin.last _,evenCol p),(mem_upper ..).mpr ⟨rfl,by simp [evenCol]⟩⟩

theorem pair_adj {j l : Fin (side k)} (h : j.val/2=l.val/2) :
    j=l ∨ cycleNext j=l ∨ cycleNext l=j := by
  have next {a b : Fin (side k)} (e : a.val+1=b.val) : cycleNext a=b := by
    have lt := b.isLt
    have p : a.val<pred k := by unfold side pred at *; omega
    apply Fin.ext
    simpa only [cycleNext,dif_pos p] using e
  by_cases eq : j.val=l.val
  · exact Or.inl (Fin.ext eq)
  · by_cases le : j.val<l.val
    · exact .inr (.inl (next (by omega)))
    · exact .inr (.inr (next (by omega)))

/-- Every fiber is a singleton or a pair connected by an edge of the end ring. -/
theorem fibers {x y : GridVertex k} (h : project x=project y) :
    x=y ∨ ∃e,(cylinder k).joins e x y := by
  rcases x with ⟨t,j⟩
  rcases y with ⟨u,l⟩
  have lev := congrArg level h
  simp only [project,level_pathVertex] at lev
  have eq := Fin.ext lev
  subst u
  have ej : j=l ∨ cycleNext j=l ∨ cycleNext l=j := by
    change pathVertex j t=pathVertex l t at h
    cases e : pathVertex l t with
    | lower p =>
      exact pair_adj (((mem_lower ..).mp (h.trans e)).2.trans ((mem_lower ..).mp e).2.symm)
    | upper p =>
      exact pair_adj (((mem_upper ..).mp (h.trans e)).2.trans ((mem_upper ..).mp e).2.symm)
    | wall i c =>
      exact Or.inl (((mem_wall ..).mp (h.trans e)).2.trans ((mem_wall ..).mp e).2.symm)
  rcases ej with rfl|eq|eq
  · exact Or.inl rfl
  · exact Or.inr ⟨.inl (t,j),Or.inl ⟨rfl,congrArg (fun a => (t,a)) eq⟩⟩
  · exact Or.inr ⟨.inl (t,l),Or.inr ⟨rfl,congrArg (fun a => (t,a)) eq⟩⟩

theorem next_odd (p : Fin (half k)) : pair (cycleNext (oddCol p))=cycleNext p := by
  apply Fin.ext
  have := p.isLt
  by_cases hp : p.val<k.1+2
  · have hd : 2*p.val+1<2*k.1+5 := by omega
    have q : cycleNext (oddCol p)=⟨2*p.val+1+1,by omega⟩ :=
      dif_pos (show (oddCol p).val<pred k from hd)
    rw [q]
    simp only [cycleNext,dif_pos hp,pair]
    omega
  · have hd : ¬(2*p.val+1<2*k.1+5) := by omega
    have q : cycleNext (oddCol p)=0 := dif_neg (show ¬((oddCol p).val<pred k) from hd)
    rw [q]
    simp only [cycleNext,dif_neg hp,pair,Fin.val_zero,Nat.zero_div]

/-- Every input edge lifts to a real edge of the planar cylinder.
Together with connected fibers this gives an explicit graph-minor certificate. -/
theorem lift_edge (e : Edge k) : ∃f : GridEdge k,
    project ((cylinder k).src f)=(graph k).src e ∧ project ((cylinder k).dst f)=(graph k).dst e := by
  rcases e with v|⟨j,t⟩
  · cases v with
    | lower p =>
      refine ⟨.inl (0,oddCol p),(mem_lower ..).mpr ⟨rfl,by simp [cylinder,oddCol]; omega⟩,(mem_lower ..).mpr ⟨rfl,?_⟩⟩
      exact congrArg Fin.val (next_odd p)
    | wall i j =>
      exact ⟨.inl (⟨i.val+1,by have := i.isLt; omega⟩,j),path_wall_at j i,path_wall_at (cycleNext j) i⟩
    | upper p =>
      refine ⟨.inl (Fin.last _,oddCol p),(mem_upper ..).mpr ⟨rfl,by simp [cylinder,oddCol]; omega⟩,
        (mem_upper ..).mpr ⟨rfl,?_⟩⟩
      exact congrArg Fin.val (next_odd p)
  · exact ⟨.inr (j,t),rfl,rfl⟩

end MO291705.Capped

namespace MO291705.Capped
open Finset
variable {k : ℕ × ℕ}

def vertexEquiv (k : ℕ × ℕ) : Vertex k ≃ Fin (half k) ⊕ (Fin (height k) × Fin (side k) ⊕ Fin (half k)) where
  toFun
    | .lower p => .inl p
    | .wall i j => .inr (.inl (i,j))
    | .upper p => .inr (.inr p)
  invFun
    | .inl p => .lower p
    | .inr (.inl (i,j)) => .wall i j
    | .inr (.inr p) => .upper p
  left_inv x := by cases x <;> rfl
  right_inv := by rintro (x|(⟨i,j⟩|p)) <;> rfl

theorem order (k : ℕ × ℕ) : Fintype.card (Vertex k)=height k*side k+side k := by
  rw [Fintype.card_congr (vertexEquiv k)]
  simp [pow_two,half,side]
  ring

theorem earlier (v : Vertex k) (positive : 0<rank v) :
    ∃u,rank u<rank v ∧ ∃e,(graph k).joins e u v := by
  cases v with
  | lower p =>
    have hp : 0<p.val := by simpa [rank,level,col] using positive
    let q : Fin (k.1+2) := ⟨p.val-1,by have := p.isLt; unfold half at *; omega⟩
    have eq : q.succ=p := Fin.ext (by dsimp [q]; omega)
    refine ⟨.lower q.castSucc,?_,.inl (.lower q.castSucc),.inl ⟨rfl,?_⟩⟩
    · simp only [rank,level,col,Fin.val_castSucc,Nat.zero_mul,Nat.zero_add]
      change p.val-1<p.val
      omega
    · change Vertex.lower (cycleNext q.castSucc)=Vertex.lower p
      rw [next_cast,eq]
  | wall i j =>
    refine ⟨pathVertex j i.castSucc.castSucc,?_,.inr (j,i.castSucc),.inl ⟨rfl,?_⟩⟩
    · apply level_lt_rank
      rw [level_pathVertex]
      exact Nat.lt_succ_self _
    · exact path_wall_at j i
  | upper p =>
    let j := evenCol p
    refine ⟨pathVertex j (Fin.last (height k)).castSucc,?_,.inr (j,Fin.last (height k)),.inl ⟨rfl,?_⟩⟩
    · apply level_lt_rank
      rw [level_pathVertex]
      exact Nat.lt_succ_self _
    · change pathVertex j (Fin.last (height k)).succ=.upper p
      apply (mem_upper ..).mpr
      simp [j,evenCol]

theorem upper_bound (k : ℕ × ℕ) :
    ∃ hist, (graph k).Trace (Network.starting _) hist {univ} ∧
      ∀P∈hist, ∀A∈P, ((graph k).cut A).card ≤ side k+2 := by
  classical
  apply Network.sweep_bound rank rank_inj (Vertex.lower 0) (by simp [rank,level,col])
    ((height k+2)*side k) (side k+2) _ earlier prefix_bound _
  · intro v
    have l : level v ≤ height k+1 := by
      cases v with
      | wall i j => have := i.isLt; simp [level]
      | lower _ | upper _ => simp [level]
    have le := Nat.mul_le_mul_right (side k) l
    have c := col_lt v
    unfold rank
    rw [show height k+2=height k+1+1 by omega,Nat.add_mul,one_mul]
    omega
  · intro v
    rw [cut_single]
    unfold side
    omega

/-- The optimal largest degree, retaining every parallel edge and deleting loops,
is exactly m+2 on this explicit 4-regular family on m²+m vertices. -/
theorem exact_width (k : ℕ × ℕ) (W : ℕ) :
    (∃hist, (graph k).Trace (Network.starting _) hist {univ} ∧
      ∀P∈hist, ∀A∈P, ((graph k).cut A).card≤W) ↔ side k+2≤W := by
  constructor
  · rintro ⟨hist,run,small⟩
    obtain ⟨P,hP,A,hA,large⟩ := lower_bound run
    exact large.trans (small P hP A hA)
  · intro h
    obtain ⟨hist,run,small⟩ := upper_bound k
    exact ⟨hist,run,fun P hP A hA => (small P hP A hA).trans h⟩

end MO291705.Capped

open MO291705.Capped in
theorem OMA.solution : type_of% @OMA.S_mo_291705.main := by
  intro k
  exact ⟨order k,by intro h; rw [order]; simp only [side,height,rowPred,h]; ring,loopless,fun _ _ => edge_unique,regular,project_onto,
    fun _ _ => fibers,lift_edge,exact_width k⟩
