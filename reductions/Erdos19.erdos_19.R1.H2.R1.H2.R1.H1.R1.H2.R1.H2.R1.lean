import OMAReductions.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-! A five-cycle common-transversal packing reduction.
Credit: @AmfixXx (Certyfikat). Parent reduction by @sanchan, PR #24551.
H1 isolates a local geometric packing lemma: classify a common transversal
by the number (0, 1, 2) of shared intersection points of the induced C5.
The private-point pair budget gives 5*f0+2*f1 <= 5*(s-2)^2. The five
possible double-shared patterns form another C5; q is the number of used
shared points. Hence f2 <= q <= 5 and f1+q <= 5*(s-2).
The arithmetic adapter derives the common-transversal bound s*(s-1)
and upper bounds on small transversals, then applies it simultaneously to
all unused blocks other than x and left mates of right mates that reach
an unused block other than x. H2 retains the original premises and these
new necessary constraints. H1/H2 are residual hypotheses, not established
by the adapter. See the accompanying written counting proof of H1.
-/
namespace OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ (n s : ℕ) (K F : Finset (Finset (Fin n))) (A B C D E : Finset (Fin n)),
    2 ≤ s → (∀ X∈K,∀ Y∈K,X≠Y → (X∩Y).card≤1) → F⊆K →
    A∈K → B∈K → C∈K → D∈K → E∈K →
    A≠B → A≠C → A≠D → A≠E → B≠C → B≠D → B≠E → C≠D → C≠E → D≠E →
    A.card ≤ s → B.card ≤ s → C.card ≤ s → D.card ≤ s → E.card ≤ s →
    Disjoint A B → Disjoint B C → Disjoint C D → Disjoint D E → Disjoint E A →
    ¬ Disjoint A C → ¬ Disjoint A D → ¬ Disjoint B D → ¬ Disjoint B E → ¬ Disjoint C E →
    (∀ X∈F, X≠A ∧ X≠B ∧ X≠C ∧ X≠D ∧ X≠E) →
    (∀ X∈F, ¬ Disjoint X A ∧ ¬ Disjoint X B ∧ ¬ Disjoint X C ∧ ¬ Disjoint X D ∧ ¬ Disjoint X E) →
    ∃ f0 f1 f2 q : ℕ, F.card=f0+f1+f2 ∧ 5*f0+2*f1≤5*(s-2)^2 ∧
      f1+q≤5*(s-2) ∧ f2≤q ∧ f2≤5 ∧
      (F.filter fun X => X.card≤3).card≤f2 ∧ (F.filter fun X => X.card≤4).card≤f1+f2

def H2 : Prop :=
  ∀ (n r m s : ℕ) (K U F : Finset (Finset (Fin n))) (L R : Fin m → Finset (Fin n)) (i j : Fin m)
    (x : Finset (Fin n)), (3≤r ∧ r*r+r-1≤n ∧ n≤r*((n-r)/(r-1)) ∧ (∃ T∈K,T.card=r) ∧ (∀ A∈K,r≤A.card) ∧
    (∀ A∈K,∀ B∈K,A≠B → (A∩B).card≤1) ∧ (∀ T∈K,n≤((K.erase T).filter fun A => (T∩A).Nonempty).card) ∧
    3≤(K.filter fun A=>3≤A.card).card ∧ (¬ ∃ e : Fin n ≃ Fin n,∀ A∈K.image (Finset.map e.toEmbedding),3≤A.card → ∃ l r : Fin n,A=Finset.Icc l r) ∧
    (¬ ∃ P Q : Finset (Finset (Fin n)),P∪Q=K ∧ Disjoint P Q ∧ (∀ A∈P,∀ B∈P,A≠B → (A∩B).Nonempty) ∧
    (∀ A∈Q,∀ B∈Q,A≠B → (A∩B).Nonempty)) ∧ (¬ ∃ T⊆K,T.card=3 ∧ ∀ A∈T,∀ B∈T,A≠B → Disjoint A B) ∧
    (∀ t,L t∈K) ∧ (∀ t,R t∈K) ∧ Function.Injective L ∧ Function.Injective R ∧ (∀ a b,L a≠R b) ∧
    (∀ t,Disjoint (L t) (R t)) ∧ U⊆K ∧ 2≤U.card ∧ (∀ A∈U,∀ B∈U,¬ Disjoint A B) ∧ (∀ t,∀ A∈U,¬ Disjoint (L t) A) ∧
    (∀ t,L t∉U) ∧ (∀ t,R t∉U) ∧ K.card=U.card+2*m ∧ U.card+m=n+1 ∧ (2 * (r - 1) < m) ∧
    (¬ ∃ w : Fin n → ℝ,∀ A∈U∪univ.image L,∑ v∈A,w v=1) ∧ (∀ a b,a≠b → Disjoint (L a) (L b) →
    ∀ y∈U,∀ z∈U,y≠z → ¬ (Disjoint y (R a) ∧ Disjoint z (R b))) ∧ i≠j ∧ Disjoint (L i) (L j) ∧
    ¬ Disjoint (R i) (R j) ∧ ¬ Disjoint (R i) (L j) ∧ ¬ Disjoint (L i) (R j) ∧ x∈U ∧
    (∀ y∈U,(Disjoint y (R i) ↔ y=x) ∧ (Disjoint y (R j) ↔ y=x)) ∧
    (∀ k,k≠i → k≠j → (∀ y∈U,y≠x → ¬ Disjoint y (R k)) ∨
    (¬ Disjoint (L k) (L i) ∧ ¬ Disjoint (L k) (L j) ∧ ¬ Disjoint (L k) (R i) ∧ ¬ Disjoint (L k) (R j)))) →
    s=max x.card (max (R i).card (max (L i).card (max (L j).card (R j).card))) →
    F=U.erase x ∪ ((univ : Finset (Fin m)).filter fun k => ∃ y∈U,y≠x ∧ Disjoint y (R k)).image L →
    F.card ≤ s*(s-1) → (F.filter fun A => A.card≤3).card≤5 → (F.filter fun A => A.card≤4).card≤5*(s-2) →
    ∃ l v : Fin (m+1) → Finset (Fin n),(∀ t,l t∈K) ∧ (∀ t,v t∈K) ∧ Function.Injective l ∧
    Function.Injective v ∧ (∀ a b,l a≠v b) ∧ ∀ t,Disjoint (l t) (v t)

/-- Eliminate the auxiliary pattern counts by elementary arithmetic. -/
lemma pattern_bounds (s N N3 N4 f0 f1 f2 q : ℕ) (hs : 2 ≤ s)
    (hN : N=f0+f1+f2) (hp : 5*f0+2*f1≤5*(s-2)^2)
    (h1 : f1+q≤5*(s-2)) (h2 : f2≤q) (h5 : f2≤5)
    (h3 : N3≤f2) (h4 : N4≤f1+f2) :
    N ≤ s*(s-1) ∧ N3≤5 ∧ N4≤5*(s-2) := by
  let t := s-2
  have hst : s=t+2 := by dsimp [t]; omega
  have he : s*(s-1)=t^2+3*t+2 := by
    rw [hst, show t+2-1=t+1 by omega]
    ring
  change 5*f0+2*f1≤5*t^2 at hp
  change f1+q≤5*t at h1
  have hb : N≤t^2+3*t+2 := by omega
  exact ⟨by rwa [he], by omega, by omega⟩

set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  intro h1 h2 n r K hr gap pack witness size linear degree many disorder nonsplit tri
    m L R U lk rk il ir apart matched sub hu2 um lm lo ro count total band weight five cycle
  obtain ⟨i,j,hij,mid,hrirj,hrilj,hlirj,x,hx,unique,isolated⟩ := cycle
  let Q : Finset (Fin m) := univ.filter fun k => ∃ y∈U,y≠x ∧ Disjoint y (R k)
  let F : Finset (Finset (Fin n)) := U.erase x ∪ Q.image L
  let s := max x.card (max (R i).card (max (L i).card (max (L j).card (R j).card)))
  have hxK := sub hx
  have xRi : Disjoint x (R i) := (unique x hx).1.mpr rfl
  have xRj : Disjoint x (R j) := (unique x hx).2.mpr rfl
  have hxs : x.card ≤ s := le_max_left _ _
  have hrs : r ≤ s := (size x hxK).trans hxs
  have hs : 2 ≤ s := by omega
  have riS : (R i).card ≤ s := (le_max_left _ _).trans (le_max_right _ _)
  have liS : (L i).card ≤ s := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have ljS : (L j).card ≤ s := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have rjS : (R j).card ≤ s := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have qinfo (k : Fin m) (hk : ∃ y∈U,y≠x ∧ Disjoint y (R k)) :
      k≠i ∧ k≠j ∧ (¬ Disjoint (L k) (L i) ∧ ¬ Disjoint (L k) (L j) ∧
        ¬ Disjoint (L k) (R i) ∧ ¬ Disjoint (L k) (R j)) := by
    obtain ⟨y,hy,hyx,hdy⟩ := hk
    have hki : k≠i := by
      intro he
      subst k
      exact hyx ((unique y hy).1.mp hdy)
    have hkj : k≠j := by
      intro he
      subst k
      exact hyx ((unique y hy).2.mp hdy)
    rcases isolated k hki hkj with dead | allMeet
    · exact (dead y hy hyx hdy).elim
    · exact ⟨hki,hkj,allMeet⟩
  have casesF (X : Finset (Fin n)) (hX : X∈F) :
      X∈U.erase x ∨ ∃ k, (∃ y∈U,y≠x ∧ Disjoint y (R k)) ∧ L k=X := by
    change X∈U.erase x ∪ Q.image L at hX
    rcases Finset.mem_union.mp hX with hu | hl
    · exact Or.inl hu
    · obtain ⟨k,hk,he⟩ := Finset.mem_image.mp hl
      exact Or.inr ⟨k,(Finset.mem_filter.mp hk).2,he⟩
  have fsub : F⊆K := by
    intro X hX
    rcases casesF X hX with hu | ⟨k,hk,rfl⟩
    · exact sub (Finset.mem_of_mem_erase hu)
    · exact lk k
  have fne : ∀ X∈F,X≠x ∧ X≠R i ∧ X≠L i ∧ X≠L j ∧ X≠R j := by
    intro X hX
    rcases casesF X hX with hu | ⟨k,hk,rfl⟩
    · obtain ⟨hne,hU⟩ := Finset.mem_erase.mp hu
      exact ⟨hne,fun he => ro i (he ▸ hU),fun he => lo i (he ▸ hU),
        fun he => lo j (he ▸ hU),fun he => ro j (he ▸ hU)⟩
    · obtain ⟨hki,hkj,_⟩ := qinfo k hk
      exact ⟨fun he => lo k (he.symm ▸ hx),apart k i,il.ne hki,il.ne hkj,apart k j⟩
  have fmeet : ∀ X∈F,¬ Disjoint X x ∧ ¬ Disjoint X (R i) ∧ ¬ Disjoint X (L i) ∧
      ¬ Disjoint X (L j) ∧ ¬ Disjoint X (R j) := by
    intro X hX
    rcases casesF X hX with hu | ⟨k,hk,rfl⟩
    · obtain ⟨hne,hU⟩ := Finset.mem_erase.mp hu
      exact ⟨um X hU x hx,fun hd => hne ((unique X hU).1.mp hd),
        fun hd => lm i X hU hd.symm,fun hd => lm j X hU hd.symm,
        fun hd => hne ((unique X hU).2.mp hd)⟩
    · obtain ⟨hki,hkj,hLi,hLj,hRi,hRj⟩ := qinfo k hk
      exact ⟨lm k x hx,hRi,hLi,hLj,hRj⟩
  obtain ⟨f0,f1,f2,q,hN,hp,hq,hf2,h5,h3,h4⟩ :=
    h1 n s K F x (R i) (L i) (L j) (R j) hs linear fsub hxK (rk i) (lk i) (lk j) (rk j)
      (fun he => ro i (he ▸ hx)) (fun he => lo i (he ▸ hx))
      (fun he => lo j (he ▸ hx)) (fun he => ro j (he ▸ hx))
      (Ne.symm (apart i i)) (Ne.symm (apart j i)) (ir.ne hij) (il.ne hij) (apart i j) (apart j j)
      hxs riS liS ljS rjS xRi (matched i).symm mid (matched j) xRj.symm
      (fun hd => lm i x hx hd.symm) (fun hd => lm j x hx hd.symm) hrilj hrirj hlirj fne fmeet
  obtain ⟨bound,bound3,bound4⟩ := pattern_bounds s F.card (F.filter fun X => X.card≤3).card
    (F.filter fun X => X.card≤4).card f0 f1 f2 q hs hN hp hq hf2 h5 h3 h4
  exact h2 n r m s K U F L R i j x
    ⟨hr,gap,pack,witness,size,linear,degree,many,disorder,nonsplit,tri,lk,rk,il,ir,apart,matched,
      sub,hu2,um,lm,lo,ro,count,total,band,weight,five,hij,mid,hrirj,hrilj,hlirj,hx,unique,isolated⟩
    rfl rfl bound bound3 bound4

end OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
