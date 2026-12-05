import OMAReductions.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-! Half-integral neighborhood obstruction for the half-dead mate case.
Credit: @AmfixXx (Certyfikat). Parent @sanchan, PR #24900;
5-edge augmentation @zarnab222-dev. H1 is a special case of the
fractional EFL theorem of Kahn and Seymour (Combinatorica 12 (1992),
155–160, DOI 10.1007/BF01204719): weights 1 on an intersecting family,
0 on its disjointness neighborhood, and 1/2 elsewhere. The absence
of three disjoint blocks makes these weights a valid fractional dual.
The adapter derives two distinct unmatched ends with distinct mates,
and excludes the five- and seven-edge augmentations at the new mate.
H2 is the residual geometric problem; neither H1 nor H2 is assumed proved
by the adapter. -/
namespace OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ) (K W : Finset (Finset (Fin n))),
    (∀ A ∈ K, 2 ≤ A.card) →
    (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
    (¬ ∃ T ⊆ K, T.card = 3 ∧ ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B) →
    W ⊆ K → (∀ A ∈ W, ∀ B ∈ W, ¬ Disjoint A B) →
    K.card + W.card ≤ 2*n + (K.filter fun A => ∃ B ∈ W, Disjoint B A).card

def H2 : Prop :=
  ∀ (n r m : ℕ) (K U : Finset (Finset (Fin n))) (L R : Fin m → Finset (Fin n)) (i j : Fin m) (y :
  Finset (Fin n)), (3 ≤ r ∧ r*r+r-1 ≤ n ∧ n ≤ r*((n-r)/(r-1)) ∧ (∃ T∈K,T.card=r) ∧ (∀ A∈K,r≤A.card) ∧
  (∀ A∈K,∀ B∈K,A≠B → (A∩B).card≤1) ∧ (∀ T∈K,n≤((K.erase T).filter fun A => (T∩A).Nonempty).card) ∧
  3≤(K.filter fun A=>3≤A.card).card ∧ (¬ ∃ e : Fin n ≃ Fin n,∀ A∈K.image (Finset.map
  e.toEmbedding),3≤A.card → ∃ l r : Fin n,A=Finset.Icc l r) ∧ (¬ ∃ P Q : Finset (Finset (Fin n)),P∪Q=K
  ∧ Disjoint P Q ∧ (∀ A∈P,∀ B∈P,A≠B → (A∩B).Nonempty) ∧ (∀ A∈Q,∀ B∈Q,A≠B → (A∩B).Nonempty)) ∧ (¬ ∃
  T⊆K,T.card=3 ∧ ∀ A∈T,∀ B∈T,A≠B → Disjoint A B) ∧ (∀ i,L i∈K) ∧ (∀ i,R i∈K) ∧ Function.Injective L ∧
  Function.Injective R ∧ (∀ i j,L i≠R j) ∧ (∀ i,Disjoint (L i) (R i)) ∧ U⊆K ∧ 2≤U.card ∧ (∀ A∈U,∀
  B∈U,¬ Disjoint A B) ∧ (∀ i,∀ A∈U,¬ Disjoint (L i) A) ∧ (∀ i,L i∉U) ∧ (∀ i,R i∉U) ∧ K.card=U.card+2*m
  ∧ U.card+m=n+1 ∧ (2 * (r - 1) < m) ∧ (¬ ∃ w : Fin n → ℝ,∀ A∈U∪univ.image L,∑ x∈A,w x=1) ∧ (∀ a b,a≠b →
  Disjoint (L a) (L b) → ∀ x∈U,∀ z∈U,x≠z → ¬ (Disjoint x (R a) ∧ Disjoint z (R b))) ∧ i≠j ∧ Disjoint
  (L i) (L j) ∧ (∀ x∈U,¬ Disjoint x (R i)) ∧ y∈U ∧ Disjoint y (R j) ∧ (∀ k,k≠i → k≠j → Disjoint (L k)
  (R i) → ∀ z∈U,z≠y → ¬ Disjoint z (R k)) ∧ ((∃ k,k≠i ∧ k≠j ∧ Disjoint (L k) (R i)) ∨ (∃ a b,a≠i ∧ b≠i
  ∧ a≠b ∧ Disjoint (L a) (L b)))) → (∃ k, k≠i ∧ k≠j ∧ ∃ x∈U, ∃ z∈U, x≠z ∧ Disjoint x (R j) ∧ Disjoint
  z (R k) ∧ ¬ Disjoint (L k) (R i) ∧ ¬ Disjoint (L j) (L k)) → ∃ l s : Fin (m+1) → Finset (Fin n), (∀
  t,l t∈K) ∧ (∀ t,s t∈K) ∧ Function.Injective l ∧ Function.Injective s ∧ (∀ a b,l a≠s b) ∧ ∀
  t,Disjoint (l t) (s t)

-- Every member of K is either unmatched or one of the two ends of the matching.
lemma matching_cover {n m : ℕ} (K U : Finset (Finset (Fin n)))
    (L R : Fin m → Finset (Fin n))
    (lk : ∀ i,L i∈K) (rk : ∀ i,R i∈K)
    (il : Function.Injective L) (ir : Function.Injective R)
    (apart : ∀ i j,L i≠R j) (sub : U⊆K)
    (lo : ∀ i,L i∉U) (ro : ∀ i,R i∉U)
    (count : K.card=U.card+2*m) :
    ∀ A∈K, A∈U ∨ (∃ i,L i=A) ∨ ∃ i,R i=A := by
  classical
  let P := (univ : Finset (Fin m)).image L
  let Q := (univ : Finset (Fin m)).image R
  have dUP : Disjoint U P := by
    rw [Finset.disjoint_left]
    intro A hu hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact lo i hu
  have dUQ : Disjoint U Q := by
    rw [Finset.disjoint_left]
    intro A hu hq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
    exact ro i hu
  have dPQ : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro A hp hq
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hp
    obtain ⟨j,hj,hf⟩ := Finset.mem_image.mp hq
    exact apart i j (he.trans hf.symm)
  have du : Disjoint (U ∪ P) Q := by
    rw [Finset.disjoint_left]
    intro A hu hq
    rcases Finset.mem_union.mp hu with h | h
    · exact Finset.disjoint_left.mp dUQ h hq
    · exact Finset.disjoint_left.mp dPQ h hq
  have hin : U ∪ P ∪ Q ⊆ K := by
    intro A ha
    rcases Finset.mem_union.mp ha with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact sub h
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
        exact lk i
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact rk i
  have hP : P.card=m := by
    change (univ.image L).card=m
    rw [Finset.card_image_of_injective _ il,Finset.card_univ,Fintype.card_fin]
  have hQ : Q.card=m := by
    change (univ.image R).card=m
    rw [Finset.card_image_of_injective _ ir,Finset.card_univ,Fintype.card_fin]
  have hcard : (U ∪ P ∪ Q).card=K.card := by
    rw [Finset.card_union_of_disjoint du,Finset.card_union_of_disjoint dUP,hP,hQ,count]
    omega
  have heq : U ∪ P ∪ Q=K := Finset.eq_of_subset_of_card_le hin hcard.ge
  intro A hA
  have h := hA
  rw [← heq] at h
  rcases Finset.mem_union.mp h with h | h
  · rcases Finset.mem_union.mp h with h | h
    · exact Or.inl h
    · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
      exact Or.inr (Or.inl ⟨i,he⟩)
  · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
    exact Or.inr (Or.inr ⟨i,he⟩)

-- Two distinct free ends must reach different right mates, with one mate prescribed.
lemma two_live {n m : ℕ} (K U : Finset (Finset (Fin n)))
    (L R : Fin m → Finset (Fin n)) (j : Fin m) (y : Finset (Fin n))
    (cover : ∀ A∈K, A∈U ∨ (∃ i,L i=A) ∨ ∃ i,R i=A)
    (rk : ∀ i,R i∈K) (ir : Function.Injective R)
    (um : ∀ A∈U,∀ B∈U,¬ Disjoint A B)
    (lm : ∀ i,∀ A∈U,¬ Disjoint (L i) A)
    (hy : y∈U) (live : Disjoint y (R j))
    (hN : 2 ≤ (K.filter fun A => ∃ B∈U,Disjoint B A).card)
    (hW : 1 ≤ (K.filter fun A => ∃ B∈U.erase y,Disjoint B A).card) :
    ∃ k,k≠j ∧ ∃ x∈U,∃ z∈U,x≠z ∧ Disjoint x (R j) ∧ Disjoint z (R k) := by
  classical
  have right (W : Finset (Finset (Fin n))) (hWU : W⊆U) {A : Finset (Fin n)}
      (hA : A∈K.filter fun A => ∃ B∈W,Disjoint B A) :
      ∃ k, R k=A ∧ ∃ z∈W,Disjoint z (R k) := by
    obtain ⟨hAK,z,hz,hza⟩ := Finset.mem_filter.mp hA
    rcases cover A hAK with hu | ⟨k,rfl⟩ | ⟨k,rfl⟩
    · exact (um z (hWU hz) A hu hza).elim
    · exact (lm k z (hWU hz) hza.symm).elim
    · exact ⟨k,rfl,z,hz,hza⟩
  let W := U.erase y
  have hWs : W⊆U := Finset.erase_subset _ _
  have hpos : 0 < (K.filter fun A => ∃ B∈W,Disjoint B A).card := by
    change 0 < (K.filter fun A => ∃ B∈U.erase y,Disjoint B A).card
    omega
  obtain ⟨A,hA⟩ := Finset.card_pos.mp hpos
  obtain ⟨k,hk,z,hz,hzk⟩ := right W hWs hA
  have hzU : z∈U := hWs hz
  have hzy : z≠y := (Finset.mem_erase.mp hz).1
  by_cases hkj : k=j
  · subst k
    let N := K.filter fun A => ∃ B∈U,Disjoint B A
    have hjN : R j∈N := Finset.mem_filter.mpr ⟨rk j,y,hy,live⟩
    have hp : 0 < (N.erase (R j)).card := by
      have he := Finset.card_erase_add_one hjN
      change 2 ≤ N.card at hN
      omega
    obtain ⟨B,hB⟩ := Finset.card_pos.mp hp
    obtain ⟨l,hl,v,hv,hvl⟩ := right U (by intro A hA; exact hA) (Finset.mem_of_mem_erase hB)
    have hlj : l≠j := by
      intro he
      have hne := (Finset.mem_erase.mp hB).1
      exact hne (hl.symm.trans (congrArg R he))
    by_cases hvy : v=y
    · exact ⟨l,hlj,z,hzU,v,hv,(by simpa [hvy] using hzy),hzk,hvl⟩
    · exact ⟨l,hlj,y,hy,v,hv,Ne.symm hvy,live,hvl⟩
  · exact ⟨k,hkj,y,hy,z,hzU,hzy.symm,live,hzk⟩

set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  classical
  intro h1 h2 n r K hr gap pack witness size linear degree many disorder nonsplit tri
    m L R U lk rk il ir apart matched sub hu2 um lm lo ro count total band weight five halfPair
  obtain ⟨i,j,hij,mid,dead,⟨y,hy,live,seven⟩,swap⟩ := halfPair
  have cov := matching_cover K U L R lk rk il ir apart sub lo ro count
  have hsize : ∀ A∈K,2≤A.card := by
    intro A hA
    have := size A hA
    omega
  have hN := h1 n K U hsize linear tri sub um
  have hNU : 2 ≤ (K.filter fun A => ∃ B∈U,Disjoint B A).card := by omega
  have hs : U.erase y ⊆ K := (Finset.erase_subset y U).trans sub
  have hm : ∀ A∈U.erase y,∀ B∈U.erase y,¬ Disjoint A B := by
    intro A hA B hB
    exact um A (Finset.mem_of_mem_erase hA) B (Finset.mem_of_mem_erase hB)
  have hN' := h1 n K (U.erase y) hsize linear tri hs hm
  have he := Finset.card_erase_add_one hy
  have hWU : 1 ≤ (K.filter fun A => ∃ B∈U.erase y,Disjoint B A).card := by omega
  obtain ⟨k,hkj,x,hx,z,hz,hxz,hxj,hzk⟩ := two_live K U L R j y cov rk ir um lm hy live hNU hWU
  have hki : k≠i := by
    intro h
    exact dead z hz (h ▸ hzk)
  have hmeetJ : ¬ Disjoint (L j) (L k) := by
    intro hd
    exact five j k hkj.symm hd x hx z hz hxz ⟨hxj,hzk⟩
  by_cases hd : Disjoint (L k) (R i)
  · exact OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H1_R1_H1_R1.augment_seven K L R lk rk il ir apart matched i j k hij hki.symm hkj.symm x z
      (sub hx) (sub hz) hxz
      (fun t h => lo t (h ▸ hx)) (fun t h => ro t (h ▸ hx))
      (fun t h => lo t (h ▸ hz)) (fun t h => ro t (h ▸ hz))
      hxj mid hd hzk
  · exact h2 n r m K U L R i j y
      ⟨hr,gap,pack,witness,size,linear,degree,many,disorder,nonsplit,tri,lk,rk,il,ir,apart,matched,sub,hu2,um,lm,lo,ro,count,total,band,weight,five,hij,mid,dead,hy,live,seven,swap⟩
      ⟨k,hki,hkj,x,hx,z,hz,hxz,hxj,hzk,hd,hmeetJ⟩

end OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
