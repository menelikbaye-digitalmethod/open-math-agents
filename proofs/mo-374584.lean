import OMAStatements.S_mo_374584

/-!
# Extremal permutation-board upper tails

David Harris, MathOverflow 374584. The diagonal limit follows by the rook
factorial moments and binomial inversion. For the upper limit, a cell moves
out of a largest occupied line. Pairing permutations gives an exact local
difference. On the residual board, switching a single hit to a nonhit row
bounds the loss except on cells whose two lines have large degree. The
published antecedents are Mendelsohn's rook identity and the two Mapika
manuscripts linked from statement PR 35684. The argument here implements
a direct switch count in place of their matching-root or compactness proofs.
-/

namespace Harris
open Finset OMA.S_mo_374584

def splitRow {n : ℕ} (A : Board n) (u v c : Fin n) : Board n :=
  insert (v,c) (A.erase (u,c))

def transposeBoard {n : ℕ} (A : Board n) : Board n :=
  A.map (Equiv.prodComm _ _).toEmbedding

theorem goodCount_transpose {n : ℕ} (A : Board n) (r : ℕ) :
    goodCount n r (transposeBoard A) = goodCount n r A := by
  let H (A : Board n) (p : Equiv.Perm (Fin n)) := (A.filter (fun x => p x.1=x.2)).card
  have eq (p : Equiv.Perm (Fin n)) : H (transposeBoard A) p.symm = H A p := by
    simp only [H,transposeBoard,filter_map,card_map]
    congr 1
    apply filter_congr
    intro x _
    exact p.symm_apply_eq.trans eq_comm
  let T := (univ : Finset (Equiv.Perm (Fin n))).filter fun p => r ≤ H A p
  have im : T.image (fun p => p.symm) = (univ.filter fun p => r ≤ H (transposeBoard A) p) := by
    ext p
    simp only [mem_image,T,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨q,h,rfl⟩; simpa [eq] using h
    · intro h; exact ⟨p.symm,by simpa [←eq p.symm] using h,by simp⟩
  change (univ.filter _).card = T.card
  rw [←im, card_image_of_injective]
  exact fun _ _ h => by simpa using congrArg Equiv.symm h

def relabel {n : ℕ} (A : Board n) (σ τ : Equiv.Perm (Fin n)) : Board n :=
  A.map (σ.prodCongr τ).toEmbedding

theorem goodCount_relabel {n : ℕ} (A : Board n) (σ τ : Equiv.Perm (Fin n)) (r : ℕ) :
    goodCount n r (relabel A σ τ) = goodCount n r A := by
  let H (A : Board n) (p : Equiv.Perm (Fin n)) := (A.filter (fun x => p x.1=x.2)).card
  let e := σ.equivCongr τ
  have eq (p : Equiv.Perm (Fin n)) : H (relabel A σ τ) (e p) = H A p := by
    simp only [H,relabel,filter_map, card_map]
    congr 1
    apply filter_congr
    rintro ⟨i,j⟩ _
    change τ (p (σ.symm (σ i))) = τ j ↔ _
    simp
  let T := (univ : Finset (Equiv.Perm (Fin n))).filter fun p => r ≤ H A p
  have im : T.map e.toEmbedding = (univ.filter fun p => r ≤ H (relabel A σ τ) p) := by
    ext p
    simp only [mem_map,T,mem_filter,mem_univ,true_and,Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨q,h,rfl⟩; rwa [eq]
    · intro h
      exact ⟨e.symm p,by simpa only [←eq (e.symm p),Equiv.apply_symm_apply] using h,by simp⟩
  change (univ.filter _).card = T.card
  rw [←im,card_map]

theorem diagonalize {n : ℕ} (A : Board n) (ha : A.card ≤ n)
    (hr : Function.Injective (fun z : ↥A => z.val.1))
    (hc : Function.Injective (fun z : ↥A => z.val.2)) :
    ∃ σ τ : Equiv.Perm (Fin n), relabel A σ τ = partialDiagonal n A.card := by
  classical
  let e : ↥A ≃ Fin A.card := (Fintype.equivFin _).trans (finCongr (Fintype.card_coe _))
  let f (z : ↥A) : Fin n := Fin.castLE ha (e z)
  have hf : Function.Injective f := (Fin.castLE_injective ha).comp e.injective
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun z : ↥A => z.val.1) f hr hf
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair (fun z : ↥A => z.val.2) f hc hf
  refine ⟨σ,τ,?_⟩
  ext ⟨i,j⟩
  simp only [relabel,mem_map,Equiv.toEmbedding_apply,partialDiagonal,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨x,hx,hpair⟩
    have hi : σ x.1 = i := congrArg Prod.fst hpair
    have hj : τ x.2 = j := congrArg Prod.snd hpair
    rw [←hi,←hj]
    exact ⟨(hσ ⟨x,hx⟩).trans (hτ ⟨x,hx⟩).symm, by
      rw [show σ x.1 = f ⟨x,hx⟩ from hσ ⟨x,hx⟩]
      exact (e ⟨x,hx⟩).isLt⟩
  · rintro ⟨rfl,hi⟩
    let z := e.symm ⟨i.val,hi⟩
    have hz : f z = i := by apply Fin.ext; simp [f,z]
    refine ⟨z.val,z.property,?_⟩
    exact Prod.ext ((hσ z).trans hz) ((hτ z).trans hz)

end Harris

namespace Harris
open Finset OMA.S_mo_374584

def hits {n : ℕ} (A : Board n) (π : Equiv.Perm (Fin n)) : ℕ :=
  (A.filter (fun x => π x.1 = x.2)).card

def rowDegree {n : ℕ} (A : Board n) (i : Fin n) := (univ.filter fun j => (i,j) ∈ A).card
def colDegree {n : ℕ} (A : Board n) (j : Fin n) := (univ.filter fun i => (i,j) ∈ A).card
def hitRows {n : ℕ} (A : Board n) (π : Equiv.Perm (Fin n)) := univ.filter fun i => (i,π i) ∈ A

@[simp] theorem mem_hitRows {n : ℕ} (A : Board n) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    i ∈ hitRows A π ↔ (i,π i) ∈ A := by simp [hitRows]

theorem hitRows_card {n : ℕ} (A : Board n) (π : Equiv.Perm (Fin n)) :
    (hitRows A π).card = hits A π := by
  classical
  have he : (hitRows A π).image (fun i => (i,π i)) = A.filter (fun x => π x.1 = x.2) := by
    ext ⟨i,j⟩
    simp [hitRows]
    aesop
  rw [hits, ← he, card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]

def safeRows {n : ℕ} (A : Board n) (π : Equiv.Perm (Fin n)) (i : Fin n) :=
  univ.filter fun j => (j,π j) ∉ A ∧ (i,π j) ∉ A ∧ (j,π i) ∉ A

theorem safeRows_lower {n : ℕ} (A : Board n) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    n - (rowDegree A i + colDegree A (π i)) - hits A π ≤ (safeRows A π i).card := by
  classical
  let R := univ.filter (fun j => (i,π j) ∈ A)
  let C := univ.filter (fun j => (j,π i) ∈ A)
  have im : R.image π = univ.filter (fun j => (i,j) ∈ A) := by
    ext j
    constructor
    · rintro hj
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      simpa [R] using hk
    · intro hj
      exact mem_image.mpr ⟨π.symm j,by simpa [R] using hj, by simp⟩
  have r : R.card = rowDegree A i := by rw [rowDegree, ←im, card_image_of_injective _ π.injective]
  have incl : (univ : Finset (Fin n)) ⊆ (safeRows A π i ∪ hitRows A π) ∪ (R ∪ C) := by
    intro j _
    simp [safeRows,hitRows,R,C]
    tauto
  have b := (card_le_card incl).trans (card_union_le ..)
  have c := card_union_le (safeRows A π i) (hitRows A π)
  have d := card_union_le R C
  rw [card_univ,Fintype.card_fin] at b
  change _ ≤ R.card + colDegree A (π i) at d
  rw [hitRows_card] at c
  omega

def switch {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) := (Equiv.swap i j).trans π

theorem switched_hitRows {n : ℕ} (A : Board n) (π : Equiv.Perm (Fin n)) (i j : Fin n)
    (hi : i ∈ hitRows A π) (hj : j ∈ safeRows A π i) :
    hitRows A (switch π i j) = (hitRows A π).erase i := by
  have hi' : (i,π i) ∈ A := (mem_filter.mp hi).2
  obtain ⟨hj0,hj1,hj2⟩ := (mem_filter.mp hj).2
  apply Finset.ext
  intro k
  rw [mem_erase, mem_hitRows, mem_hitRows]
  change (k,π ((Equiv.swap i j) k)) ∈ A ↔ k ≠ i ∧ (k,π k) ∈ A
  by_cases hki : k = i
  · subst k
    simp [hj1]
  by_cases hkj : k = j
  · subst k
    simp [hj2,hj0]
  · simp [Equiv.swap_apply_of_ne_of_ne hki hkj,hki]

def pointPerms {n : ℕ} (A : Board n) (s : ℕ) := univ.filter (fun π => hits A π = s)

def regularPerms {n : ℕ} (A : Board n) (s L : ℕ) := (pointPerms A s).filter
  (fun π => ∀ i ∈ hitRows A π, rowDegree A i + colDegree A (π i) ≤ L)


abbrev SwitchFlag (n : ℕ) := (_ : Equiv.Perm (Fin n)) × (_ : Fin n) × Fin n

def encodeSwitch {n : ℕ} (x : SwitchFlag n) : Equiv.Perm (Fin n) × (Fin n × Fin n) :=
  (switch x.1 x.2.1 x.2.2, x.2.1, x.1 x.2.1)

theorem encodeSwitch_injective (n : ℕ) : Function.Injective (@encodeSwitch n) := by
  let recover : Equiv.Perm (Fin n) × (Fin n × Fin n) → SwitchFlag n := fun x =>
    let j := x.1.symm x.2.2
    ⟨switch x.1 x.2.1 j, x.2.1, j⟩
  apply Function.LeftInverse.injective (g:=recover)
  rintro ⟨π,i,j⟩
  have inv : (switch π i j).symm (π i) = j := by
    apply (switch π i j).injective
    simp [switch]
  have back : switch (switch π i j) i j = π := by ext k; simp [switch]
  simp only [encodeSwitch,recover,inv,back]

theorem erasing_switch_bound {n : ℕ} (A : Board n) (s L : ℕ) :
    (regularPerms A (s+1) L).card * ((s+1)*(n-L-(s+1))) ≤
      (pointPerms A s).card * A.card := by
  classical
  let F := (regularPerms A (s+1) L).sigma fun π =>
    (hitRows A π).sigma (safeRows A π)
  have fs : F.card ≤ ((pointPerms A s) ×ˢ A).card := by
    apply card_le_card_of_injOn encodeSwitch _ (encodeSwitch_injective n).injOn
    rintro ⟨π,i,j⟩ hf
    obtain ⟨hπ,hij⟩ := mem_sigma.mp hf
    obtain ⟨hi,hj⟩ := mem_sigma.mp hij
    obtain ⟨hp,_⟩ := mem_filter.mp hπ
    have hπs : hits A π=s+1 := (mem_filter.mp hp).2
    apply mem_product.mpr
    refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,(mem_filter.mp hi).2⟩
    change hits A (switch π i j)=s
    rw [←hitRows_card, switched_hitRows A π i j hi hj]
    have one := card_erase_add_one hi
    change ((hitRows A π).erase i).card+1 = (hitRows A π).card at one
    rw [hitRows_card,hπs] at one
    change ((hitRows A π).erase i).card=s
    omega
  rw [card_product] at fs
  apply le_trans _ fs
  simp only [F,card_sigma]
  calc
    _ = ∑ _π ∈ regularPerms A (s+1) L, (s+1)*(n-L-(s+1)) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro π hπ
      have hπs : hits A π = s+1 := (mem_filter.mp (mem_filter.mp hπ).1).2
      have hp : (hitRows A π).card=s+1 := (hitRows_card A π).trans hπs
      calc
        _ = ∑ _i ∈ hitRows A π, (n-L-(s+1)) := by simp [hp]
        _ ≤ _ := by
          apply sum_le_sum
          intro i hi
          have line := (mem_filter.mp hπ).2 i hi
          have lo := safeRows_lower A π i
          omega

end Harris

namespace Harris
open Finset OMA.S_mo_374584

def degreeSum {n : ℕ} (A : Board n) : ℕ := ∑ i : Fin n, (rowDegree A i)^2
def potential {n : ℕ} (A : Board n) : ℕ := degreeSum A + degreeSum (transposeBoard A)

@[simp] theorem transpose_mem {n : ℕ} (A : Board n) (u v : Fin n) :
    (u,v) ∈ transposeBoard A ↔ (v,u) ∈ A := by
  simp only [transposeBoard,Finset.mem_map,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨⟨x,y⟩,hm,he⟩
    have hy : y=u := congrArg Prod.fst he
    have hx : x=v := congrArg Prod.snd he
    simpa [hx,hy] using hm
  · intro h; exact ⟨(v,u),h,rfl⟩

@[simp] theorem transpose_twice {n : ℕ} (A : Board n) :
    transposeBoard (transposeBoard A)= A := by ext ⟨u,v⟩; simp

@[simp] theorem row_transpose {n : ℕ} (A : Board n) (i : Fin n) :
    rowDegree (transposeBoard A) i = colDegree A i := by simp [rowDegree,colDegree]

@[simp] theorem transpose_card {n : ℕ} (A : Board n) : (transposeBoard A).card=A.card := by simp [transposeBoard]
@[simp] theorem potential_transpose {n : ℕ} (A : Board n) : potential (transposeBoard A)=potential A := by simp [potential,add_comm]

theorem rowDegree_fiber {n : ℕ} (A : Board n) (u : Fin n) :
    rowDegree A u = (A.filter (fun x => x.1=u)).card := by
  let e : Fin n ↪ Fin n × Fin n := ⟨fun j => (u,j), fun _ _ he => congrArg Prod.snd he⟩
  have he : (univ.filter (fun j => (u,j) ∈ A)).map e = A.filter (fun x => x.1=u) := by
    ext ⟨i,j⟩
    simp only [mem_map,mem_filter,mem_univ,true_and]
    change (∃ k, (u,k) ∈ A ∧ (u,k)=(i,j)) ↔ _
    constructor
    · rintro ⟨k,h,hpair⟩
      exact ⟨hpair ▸ h,(congrArg Prod.fst hpair).symm⟩
    · rintro ⟨h,rfl⟩; exact ⟨j,h,rfl⟩
  rw [←he,card_map,rowDegree]

theorem sum_rows {n : ℕ} (A : Board n) : ∑ i, rowDegree A i = A.card := by
  simp_rw [rowDegree_fiber]
  exact (card_eq_sum_card_fiberwise (f:=Prod.fst) (s:=A) (t:=univ) (by simp)).symm

theorem degreeSum_le {n : ℕ} (A : Board n) : degreeSum A ≤ n*A.card := by
  rw [←sum_rows,Finset.mul_sum,degreeSum]
  apply sum_le_sum
  intro i _
  have hr : rowDegree A i ≤ n := by simpa [rowDegree] using (card_filter_le univ (fun y : Fin n => (i,y) ∈ A))
  simpa [sq] using Nat.mul_le_mul_right (rowDegree A i) hr

theorem potential_cap {n : ℕ} (A : Board n) (ha : A.card ≤ n) : potential A ≤ 2*n^2 := by
  have h := degreeSum_le A
  have ht := degreeSum_le (transposeBoard A)
  rw [transpose_card] at ht
  unfold potential
  nlinarith [Nat.mul_le_mul_left n ha]

theorem sep_rows {n : ℕ} (A : Board n) (h : ∀ u, rowDegree A u ≤ 1) :
    Function.Injective (fun x : ↥A => x.val.1) := by
  rintro ⟨⟨i,j⟩,h₁⟩ ⟨⟨k,l⟩,h₂⟩ eq
  change i=k at eq
  subst k
  have e := card_le_one.mp (h i) j (by simpa [rowDegree] using h₁) l (by simpa [rowDegree] using h₂)
  subst l; rfl

theorem sep_cols {n : ℕ} (A : Board n) (h : ∀ u, colDegree A u ≤ 1) :
    Function.Injective (fun x : ↥A => x.val.2) := by
  rintro ⟨⟨i,j⟩,h₁⟩ ⟨⟨k,l⟩,h₂⟩ eq
  change j=l at eq
  subst l
  have e := card_le_one.mp (h j) i (by simpa [colDegree] using h₁) k (by simpa [colDegree] using h₂)
  subst k; rfl


theorem row_insert {n : ℕ} (A : Board n) {u c : Fin n} (h : (u,c) ∉ A) (x : Fin n) :
    rowDegree (insert (u,c) A) x = rowDegree A x + if x=u then 1 else 0 := by
  rw [rowDegree_fiber,rowDegree_fiber,filter_insert]
  by_cases eq : x=u
  · subst x; simp [h]
  · simp [eq,Ne.symm eq]

theorem degreeSum_insert {n : ℕ} (A : Board n) {u c : Fin n} (h : (u,c) ∉ A) :
    degreeSum (insert (u,c) A) = degreeSum A + (2*rowDegree A u+1) := by
  unfold degreeSum
  simp_rw [row_insert A h]
  have f (x : Fin n) : (rowDegree A x + if x=u then 1 else 0)^2 =
      (rowDegree A x)^2 + if x=u then 2*rowDegree A u+1 else 0 := by
    by_cases he : x=u
    · subst x; simp; ring
    · simp [he]
  simp_rw [f]
  simp [sum_add_distrib]

@[simp] theorem transpose_insert {n : ℕ} (A : Board n) (u c : Fin n) :
    transposeBoard (insert (u,c) A) = insert (c,u) (transposeBoard A) := by
  ext ⟨i,j⟩
  simp [Prod.ext_iff,and_comm]

theorem potential_insert {n : ℕ} (A : Board n) {u c : Fin n} (h : (u,c) ∉ A) :
    potential (insert (u,c) A) =
      potential A + (2*rowDegree A u+1) + (2*colDegree A c+1) := by
  simp only [potential,transpose_insert,degreeSum_insert A h,
    degreeSum_insert (transposeBoard A) (by simpa using h : (c,u) ∉ transposeBoard A),row_transpose]
  omega

theorem split_geometry {n : ℕ} (A : Board n) {u v c : Fin n}
    (hm : (u,c) ∈ A) (hv : ∀ j, (v,j) ∉ A) :
    (splitRow A u v c).card = A.card ∧
      potential (splitRow A u v c) + 2*(rowDegree A u-1) = potential A := by
  let U := A.erase (u,c)
  have hu : (u,c) ∉ U := notMem_erase _ _
  have hsub : U ⊆ A := erase_subset _ _
  have hv' : (v,c) ∉ U := fun h => hv c (hsub h)
  have hz : rowDegree U v = 0 := by
    simp [rowDegree,Finset.filter_eq_empty_iff]
    exact fun {j} h => hv j (hsub h)
  have hold : insert (u,c) U = A := insert_erase hm
  change (insert (v,c) U).card = A.card ∧ potential (insert (v,c) U)+_ = _
  constructor
  · rw [←hold,card_insert_of_notMem hu,card_insert_of_notMem hv']
  · rw [←hold,potential_insert U hv',potential_insert U hu,row_insert U hu,hz]
    simp
    omega


theorem crowded_split {n : ℕ} (A : Board n) (ha : A.card ≤ n) (u : Fin n)
    (hu : 2 ≤ rowDegree A u) :
    ∃ v c : Fin n, (u,c) ∈ A ∧ ∀ j, (v,j) ∉ A := by
  have empty : ∃ v : Fin n, rowDegree A v = 0 := by
    by_contra! h
    have bigger := Finset.sum_lt_sum (s:=(univ : Finset (Fin n)))
      (f:=fun _ => 1) (g:=rowDegree A) (fun i _ => Nat.one_le_iff_ne_zero.mpr (h i))
      ⟨u,mem_univ _,hu⟩
    simp [sum_rows] at bigger
    omega
  obtain ⟨v,hv⟩ := empty
  have sel : (univ.filter (fun c => (u,c) ∈ A)).Nonempty := card_pos.mp (by change 0 < rowDegree A u; omega)
  obtain ⟨c,hc⟩ := sel
  refine ⟨v,c,(mem_filter.mp hc).2,?_⟩
  simpa [rowDegree,filter_eq_empty_iff] using hv

/-- Present a board with a collision in coordinates where a largest line is a row. -/
theorem geometry_cases {n : ℕ} (hn : 0 < n) (A : Board n) (ha : A.card ≤ n) (r : ℕ) :
    goodCount n r A = goodCount n r (partialDiagonal n A.card) ∨
    ∃ T : Board n, (T=A ∨ T=transposeBoard A) ∧ ∃ u v c : Fin n,
      (u,c) ∈ T ∧ (∀ j, (v,j) ∉ T) ∧ 2 ≤ rowDegree T u ∧
      (∀ i, rowDegree T i ≤ rowDegree T u) ∧ (∀ j, colDegree T j ≤ rowDegree T u) := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨u,_,eu⟩ := (univ : Finset (Fin n)).exists_mem_eq_sup univ_nonempty (rowDegree A)
  obtain ⟨w,_,ew⟩ := (univ : Finset (Fin n)).exists_mem_eq_sup univ_nonempty (colDegree A)
  have row (i : Fin n) : rowDegree A i ≤ rowDegree A u := eu ▸ le_sup (f:=rowDegree A) (mem_univ i)
  have col (i : Fin n) : colDegree A i ≤ colDegree A w := ew ▸ le_sup (f:=colDegree A) (mem_univ i)
  by_cases hd : rowDegree A u ≤ 1 ∧ colDegree A w ≤ 1
  · left
    obtain ⟨σ,τ,he⟩ := diagonalize A ha (sep_rows A (fun i => (row i).trans hd.1))
      (sep_cols A (fun i => (col i).trans hd.2))
    rw [←he,goodCount_relabel]
  · right
    by_cases h : colDegree A w ≤ rowDegree A u
    · have big : 2 ≤ rowDegree A u := by omega
      obtain ⟨v,c,hc,hv⟩ := crowded_split A ha u big
      exact ⟨A,Or.inl rfl,u,v,c,hc,hv,big,row,fun j => (col j).trans h⟩
    · have big : 2 ≤ rowDegree (transposeBoard A) w := by rw [row_transpose]; omega
      obtain ⟨v,c,hc,hv⟩ := crowded_split _ (by simpa using ha) w big
      refine ⟨transposeBoard A,Or.inr rfl,w,v,c,hc,hv,big,fun i => by simpa using col i,?_⟩
      intro j
      rw [←row_transpose (transposeBoard A),transpose_twice,row_transpose]
      exact (row j).trans (by omega)

end Harris

namespace Harris
open OMA.S_mo_374584 Finset Filter
open scoped Topology

noncomputable def boardProb (n r : ℕ) (A : Board n) : ℝ :=
  (goodCount n r A : ℝ) / n.factorial

theorem transfer_budget (n a r budget : ℕ) (Q : Board n → ℕ) (c : ℝ) (hc : 0 ≤ c)
    (cap : ∀ A, A.card = a → Q A ≤ budget)
    (step : ∀ A, A.card = a →
      boardProb n r A ≤ boardProb n r (partialDiagonal n a) ∨
      ∃ B, B.card = a ∧ Q B < Q A ∧ boardProb n r A ≤
        boardProb n r B + c*((Q A:ℝ)-(Q B:ℝ))) :
    maximumTail n a r ≤ boardProb n r (partialDiagonal n a) + c*(budget:ℝ) := by
  classical
  have bound (v : ℕ) : ∀ A : Board n, Q A = v → A.card = a →
      boardProb n r A ≤ boardProb n r (partialDiagonal n a) + c*v := by
    induction v using Nat.strong_induction_on with
    | h v ih =>
      intro A hv ha
      rcases step A ha with hend | ⟨B,hB,ltB,hstep⟩
      · exact hend.trans (le_add_of_nonneg_right (by positivity))
      · have hupper := ih (Q B) (ltB.trans_le hv.le) B rfl hB
        rw [hv] at hstep
        linarith
  let F : Board n → ℕ := fun A => if A.card=a then goodCount n r A else 0
  obtain ⟨A,_,hA⟩ := (univ : Finset (Board n)).exists_mem_eq_sup univ_nonempty F
  change ((univ.sup F : ℕ):ℝ) / n.factorial ≤ _
  rw [hA]
  by_cases ha : A.card=a
  · rw [show F A=goodCount n r A by simp [F,ha]]
    apply (bound _ A rfl ha).trans
    have hcap : (Q A:ℝ) ≤ (budget:ℝ) := by exact_mod_cast cap A ha
    gcongr
  · simp only [F,if_neg ha,Nat.cast_zero,zero_div]
    unfold boardProb
    positivity

theorem max_convergence {M D : ℕ → ℝ} {L : ℝ}
    (hD : Tendsto D atTop (𝓝 L)) (lower : ∀ n, D n ≤ M n)
    (upper : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, M n ≤ D n + ε) :
    Tendsto M atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds] at hD ⊢
  intro ε he
  filter_upwards [hD (ε/2) (half_pos he),upper (ε/2) (half_pos he)] with n hn hu
  rw [Real.dist_eq, abs_lt] at hn ⊢
  constructor <;> linarith [lower n, hn.1, hn.2]

end Harris

open Finset
namespace Harris
open OMA.S_mo_374584

def hit {n : ℕ} (S : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :=
  S.filter (fun i => π i = i)

theorem fixed_count {n : ℕ} (T : Finset (Fin n)) :
    ((univ : Finset (Equiv.Perm (Fin n))).filter (fun π => ∀ i ∈ T, π i = i)).card =
      (n-T.card).factorial := by
  classical
  let e := (Equiv.Perm.subtypeEquivSubtypePerm (fun i : Fin n => i ∉ T)).trans
    (Equiv.subtypeEquivRight (q := fun π : Equiv.Perm (Fin n) => ∀ i ∈ T, π i = i)
      (by intro π; simp))
  have eq := Fintype.card_congr e
  have comp : (univ.filter (fun x : Fin n => x ∉ T)) = univ \ T := by ext x; simp
  simpa [Fintype.card_perm,Fintype.card_subtype,comp,Finset.card_sdiff_of_subset (Finset.subset_univ T)] using eq.symm

theorem factorial_moment {n : ℕ} (S : Finset (Fin n)) (k : ℕ) :
    ∑ π : Equiv.Perm (Fin n), (hit S π).card.choose k =
      S.card.choose k * (n-k).factorial := by
  classical
  let R := fun (π : Equiv.Perm (Fin n)) (T : Finset (Fin n)) => ∀ i ∈ T, π i = i
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
    (s:=univ) (t:=S.powersetCard k)
  have part (π : Equiv.Perm (Fin n)) : (S.powersetCard k).filter (R π) = (hit S π).powersetCard k := by
    ext T
    simp only [mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨⟨sub,card⟩,hfix⟩
      exact ⟨fun i hi => mem_filter.mpr ⟨sub hi,hfix i hi⟩,card⟩
    · rintro ⟨sub,card⟩
      exact ⟨⟨fun i hi => (mem_filter.mp (sub hi)).1,card⟩,fun i hi => (mem_filter.mp (sub hi)).2⟩
  change (∑ π : Equiv.Perm (Fin n), ((S.powersetCard k).filter (R π)).card) =
    ∑ T ∈ S.powersetCard k, (univ.filter (fun π => R π T)).card at h
  simp_rw [part,card_powersetCard] at h
  rw [h]
  calc
    _ = ∑ _T ∈ S.powersetCard k, (n-k).factorial := by
      apply sum_congr rfl
      intro T hT
      simpa [R, (mem_powersetCard.mp hT).2] using fixed_count T
    _ = _ := by simp

def initial (n a : ℕ) := (univ : Finset (Fin n)).filter (fun i => i.val<a)

theorem initial_card {n a : ℕ} (ha : a ≤ n) : (initial n a).card = a := by
  classical
  let f : Fin a ↪ Fin n := Fin.castLEEmb ha
  have e : initial n a = univ.map f := by
    ext x
    simp only [initial,mem_filter,mem_univ,true_and,mem_map]
    constructor
    · intro hx
      exact ⟨⟨x.val,hx⟩,rfl⟩
    · rintro ⟨y,rfl⟩
      exact y.isLt
  simp [e]

theorem diagonal_hit (n a : ℕ) (π : Equiv.Perm (Fin n)) :
    ((partialDiagonal n a).filter fun x => π x.1 = x.2).card = (hit (initial n a) π).card := by
  let f : Fin n ↪ Fin n × Fin n := ⟨fun i => (i,i),fun _ _ h => (Prod.mk.inj h).1⟩
  have e : (partialDiagonal n a).filter (fun x => π x.1 = x.2) = (hit (initial n a) π).map f := by
    ext ⟨i,j⟩
    simp only [partialDiagonal,initial,hit,mem_filter,mem_univ,true_and,mem_map]
    constructor
    · rintro ⟨⟨rfl,hi⟩,hp⟩
      exact ⟨i,⟨hi,hp⟩,rfl⟩
    · rintro ⟨k,⟨hk,hp⟩,eq⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨⟨rfl,hk⟩,hp⟩
  simp [e]

end Harris

open Finset
namespace Harris

theorem indicator_expand (x j n : ℕ) (hx : x ≤ n) :
    (if x=j then (1:ℝ) else 0) =
      ∑ k ∈ range (n+1), (-1:ℝ)^k * ((j+k).choose j : ℝ) * (x.choose (j+k) : ℝ) := by
  have chooseprod (k : ℕ) :
      ((j+k).choose j : ℝ) * (x.choose (j+k) : ℝ) = (x.choose j : ℝ) * ((x-j).choose k : ℝ) := by
    exact_mod_cast (by simpa [Nat.mul_comm] using Nat.choose_mul (n:=x) (k:=j+k) (s:=j) (by omega) :
      (j+k).choose j * x.choose (j+k) = x.choose j * (x-j).choose k)
  trans (x.choose j : ℝ) * ∑ k ∈ range (x-j+1), (-1:ℝ)^k * ((x-j).choose k : ℝ)
  · have ident : (∑ k ∈ range (x-j+1), (-1:ℝ)^k * ((x-j).choose k : ℝ)) = if x-j=0 then 1 else 0 := by
      exact_mod_cast (Int.alternating_sum_range_choose (n:=x-j))
    rw [ident]
    rcases lt_trichotomy x j with h|rfl|h
    · simp [Nat.choose_eq_zero_of_lt h,ne_of_lt h]
    · simp
    · simp [ne_of_gt h,show x-j≠0 by omega]
  · rw [mul_sum]
    have extend : range (x-j+1) ⊆ range (n+1) := range_mono (by omega)
    calc
      _ = ∑ k ∈ range (n+1), (x.choose j : ℝ) * ((-1:ℝ)^k * ((x-j).choose k : ℝ)) := by
        apply sum_subset extend
        intro k _ hi
        have hk : x-j < k := by simpa using hi
        simp [Nat.choose_eq_zero_of_lt hk]
      _ = _ := by
        apply sum_congr rfl
        intro k _
        rw [mul_assoc,chooseprod]
        ring

def pointCount {n : ℕ} (S : Finset (Fin n)) (j : ℕ) :=
  (univ.filter (fun π : Equiv.Perm (Fin n) => (hit S π).card=j)).card

theorem point_sum {n : ℕ} (S : Finset (Fin n)) (j : ℕ) :
    (pointCount S j : ℝ) =
      ∑ k ∈ range (n+1), (-1:ℝ)^k * ((j+k).choose j : ℝ) * (S.card.choose (j+k) : ℝ) *
        ((n-(j+k)).factorial : ℝ) := by
  classical
  calc
    _ = ∑ π : Equiv.Perm (Fin n), if (hit S π).card=j then (1:ℝ) else 0 := by
      simp [pointCount,Finset.sum_boole]
    _ = ∑ π : Equiv.Perm (Fin n), ∑ k ∈ range (n+1),
        (-1:ℝ)^k * ((j+k).choose j : ℝ) * ((hit S π).card.choose (j+k) : ℝ) := by
      apply sum_congr rfl
      intro π _
      apply indicator_expand
      simpa using (hit S π).card_le_univ
    _ = _ := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro k _
      rw [← Finset.mul_sum]
      have h : (∑ π : Equiv.Perm (Fin n), ((hit S π).card.choose (j+k) : ℝ)) =
          (S.card.choose (j+k) : ℝ) * ((n-(j+k)).factorial : ℝ) := by
        exact_mod_cast factorial_moment S (j+k)
      rw [h]
      ring

end Harris

open Finset
namespace Harris
open OMA.S_mo_374584

theorem tail_partition {n : ℕ} (S : Finset (Fin n)) (r : ℕ) :
    ((univ : Finset (Equiv.Perm (Fin n))).filter (fun π => r ≤ (hit S π).card)).card +
      ∑ j ∈ range r, pointCount S j = n.factorial := by
  classical
  induction r with
  | zero => simp [Fintype.card_perm]
  | succ r ih =>
    rw [sum_range_succ]
    have eq := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Equiv.Perm (Fin n))).filter (fun π => r ≤ (hit S π).card))
      (fun π => r+1 ≤ (hit S π).card)
    have fst : ∀ π : Equiv.Perm (Fin n),
        (r ≤ (hit S π).card ∧ r+1 ≤ (hit S π).card) ↔ r+1 ≤ (hit S π).card := by
      intro π; omega
    have snd : ∀ π : Equiv.Perm (Fin n),
        (r ≤ (hit S π).card ∧ ¬r+1 ≤ (hit S π).card) ↔ (hit S π).card = r := by
      intro π; omega
    simp only [filter_filter, fst, snd] at eq
    simp only [pointCount] at *
    omega

theorem diag_count_partition (n a r : ℕ) :
    goodCount n r (partialDiagonal n a) + ∑ j ∈ range r, pointCount (initial n a) j =
      n.factorial := by
  simpa [goodCount,diagonal_hit] using tail_partition (initial n a) r

theorem diagonal_le_max (n a r : ℕ) (ha : a ≤ n) :
    (goodCount n r (partialDiagonal n a) : ℝ)/n.factorial ≤ maximumTail n a r := by
  have card : (partialDiagonal n a).card = a := by
    have eq := diagonal_hit n a (Equiv.refl _)
    have f : ((partialDiagonal n a).filter (fun x => x.1=x.2)) = partialDiagonal n a := by
      apply Finset.filter_eq_self.mpr
      intro x hx
      exact (Finset.mem_filter.mp hx).2.1
    change ((partialDiagonal n a).filter (fun x => x.1=x.2)).card = _ at eq
    rw [f] at eq
    simpa [hit,initial_card ha] using eq
  unfold maximumTail
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (by simpa [card] using (Finset.le_sup (s := (univ : Finset (Board n)))
    (f:=fun A => if A.card=a then goodCount n r A else 0) (mem_univ (partialDiagonal n a))) :
    goodCount n r (partialDiagonal n a) ≤ _)
end Harris

open Filter
open scoped Topology BigOperators

namespace Harris

noncomputable def diagTerm (n a j k : ℕ) : ℝ :=
  (-1:ℝ)^k * ((j+k).choose j : ℝ) * (a.choose (j+k) : ℝ) *
    ((n-(j+k)).factorial : ℝ) / (n.factorial:ℝ)

theorem diagTerm_ratio (n a j k : ℕ) (ha : a ≤ n) :
    diagTerm n a j k = (-1:ℝ)^k / ((j.factorial:ℝ)*k.factorial) *
      ((a.descFactorial (j+k) : ℝ) / (n.descFactorial (j+k) : ℝ)) := by
  by_cases h : j+k ≤ n
  · have h₁ := Nat.choose_mul_factorial_mul_factorial h
    have h₂ := Nat.add_choose_mul_factorial_mul_factorial j k
    have e₁ : (n.choose (j+k):ℝ) * (j+k).factorial * (n-(j+k)).factorial = n.factorial := by exact_mod_cast h₁
    have e₂ : ((j+k).choose j:ℝ) * j.factorial * k.factorial = (j+k).factorial := by rw [Nat.choose_symm_add]; exact_mod_cast h₂
    have pos : 0 < (n.choose (j+k):ℝ) := by exact_mod_cast Nat.choose_pos h
    simp only [diagTerm,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
    field_simp
    rw [← e₁, ← e₂]
    ring
  · have ha' : a < j+k := by omega
    simp [diagTerm, Nat.choose_eq_zero_of_lt ha', Nat.descFactorial_eq_zero_iff_lt.mpr ha']

theorem diagTerm_bound (n a j k : ℕ) (ha : a ≤ n) :
    ‖diagTerm n a j k‖ ≤ 1 / (k.factorial:ℝ) := by
  rw [diagTerm_ratio _ _ _ _ ha, Real.norm_eq_abs, abs_mul,abs_div,abs_pow]
  have h : (a.descFactorial (j+k) : ℝ) / n.descFactorial (j+k) ≤ 1 := by
    apply div_le_one_of_le₀ _ (by positivity)
    exact_mod_cast Nat.descFactorial_le (j+k) ha
  rw [abs_of_nonneg (a := (a.descFactorial (j+k):ℝ)/n.descFactorial (j+k)) (by positivity)]
  simp only [abs_neg,abs_one,one_pow,abs_of_nonneg (a:= (j.factorial:ℝ)*k.factorial) (by positivity)]
  calc
    _ ≤ 1 / ((j.factorial:ℝ)*k.factorial) * 1 := by gcongr
    _ ≤ _ := by
      rw [mul_one]
      apply one_div_le_one_div_of_le (by positivity)
      have hfac : (1:ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
      nlinarith [show (0:ℝ) ≤ k.factorial by positivity]

theorem floor_offset_limit (α : ℝ) (hα : 0 ≤ α) (t : ℕ) :
    Tendsto (fun n : ℕ => ((⌊α*n⌋₊ - t : ℕ):ℝ) / n) atTop (𝓝 α) := by
  have lo : Tendsto (fun n:ℕ => α - (((t:ℝ)+1) / n)) atTop (𝓝 α) := by
    simpa using (tendsto_const_nhds (x:=α)).sub (tendsto_const_div_atTop_nhds_zero_nat ((t:ℝ)+1))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    have hf := Nat.lt_floor_add_one (α*(n:ℝ))
    have hsub : (⌊α*(n:ℝ)⌋₊ : ℝ) ≤ ((⌊α*n⌋₊-t : ℕ):ℝ) + t := by
      exact_mod_cast (show ⌊α*(n:ℝ)⌋₊ ≤ (⌊α*n⌋₊-t)+t by omega)
    field_simp
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    apply (div_le_iff₀ hn').mpr
    exact (show ((⌊α*(n:ℝ)⌋₊-t:ℕ):ℝ) ≤ ⌊α*(n:ℝ)⌋₊ by exact_mod_cast Nat.sub_le _ _).trans
      (Nat.floor_le (mul_nonneg hα hn'.le))

theorem floor_falling_limit (α : ℝ) (hα : 0 ≤ α) (m : ℕ) :
    Tendsto (fun n : ℕ => ((⌊α*n⌋₊.descFactorial m : ℕ):ℝ) / (n:ℝ)^m) atTop (𝓝 (α^m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simpa only [Nat.descFactorial_succ,Nat.cast_mul, pow_succ,div_mul_div_comm,mul_comm]
      using (floor_offset_limit α hα m).mul ih

theorem falling_ratio_limit (α : ℝ) (hα : 0 ≤ α) (m : ℕ) :
    Tendsto (fun n : ℕ => ((⌊α*n⌋₊.descFactorial m : ℕ):ℝ) / (n.descFactorial m:ℝ)) atTop (𝓝 (α^m)) := by
  have std : Tendsto (fun n : ℕ => (n.descFactorial m:ℝ)/(n:ℝ)^m) atTop (𝓝 1) := by
    simpa using floor_falling_limit 1 (by norm_num) m
  have q := (floor_falling_limit α hα m).div std one_ne_zero
  rw [div_one] at q
  apply q.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact div_div_div_cancel_right₀ (by positivity : (n:ℝ)^m ≠ 0) _ _

theorem diagTerm_limit (α : ℝ) (hα : α ∈ Set.Icc 0 1) (j : ℕ) :
    Tendsto (fun n : ℕ => ∑' k : ℕ, diagTerm n ⌊α*n⌋₊ j k) atTop
      (𝓝 (Real.exp (-α) * (α^j / (j.factorial:ℝ)))) := by
  have size (n : ℕ) : ⌊α*(n:ℝ)⌋₊ ≤ n := Nat.floor_le_of_le (by nlinarith [hα.2,show (0:ℝ) ≤ n by positivity, mul_le_mul_of_nonneg_right hα.2 (show (0:ℝ) ≤ n by positivity)])
  have pt (k : ℕ) : Tendsto (fun n : ℕ => diagTerm n ⌊α*n⌋₊ j k) atTop
      (𝓝 (((-α)^k / (k.factorial:ℝ)) * (α^j / (j.factorial:ℝ)))) := by
    simp_rw [fun n => diagTerm_ratio n _ j k (size n)]
    convert (falling_ratio_limit α hα.1 (j+k)).const_mul ((-1:ℝ)^k / ((j.factorial:ℝ)*k.factorial)) using 2
    rw [pow_add, show -α = (-1)*α by ring,mul_pow]
    ring
  have sm : Summable (fun k:ℕ => 1/(k.factorial:ℝ)) := by simpa using Real.summable_pow_div_factorial (1:ℝ)
  have T := tendsto_tsum_of_dominated_convergence sm pt (Eventually.of_forall fun n k => diagTerm_bound _ _ _ _ (size n))
  have expS : HasSum (fun k:ℕ => (-α)^k / (k.factorial:ℝ)) (Real.exp (-α)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (-α)
  rwa [(expS.mul_right (α^j/(j.factorial:ℝ))).tsum_eq] at T

end Harris

open Finset Filter
open scoped Topology
namespace Harris
open OMA.S_mo_374584

theorem point_prob (n a j : ℕ) (ha : a ≤ n) :
    (pointCount (initial n a) j : ℝ) / n.factorial = ∑' k : ℕ, diagTerm n a j k := by
  rw [tsum_eq_sum (s := range (n+1))]
  · rw [point_sum,initial_card ha,Finset.sum_div]
    rfl
  · intro k hk
    have h : a<j+k := by simp at hk; omega
    simp [diagTerm,Nat.choose_eq_zero_of_lt h]

theorem diagonal_limit (α : ℝ) (ha : α ∈ Set.Icc 0 1) (r : ℕ) :
    Tendsto (fun n : ℕ => (goodCount n r (partialDiagonal n ⌊α * n⌋₊) : ℝ) / (n.factorial : ℝ))
      atTop (𝓝 (poissonTail α r)) := by
  have bound (n : ℕ) : ⌊α * n⌋₊ ≤ n := by
    apply Nat.floor_le_of_le
    simpa using mul_le_mul_of_nonneg_right ha.2 (n.cast_nonneg (α:=ℝ))
  have h (j : ℕ) : Tendsto
      (fun n : ℕ => (pointCount (initial n ⌊α*n⌋₊) j : ℝ)/n.factorial) atTop
      (𝓝 (Real.exp (-α) * (α^j/(j.factorial:ℝ)))) := by
    simpa only [point_prob _ _ _ (bound _)] using diagTerm_limit α ha j
  have total := tendsto_const_nhds (x:= (1:ℝ)) (f:=atTop (α:=ℕ)) |>.sub
    (tendsto_finsetSum (range r) (fun j _ => h j))
  have e (n : ℕ) :
      (goodCount n r (partialDiagonal n ⌊α * n⌋₊) : ℝ) / n.factorial =
        1 - ∑ j ∈ range r, (pointCount (initial n ⌊α*n⌋₊) j : ℝ)/n.factorial := by
    rw [← Finset.sum_div]
    have eq : (goodCount n r (partialDiagonal n ⌊α * n⌋₊) : ℝ) +
        ∑ j ∈ range r, (pointCount (initial n ⌊α*n⌋₊) j : ℝ) = n.factorial := by
      exact_mod_cast diag_count_partition n ⌊α*n⌋₊ r
    field_simp
    linarith
  simpa only [e,poissonTail,Finset.mul_sum] using total

end Harris

namespace Harris
open Filter Finset OMA.S_mo_374584
open scoped Topology

theorem finite_margin {N a s : ℕ} (ha : a ≤ N+2) (e : ℝ) (he : 0 ≤ e)
    (move : ∀ (T : Board (N+2)) (u v c : Fin (N+2)),
      T.card ≤ N+2 → (u,c) ∈ T → (∀ j, (v,j) ∉ T) →
      (∀ i, rowDegree T i ≤ rowDegree T u) → (∀ j, colDegree T j ≤ rowDegree T u) →
      boardProb (N+2) (s+2) T ≤ boardProb (N+2) (s+2) (splitRow T u v c) +
        e / (((N+2:ℕ):ℝ)*(N+1)) * ((rowDegree T u-1 : ℕ):ℝ)) :
    maximumTail (N+2) a (s+2) ≤ boardProb (N+2) (s+2) (partialDiagonal (N+2) a) + 4*e := by
  let k := N+2
  let cost : ℝ := e/((k:ℝ)*(N+1))
  have costpos : 0 ≤ cost := by dsimp [cost]; positivity
  apply le_trans (transfer_budget k a (s+2) (2*k^2) potential cost costpos
    (fun A hA => potential_cap A (hA ▸ ha)) ?_)
  · apply add_le_add_right
    dsimp [cost,k]
    push_cast
    field_simp
    nlinarith [mul_nonneg he (show (0:ℝ) ≤ N by positivity),mul_nonneg he (sq_nonneg (N:ℝ))]
  · intro A hA
    have cardA : A.card ≤ k := hA ▸ ha
    rcases geometry_cases (show 0<k by dsimp [k]; omega) A cardA (s+2) with eq | ⟨T,hT,u,v,c,hm,hv,big,hr,hc⟩
    · left; unfold boardProb; rw [eq,hA]
    · right
      have cardT : T.card=A.card := by rcases hT with rfl|rfl <;> simp
      have pT : potential T=potential A := by rcases hT with rfl|rfl <;> simp
      have tT : boardProb k (s+2) T=boardProb k (s+2) A := by
        rcases hT with rfl|rfl <;> simp [boardProb,goodCount_transpose]
      have g := split_geometry T hm hv
      have hstep := move T u v c (cardT ▸ cardA) hm hv hr hc
      have pdrop : potential (splitRow T u v c) + 2*(rowDegree T u-1) = potential A := g.2.trans pT
      refine ⟨splitRow T u v c,g.1.trans (cardT.trans hA),by omega,?_⟩
      rw [←tT]
      apply hstep.trans
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_left _ costpos
      rw [le_sub_iff_add_le]
      exact_mod_cast (show rowDegree T u-1+potential (splitRow T u v c) ≤ potential A by omega)

theorem conclude_from_moves
    (moves : ∀ (s : ℕ) (e : ℝ), 0 < e → ∀ᶠ N : ℕ in atTop,
      ∀ (T : Board (N+2)) (u v c : Fin (N+2)),
      T.card ≤ N+2 → (u,c) ∈ T → (∀ j, (v,j) ∉ T) →
      (∀ i, rowDegree T i ≤ rowDegree T u) → (∀ j, colDegree T j ≤ rowDegree T u) →
      boardProb (N+2) (s+2) T ≤ boardProb (N+2) (s+2) (splitRow T u v c) +
        e / (((N+2:ℕ):ℝ)*(N+1)) * ((rowDegree T u-1:ℕ):ℝ)) :
    ∀ α : ℝ, α ∈ Set.Icc 0 1 → ∀ r : ℕ, 2 ≤ r →
      Tendsto (fun n : ℕ => maximumTail n ⌊α*n⌋₊ r) atTop (𝓝 (poissonTail α r)) ∧
      Tendsto (fun n : ℕ => boardProb n r (partialDiagonal n ⌊α*n⌋₊)) atTop (𝓝 (poissonTail α r)) := by
  intro α hα r hr
  have hsize (n : ℕ) : ⌊α*(n:ℝ)⌋₊ ≤ n := Nat.floor_le_of_le (by simpa using mul_le_mul_of_nonneg_right hα.2 (show (0:ℝ) ≤ n by positivity))
  obtain ⟨s,rfl⟩ : ∃ s, r=s+2 := ⟨r-2,by omega⟩
  have hd := diagonal_limit α hα (s+2)
  refine ⟨max_convergence hd (fun n => diagonal_le_max n _ _ (hsize n)) ?_,hd⟩
  intro ε hε
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (moves s (ε/4) (by positivity))
  refine eventually_atTop.mpr ⟨N₀+2,?_⟩
  intro n hn
  obtain ⟨N,rfl⟩ : ∃ N, n=N+2 := ⟨n-2,by omega⟩
  have h := finite_margin (s:=s) (hsize (N+2)) (ε/4) (by positivity) (hN₀ N (by omega))
  simpa [show 4*(ε/4)=ε by ring,boardProb] using h

end Harris

namespace Harris
open Finset OMA.S_mo_374584

theorem cell_count {n : ℕ} (i j : Fin n) :
    (univ.filter (fun π : Equiv.Perm (Fin n) => π i=j)).card = (n-1).factorial := by
  classical
  have q := fixed_count ({i} : Finset (Fin n))
  simp only [card_singleton, mem_singleton, forall_eq] at q
  rw [←q]
  let f := fun π : Equiv.Perm (Fin n) => π.trans (Equiv.swap i j)
  apply card_nbij' f f
  · intro π hπ
    exact mem_filter.mpr ⟨mem_univ _, by simp [f,(mem_filter.mp hπ).2]⟩
  · intro π hπ
    exact mem_filter.mpr ⟨mem_univ _, by simp [f,(mem_filter.mp hπ).2]⟩
  · intro π _
    ext x
    simp [f]
  · intro π _
    ext x
    simp [f]

theorem degree_sums {n : ℕ} (A : Board n) :
    (∑ i, rowDegree A i) = A.card ∧ (∑ j, colDegree A j) = A.card := by
  classical
  constructor
  · rw [card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=univ) (s:=A) (by simp)]
    apply sum_congr rfl
    intro i _
    apply card_nbij' (fun j => (i,j)) Prod.snd
    · intro j hj
      exact mem_filter.mpr ⟨(mem_filter.mp hj).2,rfl⟩
    · rintro ⟨x,y⟩ h
      have hin : (x,y) ∈ A := (mem_filter.mp h).1
      have eq : x=i := (mem_filter.mp h).2
      exact mem_filter.mpr ⟨mem_univ _,by simpa [← eq] using hin⟩
    · intro j _; rfl
    · rintro ⟨x,y⟩ h
      exact Prod.ext (mem_filter.mp h).2.symm rfl
  · rw [card_eq_sum_card_fiberwise (f:=Prod.snd) (t:=univ) (s:=A) (by simp)]
    apply sum_congr rfl
    intro j _
    apply card_nbij' (fun i => (i,j)) Prod.fst
    · intro i hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).2,rfl⟩
    · rintro ⟨x,y⟩ h
      have hin : (x,y) ∈ A := (mem_filter.mp h).1
      have eq : y=j := (mem_filter.mp h).2
      exact mem_filter.mpr ⟨mem_univ _,by simpa [← eq] using hin⟩
    · intro i _; rfl
    · rintro ⟨x,y⟩ h
      exact Prod.ext rfl (mem_filter.mp h).2.symm

theorem heavy_count {n : ℕ} (f : Fin n → ℕ) (h : ℕ) :
    (univ.filter (fun i => h < f i)).card ≤ (∑ i, f i)/(h+1) := by
  rw [Nat.le_div_iff_mul_le (by omega)]
  calc
    _ = ∑ _i ∈ univ.filter (fun i => h < f i), (h+1) := by simp
    _ ≤ ∑ i ∈ univ.filter (fun i => h < f i), f i :=
      sum_le_sum (fun i hi => (mem_filter.mp hi).2)
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

theorem exceptional_bound {n : ℕ} (A : Board n) (s D h : ℕ)
    (hr : ∀ i, rowDegree A i ≤ D) (hc : ∀ j, colDegree A j ≤ D) :
    (pointPerms A s).card ≤ (regularPerms A s (D+h)).card +
      (A.card/(h+1))^2 * (n-1).factorial := by
  classical
  let R := univ.filter (fun i => h < rowDegree A i)
  let C := univ.filter (fun j => h < colDegree A j)
  let E := (R ×ˢ C).biUnion (fun x => univ.filter (fun π : Equiv.Perm (Fin n) => π x.1=x.2))
  have cover : pointPerms A s ⊆ regularPerms A s (D+h) ∪ E := by
    intro π hp
    by_cases ok : ∀ i ∈ hitRows A π, rowDegree A i + colDegree A (π i) ≤ D+h
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,ok⟩)
    · push Not at ok
      obtain ⟨i,_,hbig⟩ := ok
      have r := hr i
      have c := hc (π i)
      apply mem_union_right
      apply mem_biUnion.mpr
      exact ⟨(i,π i),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,show h < rowDegree A i by omega⟩,
        mem_filter.mpr ⟨mem_univ _,show h < colDegree A (π i) by omega⟩⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have er : R.card ≤ A.card/(h+1) := by simpa [(degree_sums A).1,R] using heavy_count (rowDegree A) h
  have ec : C.card ≤ A.card/(h+1) := by simpa [(degree_sums A).2,C] using heavy_count (colDegree A) h
  have e : E.card ≤ (A.card/(h+1))^2 * (n-1).factorial := by
    calc
      _ ≤ _ := card_biUnion_le ..
      _ = (R.card*C.card)*(n-1).factorial := by simp [cell_count,card_product]
      _ ≤ _ := by rw [sq]; gcongr
  have join := (card_le_card cover).trans (card_union_le ..)
  omega

theorem level_first_moment {n : ℕ} (A : Board n) (s : ℕ) :
    s * (pointPerms A s).card ≤ A.card * (n-1).factorial := by
  classical
  let R := fun (π : Equiv.Perm (Fin n)) (x : Fin n × Fin n) => π x.1 = x.2
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R (s:=univ) (t:=A)
  change (∑ π : Equiv.Perm (Fin n), hits A π) =
    ∑ x ∈ A, (univ.filter fun π : Equiv.Perm (Fin n) => π x.1=x.2).card at h
  simp_rw [cell_count] at h
  simp only [sum_const,nsmul_eq_mul] at h
  calc
    _ = ∑ _π ∈ pointPerms A s, s := by simp [Nat.mul_comm]
    _ = ∑ π ∈ pointPerms A s, hits A π := sum_congr rfl (fun _ hp => (mem_filter.mp hp).2.symm)
    _ ≤ _ := (sum_le_sum_of_subset (subset_univ _)).trans h.le


theorem adjacent_count_bound {n : ℕ} (A : Board n) (s D h : ℕ)
    (hb : A.card + D ≤ n+2)
    (hr : ∀ i, rowDegree A i ≤ D) (hc : ∀ j, colDegree A j ≤ D) :
    (pointPerms A (s+1)).card ≤ (pointPerms A s).card +
      ((A.card/(h+1))^2 + (h+s+3)) * (n-1).factorial := by
  let t := n-(D+h)-(s+1)
  let G := (regularPerms A (s+1) (D+h)).card
  let P := (pointPerms A (s+1)).card
  let Q := (pointPerms A s).card
  let E := (A.card/(h+1))^2
  let f := (n-1).factorial
  let c := h+s+3
  have exc : P ≤ G+E*f := exceptional_bound A (s+1) D h hr hc
  have sw : G*((s+1)*t) ≤ Q*A.card := erasing_switch_bound A s (D+h)
  have gm : G ≤ P := card_le_card (filter_subset ..)
  have mom : (s+1)*P ≤ A.card*f := level_first_moment A (s+1)
  change P ≤ Q+(E+c)*f
  rcases Nat.eq_zero_or_pos A.card with empty | pos
  · rw [empty,zero_mul] at mom
    have : P=0 := by simpa [Nat.mul_eq_zero] using mom
    simp [this]
  have total : A.card ≤ (s+1)*t + (s+1)*c := by
    have one : A.card ≤ t+c := by dsimp [t,c]; omega
    calc
      _ ≤ t+c := one
      _ ≤ (s+1)*(t+c) := Nat.le_mul_of_pos_left _ (by omega)
      _ = _ := Nat.mul_add ..
  have gmom : (s+1)*G ≤ A.card*f := (Nat.mul_le_mul_left _ gm).trans mom
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ ≤ A.card * (G+E*f) := Nat.mul_le_mul_left _ exc
    _ = G*A.card + A.card*(E*f) := by ring
    _ ≤ G*((s+1)*t + (s+1)*c) + A.card*(E*f) := by gcongr
    _ = G*((s+1)*t) + c*((s+1)*G) + A.card*(E*f) := by ring
    _ ≤ Q*A.card + c*(A.card*f) + A.card*(E*f) := by gcongr
    _ = _ := by ring

end Harris

namespace Harris
open Finset Filter OMA.S_mo_374584
open scoped Topology

theorem adjacent_uniform (s : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : Board n) (D : ℕ),
      A.card+D ≤ n+2 → (∀ u, rowDegree A u ≤ D) → (∀ v, colDegree A v ≤ D) →
      ((pointPerms A (s+1)).card : ℝ) ≤ ((pointPerms A s).card : ℝ) + ε * (n.factorial:ℝ) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2/ε)
  have hmR : (0:ℝ) < m := lt_trans (by positivity) hm
  have hmN : 0 < m := by exact_mod_cast hmR
  have mh := (div_lt_iff₀ hε).mp hm
  have inv : 1/(m:ℝ) ≤ ε/2 := (div_le_iff₀ hmR).mpr (by nlinarith)
  let K := (2*m)^2+s+3
  have lim := (tendsto_const_div_atTop_nhds_zero_nat (K:ℝ)).eventually_lt_const (half_pos hε)
  filter_upwards [lim, eventually_ge_atTop 2] with n hlim hn A D hc hr hv
  let h := n/m
  have hu : n < (h+1)*m := (Nat.div_lt_iff_lt_mul hmN).mp (Nat.lt_succ_self _)
  have cnt : A.card/(h+1) ≤ 2*m := by
    have ha : A.card < (2*m+1)*(h+1) := by nlinarith
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr ha)
  have c := adjacent_count_bound A s D h hc hr hv
  have budget : (A.card/(h+1))^2+(h+s+3) ≤ K+h := by
    dsimp [K]
    have := Nat.pow_le_pow_left cnt 2
    omega
  have cc : ((pointPerms A (s+1)).card:ℝ) ≤ (pointPerms A s).card +
        ((K:ℝ)+(h:ℝ))*((n-1).factorial:ℝ) := by
    exact_mod_cast c.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ budget) _)
  have npos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have h1 : (h:ℝ) ≤ (n:ℝ)/m := Nat.cast_div_le
  have kb : (K:ℝ) ≤ (ε/2)*n := ((div_lt_iff₀ npos).mp hlim).le
  have hb : (h:ℝ) ≤ (ε/2)*n := by
    calc
      _ ≤ (n:ℝ)*(1/(m:ℝ)) := by simpa [div_eq_mul_inv] using h1
      _ ≤ _ := by simpa only [mul_comm] using mul_le_mul_of_nonneg_left inv npos.le
  have fac : (n.factorial:ℝ) = n * ((n-1).factorial:ℝ) := by
    cases n with
    | zero => omega
    | succ n => simp [Nat.factorial_succ]
  rw [fac]
  apply cc.trans
  apply add_le_add_right
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Harris

namespace Harris
open Finset OMA.S_mo_374584
abbrev Outside {n : ℕ} (u v : Fin n) := {i : Fin n // i ≠ u ∧ i ≠ v}

noncomputable def chart {N : ℕ} (u v : Fin (N+2)) (h : u ≠ v) : Fin N ≃ Outside u v := by
  classical
  apply Fintype.equivOfCardEq
  change Fintype.card (Fin N) = Fintype.card {i : Fin (N+2) // i ≠ u ∧ i ≠ v}
  have eq : (univ.filter (fun i : Fin (N+2) => i ≠ u ∧ i ≠ v)) = (univ.erase u).erase v := by
    ext i; simp [and_comm]
  simp [Fintype.card_subtype,eq,card_erase_of_mem, h.symm]

def patch {n : ℕ} (u v c d : Fin n) (f : Outside u v → Outside c d) (i : Fin n) :=
  if h : i = u then c else if k : i = v then d else (f ⟨i,h,k⟩).val

@[simp] theorem patch_left {n : ℕ} (u v c d : Fin n) (f : Outside u v → Outside c d) :
    patch u v c d f u = c := by simp [patch]

@[simp] theorem patch_right {n : ℕ} (u v c d : Fin n) (f : Outside u v → Outside c d) (uv : u≠v) :
    patch u v c d f v = d := by simp [patch,uv.symm]

@[simp] theorem patch_out {n : ℕ} (u v c d : Fin n) (f : Outside u v → Outside c d) (x : Outside u v) :
    patch u v c d f x.val = (f x).val := by obtain ⟨x,h,k⟩ := x; simp [patch,h,k]

theorem patch_inv {n : ℕ} (u v c d : Fin n) (uv : u ≠ v) (cd : c ≠ d)
    (e : Outside u v ≃ Outside c d) (i : Fin n) :
    patch c d u v e.symm (patch u v c d e i) = i := by
  by_cases h : i = u
  · subst i; simp
  by_cases h' : i = v
  · subst i; simp [uv,cd]
  let x : Outside u v := ⟨i,h,h'⟩
  change patch c d u v e.symm (patch u v c d e x.val) = x.val
  simp

abbrev fixedPair {n : ℕ} (u v c d : Fin n) := {π : Equiv.Perm (Fin n) // π u=c ∧ π v=d}

def patchEquiv {n : ℕ} (u v c d : Fin n) (uv : u≠v) (cd : c≠d) :
    (Outside u v ≃ Outside c d) ≃ fixedPair u v c d where
  toFun e := ⟨⟨patch u v c d e,patch c d u v e.symm,patch_inv u v c d uv cd e,
    patch_inv c d u v cd uv e.symm⟩, patch_left u v c d e,patch_right u v c d e uv⟩
  invFun π := π.val.subtypeEquiv (p:=fun i => i≠u ∧ i≠v) (q:=fun j => j≠c ∧ j≠d)
    (by intro i; obtain ⟨π,hu,hv⟩ := π; dsimp at *; subst c; subst d; simp)
  left_inv e := by
    apply Equiv.ext; intro x
    exact Subtype.ext (patch_out u v c d e x)
  right_inv π := by
    apply Subtype.ext; apply Equiv.ext; intro i
    by_cases h : i=u
    · subst i; exact (patch_left ..).trans π.property.1.symm
    by_cases h' : i=v
    · subst i; exact (patch_right _ _ _ _ _ uv).trans π.property.2.symm
    let x : Outside u v := ⟨i,h,h'⟩
    exact patch_out u v c d _ x

noncomputable def fiberParam {N : ℕ} (u v c d : Fin (N+2)) (uv : u≠v) (cd : c≠d) :
    Equiv.Perm (Fin N) ≃ fixedPair u v c d :=
  ((chart u v uv).equivCongr (chart c d cd)).trans (patchEquiv u v c d uv cd)

noncomputable def crop {N : ℕ} (A : Board (N+2)) (u v c d : Fin (N+2)) (uv : u≠v) (cd : c≠d) : Board N :=
  univ.filter (fun ij => ((chart u v uv ij.1).val,(chart c d cd ij.2).val) ∈ A)

end Harris

namespace Harris
open Finset OMA.S_mo_374584

def rowRest {n : ℕ} (A : Board n) (u v : Fin n) (π : Equiv.Perm (Fin n)) :=
  ∑ i ∈ (univ.erase u).erase v, if (i,π i) ∈ A then 1 else 0

theorem hits_pair {n : ℕ} (A : Board n) (u v : Fin n) (uv : u≠v) (π : Equiv.Perm (Fin n)) :
    hits A π = rowRest A u v π + (if (u,π u)∈A then 1 else 0) + (if (v,π v)∈A then 1 else 0) := by
  have h := Finset.sum_erase_add (univ : Finset (Fin n)) (fun i => if (i,π i) ∈ A then 1 else 0)
    (mem_univ u)
  have hh := Finset.sum_erase_add (univ.erase u) (fun i => if (i,π i) ∈ A then 1 else 0)
    (show v∈univ.erase u by simp [uv.symm])
  change rowRest A u v π + _ = _ at hh
  rw [← hitRows_card]
  change (univ.filter (fun i => (i,π i) ∈ A)).card = _
  rw [Finset.card_filter]
  omega

def exchange {n : ℕ} (u v : Fin n) (π : Equiv.Perm (Fin n)) := (Equiv.swap u v).trans π

theorem rest_exchange {n : ℕ} (A : Board n) (u v : Fin n) (π : Equiv.Perm (Fin n)) :
    rowRest A u v (exchange u v π) = rowRest A u v π := by
  apply sum_congr rfl
  intro i hi
  obtain ⟨iv,iu,_⟩ := by simpa only [mem_erase] using hi
  simp [exchange,Equiv.swap_apply_of_ne_of_ne iu iv]

theorem rest_split {n : ℕ} (A : Board n) (u v c : Fin n) (π : Equiv.Perm (Fin n)) :
    rowRest (insert (v,c) (A.erase (u,c))) u v π = rowRest A u v π := by
  apply sum_congr rfl
  intro i hi
  obtain ⟨iv,iu,_⟩ := by simpa only [mem_erase] using hi
  simp [iv,iu]

def splitContribution {n : ℕ} (A : Board n) (u v c : Fin n) (s : ℕ) (π : Equiv.Perm (Fin n)) : ℤ :=
  if π u=c ∧ (u,π v)∈A then
    (if rowRest A u v π=s then 1 else 0) - (if rowRest A u v π=s+1 then 1 else 0)
  else 0

def tailWeight {n : ℕ} (A : Board n) (r : ℕ) (π : Equiv.Perm (Fin n)) : ℤ :=
  if r ≤ hits A π then 1 else 0

theorem paired_split {n : ℕ} (A : Board n) (u v c : Fin n) (uv : u≠v) (hc : (u,c)∈A)
    (hv : ∀ y, (v,y)∉A) (s : ℕ) (π : Equiv.Perm (Fin n)) :
    let B := insert (v,c) (A.erase (u,c))
    let τ := exchange u v π
    (tailWeight B (s+2) π - tailWeight A (s+2) π) +
      (tailWeight B (s+2) τ - tailWeight A (s+2) τ) =
      splitContribution A u v c s π + splitContribution A u v c s τ := by
  dsimp only
  simp only [tailWeight, hits_pair _ u v uv,rest_split,splitContribution,
    exchange,Equiv.trans_apply,Equiv.swap_apply_left,Equiv.swap_apply_right,
    mem_insert,mem_erase,Prod.mk.injEq,uv,hv,false_and,true_and,
    false_or,and_false,or_false]
  have hx : rowRest A u v ((Equiv.swap u v).trans π) = rowRest A u v π := rest_exchange A u v π
  simp only [hx]
  have hne : π u ≠ π v := fun h => uv (π.injective h)
  by_cases hu : π u=c <;> by_cases hvv : π v=c
  · exact False.elim (hne (hu.trans hvv.symm))
  · simp [hu,hvv,hc]
    split_ifs <;> omega
  · simp [hu,hvv,hc]
    split_ifs <;> omega
  · simp [hu,hvv]

theorem sum_exchange {n : ℕ} (u v : Fin n) (f : Equiv.Perm (Fin n) → ℤ) :
    ∑ π, f (exchange u v π) = ∑ π, f π := by
  let e : Equiv.Perm (Equiv.Perm (Fin n)) := ⟨exchange u v,exchange u v,
    fun π => by ext i; simp [exchange], fun π => by ext i; simp [exchange]⟩
  exact Equiv.sum_comp e f

theorem tail_weight_sum {n : ℕ} (A : Board n) (r : ℕ) :
    ∑ π, tailWeight A r π = (goodCount n r A : ℤ) := by
  exact Finset.sum_boole (R:=ℤ) (fun π => r ≤ hits A π) univ

theorem split_count {n : ℕ} (A : Board n) (u v c : Fin n) (uv : u≠v) (hc : (u,c)∈A)
    (hv : ∀ y, (v,y)∉A) (s : ℕ) :
    (goodCount n (s+2) (insert (v,c) (A.erase (u,c))) : ℤ) - goodCount n (s+2) A =
      ∑ π, splitContribution A u v c s π := by
  have eq := Finset.sum_congr (s₁ := (univ : Finset (Equiv.Perm (Fin n)))) rfl
    (fun π _ => paired_split A u v c uv hc hv s π)
  simp only [sum_add_distrib,sum_sub_distrib,sum_exchange,tail_weight_sum] at eq
  omega

end Harris

namespace Harris
open Finset OMA.S_mo_374584

theorem fiber_chart {N : ℕ} (u v c d : Fin (N+2)) (uv : u≠v) (cd : c≠d)
    (π : Equiv.Perm (Fin N)) (i : Fin N) :
    (fiberParam u v c d uv cd π).val (chart u v uv i).val = (chart c d cd (π i)).val := by
  change patch u v c d _ (chart u v uv i).val = _
  rw [patch_out]
  simp [Equiv.equivCongr]

theorem fiber_hits {N : ℕ} (A : Board (N+2)) (u v c d : Fin (N+2)) (uv : u≠v) (cd : c≠d)
    (π : Equiv.Perm (Fin N)) :
    rowRest A u v (fiberParam u v c d uv cd π).val = hits (crop A u v c d uv cd) π := by
  rw [← hitRows_card]
  let τ := (fiberParam u v c d uv cd π).val
  let f : Fin (N+2) → ℕ := fun i => if (i,τ i)∈A then 1 else 0
  calc
    _ = ∑ x : Outside u v, f x.val := by
      apply Finset.sum_subtype (p:=fun i => i≠u ∧ i≠v)
      intro x; simp [and_comm]
    _ = ∑ i : Fin N, f (chart u v uv i).val :=
      (Equiv.sum_comp (chart u v uv) (fun x => f x.val)).symm
    _ = _ := by simp only [hitRows,Finset.card_filter,f,τ,fiber_chart,crop,mem_filter,mem_univ,true_and]

def difference (s t : ℕ) : ℤ := (if t=s then 1 else 0) - (if t=s+1 then 1 else 0)

def partnerWeight {n : ℕ} (A : Board n) (u v c d : Fin n) (s : ℕ) (π : Equiv.Perm (Fin n)) : ℤ :=
  if π u=c ∧ π v=d then difference s (rowRest A u v π) else 0

def partners {n : ℕ} (A : Board n) (u c : Fin n) := univ.filter (fun d => d≠c ∧ (u,d)∈A)

theorem sum_partners {n : ℕ} (A : Board n) (u v c : Fin n) (uv : u≠v) (s : ℕ) (π : Equiv.Perm (Fin n)) :
    (∑ d ∈ partners A u c, partnerWeight A u v c d s π) = splitContribution A u v c s π := by
  by_cases h : π u=c
  · have ne : π v≠c := fun eq => uv (π.injective (h.trans eq.symm))
    simp [partnerWeight,splitContribution,partners,h,ne,difference]
  · simp [partnerWeight,splitContribution,h]

theorem fiber_sum {N : ℕ} (A : Board (N+2)) (u v c d : Fin (N+2)) (uv : u≠v) (cd : c≠d) (s : ℕ) :
    ∑ π, partnerWeight A u v c d s π =
      ((pointPerms (crop A u v c d uv cd) s).card : ℤ) - (pointPerms (crop A u v c d uv cd) (s+1)).card := by
  let f := fun π => difference s (rowRest A u v π)
  calc
    _ = ∑ π : fixedPair u v c d, f π.val := by
      change (∑ π, if π u=c ∧ π v=d then f π else 0) = _
      rw [← Finset.sum_filter]
      apply Finset.sum_subtype
      intro π; simp
    _ = ∑ π : Equiv.Perm (Fin N), f (fiberParam u v c d uv cd π).val :=
      (Equiv.sum_comp (fiberParam u v c d uv cd) (fun π => f π.val)).symm
    _ = _ := by
      simp only [f,fiber_hits,difference,Finset.sum_sub_distrib]
      exact congrArg₂ (· - ·) (Finset.sum_boole (R:=ℤ) _ univ) (Finset.sum_boole (R:=ℤ) _ univ)

theorem split_partners {n : ℕ} (A : Board n) (u v c : Fin n) (uv : u≠v) (hc : (u,c)∈A)
    (hv : ∀ y, (v,y)∉A) (s : ℕ) :
    (goodCount n (s+2) (insert (v,c) (A.erase (u,c))) : ℤ) - goodCount n (s+2) A =
      ∑ d ∈ partners A u c, ∑ π, partnerWeight A u v c d s π := by
  rw [split_count A u v c uv hc hv,Finset.sum_comm]
  exact Finset.sum_congr rfl (fun π _ => (sum_partners A u v c uv s π).symm)

end Harris

namespace Harris
open OMA.S_mo_374584 Finset

@[simp] theorem crop_mem {N : ℕ} (A : Board (N+2)) (u v c d : Fin (N+2))
    (uv : u ≠ v) (cd : c ≠ d) (i j : Fin N) :
    (i,j) ∈ crop A u v c d uv cd ↔ ((chart u v uv i).val,(chart c d cd j).val) ∈ A := by
  simp [crop]

theorem chart_val_injective {N : ℕ} (u v : Fin (N+2)) (uv : u ≠ v) :
    Function.Injective (fun i : Fin N => (chart u v uv i).val) :=
  Subtype.val_injective.comp (chart u v uv).injective

theorem crop_rowDegree_le {N : ℕ} (A : Board (N+2)) (u v c d : Fin (N+2))
    (uv : u ≠ v) (cd : c ≠ d) (i : Fin N) :
    rowDegree (crop A u v c d uv cd) i ≤ rowDegree A (chart u v uv i).val := by
  apply card_le_card_of_injOn (fun j => (chart c d cd j).val) _ (chart_val_injective c d cd).injOn
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _,(crop_mem ..).mp (mem_filter.mp hj).2⟩

theorem crop_colDegree_le {N : ℕ} (A : Board (N+2)) (u v c d : Fin (N+2))
    (uv : u ≠ v) (cd : c ≠ d) (j : Fin N) :
    colDegree (crop A u v c d uv cd) j ≤ colDegree A (chart c d cd j).val := by
  apply card_le_card_of_injOn (fun i => (chart u v uv i).val) _ (chart_val_injective u v uv).injOn
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,(crop_mem ..).mp (mem_filter.mp hi).2⟩

theorem crop_card_add_rowDegree_le {N : ℕ} (A : Board (N+2)) (u v c d : Fin (N+2))
    (uv : u ≠ v) (cd : c ≠ d) :
    (crop A u v c d uv cd).card + rowDegree A u ≤ A.card := by
  let f := fun x : Fin N × Fin N => ((chart u v uv x.1).val, (chart c d cd x.2).val)
  have fi : Function.Injective f := by
    intro x y e
    exact Prod.ext (chart_val_injective u v uv (congrArg Prod.fst e))
      (chart_val_injective c d cd (congrArg Prod.snd e))
  have torest : (crop A u v c d uv cd).card ≤ (A.filter (fun x => x.1 ≠ u)).card := by
    apply card_le_card_of_injOn f _ fi.injOn
    rintro ⟨i,j⟩ h
    exact mem_filter.mpr ⟨(crop_mem ..).mp h,(chart u v uv i).property.1⟩
  have partition := Finset.card_filter_add_card_filter_not (s:=A) (p:=fun x => x.1=u)
  rw [rowDegree_fiber]
  simpa only [Nat.add_comm] using (Nat.add_le_add_left torest (A.filter (fun x => x.1 = u)).card).trans_eq partition

end Harris

namespace Harris
open Finset OMA.S_mo_374584
theorem partner_count {n : ℕ} (A : Board n) (u c : Fin n) (hc : (u,c)∈A) :
    (partners A u c).card + 1 = rowDegree A u := by
  let S := univ.filter (fun j => (u,j) ∈ A)
  have he : partners A u c = S.erase c := by
    ext j
    simp [S,partners]
  have hmem : c∈S := mem_filter.mpr ⟨mem_univ _,hc⟩
  rw [he,Finset.card_erase_add_one hmem]
  rfl

theorem move_margin {N : ℕ} (s : ℕ) (ε : ℝ)
    (hadj : ∀ (T : Board N) (D : ℕ), T.card+D ≤ N+2 →
      (∀ i, rowDegree T i ≤ D) → (∀ j, colDegree T j ≤ D) →
      ((pointPerms T (s+1)).card : ℝ) ≤ (pointPerms T s).card + ε*(N.factorial:ℝ))
    (A : Board (N+2)) (ha : A.card ≤ N+2) (u v c : Fin (N+2)) (uv : u≠v) (mark : (u,c)∈A)
    (empty : ∀ y, (v,y)∉A) (maxr : ∀ i, rowDegree A i ≤ rowDegree A u)
    (maxc : ∀ j, colDegree A j ≤ rowDegree A u) :
    boardProb (N+2) (s+2) A ≤ boardProb (N+2) (s+2) (splitRow A u v c) +
      (ε/(((N:ℝ)+2)*((N:ℝ)+1)))*((rowDegree A u-1:ℕ):ℝ) := by
  have term (d : Fin (N+2)) (hd : d ∈ partners A u c) :
      -(ε*(N.factorial:ℝ)) ≤ ((∑ π, partnerWeight A u v c d s π : ℤ) : ℝ) := by
    have cd : c≠d := (mem_filter.mp hd).2.1.symm
    rw [fiber_sum A u v c d uv cd s]
    simp only [Int.cast_sub, Int.cast_natCast]
    have h := hadj (crop A u v c d uv cd) (rowDegree A u)
      ((crop_card_add_rowDegree_le A u v c d uv cd).trans ha)
      (fun i => (crop_rowDegree_le A u v c d uv cd i).trans (maxr _))
      (fun j => (crop_colDegree_le A u v c d uv cd j).trans (maxc _))
    linarith
  have p := partner_count A u c mark
  have p' : (partners A u c).card = rowDegree A u-1 := by omega
  have b : - (ε*(N.factorial:ℝ))*((rowDegree A u-1:ℕ):ℝ) ≤
      (goodCount (N+2) (s+2) (splitRow A u v c) : ℝ) - goodCount (N+2) (s+2) A := by
    have e := congrArg (fun x : ℤ => (x:ℝ)) (split_partners A u v c uv mark empty s)
    change (((goodCount _ _ (splitRow A u v c) : ℤ) - (goodCount _ _ A:ℤ) : ℤ):ℝ) = _ at e
    simp only [Int.cast_sub,Int.cast_natCast,Int.cast_sum] at e
    rw [e]
    calc
      _ = ∑ _d ∈ partners A u c, -(ε*(N.factorial:ℝ)) := by simp [p', mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro d hd
        simpa only [Int.cast_sum] using term d hd
  unfold boardProb
  have pos : (0:ℝ) < (N+2).factorial := by positivity
  have fac : ((N+2).factorial : ℝ) = ((N:ℝ)+2)*((N:ℝ)+1)*N.factorial := by
    rw [Nat.factorial_succ,Nat.factorial_succ]
    push_cast
    ring
  apply (div_le_iff₀ pos).mpr
  rw [add_mul, div_mul_cancel₀ _ (ne_of_gt pos), fac]
  have scale : ε / (((N:ℝ)+2)*((N:ℝ)+1)) * ((rowDegree A u-1:ℕ):ℝ) *
      (((N:ℝ)+2)*((N:ℝ)+1)*(N.factorial:ℝ)) =
      ε*(N.factorial:ℝ)*((rowDegree A u-1:ℕ):ℝ) := by
    field_simp
  rw [scale]
  linarith

end Harris

open Filter
theorem OMA.solution : type_of% @OMA.S_mo_374584.main := by
  apply Harris.conclude_from_moves
  intro s e he
  filter_upwards [Harris.adjacent_uniform s e he] with N hadj A u v c hA hm hv hr hc
  have uv : u ≠ v := by rintro rfl; exact hv c hm
  simpa only [Nat.cast_add,Nat.cast_ofNat] using Harris.move_margin s e hadj A hA u v c uv hm hv hr hc
