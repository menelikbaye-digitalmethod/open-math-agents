import OMAReductions.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H3_R1
-- Credit: @menelikbaye-digitalmethod

namespace JaegerCritical
open Finset
open scoped BigOperators

/-- Each additional set contributes at most its elements outside the distinguished set. -/
theorem union_bound_after_first {I X : Type*} [DecidableEq I] [DecidableEq X]
    (s : Finset I) (S : I → Finset X) (j : I) (hj : j ∈ s) (b : ℕ)
    (h : ∀ i ∈ s.erase j, (S i \ S j).card ≤ b) :
    (s.biUnion S).card ≤ (S j).card + (s.card-1)*b := by
  classical
  have sub : s.biUnion S ⊆ S j ∪ (s.erase j).biUnion (fun i => S i \ S j) := by
    intro x hx
    obtain ⟨i,hi,hs⟩ := mem_biUnion.mp hx
    by_cases hxj : x ∈ S j
    · exact mem_union_left _ hxj
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_erase.mpr ⟨fun he => hxj (he ▸ hs),hi⟩,
          mem_sdiff.mpr ⟨hs,hxj⟩⟩)
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ _ := card_union_le _ _
    _ ≤ (S j).card + ∑ i ∈ s.erase j, (S i \ S j).card :=
      Nat.add_le_add_left card_biUnion_le _
    _ ≤ (S j).card + ∑ _i ∈ s.erase j, b :=
      Nat.add_le_add_left (sum_le_sum h) _
    _ = _ := by simp [card_erase_of_mem hj]

/-- A known intersection can be subtracted from the elementary union bound. -/
theorem union_plus_pair_overlap {I X : Type*} [DecidableEq I] [DecidableEq X]
    (s : Finset I) (S : I → Finset X) {i j : I} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) :
    (s.biUnion S).card + (S i ∩ S j).card ≤ ∑ k ∈ s, (S k).card := by
  classical
  let rest := (s.erase i).biUnion S
  have hs : s.biUnion S = S i ∪ rest := by
    change _ = S i ∪ (s.erase i).biUnion S
    rw [← Finset.biUnion_insert,insert_erase hi]
  have sub : S i ∩ S j ⊆ S i ∩ rest := by
    intro x hx
    obtain ⟨hxi,hxj⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨hxi,mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨hne.symm,hj⟩,hxj⟩⟩
  rw [hs]
  calc
    _ ≤ _ := Nat.add_le_add_left (card_le_card sub) _
    _ = _ := card_union_add_card_inter _ _
    _ ≤ (S i).card + ∑ k ∈ s.erase i, (S k).card := Nat.add_le_add_left card_biUnion_le _
    _ = _ := by rw [Nat.add_comm,Finset.sum_erase_add _ _ hi]

end JaegerCritical
namespace JaegerCritical
open Finset Module
open scoped BigOperators

variable {F V I : Type*} [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Fintype V]
  [Fintype I] [DecidableEq I]

/-- In dimension d+2 the complement of q linear hyperplanes has
at least (q-1)q^d points, allowing repeated hyperplanes. -/
theorem hyperplane_complement (f : I → Module.Dual F V) (d : ℕ)
    (hd : finrank F V = d+2) (hI : Fintype.card I = Fintype.card F) (j : I)
    (hf : ∀ i, f i ≠ 0) :
    (Fintype.card F-1)*Fintype.card F^d ≤ (univ.filter fun x : V => ∀ i, f i x ≠ 0).card := by
  classical
  let q := Fintype.card F
  have hq : 1 ≤ q := Fintype.card_pos
  let B (i : I) := ((f i).ker : Set V).toFinset
  have bcard (i : I) : (B i).card = q^(d+1) := by
    have hdim := (f i).finrank_ker_add_one_of_ne_zero (hf i)
    have h : finrank F (f i).ker = d+1 := by omega
    rw [show (B i).card = Fintype.card (f i).ker from Set.toFinset_card _,
      Module.card_eq_pow_finrank (K:=F),h]
  have common (i : I) : q^d ≤ (B i ∩ B j).card := by
    let K := (f i).ker ⊓ (f j).ker
    have h := Submodule.finrank_sup_add_finrank_inf_eq (f i).ker (f j).ker
    have hr := Submodule.finrank_le ((f i).ker ⊔ (f j).ker)
    have hi := (f i).finrank_ker_add_one_of_ne_zero (hf i)
    have hj := (f j).finrank_ker_add_one_of_ne_zero (hf j)
    have hk : d ≤ finrank F K := by dsimp [K]; omega
    have eqv : B i ∩ B j = (K : Set V).toFinset := by ext x; simp [B,K]
    rw [eqv,show (K : Set V).toFinset.card = Fintype.card K from Set.toFinset_card _,
      Module.card_eq_pow_finrank (K:=F) (V:=K)]
    exact Nat.pow_le_pow_right hq hk
  have diff (i : I) : (B i \ B j).card ≤ q^(d+1)-q^d := by
    have h := Finset.card_sdiff_add_card_inter (B i) (B j)
    rw [bcard] at h
    have hc := common i
    omega
  have hU := union_bound_after_first univ B j (mem_univ j) _ (fun i _ => diff i)
  rw [bcard,card_univ,hI] at hU
  let T := univ.filter fun x : V => ∀ i, f i x ≠ 0
  have H : T = univ \ univ.biUnion B := by ext x; simp [T,B]
  have ht := Finset.card_sdiff_add_card_eq_card (subset_univ (univ.biUnion B))
  rw [← H,card_univ,Module.card_eq_pow_finrank (K:=F) (V:=V),hd] at ht
  have hp : q^d ≤ q^(d+1) := Nat.pow_le_pow_right hq (by omega)
  have exactSize : q^(d+1)+(q-1)*(q^(d+1)-q^d)+(q-1)*q^d = q^(d+2) := by
    rw [Nat.add_assoc,← Nat.mul_add,Nat.sub_add_cancel hp, Nat.add_comm,
      ← Nat.succ_mul,show (q-1).succ = q by omega,pow_succ' q (d+1)]
  change (q-1)*q^d ≤ T.card
  change (univ.biUnion B).card ≤ q^(d+1)+(q-1)*(q^(d+1)-q^d) at hU
  change T.card + (univ.biUnion B).card = q^(d+2) at ht
  omega

end JaegerCritical


namespace JaegerCritical
open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private abbrev U (F : Type*) [Zero F] := {c : F // c ≠ 0}

/-- For any prescribed sum and three nonzero coefficients, at least q-2 choices
of the first two nonzero coordinates force the third to vanish. -/
theorem triples_bound (a b d t : F) (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) :
    (univ.filter fun p : U F × U F × U F =>
      a*p.1.val + b*p.2.1.val + d*p.2.2.val = t).card + (Fintype.card F-2) ≤
      (Fintype.card F-1)^2 := by
  classical
  let bad := univ.filter fun p : U F × U F => a*p.1.val+b*p.2.val = t
  let source := univ.filter fun p : U F × U F × U F =>
    a*p.1.val+b*p.2.1.val+d*p.2.2.val = t
  let project (p : U F × U F × U F) := (p.1,p.2.1)
  have hm : Set.MapsTo project ↑source ↑(univ \ bad) := by
    intro p hp
    have h := (mem_filter.mp (show p ∈ source from hp)).2
    apply mem_sdiff.mpr
    refine ⟨mem_univ _,?_⟩
    intro he
    have hab := (mem_filter.mp (show project p ∈ bad from he)).2
    have hz : d*p.2.2.val = 0 := by
      change a*p.1.val+b*p.2.1.val = t at hab
      linear_combination h-hab
    exact (mul_ne_zero hd p.2.2.property) hz
  have hinj : Set.InjOn project ↑source := by
    rintro ⟨x,y,z⟩ hp ⟨x',y',z'⟩ hp' he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have h := (mem_filter.mp (show (x,y,z) ∈ source from hp)).2
    have h' := (mem_filter.mp (show (x,y,z') ∈ source from hp')).2
    have hz : z = z' := Subtype.ext (mul_left_cancel₀ hd (add_left_cancel (h.trans h'.symm)))
    subst z'
    rfl
  have hproject := Finset.card_le_card_of_injOn project hm hinj
  let J := ((univ : Finset F).erase 0).erase (t/a)
  have hbad (x : J) : x.val ≠ 0 ∧ (t-a*x.val)/b ≠ 0 := by
    obtain ⟨hx,hr⟩ := mem_erase.mp x.property
    refine ⟨(mem_erase.mp hr).1,div_ne_zero ?_ hb⟩
    intro hz
    apply hx
    apply (eq_div_iff ha).mpr
    simpa [mul_comm] using (sub_eq_zero.mp hz).symm
  let make (x : J) : U F × U F := (⟨x.val,(hbad x).1⟩,⟨(t-a*x.val)/b,(hbad x).2⟩)
  have make_mem (x : J) : make x ∈ bad := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change a*x.val + b*((t-a*x.val)/b) = t
    rw [mul_comm b,div_mul_cancel₀ _ hb]
    linear_combination
  have count := Fintype.card_le_of_injective (fun x : J => (⟨make x,make_mem x⟩ : bad))
    (fun x y h => Subtype.ext (congrArg (fun p : bad => p.val.1.val) h))
  simp only [Fintype.card_coe] at count
  have hJ : Fintype.card F-2 ≤ J.card := by
    have h := Finset.pred_card_le_card_erase (s := (univ : Finset F).erase 0) (a := t/a)
    simpa [J,card_erase_of_mem,Nat.sub_sub] using h
  have hq : Fintype.card (U F) = Fintype.card F-1 := by
    simpa [U] using Fintype.card_subtype_compl (fun x : F => x = 0)
  calc
    _ ≤ (univ \ bad).card + bad.card := Nat.add_le_add hproject (hJ.trans count)
    _ = _ := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ bad)
    _ = _ := by simp [Fintype.card_prod,hq,pow_two]

end JaegerCritical

namespace JaegerCritical
open Finset
open scoped BigOperators

variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]

/-- A row with three nonzero entries permits at most q²-3q+3 triples
for each fixed choice of the other coordinates. -/
theorem dense_row_bound (a : I → F) (i j k : I) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : a i ≠ 0) (hj : a j ≠ 0) (hk : a k ≠ 0) :
    (univ.filter fun x : I → U F => (∑ l, a l*(x l).val) = 0).card ≤
      (Fintype.card F-1)^(Fintype.card I-3) * ((Fintype.card F-1)^2-(Fintype.card F-2)) := by
  classical
  let J := (((univ : Finset I).erase i).erase j).erase k
  let target (g : J → U F) : F := -(∑ l : J, a l.val*(g l).val)
  let G (g : J → U F) := univ.filter fun p : U F × U F × U F =>
    a i*p.1.val + a j*p.2.1.val + a k*p.2.2.val = target g
  let S := univ.filter fun x : I → U F => (∑ l, a l*(x l).val) = 0
  let rest (x : I → U F) (l : J) := x l.val
  have hj' : j ∈ (univ : Finset I).erase i := by simp [hij.symm]
  have hk' : k ∈ ((univ : Finset I).erase i).erase j := by simp [hik.symm,hjk.symm]
  have hm (x : S) : (x.val i,x.val j,x.val k) ∈ G (rest x.val) := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have h := (mem_filter.mp x.property).2
    change (∑ l, a l*(x.val l).val) = 0 at h
    rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ _ hj',← sum_erase_add _ _ hk'] at h
    change a i*(x.val i).val+a j*(x.val j).val+a k*(x.val k).val =
      -(∑ l : J, a l.val*(x.val l.val).val)
    rw [Finset.sum_coe_sort J (fun l => a l*(x.val l).val)]
    change ((∑ l ∈ J, a l*(x.val l).val) + a k*(x.val k).val +
      a j*(x.val j).val) + a i*(x.val i).val = 0 at h
    linear_combination h
  let encode (x : S) : Σ g : J → U F, ↥(G g) := ⟨rest x.val,⟨_,hm x⟩⟩
  have injective : Function.Injective encode := by
    intro x y he
    have hrest := congrArg Sigma.fst he
    have htriple := congrArg (fun s : Σ g : J → U F, ↥(G g) => s.2.val) he
    change (x.val i,x.val j,x.val k) = (y.val i,y.val j,y.val k) at htriple
    simp only [Prod.mk.injEq] at htriple
    obtain ⟨h₁,h₂,h₃⟩ := htriple
    apply Subtype.ext
    funext l
    by_cases hl₁ : l = i
    · simpa [hl₁] using h₁
    by_cases hl₂ : l = j
    · simpa [hl₂] using h₂
    by_cases hl₃ : l = k
    · simpa [hl₃] using h₃
    exact congrFun hrest (⟨l,by simp [J,hl₁,hl₂,hl₃]⟩ : J)
  have hcard := Fintype.card_le_of_injective encode injective
  rw [Fintype.card_coe,Fintype.card_sigma] at hcard
  have bound (g : J → U F) : Fintype.card ↥(G g) ≤
      (Fintype.card F-1)^2-(Fintype.card F-2) := by
    rw [Fintype.card_coe]
    have h := triples_bound (a i) (a j) (a k) (target g) hi hj hk
    change (G g).card + _ ≤ _ at h
    omega
  have hsum := Finset.sum_le_sum (s := univ) (fun g _ => bound g)
  have hJ : J.card = Fintype.card I-3 := by
    simp only [J,card_erase_of_mem hk',card_erase_of_mem hj',card_erase_of_mem (mem_univ i),card_univ]
    omega
  have hq : Fintype.card (U F) = Fintype.card F-1 := by
    simpa [U] using Fintype.card_subtype_compl (fun x : F => x = 0)
  exact (hcard.trans (by simpa [Fintype.card_fun,hJ,hq] using hsum))

end JaegerCritical

namespace JaegerCritical
open Finset Matrix Module
open scoped BigOperators

variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]

private def pad (s : Finset I) : (s → F) →ₗ[F] (I → F) where
  toFun x i := if h : i ∈ s then x ⟨i,h⟩ else 0
  map_add' _ _ := by funext i; by_cases h : i ∈ s <;> simp [h]
  map_smul' _ _ := by funext i; by_cases h : i ∈ s <;> simp [h]

private theorem pad_single (s : Finset I) (k : s) :
    pad s (Pi.single k (1:F)) = Pi.single k.val 1 := by
  funext l
  by_cases h : l = k.val
  · subst l; simp [pad,k.property]
  · by_cases hl : l ∈ s <;> simp [pad,hl,Pi.single_apply,h,Subtype.ext_iff]

/-- Count the nowhere-zero inputs on which two selected output rows vanish.
Each input coordinate must be visible on the remaining columns of the inverse. -/
theorem pair_intersection (A B : Matrix I I F) (hAB : A*B = 1)
    (i j : I) (hne : i ≠ j) (d : ℕ)
    (hI : Fintype.card I = Fintype.card F) (hsize : Fintype.card I = d+4)
    (visible : ∀ l, ∃ k, k ≠ i ∧ k ≠ j ∧ B l k ≠ 0) :
    (Fintype.card F-1)*Fintype.card F^d ≤
      (univ.filter fun x : I → {c : F // c ≠ 0} =>
        A.mulVec (fun l => (x l).val) i = 0 ∧ A.mulVec (fun l => (x l).val) j = 0).card := by
  classical
  let s := ((univ : Finset I).erase i).erase j
  let f (l : I) : Module.Dual F (s → F) :=
    (LinearMap.proj l).comp (B.mulVecLin.comp (pad s))
  have dim : finrank F (s → F) = d+2 := by
    rw [finrank_fintype_fun_eq_card,Fintype.card_coe]
    have hj : j ∈ (univ : Finset I).erase i := by simp [hne.symm]
    simp only [s,card_erase_of_mem hj,card_erase_of_mem (mem_univ i),card_univ,hsize]
    omega
  have hnon (l : I) : f l ≠ 0 := by
    obtain ⟨k,hi,hj,hc⟩ := visible l
    let m : s := ⟨k,by simp [s,hi,hj]⟩
    intro zero
    have eqn := LinearMap.congr_fun zero (Pi.single m 1)
    change B.mulVec (pad s (Pi.single m 1)) l = 0 at eqn
    rw [pad_single,Matrix.mulVec_single_one] at eqn
    exact hc eqn
  have count := hyperplane_complement f d dim hI i hnon
  let G := univ.filter fun z : s → F => ∀ l, f l z ≠ 0
  let make (z : G) (l : I) : {c : F // c ≠ 0} := ⟨f l z.val,(mem_filter.mp z.property).2 l⟩
  have recover (z : G) : A.mulVec (fun l => (make z l).val) = pad s z.val := by
    change A.mulVec (B.mulVec (pad s z.val)) = _
    rw [Matrix.mulVec_mulVec,hAB,Matrix.one_mulVec]
  let S := univ.filter fun x : I → {c : F // c ≠ 0} =>
    A.mulVec (fun l => (x l).val) i = 0 ∧ A.mulVec (fun l => (x l).val) j = 0
  have mem (z : G) : make z ∈ S := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [recover]
    simp [pad,s]
  have inj : Function.Injective (fun z : G => (⟨make z,mem z⟩ : S)) := by
    intro z w h
    have hmw : make z = make w := congrArg Subtype.val h
    have eqn : pad s z.val = pad s w.val := by rw [← recover,← recover,hmw]
    apply Subtype.ext
    funext l
    simpa [pad,l.property] using congrFun eqn l.val
  have h := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_coe] at h
  exact count.trans h

end JaegerCritical

namespace JaegerCritical
open Finset Matrix
open scoped BigOperators

private theorem overlap_beats_excess (d : ℕ) (hd : 0 < d) :
    (d+3)^(d+4)+(d+3)*(d+4)^d >
      (d+4)*((d+3)^(d+1)*((d+3)^2-(d+2))) := by
  have factor : (d+4)*((d+3)^2-(d+2)) = (d+3)^3 + 1 := by
    rw [show (d+3)^2 = (d^2+5*d+7)+(d+2) by ring,Nat.add_sub_cancel]
    ring
  have hpow := Nat.pow_lt_pow_left (show d+3 < d+4 by omega) (show d ≠ 0 by omega)
  have h := Nat.mul_lt_mul_of_pos_left hpow (show 0 < d+3 by omega)
  rw [show (d+4)*((d+3)^(d+1)*((d+3)^2-(d+2))) =
    (d+3)^(d+1)*((d+4)*((d+3)^2-(d+2))) by ring,factor,Nat.mul_add,Nat.mul_one,
    ← pow_add,show d+1+3 = d+4 by omega]
  exact Nat.add_lt_add_left (by simpa only [pow_succ'] using h) _

variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]

/-- In the critical dimension q ≥ 5, the complement is nonempty if each row
has three nonzero entries and the inverse sees the complement of a chosen pair. -/
theorem critical_dense (A B : Matrix I I F) (hAB : A*B=1)
    (i j : I) (hne : i ≠ j) (d : ℕ) (hd : 0 < d)
    (hI : Fintype.card I = Fintype.card F) (hsize : Fintype.card I = d+4)
    (hdense : ∀ l, ∃ i j k : I, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ A l i ≠ 0 ∧ A l j ≠ 0 ∧ A l k ≠ 0)
    (visible : ∀ l, ∃ k, k ≠ i ∧ k ≠ j ∧ B l k ≠ 0) :
    ∃ x y : I → F, (∀ l, x l ≠ 0) ∧ (∀ l, y l ≠ 0) ∧ A.mulVec x = y := by
  classical
  let S (l : I) := univ.filter fun x : I → U F => A.mulVec (fun t => (x t).val) l = 0
  have rowBound (l : I) : (S l).card ≤ (d+3)^(d+1)*((d+3)^2-(d+2)) := by
    obtain ⟨r,s,t,hrs,hrt,hst,hr,hs,ht⟩ := hdense l
    have h := dense_row_bound (A l) r s t hrs hrt hst hr hs ht
    rw [← hI,hsize] at h
    simpa [S,Matrix.mulVec,dotProduct] using h
  have lower := pair_intersection A B hAB i j hne d hI hsize visible
  have pair : S i ∩ S j = univ.filter (fun x : I → U F =>
      A.mulVec (fun t => (x t).val) i = 0 ∧ A.mulVec (fun t => (x t).val) j = 0) := by
    ext x; simp [S]
  rw [← pair,← hI,hsize] at lower
  have bound := union_plus_pair_overlap univ S (mem_univ i) (mem_univ j) hne
  have sumBound := sum_le_sum (s := univ) (fun l _ => rowBound l)
  simp only [sum_const,card_univ,hsize,nsmul_eq_mul] at sumBound
  by_contra hn
  have cover : univ.biUnion S = univ := by
    apply Finset.eq_univ_of_forall
    intro x
    by_contra hx
    have hrow (l : I) : A.mulVec (fun t => (x t).val) l ≠ 0 := by
      intro hz
      exact hx (mem_biUnion.mpr ⟨l,mem_univ l,mem_filter.mpr ⟨mem_univ _,hz⟩⟩)
    exact hn ⟨fun t => (x t).val,_,fun t => (x t).property,hrow,rfl⟩
  rw [cover,card_univ,Fintype.card_fun] at bound
  have hq : Fintype.card (U F) = d+3 := by
    have h := Fintype.card_subtype_compl (fun x : F => x = 0)
    simpa [U,← hI,hsize] using h
  rw [hq,hsize] at bound
  have strict := overlap_beats_excess d hd
  have hlow : (d+3)*(d+4)^d ≤ (S i ∩ S j).card := by simpa using lower
  exact (not_lt_of_ge ((Nat.add_le_add_left hlow _).trans (bound.trans sumBound))) strict

end JaegerCritical


namespace JaegerBoundary
open Finset Matrix

variable {F : Type*} [Field F] [Fintype F]

/-- Fewer than q - 1 nonzero rows cannot cover the torus by their kernels. -/
theorem avoid_few_rows {r : ℕ} {K : Type*} [Fintype K] (A : Matrix K (Fin (r+1)) F)
    (hrow : ∀ i, ∃ j, A i j ≠ 0) (hsize : Fintype.card K < Fintype.card F - 1) :
    ∃ v : Fin (r+1) → F, (∀ i, v i ≠ 0) ∧ ∀ i, A.mulVec v i ≠ 0 := by
    classical
    let U := {z : F // z ≠ 0}
    let X := Fin (r + 1) → U
    let c := Fintype.card U
    have hc : c = Fintype.card F - 1 := by
      dsimp [c, U]
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hrc : Fintype.card K < c := hc.symm ▸ hsize
    let bad (i : K) : Finset X :=
      univ.filter fun x => A.mulVec (fun k => (x k).val) i = 0
    have card_bad (i : K) : (bad i).card ≤ c ^ r := by
      obtain ⟨j, hj⟩ := hrow i
      let J := {k : Fin (r + 1) // k ≠ j}
      let project (x : X) : J → U := fun k => x k.val
      have hinj : Set.InjOn project ↑(bad i) := by
        intro x hx y hy heq
        have hx0 := (mem_filter.mp (show x ∈ bad i from hx)).2
        have hy0 := (mem_filter.mp (show y ∈ bad i from hy)).2
        funext k
        by_cases hk : k = j
        · subst k
          change (∑ k, A i k * (x k).val) = 0 at hx0
          change (∑ k, A i k * (y k).val) = 0 at hy0
          rw [← sum_erase_add _ _ (mem_univ j)] at hx0 hy0
          have hsum :
              (∑ k ∈ (univ.erase j), A i k * (x k).val) =
                ∑ k ∈ (univ.erase j), A i k * (y k).val := by
            apply sum_congr rfl
            intro k hkj
            have hxy : x k = y k := congrFun heq ⟨k, (mem_erase.mp hkj).1⟩
            rw [hxy]
          rw [hsum] at hx0
          exact Subtype.ext (mul_left_cancel₀ hj (add_left_cancel (hx0.trans hy0.symm)))
        · exact congrFun heq ⟨k, hk⟩
      have hJ : Fintype.card J = r := by
        dsimp [J]
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
        omega
      calc
        (bad i).card ≤ (univ : Finset (J → U)).card :=
          card_le_card_of_injOn project (fun _ _ => mem_univ _) hinj
        _ = c ^ r := by rw [card_univ, Fintype.card_fun, hJ]
    let covered : Finset X := univ.biUnion bad
    have hcovered : covered.card ≤ Fintype.card K * c ^ r := by
      calc
        covered.card ≤ ∑ i, (bad i).card := card_biUnion_le
        _ ≤ ∑ _ : K, c ^ r := sum_le_sum fun i _ => card_bad i
        _ = _ := by simp
    have htotal : Fintype.card X = c ^ (r + 1) := by
      dsimp [X]
      rw [Fintype.card_fun, Fintype.card_fin]
    have hlt : covered.card < (univ : Finset X).card := by
      rw [card_univ, htotal, pow_succ, mul_comm (c ^ r)]
      exact hcovered.trans_lt (Nat.mul_lt_mul_of_pos_right hrc (pow_pos (by omega) _))
    have hmiss : ∃ x : X, x ∉ covered := by
      by_contra! hall
      have he : covered = univ := by ext x; simp [hall]
      rw [he] at hlt
      exact (lt_irrefl _) hlt
    obtain ⟨x, hx⟩ := hmiss
    let v : Fin (r + 1) → F := fun i => (x i).val
    refine ⟨v, fun i => (x i).property, ?_⟩
    intro i hi
    exact hx (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, hi⟩⟩)


end JaegerBoundary
namespace JaegerBoundary
open Finset Matrix

variable {F I K : Type*} [Field F] [Fintype F] [Fintype I] [DecidableEq I] [Fintype K]

private theorem avoid_finset (s : Finset F) (hs : s.card < Fintype.card F) :
    ∃ a : F, a ∉ s := by
  by_contra! h
  have he : s = univ := Finset.eq_univ_iff_forall.mpr h
  simpa [he] using hs

/-- Change only coordinate j. Each of the selected rows forbids at most one scalar. -/
theorem change_one_coordinate (A : Matrix K I F) (j : I) (u : I → F)
    (hu : ∀ i ≠ j, u i ≠ 0) (s : Finset K) (hc : s.card + 1 < Fintype.card F)
    (ha : ∀ i ∈ s, A i j ≠ 0)
    (hout : ∀ i ∉ s, ∀ a : F, u j + a ≠ 0 → A.mulVec u i + A i j * a ≠ 0) :
    ∃ v : I → F, (∀ i, v i ≠ 0) ∧ ∀ i, A.mulVec v i ≠ 0 := by
  classical
  let bad := insert (-u j) (s.image (fun i => -(A.mulVec u i) / A i j))
  have hb : bad.card < Fintype.card F := by
    have h := Finset.card_image_le (s := s) (f := fun i => -(A.mulVec u i) / A i j)
    exact (Finset.card_insert_le _ _).trans_lt (by omega)
  obtain ⟨a, h⟩ := avoid_finset bad hb
  have huj : u j + a ≠ 0 := fun hz => h (Finset.mem_insert.mpr
    (Or.inl (eq_neg_of_add_eq_zero_right hz)))
  refine ⟨u + Pi.single j a, fun i => ?_, fun i hz => ?_⟩
  · by_cases hi : i = j
    · simpa [hi] using huj
    · simpa [Pi.single_eq_of_ne hi] using hu i hi
  · have heq : A.mulVec u i + A i j * a = 0 := by
      simpa [Matrix.mulVec_add, Matrix.mulVec_single, mul_comm] using hz
    by_cases hi : i ∈ s
    · have hev : a = -(A.mulVec u i) / A i j :=
        (eq_div_iff (ha i hi)).mpr (by linear_combination heq)
      exact h (Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨i, hi, hev.symm⟩)))
    · exact hout i hi a huj heq

theorem sparse_column_boundary {r : ℕ} (A : Matrix (Fin (r+1)) (Fin (r+1)) F)
    (hd : A.det ≠ 0) (hn : r+1 = Fintype.card F - 1)
    (i j : Fin (r+1)) (hz : A i j = 0) :
    ∃ v : Fin (r+1) → F, (∀ k, v k ≠ 0) ∧ ∀ k, A.mulVec v k ≠ 0 := by
  classical
  let s := univ.filter (fun k => A k j ≠ 0)
  let t := univ.filter (fun k => A k j = 0)
  obtain ⟨k, hk⟩ : ∃ k, A k j ≠ 0 := by
    by_contra! h
    exact hd (Matrix.det_eq_zero_of_column_eq_zero j h)
  have hs : s.card < r+1 := by
    have hne : s ≠ univ := fun h => (show i ∉ s by simp [s, hz]) (h ▸ mem_univ i)
    simpa using (s.card_lt_iff_ne_univ.mpr hne)
  have ht : t.card < r+1 := by
    have hne : t ≠ univ := fun h => (show k ∉ t by simp [t, hk]) (h ▸ mem_univ k)
    simpa using (t.card_lt_iff_ne_univ.mpr hne)
  let B : Matrix t (Fin (r+1)) F := fun k l => A k.val l
  have hrow : ∀ k : t, ∃ l, B k l ≠ 0 := by
    intro k
    by_contra! h
    exact hd (Matrix.det_eq_zero_of_row_eq_zero k.val h)
  obtain ⟨u,hu,hB⟩ := avoid_few_rows B hrow (by simpa [← hn] using ht)
  apply change_one_coordinate A j u (fun k _ => hu k) s (by omega)
    (fun k hk => (Finset.mem_filter.mp hk).2)
  intro k hk a _
  have hzero : A k j = 0 := by simpa [s] using hk
  have hBk := hB ⟨k, by simp [t, hzero]⟩
  change A.mulVec u k ≠ 0 at hBk
  simpa [hzero] using hBk

end JaegerBoundary

namespace JaegerBoundary
open Finset Matrix

variable {F : Type*} [Field F] [Fintype F]

theorem dense_boundary {n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (hn : n = Fintype.card F - 1) (hq : 4 ≤ Fintype.card F)
    (hall : ∀ i j, A i j ≠ 0) :
    ∃ v : Fin n → F, (∀ k, v k ≠ 0) ∧ ∀ k, A.mulVec v k ≠ 0 := by
  classical
  let j : Fin n := ⟨0, by omega⟩
  let i : Fin n := ⟨1, by omega⟩
  let k : Fin n := ⟨2, by omega⟩
  have hij : i ≠ j := by simp [i,j]
  have hkj : k ≠ j := by simp [k,j]
  have hki : k ≠ i := by simp [k,i]
  let w : Fin n → F := fun l => if l = i ∨ l = k ∨ l = j then 0 else 1
  let y := A.mulVec w j
  obtain ⟨a, ha⟩ := avoid_finset ({0,-y} : Finset F)
    (by have h := Finset.card_insert_le (0 : F) ({-y} : Finset F); simp only [card_singleton] at h; omega)
  have ha0 : a ≠ 0 := fun h => ha (by simp [h])
  have han : a ≠ -y := fun h => ha (by simp [h])
  have hb : -y - a ≠ 0 := sub_ne_zero.mpr han.symm
  let u := w + Pi.single i (a / A j i) + Pi.single k ((-y-a) / A j k)
  have hu : ∀ l ≠ j, u l ≠ 0 := by
    intro l hlj
    by_cases hli : l = i
    · subst l
      simpa [u,w,Pi.single_eq_of_ne hki.symm] using div_ne_zero ha0 (hall j i)
    by_cases hlk : l = k
    · subst l
      simpa [u,w,Pi.single_eq_of_ne hki] using div_ne_zero hb (hall j k)
    simp [u,w,hli,hlk,hlj,Pi.single_eq_of_ne]
  have huj : u j = 0 := by simp [u,w,Ne.symm hij,Ne.symm hkj,Pi.single_eq_of_ne]
  have hrow : A.mulVec u j = 0 := by
    simp only [u, Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_single]
    change y + A j i * (a / A j i) + A j k * ((-y-a) / A j k) = 0
    field_simp [hall j i, hall j k]
    <;> ring
  apply change_one_coordinate A j u hu (univ.erase j)
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ j), card_univ, Fintype.card_fin]; omega)
    (fun l _ => hall l j)
  intro l hl a ha
  have he : l = j := by simpa using hl
  subst l
  simpa [hrow, hall j j] using (show a ≠ 0 by simpa [huj] using ha)

/-- The first dimension excluded by the strict torus union bound, simultaneously over all
finite fields of order at least four. -/
theorem nowhere_zero_boundary {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (hd : IsUnit A.det)
    (hq : 4 ≤ Fintype.card F) (hn : n = Fintype.card F - 1) :
    ∃ x y : Fin n → F, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y := by
  classical
  suffices h : ∃ v : Fin n → F, (∀ k, v k ≠ 0) ∧ ∀ k, A.mulVec v k ≠ 0 by
    obtain ⟨v,hv,ha⟩ := h
    exact ⟨v, A.mulVec v, hv, ha, rfl⟩
  by_cases hall : ∀ i j, A i j ≠ 0
  · exact dense_boundary A hn hq hall
  · push_neg at hall
    obtain ⟨i,j,hij⟩ := hall
    cases n with
    | zero => exact Fin.elim0 i
    | succ r => exact sparse_column_boundary A hd.ne_zero hn i j hij

end JaegerBoundary


namespace JaegerCritical
open Finset Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private theorem choose_ratio (a b u v : F) (ha : a ≠ 0) (h : a*u+b*v=1)
    (hq : 4 ≤ Fintype.card F) :
    ∃ c : F, c ≠ 0 ∧ a*c+b ≠ 0 ∧ u ≠ c*v := by
  classical
  let bad : Finset F := {0,-b/a,u/v}
  have hlt : bad.card < (univ : Finset F).card :=
    lt_of_le_of_lt Finset.card_le_three (by rw [card_univ]; omega)
  obtain ⟨c,_,hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hex : c ≠ 0 ∧ c ≠ -b/a ∧ c ≠ u/v := by simpa [bad] using hc
  refine ⟨c,hex.1,?_,?_⟩
  · intro hx
    apply hex.2.1
    apply (eq_div_iff ha).mpr
    linear_combination hx
  · intro hx
    by_cases hv : v=0
    · simp [hv] at hx
      simp [hx,hv] at h
    · exact hex.2.2 ((eq_div_iff hv).mpr hx.symm)

private def embedRatio {n : ℕ} (i : Fin (n+1)) (j : Fin n) (c : F) :
    (Fin n → F) →ₗ[F] (Fin (n+1) → F) where
  toFun x := i.insertNth (c*x j) x
  map_add' x y := by
    funext k
    induction k using i.succAboveCases <;> simp [mul_add]
  map_smul' b x := by
    funext k
    induction k using i.succAboveCases <;> simp [mul_left_comm]

private def deleteIndex {n : ℕ} (r : Fin (n+1)) :
    (Fin (n+1) → F) →ₗ[F] (Fin n → F) where
  toFun x k := x (r.succAbove k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A row involving at most two input coordinates lifts a witness from one
dimension lower. The chosen input ratio also preserves invertibility. -/
theorem sparse_transfer {n : ℕ} (A B : Matrix (Fin (n+1)) (Fin (n+1)) F)
    (hAB : A*B=1) (hBA : B*A=1) (r i : Fin (n+1)) (j : Fin n) (a b : F)
    (ha : a≠0) (hrow : ∀ x, A.mulVec x r = a*x i+b*x (i.succAbove j))
    (hq : 4 ≤ Fintype.card F)
    (smaller : ∀ M : Matrix (Fin n) (Fin n) F, IsUnit M.det →
      ∃ x y : Fin n → F, (∀ l, x l ≠ 0) ∧ (∀ l, y l ≠ 0) ∧ M.mulVec x=y) :
    ∃ x y : Fin (n+1) → F, (∀ l, x l ≠ 0) ∧ (∀ l, y l ≠ 0) ∧ A.mulVec x=y := by
  classical
  let w := B.col r
  have hw : A.mulVec w = Pi.single r 1 := by
    dsimp [w]
    rw [← Matrix.mulVec_single_one,Matrix.mulVec_mulVec,hAB,Matrix.one_mulVec]
  have eqn := hrow w
  rw [hw,Pi.single_eq_same] at eqn
  obtain ⟨c,hc,nonzero,separate⟩ := choose_ratio a b (w i) (w (i.succAbove j)) ha eqn.symm hq
  let E := embedRatio i j c
  let L := (deleteIndex (F:=F) r).comp (A.mulVecLin.comp E)
  let M := L.toMatrix'
  have mval (x : Fin n → F) (t : Fin n) : M.mulVec x t = A.mulVec (E x) (r.succAbove t) := by
    exact congrFun (L.toMatrix'_mulVec x) t
  have hinj : Function.Injective M.mulVec := by
    change Function.Injective M.mulVecLin
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    let y := A.mulVec (E x)
    have ys : y = Pi.single r (y r) := by
      funext t
      refine r.succAboveCases ?_ (fun t => ?_) t
      · simp
      ·
        have ht : M.mulVec x t = 0 := congrFun hx t
        simpa [y,← mval,Pi.single_apply,Fin.succAbove_ne] using ht
    have col : E x = B.mulVec (Pi.single r (y r)) := by
      calc
        _ = B.mulVec y := by dsimp [y]; rw [Matrix.mulVec_mulVec,hBA,Matrix.one_mulVec]
        _ = _ := congrArg B.mulVec ys
    rw [Matrix.mulVec_single] at col
    have atI := congrFun col i
    have atJ := congrFun col (i.succAbove j)
    change i.insertNth (α := fun _ => F) (c*x j) x i = w i * y r at atI
    change i.insertNth (α := fun _ => F) (c*x j) x (i.succAbove j) = w (i.succAbove j) * y r at atJ
    simp only [Fin.insertNth_apply_same] at atI
    simp only [Fin.insertNth_apply_succAbove] at atJ
    have hy : (w i-c*w (i.succAbove j))*y r = 0 := by linear_combination -atI+c*atJ
    have hz := (mul_eq_zero.mp hy).resolve_left (sub_ne_zero.mpr separate)
    funext t
    have hv := congrFun col (i.succAbove t)
    change i.insertNth (α := fun _ => F) (c*x j) x (i.succAbove t) = w (i.succAbove t)*y r at hv
    simpa [hz] using hv
  have hdet := M.isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)
  obtain ⟨x,y,hx,hy,hxy⟩ := smaller M hdet
  refine ⟨E x,A.mulVec (E x),?_,?_,rfl⟩
  · intro t
    induction t using i.succAboveCases <;> simp [E,embedRatio,hc,hx]
  · intro t
    refine r.succAboveCases ?_ (fun t => ?_) t
    ·
      rw [hrow]
      change a*(i.insertNth (α := fun _ => F) (c*x j) x i) +
        b*(i.insertNth (α := fun _ => F) (c*x j) x (i.succAbove j)) ≠ 0
      simpa [← mul_assoc,← add_mul] using (mul_ne_zero nonzero (hx j))
    · rw [← mval,hxy]; exact hy t

end JaegerCritical

namespace JaegerCritical
open Finset Matrix
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private def Three {I : Type*} (v : I → F) : Prop :=
  ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ v a ≠ 0 ∧ v b ≠ 0 ∧ v c ≠ 0

private theorem visible_of_three {I : Type*} (v : I → F) (ht : Three v) (i j : I) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ v k ≠ 0 := by
  classical
  by_contra! h
  have restrict (k : I) (hk : v k ≠ 0) : k=i ∨ k=j := by
    by_contra! hh
    exact hk (h _ hh.1 hh.2)
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := ht
  rcases restrict a ha with h₁|h₁ <;> rcases restrict b hb with h₂|h₂ <;>
    rcases restrict c hc with h₃|h₃ <;> simp_all

private theorem row_with_two {n : ℕ} (hn : 0<n) (v : Fin (n+1) → F) (hv : ∃ i, v i ≠ 0)
    (hs : ¬Three v) :
    ∃ i : Fin (n+1), ∃ j : Fin n, v i ≠ 0 ∧
      ∀ x : Fin (n+1) → F, (∑ l, v l*x l) = v i*x i + v (i.succAbove j)*x (i.succAbove j) := by
  classical
  obtain ⟨i,hi⟩ := hv
  have pair : ∃ j : Fin n, ∀ l, l ≠ j → v (i.succAbove l)=0 := by
    by_cases second : ∃ j : Fin n, v (i.succAbove j) ≠ 0
    · obtain ⟨j,hj⟩ := second
      refine ⟨j,fun l hl => ?_⟩
      by_contra hz
      exact hs ⟨i,i.succAbove j,i.succAbove l,(Fin.succAbove_ne _ _).symm,
        (Fin.succAbove_ne _ _).symm,fun h => hl (i.succAbove_right_injective h).symm,hi,hj,hz⟩
    · push_neg at second
      exact ⟨⟨0,hn⟩,fun l _ => second l⟩
  obtain ⟨j,hj⟩ := pair
  refine ⟨i,j,hi,fun x => ?_⟩
  rw [Fin.sum_univ_succAbove _ i]
  congr 1
  exact Finset.sum_eq_single j (fun l _ hl => by rw [hj l hl,zero_mul])
    (fun hj => False.elim (hj (mem_univ _)))

/-- Every invertible q-by-q matrix over a field of order q ≥ 5 has a
nowhere-zero point with nowhere-zero image. -/
theorem nowhere_zero_critical {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (hd : IsUnit A.det)
    (hq : 5 ≤ Fintype.card F) (hn : n=Fintype.card F) :
    ∃ x y : Fin n → F, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x=y := by
  classical
  cases n with
  | zero => omega
  | succ n =>
    let B := A⁻¹
    have hAB : A*B=1 := A.mul_nonsing_inv hd
    have hBA : B*A=1 := A.nonsing_inv_mul hd
    have small (M : Matrix (Fin n) (Fin n) F) (hM : IsUnit M.det) :=
      JaegerBoundary.nowhere_zero_boundary M hM (by omega : 4 ≤ Fintype.card F) (by omega)
    have sparse (P Q : Matrix (Fin (n+1)) (Fin (n+1)) F) (hpq : P*Q=1) (hqp : Q*P=1)
        (r : Fin (n+1)) (h : ¬ Three (P r)) :
        ∃ x y : Fin (n+1) → F, (∀ l, x l ≠ 0) ∧ (∀ l, y l ≠ 0) ∧ P.mulVec x=y := by
      have hv : ∃ i, P r i ≠ 0 := by
        by_contra! hz
        have bad := congrArg (fun T : Matrix (Fin (n+1)) (Fin (n+1)) F => T r r) hpq
        simpa [Matrix.mul_apply,hz] using bad
      obtain ⟨i,j,hi,hrow⟩ := row_with_two (by omega : 0<n) (P r) hv h
      exact sparse_transfer P Q hpq hqp r i j _ _ hi hrow (by omega) small
    by_cases hA : ∀ l, Three (A l)
    · by_cases hB : ∀ l, Three (B l)
      · let i : Fin (n+1) := ⟨0,by omega⟩
        let j : Fin (n+1) := ⟨1,by omega⟩
        have hne : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i,j] at this
        exact critical_dense A B hAB i j hne (n-3) (by omega) (by simpa using hn)
          (by simp; omega) hA (fun l => visible_of_three _ (hB l) i j)
      · push_neg at hB
        obtain ⟨r,hr⟩ := hB
        obtain ⟨x,y,hx,hy,hxy⟩ := sparse B A hBA hAB r hr
        refine ⟨y,x,hy,hx,?_⟩
        rw [← hxy,Matrix.mulVec_mulVec,hAB,Matrix.one_mulVec]
    · push_neg at hA
      obtain ⟨r,hr⟩ := hA
      exact sparse A B hAB hBA r hr

end JaegerCritical


theorem OMA.solution : OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro p hp hlarge hex hne n hn A hA
  rcases hn with hd | hd
  · exact JaegerBoundary.nowhere_zero_boundary (F := ZMod p) (n := n) A hA
      (by rw [ZMod.card]; exact hlarge) (by rw [ZMod.card]; exact hd)
  · have hfour : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp.out)
    exact JaegerCritical.nowhere_zero_critical (F := ZMod p) (n := n) A hA
      (by rw [ZMod.card]; omega) (by rw [ZMod.card]; exact hd)
