import OMAStatements.S_mo_207887
import Mathlib

/-!
# Sentences true in all finite groups

For part (b) we prove that the identity is a witness in every group.
If w(1,y,z) moves a point, its finite evaluation path can first be
simulated by two permutations of a finite set. In a sufficiently large
symmetric group consider any proposed first-variable witness x. Choose
many disjoint bounded orbit segments of x with the same internal
coincidences. Permuting their labels simulates the two test permutations,
while each occurrence of x only changes the offset along the segment.
The nontrivial erased word therefore still moves a point.

This gives a direct elementary proof of the implication also supplied by
the nonsingular case of Schneider and Thom, *Word maps with constants on
symmetric groups*, https://arxiv.org/abs/2206.11956.

For part (a) it suffices to solve one-variable equations with coefficients
the two generators of a fixed free group, given one common root in its free profinite completion. The compactness
argument also applies to arbitrary simultaneous systems of word equations. Inverting the word reduces negative exponent sum to positive.
A solution of length at most R is detected exactly in one specified finite
2-group of matrices, and the two remaining cases ask for one successful radius.
Each remaining case comes with a common word witness in all groups of nilpotency class at most two. The cases are separated by the signed exponent of the unknown.
-/

namespace GroupLinear
open FirstOrder FirstOrder.Language FirstOrder.Field FirstOrder.Ring
open scoped FirstOrder
open BoundedFormula

private theorem across (φ : Language.ring.Sentence)
    (base : ∀ (p : ℕ) [Fact p.Prime], letI := compatibleRingOfRing (AlgebraicClosure (ZMod p))
      AlgebraicClosure (ZMod p) ⊨ φ)
    (K : Type) [Field K] [IsAlgClosed K] [CompatibleRing K] : K ⊨ φ := by
  have pos {p : ℕ} (hp : p.Prime) : Theory.ACF p ⊨ᵇ φ := by
    letI : Fact p.Prime := ⟨hp⟩
    letI := compatibleRingOfRing (AlgebraicClosure (ZMod p))
    exact ((ACF_isComplete (Or.inl hp)).realize_sentence_iff _ (AlgebraicClosure (ZMod p))).1 (base p)
  let q := ringChar K
  have c := CharP.char_is_prime_or_zero K q
  apply ((ACF_isComplete c).realize_sentence_iff _ K).2
  rcases c with h|h
  · exact pos h
  · rw [h,ACF_zero_realize_iff_infinite_ACF_prime_realize]
    convert! Set.infinite_univ (α := Nat.Primes)
    exact Set.eq_univ_iff_forall.mpr (fun p => pos p.2)

private noncomputable def equations {P Z I J : Type} [Finite P] [Finite Z] [Finite I] [Finite J]
    (pre : I → FreeCommRing P) (post : J → FreeCommRing (P ⊕ Z)) : Language.ring.Sentence :=
  let h : Language.ring.Formula P := iInf (fun i => (termOfFreeCommRing (pre i)).equal 0)
  let k : Language.ring.Formula (P ⊕ Z) := iInf (fun j => (termOfFreeCommRing (post j)).equal 0)
  Formula.iAlls P (Formula.relabel Sum.inr (h.imp (Formula.iExs Z k)))

private theorem realize_eqs {P Z I J K : Type} [Finite P] [Finite Z] [Finite I] [Finite J]
    [Field K] [CompatibleRing K] (pre : I → FreeCommRing P) (post : J → FreeCommRing (P ⊕ Z)) :
    (K ⊨ equations pre post) ↔ ∀ v : P → K, (∀ i,FreeCommRing.lift v (pre i)=0) →
      ∃ w : Z → K, ∀ j, FreeCommRing.lift (Sum.elim v w) (post j)=0 := by
  simp [equations,Sentence.Realize,Formula.Realize,Formula.relabel,Term.equal,Function.comp_def,
    realize_termOfFreeCommRing]

open Matrix
open scoped MatrixGroups
private theorem small_matrices {F K : Type} [Field F] [Finite F] [Field K]
    [Algebra F K] [alg : Algebra.IsAlgebraic F K] (n : ℕ)
    (x y : GL (Fin n) K) :
    ∃ (H : Type) (_ : Group H) (_ : Finite H) (f : H →* GL (Fin n) K),
      x ∈ Set.range f ∧ y ∈ Set.range f := by
  classical
  let entry (b : Bool × Bool × Fin n × Fin n) : K :=
    if b.1 then (if b.2.1 then x else x⁻¹) b.2.2.1 b.2.2.2
    else (if b.2.1 then y else y⁻¹) b.2.2.1 b.2.2.2
  let s := Finset.univ.image entry
  let A := Algebra.adjoin F (s : Set K)
  have mem (b) : entry b ∈ A := Algebra.subset_adjoin (Finset.mem_image_of_mem entry (Finset.mem_univ b))
  have := isNoetherian_adjoin_finset s (fun x _ => isAlgebraic_iff_isIntegral.1 (alg.isAlgebraic x))
  haveI : Finite A := Module.finite_of_finite F
  let f := Matrix.GeneralLinearGroup.map (n:=Fin n) A.val.toRingHom
  refine ⟨GL (Fin n) A,inferInstance,inferInstance,f,?_,?_⟩
  · let X : Matrix (Fin n) (Fin n) A := Matrix.of (fun i j => ⟨x i j,mem (true,true,i,j)⟩)
    let Xi : Matrix (Fin n) (Fin n) A := Matrix.of (fun i j => ⟨(x⁻¹) i j,mem (true,false,i,j)⟩)
    have inj : Function.Injective (A.val.toRingHom.mapMatrix (m:=Fin n)) := Matrix.map_injective Subtype.val_injective
    have hx : A.val.toRingHom.mapMatrix X=x.val := rfl
    have hi : A.val.toRingHom.mapMatrix Xi=x.inv := rfl
    refine ⟨⟨X,Xi,inj (by rw [map_mul,map_one,hx,hi,x.val_inv]),inj (by rw [map_mul,map_one,hi,hx,x.inv_val])⟩,Units.ext hx⟩
  · let Y : Matrix (Fin n) (Fin n) A := Matrix.of (fun i j => ⟨y i j,mem (false,true,i,j)⟩)
    let Yi : Matrix (Fin n) (Fin n) A := Matrix.of (fun i j => ⟨(y⁻¹) i j,mem (false,false,i,j)⟩)
    have inj : Function.Injective (A.val.toRingHom.mapMatrix (m:=Fin n)) := Matrix.map_injective Subtype.val_injective
    have hy : A.val.toRingHom.mapMatrix Y=y.val := rfl
    have hi : A.val.toRingHom.mapMatrix Yi=y.inv := rfl
    refine ⟨⟨Y,Yi,inj (by rw [map_mul,map_one,hy,hi,y.val_inv]),inj (by rw [map_mul,map_one,hi,hy,y.inv_val])⟩,Units.ext hy⟩

private abbrev IJ (n : ℕ) := Fin n × Fin n
private abbrev V (n : ℕ) := Bool × IJ n
private abbrev Par (n : ℕ) := Bool × V n
private abbrev M (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
private def mat {n R} (v : V n → R) (b : Bool) : M n R := Matrix.of (fun i j => v (b,i,j))
private def unitCond {n R} [CommRing R] (v : V n → R) (q : V n) : R :=
  (mat v q.1 * mat v (!q.1) - 1) q.2.1 q.2.2
private def preCond {n R} [CommRing R] (v : Par n → R) (q : Par n) : R :=
  unitCond (fun r => v (q.1,r)) q.2
private def letters {n R} (v : Par n ⊕ V n → R) (i : Fin 3) (b : Bool) : M n R :=
  ![mat (fun r => v (.inl (true,r))) b,mat (fun r => v (.inl (false,r))) b,
    mat (fun r => v (.inr r)) b] i
private def word {n R} [CommRing R] (v : Par n ⊕ V n → R) (l : List (Fin 3 × Bool)) :
    M n R := (l.map (fun x => letters v x.1 x.2)).prod
private def postCond {n R} [CommRing R] (l : List (Fin 3 × Bool)) (v : Par n ⊕ V n → R) :
    V n ⊕ IJ n → R := Sum.elim (unitCond (fun r => v (.inr r)))
      (fun ij => (word v l - 1) ij.1 ij.2)

private theorem natural_unit {n R S} [CommRing R] [CommRing S] (f : R →+* S)
    (v : V n → R) (q : V n) : f (unitCond v q)= unitCond (f ∘ v) q := by
  change (f.mapMatrix (mat v q.1 * mat v (!q.1) - 1)) q.2.1 q.2.2=_
  rw [map_sub,map_mul,map_one]
  rfl
private theorem natural_word {n R S} [CommRing R] [CommRing S] (f : R →+* S)
    (v : Par n ⊕ V n → R) (l : List (Fin 3 × Bool)) :
    f.mapMatrix (word v l)= word (f ∘ v) l := by
  unfold word
  rw [map_list_prod,List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨i,b⟩ _
  fin_cases i <;> rfl
private theorem natural_post {n R S} [CommRing R] [CommRing S] (f : R →+* S)
    (v : Par n ⊕ V n → R) (l : List (Fin 3 × Bool)) (q) :
    f (postCond l v q)=postCond l (f ∘ v) q := by
  cases q with
  | inl r => exact natural_unit f _ r
  | inr ij =>
    change (f.mapMatrix (word v l-1)) ij.1 ij.2=_
    rw [map_sub,map_one,natural_word]
    rfl

private theorem matrix_sentence (n : ℕ) (l : List (Fin 3 × Bool)) {K : Type}
    [Field K] [CompatibleRing K] :
    (K ⊨ equations (preCond (n:=n) FreeCommRing.of) (postCond l FreeCommRing.of)) ↔
    ∀ x : Par n → K, (∀ q,preCond x q=0) →
      ∃ z : V n → K, ∀ q,postCond l (Sum.elim x z) q=0 := by
  rw [realize_eqs]
  have pr (v : Par n → K) (q : Par n) : FreeCommRing.lift v (preCond FreeCommRing.of q)=preCond v q := by
    rw [preCond,natural_unit]
    simp [preCond,Function.comp_def]
  have po (v : Par n ⊕ V n → K) (q) : FreeCommRing.lift v (postCond l FreeCommRing.of q)=postCond l v q := by
    rw [natural_post]
    simp [Function.comp_def]
  simp only [pr,po]

private def raw {K n} [Field K] (x : GL (Fin n) K) : V n → K :=
  fun q => (if q.1 then x.val else x.inv) q.2.1 q.2.2
private theorem raw_good {K n} [Field K] (x : GL (Fin n) K) (q) : unitCond (raw x) q=0 := by
  obtain ⟨b,i,j⟩ := q
  cases b
  · change (x.inv*x.val-1) i j=0
    rw [x.inv_val,sub_self];rfl
  · change (x.val*x.inv-1) i j=0
    rw [x.val_inv,sub_self];rfl
private def unpack {K n} [Field K] (v : V n → K) (good : ∀ q,unitCond v q=0) : GL (Fin n) K :=
  ⟨mat v true,mat v false,by ext i j;exact sub_eq_zero.mp (good (true,i,j)),
    by ext i j;exact sub_eq_zero.mp (good (false,i,j))⟩
private theorem raw_unpack {K n} [Field K] (v : V n → K) (good : ∀ q,unitCond v q=0) :
    raw (unpack v good)=v := by
  funext ⟨b,i,j⟩
  cases b <;> rfl
private def inputs {K n} [Field K] (x y : GL (Fin n) K) : Par n → K :=
  fun q => if q.1 then raw x q.2 else raw y q.2
private theorem word_value {K n} [Field K] (x y z : GL (Fin n) K) (w : FreeGroup (Fin 3)) :
    word (Sum.elim (inputs x y) (raw z)) w.toWord=(FreeGroup.lift ![x,y,z] w).val := by
  conv_rhs => rw [← FreeGroup.mk_toWord (x:=w),FreeGroup.lift_mk]
  change _=(Units.coeHom _) ((w.toWord.map _).prod)
  rw [map_list_prod,List.map_map]
  unfold word
  congr 1
  apply List.map_congr_left
  rintro ⟨i,b⟩ _
  fin_cases i <;> cases b <;> rfl

private theorem sentence_iff {K : Type} [Field K] [CompatibleRing K] (n : ℕ) (w : FreeGroup (Fin 3)) :
    (K ⊨ equations (preCond (n:=n) FreeCommRing.of) (postCond w.toWord FreeCommRing.of)) ↔
      ∀ x y : GL (Fin n) K, ∃ z : GL (Fin n) K, FreeGroup.lift ![x,y,z] w=1 := by
  rw [matrix_sentence]
  constructor
  · intro h x y
    have admissible (q : Par n) : preCond (inputs x y) q=0 := by
      rcases q with ⟨b,r⟩
      cases b
      · exact raw_good y r
      · exact raw_good x r
    obtain ⟨v,hv⟩ := h (inputs x y) admissible
    have good (r) : unitCond v r=0 := hv (.inl r)
    let z := unpack v good
    refine ⟨z,Units.ext ?_⟩
    rw [←word_value]
    ext i j
    have e := hv (.inr (i,j))
    change (word (Sum.elim (inputs x y) v) w.toWord) i j - (1:M n K) i j=0 at e
    rw [show raw z=v from raw_unpack v good]
    exact sub_eq_zero.mp e
  · intro h v hv
    let x := unpack (fun r => v (true,r)) (fun r => hv (true,r))
    let y := unpack (fun r => v (false,r)) (fun r => hv (false,r))
    have ev : inputs x y=v := by
      funext ⟨b,r⟩
      cases b
      · exact congrFun (raw_unpack (fun r => v (false,r)) (fun r => hv (false,r))) r
      · exact congrFun (raw_unpack (fun r => v (true,r)) (fun r => hv (true,r))) r
    obtain ⟨z,hz⟩ := h x y
    refine ⟨raw z,?_⟩
    rintro (r|⟨i,j⟩)
    · exact raw_good z r
    · change (word (Sum.elim v (raw z)) w.toWord-1) i j=0
      rw [←ev,word_value,hz,Units.val_one,sub_self];rfl

/-- A word equation soluble at every pair in each finite group is soluble at
every pair of matrices in every general linear group over an algebraically closed field. -/
theorem linear_witness (w : FreeGroup (Fin 3))
    (allG : ∀ (G : Type) [Group G] [Finite G], ∀ x y : G, ∃ z : G, FreeGroup.lift ![x,y,z] w=1)
    (n : ℕ) (K : Type) [Field K] [IsAlgClosed K] (x y : GL (Fin n) K) :
    ∃ z : GL (Fin n) K, FreeGroup.lift ![x,y,z] w=1 := by
  letI := compatibleRingOfRing K
  apply (sentence_iff n w).1 _ x y
  apply across
  intro p hp
  letI := compatibleRingOfRing (AlgebraicClosure (ZMod p))
  apply (sentence_iff n w).2
  intro a b
  obtain ⟨H,group,fin,f,⟨u,rfl⟩,⟨v,rfl⟩⟩ := small_matrices (F:=ZMod p) n a b
  obtain ⟨q,hq⟩ := allG H u v
  refine ⟨f q,?_⟩
  have eq : f.comp (FreeGroup.lift ![u,v,q])=FreeGroup.lift ![f u,f v,f q] := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i <;> simp
  change (FreeGroup.lift ![f u,f v,f q]) w=1
  rw [←eq,MonoidHom.comp_apply,hq,map_one]

end GroupLinear

namespace WordProfinite
open Set
open scoped Topology
private theorem lift_natural {A X Y : Type} [Group X] [Group Y] (f : X →* Y) (v : A → X)
    (w : FreeGroup A) : f (FreeGroup.lift v w)=FreeGroup.lift (f ∘ v) w := by
  have h : f.comp (FreeGroup.lift v)=FreeGroup.lift (f ∘ v) := by
    apply FreeGroup.ext_hom
    intro i
    simp
  exact DFunLike.congr_fun h w

private theorem continuous_word {A T G : Type} [TopologicalSpace T] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (v : T → A → G) (h : ∀ i,Continuous (fun t => v t i)) (w : FreeGroup A) :
    Continuous (fun t => FreeGroup.lift (v t) w) := by
  induction w using FreeGroup.induction_on with
  | C1 => simpa using (continuous_const : Continuous (fun _ : T => (1:G)))
  | of a => simpa using h a
  | inv_of a => simp only [map_inv,FreeGroup.lift_apply_of]; exact (h a).inv
  | mul x y hx hy => simp only [map_mul]; exact hx.mul hy

/-- A system of group-word equations with fixed coefficients has a common
root in a profinite group precisely when each finite subsystem has one in
every quotient by an open normal subgroup. The set of unknowns may be infinite. -/
theorem compact_system {A V W : Type} (G : ProfiniteGrp.{0}) (a : A → G)
    (word : W → FreeGroup (A ⊕ V)) :
    (∃ z : V → G, ∀ i,FreeGroup.lift (Sum.elim a z) (word i)=1) ↔
    ∀ s : Finset W, ∀ N : OpenNormalSubgroup G, ∃ z : V → G ⧸ N.toSubgroup,
      ∀ i ∈ s, FreeGroup.lift (Sum.elim ((QuotientGroup.mk' N.toSubgroup) ∘ a) z) (word i)=1 := by
  classical
  constructor
  · rintro ⟨z,hz⟩ s N
    let f := QuotientGroup.mk' N.toSubgroup
    refine ⟨f ∘ z,fun i _ => ?_⟩
    have e := lift_natural f (Sum.elim a z) (word i)
    rw [hz,map_one] at e
    exact (show (f ∘ Sum.elim a z)=Sum.elim (f ∘ a) (f ∘ z) by funext j;cases j <;> rfl) ▸ e.symm
  · intro localRoot
    let label := Finset W × OpenNormalSubgroup G
    let S (q : label) : Set (V → G) := {z | ∀ i ∈ q.1,FreeGroup.lift (Sum.elim a z) (word i) ∈ q.2}
    have closed (q) : IsClosed (S q) := by
      have cont (i : W) : Continuous (fun z : V → G => FreeGroup.lift (Sum.elim a z) (word i)) :=
        continuous_word (fun z : V → G => Sum.elim a z) (by rintro (b|v); exact continuous_const; exact continuous_apply v) _
      have e : S q=⋂ i ∈ q.1,(fun z : V → G => FreeGroup.lift (Sum.elim a z) (word i)) ⁻¹' (q.2 : Set G) := by ext;simp [S]
      rw [e]
      exact isClosed_iInter (fun i => isClosed_iInter (fun _ => q.2.toOpenSubgroup.isClosed.preimage (cont i)))
    have directed : Directed (· ⊇ ·) S := by
      rintro ⟨s,n⟩ ⟨t,m⟩
      refine ⟨(s∪t,n⊓m),?_,?_⟩
      · intro z hz i hi
        exact (hz i (Finset.mem_union_left t hi)).1
      · intro z hz i hi
        exact (hz i (Finset.mem_union_right s hi)).2
    have existsRoot (q) : (S q).Nonempty := by
      obtain ⟨v,hv⟩ := localRoot q.1 q.2
      let f := QuotientGroup.mk' q.2.toSubgroup
      choose z eq using fun i => QuotientGroup.mk'_surjective q.2.toSubgroup (v i)
      have e : f ∘ Sum.elim a z=Sum.elim (f ∘ a) v := by
        funext j
        cases j with
        | inl b => rfl
        | inr i => exact eq i
      refine ⟨z,fun i hi => (QuotientGroup.eq_one_iff _).mp ?_⟩
      change f (FreeGroup.lift (Sum.elim a z) (word i))=1
      rw [lift_natural,e]
      exact hv i hi
    haveI : Nonempty label := ⟨(∅,{ toOpenSubgroup := ⊤, isNormal' := Subgroup.normal_top })⟩
    obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S directed existsRoot
      (fun i => (closed i).isCompact) closed
    refine ⟨z,fun i => ?_⟩
    by_contra h
    obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (isOpen_compl_singleton (X:=G) (x:=FreeGroup.lift (Sum.elim a z) (word i)))
      (show (1:G) ∈ ({FreeGroup.lift (Sum.elim a z) (word i)} : Set G)ᶜ from fun e => h e.symm)
    exact hN ((mem_iInter.mp hz ({i},N)) i (Finset.mem_singleton_self _)) rfl

open ProfiniteGrp.ProfiniteCompletion CategoryTheory
private abbrev F (A : Type) := GrpCat.of (FreeGroup A)
private noncomputable def generators (A : Type) (i : A) : completion (F A) :=
  etaFn (F A) (FreeGroup.of i)

/-- Substituting into a single profinite solution works simultaneously for every equation. -/
theorem continuous_substitution {A V W : Type} (words : W → FreeGroup (A ⊕ V))
    (z : V → completion (F A)) (hz : ∀ i,FreeGroup.lift (Sum.elim (generators A) z) (words i)=1)
    (P : ProfiniteGrp.{0}) (a : A → P) :
    ∃ f : completion (F A) ⟶ P, (∀ j,f (generators A j)=a j) ∧
      ∀ i,FreeGroup.lift (Sum.elim a (f ∘ z)) (words i)=1 := by
  let g : F A ⟶ GrpCat.of P := GrpCat.ofHom (FreeGroup.lift a)
  let f := lift g
  have ev (i) : f (generators A i)=a i := by
    have eq := ConcreteCategory.congr_hom (lift_eta g) (FreeGroup.of i)
    exact eq.trans (FreeGroup.lift_apply_of (f:=a))
  refine ⟨f,ev,fun i => ?_⟩
  have e := lift_natural f.hom.toMonoidHom (Sum.elim (generators A) z) (words i)
  have sub : f.hom.toMonoidHom ∘ Sum.elim (generators A) z=Sum.elim a (f ∘ z) := by
    funext j
    cases j with
    | inl k => exact ev k
    | inr k => rfl
  rw [hz,map_one,sub] at e
  exact e.symm

/-- The same tuple of profinite words supplies witnesses to a whole system of equations,
in every profinite group, by continuous substitution for its coefficients. -/
theorem free_profinite_witness {A V W : Type} (words : W → FreeGroup (A ⊕ V)) :
    (∀ (G : Type) [Group G] [Finite G] (a : A → G) (s : Finset W),
      ∃ z : V → G, ∀ i ∈ s,FreeGroup.lift (Sum.elim a z) (words i)=1) ↔
    ∃ z : V → completion (F A), ∀ i,FreeGroup.lift (Sum.elim (generators A) z) (words i)=1 := by
  constructor
  · intro finiteRoot
    apply (compact_system _ _ _).2
    intro s N
    exact finiteRoot _ _ s
  · rintro ⟨z,hz⟩ G inst fin a s
    let P := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of G)
    obtain ⟨f,_,root⟩ := continuous_substitution words z hz P a
    exact ⟨f ∘ z,fun i _ => root i⟩

private def renameThree : Fin 3 → Fin 2 ⊕ Unit := ![.inl 0,.inl 1,.inr ()]
private noncomputable def wordThree (w : FreeGroup (Fin 3)) : FreeGroup (Fin 2 ⊕ Unit) :=
  FreeGroup.lift (FreeGroup.of ∘ renameThree) w
private theorem wordThree_eval {G : Type} [Group G] (a : Fin 2 → G) (z : Unit → G) (w) :
    FreeGroup.lift (Sum.elim a z) (wordThree w)=FreeGroup.lift ![a 0,a 1,z ()] w := by
  have eq : (FreeGroup.lift (Sum.elim a z)).comp (FreeGroup.lift (FreeGroup.of ∘ renameThree))=
      FreeGroup.lift ![a 0,a 1,z ()] := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i <;> simp [renameThree]
  exact DFunLike.congr_fun eq w

/-- A single point of the free profinite group on two generators encodes
solubility at every coefficient pair in every finite group. -/
theorem free_pair (w : FreeGroup (Fin 3)) :
    (∀ (G : Type) [Group G] [Finite G], ∀ x y : G, ∃ z : G, FreeGroup.lift ![x,y,z] w=1) ↔
      ∃ z : completion (F (Fin 2)), FreeGroup.lift ![generators (Fin 2) 0,generators (Fin 2) 1,z] w=1 := by
  classical
  have eq := free_profinite_witness (fun _ : Unit => wordThree w)
  constructor
  · intro good
    obtain ⟨z,hz⟩ := eq.1 (fun G inst fin a s => by
      obtain ⟨t,ht⟩ := good G (a 0) (a 1)
      exact ⟨fun _ => t,fun _ _ => (wordThree_eval ..).trans ht⟩)
    exact ⟨z (), (wordThree_eval ..).symm.trans (hz ())⟩
  · rintro ⟨z,hz⟩ G inst fin x y
    obtain ⟨t,ht⟩ := eq.2 ⟨fun _ => z,fun _ => (wordThree_eval ..).trans hz⟩ G ![x,y] {()}
    exact ⟨t (), (wordThree_eval ..).symm.trans (ht () (Finset.mem_singleton_self _))⟩

end WordProfinite

namespace WordGirth
open Matrix
open scoped MatrixGroups
private abbrev L := Fin 2 × Bool
private abbrev F := FreeGroup (Fin 2)
private def gen (i : Fin 2) : SL(2,ℤ) :=
  ![SpecialLinearGroup.transvection (zero_ne_one : (0:Fin 2)≠1) 4,
    SpecialLinearGroup.transvection (one_ne_zero : (1:Fin 2)≠0) 4] i
private def letter (l : L) : SL(2,ℤ) := cond l.2 (gen l.1) (gen l.1)⁻¹
private def step (l : L) (v : Fin 2 → ℤ) : Fin 2 → ℤ :=
  let c : ℤ := if l.2 then 4 else -4
  if l.1=0 then ![v 0+c*v 1,v 1] else ![v 0,v 1+c*v 0]
private theorem advance (l : L) (v : Fin 2 → ℤ) : letter l • v = step l v := by
  rcases l with ⟨i,b⟩
  ext j
  change ((letter (i,b)).val *ᵥ v) j=_
  fin_cases i <;> cases b <;> fin_cases j <;>
    simp [letter,gen,SpecialLinearGroup.transvection_inv,SpecialLinearGroup.smul_def,
      SpecialLinearGroup.transvection_coe,step,Matrix.smul_eq_mulVec,Matrix.add_mulVec,
      Matrix.single_mulVec_eq,Pi.single_apply] <;> ring

private def sector (l : L) (v : Fin 2 → ℤ) : Prop :=
  let a := v l.1
  let b := (if l.2 then 1 else -1 : ℤ)*v (if l.1=0 then 1 else 0)
  (0<b ∧ b<a) ∨ (a<b ∧ b<0)
private theorem first (l : L) : sector l (step l (fun _ => 1)) := by
  obtain ⟨i,b⟩ := l
  fin_cases i <;> cases b <;> norm_num [sector,step]
private theorem next (a b : L) (v : Fin 2 → ℤ) (red : a.1=b.1 → a.2=b.2)
    (old : sector b v) : sector a (step a v) := by
  obtain ⟨i,s⟩ := a
  obtain ⟨j,t⟩ := b
  fin_cases i <;> fin_cases j <;> cases s <;> cases t <;>
    simp [sector,step] at * <;> omega
private theorem out (a : L) : ¬sector a (fun _ => 1) := by
  obtain ⟨i,b⟩ := a
  fin_cases i <;> cases b <;> norm_num [sector,step]

private def value (l : List L) : Fin 2 → ℤ := (FreeGroup.lift gen (FreeGroup.mk l)) • fun _ => 1
private theorem cons_step (a : L) (l : List L) : value (a::l)=step a (value l) := by
  change ((l.cons a).map letter).prod • _=_
  rw [List.map_cons,List.prod_cons,mul_smul,advance]
  rfl
private theorem ping (a : L) (l : List L) (h : FreeGroup.IsReduced (a::l)) : sector a (value (a::l)) := by
  induction l generalizing a with
  | nil => rw [cons_step];exact first _
  | cons b tail ih =>
    rw [cons_step]
    obtain ⟨rel,rest⟩ := List.isChain_cons_cons.mp h
    exact next a b _ rel (ih b rest)

private theorem bound (l : List L) (j : Fin 2) :
    -(5^(l.length) : ℤ)≤value l j ∧ value l j≤5^(l.length) := by
  induction l generalizing j with
  | nil => simp [value,FreeGroup.lift_mk]
  | cons a l ih =>
    have h := ih 0
    have k := ih 1
    rw [cons_step,List.length_cons,pow_succ]
    obtain ⟨i,b⟩ := a
    fin_cases i <;> cases b <;> fin_cases j <;> simp [step] <;> omega

private def rep (n : ℕ) : F →* SL(2,ZMod n) :=
  (SpecialLinearGroup.map (Int.castRingHom (ZMod n))).comp (FreeGroup.lift gen)

private theorem collision {n : ℕ} (w : F) (e : rep n w=1) (j : Fin 2) :
    (value w.toWord j : ZMod n)=1 := by
  let M := (FreeGroup.lift gen w).val
  have eq (i k : Fin 2) : ((M i k : ℤ) : ZMod n)=(1 : Matrix (Fin 2) (Fin 2) (ZMod n)) i k := by
    exact congrArg (fun g : SL(2,ZMod n) => g.val i k) e
  change (((FreeGroup.lift gen (FreeGroup.mk w.toWord)) • (fun _ : Fin 2 => (1:ℤ))) j : ZMod n)=1
  rw [FreeGroup.mk_toWord]
  change (((M *ᵥ (fun _ => (1:ℤ))) j : ℤ) : ZMod n)=1
  simp only [Matrix.mulVec, dotProduct,Fin.sum_univ_two,mul_one,Int.cast_add]
  rw [eq,eq]
  fin_cases j <;> simp [Matrix.one_apply]

/-- Reduction modulo n of the two integral elementary matrices with
off-diagonal entry 4 detects every nontrivial word of length r if n > 5^r+1. -/
theorem girth (n : ℕ) (w : F) (hn : 5^w.toWord.length+1<n) (e : rep n w=1) : w=1 := by
  by_contra bad
  have nonempty : w.toWord ≠ [] := fun h => bad (FreeGroup.toWord_eq_nil_iff.mp h)
  obtain ⟨a,l,hl⟩ := List.exists_cons_of_ne_nil nonempty
  have inside := ping a l (hl ▸ FreeGroup.isReduced_toWord (x:=w))
  apply out a
  have equal : value w.toWord = fun _ => 1 := by
    funext j
    have c := collision w e j
    have div : (n:ℤ) ∣ value w.toWord j-1 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1
      rw [Int.cast_sub,Int.cast_one,c,sub_self]
    have hb := bound w.toWord j
    have lim : (5:ℤ)^w.toWord.length+1<n := by exact_mod_cast hn
    by_contra diff
    have nz : value w.toWord j-1≠0 := sub_ne_zero.mpr diff
    rcases lt_or_gt_of_ne nz with neg|pos
    · have ge := Int.le_of_dvd (neg_pos.mpr neg) (dvd_neg.mpr div)
      omega
    · have ge := Int.le_of_dvd pos div
      omega
  rw [hl] at equal
  rwa [equal] at inside

private theorem length_substitution {A : Type} (v : A → F) (k : ℕ)
    (bound : ∀ i, FreeGroup.norm (v i)≤k) (w : FreeGroup A) [DecidableEq A] :
    FreeGroup.norm (FreeGroup.lift v w)≤w.toWord.length*k := by
  have aux (l : List (A × Bool)) : FreeGroup.norm (FreeGroup.lift v (FreeGroup.mk l))≤l.length*k := by
    induction l with
    | nil => simp [FreeGroup.lift_mk,FreeGroup.norm_one]
    | cons a l h =>
      have mul : FreeGroup.lift v (FreeGroup.mk (a::l))=
          (cond a.2 (v a.1) (v a.1)⁻¹)*FreeGroup.lift v (FreeGroup.mk l) := by simp [FreeGroup.lift_mk]
      rw [mul,List.length_cons,Nat.succ_mul]
      apply (FreeGroup.norm_mul_le ..).trans
      cases a with | mk i b =>
        cases b <;> simp only [Bool.cond_false,Bool.cond_true,FreeGroup.norm_inv_eq] <;>
          have := bound i <;> omega
  simpa only [FreeGroup.mk_toWord] using aux w.toWord

private def sub (w : FreeGroup (Fin 3)) (t : F) : F :=
  FreeGroup.lift ![FreeGroup.of 0,FreeGroup.of 1,t] w
private theorem length_sub (w : FreeGroup (Fin 3)) (t : F) :
    FreeGroup.norm (sub w t)≤w.toWord.length*max 1 (FreeGroup.norm t) := by
  apply length_substitution
  intro i
  fin_cases i <;> simp [FreeGroup.norm_of]

/-- In a single explicit two-generator congruence quotient, every root with a
short enough word representative already gives an exact root in the free group. -/
theorem lift_short (n : ℕ) (w : FreeGroup (Fin 3)) (t : F)
    (size : 5^(w.toWord.length*max 1 (FreeGroup.norm t))+1<n)
    (root : rep n (sub w t)=1) : sub w t=1 := by
  apply girth n _ _ root
  have le := Nat.pow_le_pow_right (show 0<5 by decide) (length_sub w t)
  exact (Nat.succ_le_succ le).trans_lt size

private theorem finite_approx (w : FreeGroup (Fin 3))
    (h : ∀ (G : Type) [Group G] [Finite G], ∀ x y : G, ∃ z : G,FreeGroup.lift ![x,y,z] w=1)
    (n : ℕ) [NeZero n] : ∃ t : F,rep n (sub w t)=1 := by
  let f := (rep n).rangeRestrict
  obtain ⟨z,hz⟩ := h (rep n).range (f (FreeGroup.of 0)) (f (FreeGroup.of 1))
  obtain ⟨t,rfl⟩ := (rep n).rangeRestrict_surjective z
  have eq : f.comp (FreeGroup.lift ![FreeGroup.of 0,FreeGroup.of 1,t])=
      FreeGroup.lift ![f (FreeGroup.of 0),f (FreeGroup.of 1),f t] := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i <;> simp
  refine ⟨t,?_⟩
  have hh : f (sub w t)=1 := (DFunLike.congr_fun eq w).trans hz
  exact congrArg Subtype.val hh

/-- For each proposed radius R, one specified finite matrix group suffices
to test whether a free-group witness of length at most R exists. -/
theorem bounded_criterion (w : FreeGroup (Fin 3)) (R n : ℕ)
    (size : 5^(w.toWord.length*max 1 R)+1<n) :
    (∃ t : F,FreeGroup.norm t≤R ∧ sub w t=1) ↔
    ∃ t : F,FreeGroup.norm t≤R ∧ rep n (sub w t)=1 := by
  constructor
  · rintro ⟨t,h,eq⟩
    exact ⟨t,h,by rw [eq,map_one]⟩
  · rintro ⟨t,h,eq⟩
    refine ⟨t,h,lift_short n w t ?_ eq⟩
    exact (Nat.succ_le_succ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (max_le_max_left 1 h)))).trans_lt size

private abbrev M := Matrix (Fin 2) (Fin 2) ℤ
private theorem mod_two (w : F) : rep 2 w=1 := by
  have zero : rep 2=1 := by
    apply FreeGroup.ext_hom
    intro i
    change SpecialLinearGroup.map (Int.castRingHom (ZMod 2)) (FreeGroup.lift gen (FreeGroup.of i))=1
    rw [FreeGroup.lift_apply_of]
    apply Subtype.ext
    ext j k
    change ((gen i).val j k : ZMod 2)=(1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  rw [zero];rfl

private theorem initial (w : F) : ∃ B : M, (FreeGroup.lift gen w).val=1+(2:ℤ) • B := by
  let A := (FreeGroup.lift gen w).val
  have dv (i j : Fin 2) : (2:ℤ) ∣ A i j-(1:M) i j := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1
    have e := congrArg (fun g : SL(2,ZMod 2) => g.val i j) (mod_two w)
    change ((A i j:ℤ):ZMod 2)=(1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) i j at e
    rw [Int.cast_sub,e]
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
  choose B hB using dv
  refine ⟨Matrix.of B,?_⟩
  ext i j
  change A i j=(1:M) i j+2*B i j
  linarith only [hB i j]

private theorem power_near (A : M) (h : ∃ B : M,A=1+(2:ℤ) • B) (k : ℕ) :
    ∃ B : M,A^(2^k)=1+((2:ℤ)^(k+1)) • B := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨B+((2:ℤ)^k) • (B*B),?_⟩
    rw [pow_succ 2 k,pow_mul,hB,pow_two,add_mul,mul_add,mul_add,one_mul,one_mul,mul_one,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_add,smul_smul]
    ext i j
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,pow_succ]
    ring

/-- All the explicit quotient groups at powers of two are finite 2-groups.
In the quotient modulo 2^(k+1), every element has order dividing 2^k. -/
theorem exponent_bound (k : ℕ) (g : (rep (2^(k+1))).range) : g^(2^k)=1 := by
  obtain ⟨w,hw⟩ := g.property
  apply Subtype.ext
  change g.val^(2^k)=1
  rw [←hw,←map_pow]
  obtain ⟨B,e⟩ := power_near _ (initial w) k
  apply Subtype.ext
  ext i j
  change (((FreeGroup.lift gen (w^(2^k))).val i j:ℤ) : ZMod (2^(k+1)))=(1 : Matrix (Fin 2) (Fin 2) (ZMod (2^(k+1)))) i j
  rw [map_pow]
  change ((((FreeGroup.lift gen w).val^(2^k)) i j:ℤ) : ZMod (2^(k+1)))=_
  rw [e]
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  have zero : (2:ZMod (2^(k+1)))^(k+1)=0 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^(k+1))
  rw [zero,zero_mul,add_zero]
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
theorem two_group (k : ℕ) : IsPGroup 2 (rep (2^(k+1))).range :=
  isPGroup_iff_pow_pow_eq_one.2 (fun g => ⟨k,exponent_bound k g⟩)

private def modulus (w : FreeGroup (Fin 3)) (R : ℕ) : ℕ :=
  2^(3*(w.toWord.length*max 1 R)+2)
private theorem exceeds (w : FreeGroup (Fin 3)) (R : ℕ) :
    5^(w.toWord.length*max 1 R)+1 < modulus w R := by
  let k := w.toWord.length*max 1 R
  have h : 5^k≤8^k := Nat.pow_le_pow_left (by decide) _
  change 5^k+1 < 2^(3*k+2)
  have base : (2:ℕ)^(3*k)=8^k := pow_mul 2 3 k
  rw [pow_add,base]
  change 5^k+1<8^k*4
  have pos : 0<8^k := by positivity
  omega
private theorem mod_nonzero (w : FreeGroup (Fin 3)) (R : ℕ) : NeZero (modulus w R) :=
  ⟨by unfold modulus;positivity⟩
private noncomputable def minimum (w : FreeGroup (Fin 3)) (R : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ t : F,FreeGroup.norm t=n ∧ rep (modulus w R) (sub w t)=1}
private theorem attained (w : FreeGroup (Fin 3))
    (h : ∀ (G : Type) [Group G] [Finite G], ∀ x y : G,∃ z : G,FreeGroup.lift ![x,y,z] w=1) (R : ℕ) :
    ∃ t : F,FreeGroup.norm t=minimum w R ∧ rep (modulus w R) (sub w t)=1 := by
  haveI := mod_nonzero w R
  obtain ⟨t,eq⟩ := finite_approx w h (modulus w R)
  exact Nat.sInf_mem (s := {n | ∃ t : F,FreeGroup.norm t=n ∧ rep (modulus w R) (sub w t)=1}) ⟨_,t,rfl,eq⟩

/-- With roots in all finite groups, the shortest witness lengths in these
specified finite 2-groups have an exact dichotomy: eventual equality with
the shortest genuine witness, or strict growth beyond each current radius. -/
theorem length_dichotomy (w : FreeGroup (Fin 3))
    (h : ∀ (G : Type) [Group G] [Finite G], ∀ x y : G,∃ z : G,FreeGroup.lift ![x,y,z] w=1) :
    (∃ t : F,sub w t=1 ∧ ∀ R≥FreeGroup.norm t,minimum w R=FreeGroup.norm t) ∨
    ((∀ t : F,sub w t≠1) ∧ ∀ R,R < minimum w R) := by
  classical
  by_cases root : ∃ t : F,sub w t=1
  · obtain ⟨t0,ht0⟩ := root
    let S : Set ℕ := {d | ∃ t : F,FreeGroup.norm t=d ∧ sub w t=1}
    obtain ⟨t,ht,eq⟩ := (show sInf S ∈ S from Nat.sInf_mem ⟨_,t0,rfl,ht0⟩)
    refine Or.inl ⟨t,eq,fun R hR => ?_⟩
    have upper : minimum w R≤FreeGroup.norm t := Nat.sInf_le ⟨t,rfl,by rw [eq,map_one]⟩
    obtain ⟨v,ev,hs⟩ := attained w h R
    have small : FreeGroup.norm v≤R := ev ▸ upper.trans hR
    have realRoot := lift_short (modulus w R) w v
      ((Nat.succ_le_succ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (max_le_max_left 1 small)))).trans_lt (exceeds w R)) hs
    exact le_antisymm upper (ht ▸ ev ▸ Nat.sInf_le (s:=S) ⟨v,rfl,realRoot⟩)
  · push_neg at root
    refine Or.inr ⟨root,fun R => ?_⟩
    by_contra! low
    obtain ⟨v,ev,hv⟩ := attained w h R
    obtain ⟨t,_,ht⟩ := (bounded_criterion w R _ (exceeds w R)).2 ⟨v,ev.trans_le low,hv⟩
    exact root t ht

private def coeff (n : ℕ) (i : Fin 2) : SL(2,ZMod n) :=
  ![SpecialLinearGroup.transvection (zero_ne_one : (0:Fin 2)≠1) 4,
    SpecialLinearGroup.transvection (one_ne_zero : (1:Fin 2)≠0) 4] i
private theorem rep_eq (n : ℕ) : rep n=FreeGroup.lift (coeff n) := by
  apply FreeGroup.ext_hom
  intro i
  change SpecialLinearGroup.map (Int.castRingHom (ZMod n)) (FreeGroup.lift gen (FreeGroup.of i))=_
  rw [FreeGroup.lift_apply_of,FreeGroup.lift_apply_of]
  apply Subtype.ext
  ext j k
  change ((gen i).val j k : ZMod n)=(coeff n i).val j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [gen,coeff,SpecialLinearGroup.transvection_coe,Matrix.one_apply,Matrix.single_apply]
private theorem apply_sub (n : ℕ) (w : FreeGroup (Fin 3)) (t : F) :
    rep n (sub w t)=FreeGroup.lift ![coeff n 0,coeff n 1,FreeGroup.lift (coeff n) t] w := by
  have e : (rep n).comp (FreeGroup.lift ![FreeGroup.of 0,FreeGroup.of 1,t])=
      FreeGroup.lift ![coeff n 0,coeff n 1,FreeGroup.lift (coeff n) t] := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i <;> simp [rep_eq]
  exact DFunLike.congr_fun e w

/-- A discrete solution exists precisely when one finite 2-group test admits
a witness in the indicated finite ball of radius R. -/
theorem single_test (w : FreeGroup (Fin 3)) :
    (∃ t : F,sub w t=1) ↔ ∃ R : ℕ, let n := 2^(3*(w.toWord.length*max 1 R)+2)
      let v : Fin 2 → SL(2,ZMod n) := ![
        SpecialLinearGroup.transvection (zero_ne_one : (0:Fin 2)≠1) 4,
        SpecialLinearGroup.transvection (one_ne_zero : (1:Fin 2)≠0) 4]
      ∃ t : F,FreeGroup.norm t≤R ∧ FreeGroup.lift ![v 0,v 1,FreeGroup.lift v t] w=1 := by
  constructor
  · rintro ⟨t,e⟩
    refine ⟨FreeGroup.norm t,t,le_rfl,?_⟩
    let n := modulus w (FreeGroup.norm t)
    change FreeGroup.lift ![coeff n 0,coeff n 1,FreeGroup.lift (coeff n) t] w=1
    rw [←apply_sub,e,map_one]
  · rintro ⟨R,t,le,eq⟩
    change FreeGroup.lift ![coeff (modulus w R) 0,coeff (modulus w R) 1,FreeGroup.lift (coeff (modulus w R)) t] w=1 at eq
    rw [←apply_sub] at eq
    obtain ⟨s,_,hs⟩ := (bounded_criterion w R (modulus w R) (exceeds w R)).2 ⟨t,le,eq⟩
    exact ⟨s,hs⟩

end WordGirth

namespace WordCoefficient

theorem covers_of_inv {w : FreeGroup (Fin 3)} (h : (∃ c u : FreeGroup (Fin 2), w⁻¹=FreeGroup.lift ![FreeGroup.lift ![FreeGroup.of 0,FreeGroup.of 1] c,FreeGroup.of 2] u ∧ ((∃ x y : Multiplicative ℤ, FreeGroup.lift ![x,y] c=Multiplicative.ofAdd 1) ∨
      (∀ (G : Type) [Group G] (x y : G), let k := x*y*x⁻¹*y⁻¹
        Commute x k → Commute y k → FreeGroup.lift ![x,y] c=k)))) : (∃ c u : FreeGroup (Fin 2), w=FreeGroup.lift ![FreeGroup.lift ![FreeGroup.of 0,FreeGroup.of 1] c,FreeGroup.of 2] u ∧ ((∃ x y : Multiplicative ℤ, FreeGroup.lift ![x,y] c=Multiplicative.ofAdd 1) ∨
      (∀ (G : Type) [Group G] (x y : G), let k := x*y*x⁻¹*y⁻¹
        Commute x k → Commute y k → FreeGroup.lift ![x,y] c=k))) := by
  obtain ⟨c,u,eq,det⟩ := h
  refine ⟨c,u⁻¹,?_,det⟩
  change w=(FreeGroup.lift _) (u⁻¹)
  rw [map_inv]
  exact (inv_inv w).symm.trans (congrArg Inv.inv eq)

end WordCoefficient

namespace OMA.R_mo_207887_R1

/-- Two labelled point families with the same collision pattern can be matched by a permutation. -/
theorem extend_edges {A B : Type} [Finite B] (u v : A → B)
    (h : ∀ i j, u i = u j ↔ v i = v j) :
    ∃ p : Equiv.Perm B, ∀ a, p (u a) = v a := by
  classical
  let := Fintype.ofFinite B
  let f : Set.range u → Set.range v := fun x => ⟨v x.2.choose,Set.mem_range_self _⟩
  let g : Set.range v → Set.range u := fun x => ⟨u x.2.choose,Set.mem_range_self _⟩
  have hf (i : A) : f ⟨u i,Set.mem_range_self _⟩ = ⟨v i,Set.mem_range_self _⟩ :=
    Subtype.ext ((h _ _).mp (Exists.choose_spec (Set.mem_range_self i : u i ∈ Set.range u)))
  have hg (i : A) : g ⟨v i,Set.mem_range_self _⟩ = ⟨u i,Set.mem_range_self _⟩ :=
    Subtype.ext ((h _ _).mpr (Exists.choose_spec (Set.mem_range_self i : v i ∈ Set.range v)))
  let e : Set.range u ≃ Set.range v :=
    ⟨f,g,by rintro ⟨_,i,rfl⟩; rw [hf,hg],by rintro ⟨_,i,rfl⟩; rw [hg,hf]⟩
  let hcomp := Fintype.card_compl_eq_card_compl (· ∈ Set.range u) (· ∈ Set.range v) (Fintype.card_congr e)
  let e' := Fintype.equivOfCardEq hcomp
  refine ⟨Equiv.subtypeCongr e e',fun a => ?_⟩
  simp [Equiv.subtypeCongr,Equiv.sumCompl_symm_apply_of_pos (Set.mem_range_self a : u a ∈ Set.range u),e,hf]

/-- Restrict an arbitrary permutation to a finite set, preserving every edge whose ends lie in it. -/
theorem simulate_on {A : Type} (s : Finset A) (g : Equiv.Perm A) :
    ∃ p : Equiv.Perm s, ∀ (i j : s), g i = j → p i = j := by
  classical
  let D := {i : s // g i ∈ s}
  let u : D → s := fun i => i.1
  let v : D → s := fun i => ⟨g i.1,i.2⟩
  have hu : Function.Injective u := Subtype.val_injective
  have hv : Function.Injective v := by
    intro i j hij
    apply Subtype.ext
    exact Subtype.ext (g.injective (congrArg Subtype.val hij))
  obtain ⟨p,hp⟩ := extend_edges u v (fun i j => hu.eq_iff.trans hv.eq_iff.symm)
  refine ⟨p,fun i j hij => ?_⟩
  have hi : g i ∈ s := hij ▸ j.2
  exact (hp ⟨i,hi⟩).trans (Subtype.ext hij)

open OMA.S_mo_207887

theorem finite_test {G : Type} [Group G] (y z : G) (w : FreeGroup (Fin 3))
    (h : eval w 1 y z ≠ 1) :
    ∃ (B : Type) (_ : Fintype B) (Y Z : Equiv.Perm B), eval w 1 Y Z ≠ 1 := by
  classical
  induction w using Quot.inductionOn with | h L =>
  let g : Fin 3 → G := ![1,y,z]
  let v := fun l : List (Fin 3 × Bool) => (FreeGroup.lift g) (FreeGroup.mk l)
  let s : Finset G := (L.tails.map v).toFinset
  have hs (l) (hl : l <:+ L) : v l ∈ s := by
    apply List.mem_toFinset.mpr
    exact List.mem_map.mpr ⟨l,(List.mem_tails l L).2 hl,rfl⟩
  have e₀ : v [] = 1 := by simp [v,FreeGroup.lift_mk]
  have h₀ : (1 : G) ∈ s := e₀ ▸ hs [] List.nil_suffix
  obtain ⟨Y,hY⟩ := simulate_on s (Equiv.mulLeft y)
  obtain ⟨Z,hZ⟩ := simulate_on s (Equiv.mulLeft z)
  let P : Fin 3 → Equiv.Perm s := ![1,Y,Z]
  have step (i : Fin 3) (a b : s) (hab : (g i)*a = b) : P i a = b := by
    fin_cases i
    · apply Subtype.ext; simpa [P,g] using hab
    · exact hY _ _ hab
    · exact hZ _ _ hab
  let o : s := ⟨1,h₀⟩
  have trace (l : List (Fin 3 × Bool)) (hl : l <:+ L) :
      ((FreeGroup.lift P (FreeGroup.mk l)) o : G) = v l := by
    induction l with
    | nil => simp [FreeGroup.lift_mk,v,o]
    | cons t l ih =>
      have tail := ih ((List.suffix_cons t l).trans hl)
      let a := (FreeGroup.lift P (FreeGroup.mk l)) o
      let b : s := ⟨v (t::l),hs _ hl⟩
      change (a : G) = v l at tail
      obtain ⟨i,sg⟩ := t
      have he : v ((i,sg)::l) = (if sg then g i else (g i)⁻¹) * v l := by
        cases sg <;> simp [v,FreeGroup.lift_mk]
      have heP : FreeGroup.lift P (FreeGroup.mk ((i,sg)::l)) =
          (if sg then P i else (P i)⁻¹) * FreeGroup.lift P (FreeGroup.mk l) := by
        cases sg <;> simp [FreeGroup.lift_mk]
      rw [heP,Equiv.Perm.mul_apply]
      change ((if sg then P i else (P i)⁻¹) a : G) = b.val
      cases sg with
      | false =>
        simp only [Bool.false_eq_true,if_false] at he ⊢
        have hba : g i * b.val = a.val := by rw [tail]; dsimp [b]; rw [he]; simp
        have hh := step i b a hba
        exact congrArg Subtype.val ((Equiv.symm_apply_eq (P i)).2 hh.symm)
      | true =>
        simp only [if_true] at he ⊢
        exact congrArg Subtype.val (step i a b (by rw [tail]; exact he.symm))
  refine ⟨s,inferInstance,Y,Z,?_⟩
  intro ht
  apply h
  have ht' : FreeGroup.lift P (FreeGroup.mk L) = 1 := ht
  have tr := trace L (List.suffix_refl L)
  rw [ht'] at tr
  exact tr.symm

open Finset

/-- Greedily choose points whose labelled images under a fixed finite list of permutations
do not overlap. -/
theorem pack {U J : Type} [Fintype U] [Fintype J] (r : J → Equiv.Perm U) (k : ℕ)
    (bound : k * (1 + Fintype.card J * Fintype.card J) ≤ Fintype.card U) :
    ∃ S : Finset U, S.card = k ∧ ∀ x ∈ S, ∀ y ∈ S, ∀ i j, r i x = r j y → x = y := by
  classical
  induction k with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨S,hS,sep⟩ := ih ((Nat.mul_le_mul_right _ (Nat.le_succ k)).trans bound)
    let V := S ×ˢ (univ : Finset (J × J))
    let F := S ∪ V.image (fun t => (r t.2.2).symm (r t.2.1 t.1))
    have cardF : F.card ≤ k * (1 + Fintype.card J * Fintype.card J) := by
      refine (card_union_le ..).trans ((Nat.add_le_add_left Finset.card_image_le S.card).trans ?_)
      simp [V,hS,Nat.mul_add]
    have small : F.card < (univ : Finset U).card := by
      simp only [card_univ]
      exact cardF.trans_lt ((Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self k) (by omega)).trans_le bound)
    obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card small
    have fresh : z ∉ S := fun h => hz (mem_union_left _ h)
    have apart {x : U} (hx : x ∈ S) (i j : J) : r i x ≠ r j z := by
      intro he
      apply hz
      apply mem_union_right
      exact mem_image.mpr ⟨(x,i,j),mem_product.mpr ⟨hx,mem_univ _⟩,by simp [he]⟩
    refine ⟨insert z S, by simp [fresh,hS],?_⟩
    intro x hx y hy i j he
    by_cases ex : x=z
    · by_cases ey : y=z
      · exact ex.trans ey.symm
      · exact False.elim (apart ((mem_insert.mp hy).resolve_left ey) j i (ex ▸ he.symm))
    · have hxS := (mem_insert.mp hx).resolve_left ex
      by_cases ey : y=z
      · exact False.elim (apart hxS i j (ey ▸ he))
      · exact sep x hxS y ((mem_insert.mp hy).resolve_left ey) i j he

/-- In a large enough finite set, the disjoint patches can all be chosen
with exactly the same internal coincidence relations. -/
theorem patches (B J : Type) [Fintype B] [Fintype J] :
    ∃ N : ℕ, ∀ r : J → Equiv.Perm (Fin N), ∃ f : B → Fin N,
      (∀ a b i j, r i (f a) = r j (f b) → a = b) ∧
      (∀ a b i j, r i (f a) = r j (f a) ↔ r i (f b) = r j (f b)) := by
  classical
  let C := J → J → Bool
  let k := Fintype.card C * Fintype.card B + 1
  let N := k * (1 + Fintype.card J * Fintype.card J)
  refine ⟨N,fun r => ?_⟩
  obtain ⟨S,hS,sep⟩ := pack r k (by simp [N])
  let color : S → C := fun x i j => decide (r i x.val = r j x.val)
  have big : Fintype.card C * Fintype.card B < Fintype.card S := by simp [hS,k]
  obtain ⟨c,hc⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card color big
  obtain ⟨e,he⟩ := Function.Embedding.exists_of_card_le_finset hc.le
  have good (a : B) : color (e a) = c :=
    (mem_filter.mp (he (Set.mem_range_self a))).2
  refine ⟨fun a => (e a).val, ?_, ?_⟩
  · intro a b i j eq
    exact e.injective (Subtype.ext (sep _ (e a).property _ (e b).property i j eq))
  · intro a b i j
    have h := congrFun (congrFun ((good a).trans (good b).symm) i) j
    simpa [color] using h

open OMA.S_mo_207887

theorem move_patches {B U J : Type} [Finite U] (g : B → J → U)
    (sep : ∀ a b i j, g a i = g b j → a=b)
    (same : ∀ a b i j, g a i = g a j ↔ g b i = g b j)
    (p : Equiv.Perm B) : ∃ P : Equiv.Perm U, ∀ a i, P (g a i) = g (p a) i := by
  let u := fun t : B × J => g t.1 t.2
  let v := fun t : B × J => g (p t.1) t.2
  have comp : ∀ i j, u i = u j ↔ v i = v j := by
    rintro ⟨a,i⟩ ⟨b,j⟩
    constructor
    · intro eq
      obtain rfl := sep _ _ _ _ eq
      exact (same a (p a) i j).mp eq
    · intro eq
      obtain rfl := p.injective (sep _ _ _ _ eq)
      exact (same (p a) a i j).mp eq
  obtain ⟨P,hP⟩ := extend_edges u v comp
  exact ⟨P,fun a i => hP (a,i)⟩

/-- A finite test where erasing the first variable changes a point can be
simulated against every choice of its value in one larger symmetric group. -/
theorem large_counterexample {B : Type} [Fintype B] (Y Z : Equiv.Perm B)
    (L : List (Fin 3 × Bool)) (fails : eval (FreeGroup.mk L) 1 Y Z ≠ 1) :
    ∃ N : ℕ, ∀ x : Equiv.Perm (Fin N), ∃ y z : Equiv.Perm (Fin N),
      eval (FreeGroup.mk L) x y z ≠ 1 := by
  classical
  let D : ℤ := L.length
  let J := Set.Icc (-D) D
  let : Fintype J := inferInstanceAs (Fintype (Set.Icc (-D) D))
  obtain ⟨N,pack⟩ := patches B J
  refine ⟨N,fun x => ?_⟩
  let r := fun t : J => x ^ (t.val : ℤ)
  obtain ⟨f,sep,same⟩ := pack r
  let grid := fun a (t : J) => r t (f a)
  obtain ⟨y,hy⟩ := move_patches grid sep same Y
  obtain ⟨z,hz⟩ := move_patches grid sep same Z
  let small : Fin 3 → Equiv.Perm B := ![1,Y,Z]
  let big : Fin 3 → Equiv.Perm (Fin N) := ![x,y,z]
  have act (P : Equiv.Perm (Fin N)) (p : Equiv.Perm B)
      (hp : ∀ a i, P (grid a i) = grid (p a) i) (sg : Bool) (a : B) (i : J) :
      (if sg then P else P⁻¹) (grid a i) = grid ((if sg then p else p⁻¹) a) i := by
    cases sg
    · simp only [Bool.false_eq_true,if_false]
      apply (Equiv.symm_apply_eq P).2
      simpa using (hp (p.symm a) i).symm
    · exact hp a i
  have trace (l : List (Fin 3 × Bool)) (hl : l.length ≤ L.length) (b : B) :
      ∃ t : ℤ, - (l.length : ℤ) ≤ t ∧ t ≤ l.length ∧
        (FreeGroup.lift big (FreeGroup.mk l)) (f b) =
          (x ^ t) (f ((FreeGroup.lift small (FreeGroup.mk l)) b)) := by
    induction l with
    | nil => exact ⟨0,by simp,by simp,by simp [FreeGroup.lift_mk]⟩
    | cons e l ih =>
      simp only [List.length_cons] at hl ⊢
      obtain ⟨t,htl,htr,he⟩ := ih (by omega)
      let i : J := ⟨t,by change -(L.length : ℤ) ≤ t ∧ t ≤ (L.length : ℤ); constructor <;> omega⟩
      obtain ⟨j,sg⟩ := e
      have head {A : Type} [Group A] (p : Fin 3 → A) :
          FreeGroup.lift p (FreeGroup.mk ((j,sg)::l)) =
          (if sg then p j else (p j)⁻¹) * FreeGroup.lift p (FreeGroup.mk l) := by
        cases sg <;> simp [FreeGroup.lift_mk]
      rw [head,head,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,he]
      let a := (FreeGroup.lift small (FreeGroup.mk l)) b
      change ∃ t' : ℤ, _ ∧ _ ∧ (if sg then big j else (big j)⁻¹) ((x^t) (f a)) =
        (x^t') (f ((if sg then small j else (small j)⁻¹) a))
      fin_cases j
      · cases sg
        · refine ⟨-1+t,by omega,by omega,?_⟩
          simp [big,small,zpow_add,Equiv.Perm.mul_apply]
        · refine ⟨1+t,by omega,by omega,?_⟩
          simp [big,small,zpow_add,Equiv.Perm.mul_apply]
      · exact ⟨t,by omega,by omega,act y Y hy sg a i⟩
      · exact ⟨t,by omega,by omega,act z Z hz sg a i⟩
  refine ⟨y,z,fun hw => fails ?_⟩
  have eq : FreeGroup.lift big (FreeGroup.mk L) = 1 := hw
  apply Equiv.ext
  intro b
  obtain ⟨t,ht₁,ht₂,ht⟩ := trace L le_rfl b
  let i : J := ⟨t,ht₁,ht₂⟩
  let o : J := ⟨0,by change -(L.length : ℤ) ≤ 0 ∧ 0 ≤ (L.length : ℤ); constructor <;> omega⟩
  apply sep _ b i o
  change (x ^ t) (f ((FreeGroup.lift small (FreeGroup.mk L)) b)) = (x ^ (0 : ℤ)) (f b)
  simpa only [eq,zpow_zero,Equiv.Perm.one_apply] using ht.symm

/-- Part (b): the identity itself serves as the witness in every group. -/
theorem erased_law (w : FreeGroup (Fin 3))
    (h : ∀ (G : Type) [Group G] [Finite G], ∃ x : G, ∀ y z : G, eval w x y z = 1)
    (G : Type) [Group G] (y z : G) : eval w 1 y z = 1 := by
  by_contra bad
  obtain ⟨B,inst,Y,Z,fail⟩ := finite_test y z w bad
  induction w using Quot.inductionOn with | h L =>
  obtain ⟨N,hn⟩ := large_counterexample Y Z L fail
  obtain ⟨u,hu⟩ := h (Equiv.Perm (Fin N))
  obtain ⟨p,q,hpq⟩ := hn u
  exact hpq (hu p q)

open OMA.S_mo_207887

theorem natural_eval {F G : Type} [Group F] [Group G] (φ : F →* G)
    (w : FreeGroup (Fin 3)) (a b t : F) :
    φ (eval w a b t) = eval w (φ a) (φ b) (φ t) := by
  have h : φ.comp (FreeGroup.lift ![a,b,t]) = FreeGroup.lift ![φ a,φ b,φ t] := by
    apply FreeGroup.ext_hom
    intro i; fin_cases i <;> simp
  exact DFunLike.congr_fun h w

/-- The class-two case of the finite-to-arbitrary-group implication. -/
def H3 : Prop := ∀ w : FreeGroup (Fin 3),
    (∀ (G : Type) [Group G] [Finite G], ∀ x y : G, ∃ z : G, eval w x y z=1) →
    (∃ s t v : ℤ, ∀ (G : Type) [Group G] (x y : G),
    let k := x*y*x⁻¹*y⁻¹
    Commute x k → Commute y k → eval w x y (y^t*x^s*k^v)=1) ∧
    (∀ c u : FreeGroup (Fin 2), w=FreeGroup.lift ![FreeGroup.lift ![FreeGroup.of 0,FreeGroup.of 1] c,FreeGroup.of 2] u → ((∃ x y : Multiplicative ℤ, FreeGroup.lift ![x,y] c=Multiplicative.ofAdd 1) ∨
      (∀ (G : Type) [Group G] (x y : G), let k := x*y*x⁻¹*y⁻¹
        Commute x k → Commute y k → FreeGroup.lift ![x,y] c=k)) →
      ∃ j : ℤ, ∀ (G : Type) [Group G] (x y : G), eval w x y ((FreeGroup.lift ![x,y] c)^j)=1) ∧
    (∀ c u : FreeGroup (Fin 2),
      w=FreeGroup.lift ![FreeGroup.lift ![FreeGroup.of 0,FreeGroup.of 1] c,FreeGroup.of 2] u →
      (eval w (1:Multiplicative ℤ) 1 (Multiplicative.ofAdd 1)).toAdd=0 →
      ∀ (G : Type) [Group G] (x y : G), eval w x y 1=1)

/-- One-variable equations with zero signed exponent of the unknown, over the rank-two free group. -/
def H1 : Prop :=
  let F := FreeGroup (Fin 2)
  let a : F := FreeGroup.of 0
  let b : F := FreeGroup.of 1
  ∀ w : FreeGroup (Fin 3), ¬(∃ c u : FreeGroup (Fin 2), w=FreeGroup.lift ![FreeGroup.lift ![FreeGroup.of 0,FreeGroup.of 1] c,FreeGroup.of 2] u) → (∃ s t v : ℤ, ∀ (G : Type) [Group G] (x y : G),
    let k := x*y*x⁻¹*y⁻¹
    Commute x k → Commute y k → eval w x y (y^t*x^s*k^v)=1) →
    (∀ (n : ℕ) (K : Type) [Field K] [IsAlgClosed K] (x y : Matrix.GeneralLinearGroup (Fin n) K), ∃ z, eval w x y z=1) →
    (eval w (1 : Multiplicative ℤ) 1 (Multiplicative.ofAdd 1)).toAdd = 0 →
    (let η := ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of F)
     ∃ t : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of F), eval w (η a) (η b) t=1) →
    ∃ R : ℕ, let n := 2^(3*(w.toWord.length*max 1 R)+2)
      let v : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) (ZMod n) := ![
        Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0:Fin 2)≠1) 4,
        Matrix.SpecialLinearGroup.transvection (one_ne_zero : (1:Fin 2)≠0) 4]
      ∃ t : F, FreeGroup.norm t≤R ∧ eval w (v 0) (v 1) (FreeGroup.lift v t)=1

/-- One-variable equations with positive signed exponent of the unknown, over the rank-two free group. -/
def H2 : Prop :=
  let F := FreeGroup (Fin 2)
  let a : F := FreeGroup.of 0
  let b : F := FreeGroup.of 1
  ∀ w : FreeGroup (Fin 3), ¬(∃ c u : FreeGroup (Fin 2), w=FreeGroup.lift ![FreeGroup.lift ![FreeGroup.of 0,FreeGroup.of 1] c,FreeGroup.of 2] u ∧ ((∃ x y : Multiplicative ℤ, FreeGroup.lift ![x,y] c=Multiplicative.ofAdd 1) ∨
      (∀ (G : Type) [Group G] (x y : G), let k := x*y*x⁻¹*y⁻¹
        Commute x k → Commute y k → FreeGroup.lift ![x,y] c=k))) → (∃ s t v : ℤ, ∀ (G : Type) [Group G] (x y : G),
    let k := x*y*x⁻¹*y⁻¹
    Commute x k → Commute y k → eval w x y (y^t*x^s*k^v)=1) →
    (∀ (n : ℕ) (K : Type) [Field K] [IsAlgClosed K] (x y : Matrix.GeneralLinearGroup (Fin n) K), ∃ z, eval w x y z=1) →
    0 < (eval w (1 : Multiplicative ℤ) 1 (Multiplicative.ofAdd 1)).toAdd →
    (let η := ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of F)
     ∃ t : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of F), eval w (η a) (η b) t=1) →
    ∃ R : ℕ, let n := 2^(3*(w.toWord.length*max 1 R)+2)
      let v : Fin 2 → Matrix.SpecialLinearGroup (Fin 2) (ZMod n) := ![
        Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0:Fin 2)≠1) 4,
        Matrix.SpecialLinearGroup.transvection (one_ne_zero : (1:Fin 2)≠0) 4]
      ∃ t : F, FreeGroup.norm t≤R ∧ eval w (v 0) (v 1) (FreeGroup.lift v t)=1

/-- The word map is invertible on any nilpotent group on which its last
exponent admits a uniform inverse power. -/
def H4 : Prop := ∀ (w : FreeGroup (Fin 3)) (e : ℤ) (G : Type) [Group G] [Group.IsNilpotent G],
  let d := (eval w (1 : Multiplicative ℤ) 1 (Multiplicative.ofAdd 1)).toAdd
  (∀ g : G, g^(d*e)=g) → ∀ x y : G, Function.Bijective (eval w x y)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_207887.main := by
  intro hz hp hclass hnil
  constructor
  · intro w hw G _ x y
    obtain ⟨witness,cyclic,erases⟩ := hclass w hw
    by_cases covered : (∃ c u : FreeGroup (Fin 2), w=FreeGroup.lift ![FreeGroup.lift ![FreeGroup.of 0,FreeGroup.of 1] c,FreeGroup.of 2] u ∧ ((∃ x y : Multiplicative ℤ, FreeGroup.lift ![x,y] c=Multiplicative.ofAdd 1) ∨
      (∀ (G : Type) [Group G] (x y : G), let k := x*y*x⁻¹*y⁻¹
        Commute x k → Commute y k → FreeGroup.lift ![x,y] c=k)))
    · obtain ⟨c,u,shape,det⟩ := covered
      obtain ⟨j,valid⟩ := cyclic c u shape det
      exact ⟨_,valid G x y⟩
    by_cases power : Group.IsNilpotent G ∧ ∃ e : ℤ, ∀ g : G,
        g^((eval w (1 : Multiplicative ℤ) 1 (Multiplicative.ofAdd 1)).toAdd*e)=g
    · obtain ⟨nil,e,he⟩ := power
      letI : Group.IsNilpotent G := nil
      exact ((hnil w e G he x y).2 1)
    have linear := GroupLinear.linear_witness w hw
    by_cases central : Commute x (x*y*x⁻¹*y⁻¹) ∧ Commute y (x*y*x⁻¹*y⁻¹)
    · obtain ⟨s,t,v,valid⟩ := witness
      exact ⟨_,valid G x y central.1 central.2⟩
    let F := FreeGroup (Fin 2)
    let a : F := FreeGroup.of 0
    let b : F := FreeGroup.of 1
    have localRoot := (WordProfinite.free_pair w).1 hw
    let e := fun v : FreeGroup (Fin 3) => (eval v (1 : Multiplicative ℤ) 1 (Multiplicative.ofAdd 1)).toAdd
    have hi {A : Type} [Group A] (x y z : A) :
        eval w⁻¹ x y z = (eval w x y z)⁻¹ := map_inv _ _
    have root : ∃ t : F, eval w a b t = 1 := by
      rcases lt_trichotomy (e w) 0 with neg|zero|pos
      · have pos' : 0 < e w⁻¹ := by
          change 0 < Multiplicative.toAdd (eval w⁻¹ (1 : Multiplicative ℤ) 1 (Multiplicative.ofAdd 1))
          rw [hi]
          exact neg_pos.mpr neg
        have inverseWitness : (∃ s t v : ℤ, ∀ (G : Type) [Group G] (x y : G),
    let k := x*y*x⁻¹*y⁻¹
    Commute x k → Commute y k → eval w⁻¹ x y (y^t*x^s*k^v)=1) := by
          obtain ⟨s,t,v,valid⟩ := witness
          refine ⟨s,t,v,?_⟩
          intro K inst a b c ac bc
          rw [hi,valid K a b ac bc,inv_one]
        have linInv : ∀ (n : ℕ) (K : Type) [Field K] [IsAlgClosed K] (x y : Matrix.GeneralLinearGroup (Fin n) K), ∃ z, eval w⁻¹ x y z=1 := by
          intro n K _ _ a b
          obtain ⟨z,eq⟩ := linear n K a b
          change eval w a b z=1 at eq
          exact ⟨z,by rw [hi,eq,inv_one]⟩
        have cert := hp w⁻¹ (fun h => covered (WordCoefficient.covers_of_inv h)) inverseWitness linInv pos' (by
          obtain ⟨v,hv⟩ := localRoot
          refine ⟨v,?_⟩
          exact (map_inv _ w).trans (congrArg Inv.inv hv |>.trans inv_one))
        obtain ⟨t,ht⟩ := (WordGirth.single_test w⁻¹).2 cert
        exact ⟨t,inv_eq_one.mp ((hi a b t) ▸ ht)⟩
      · by_cases shaped : ∃ c u : FreeGroup (Fin 2), w=FreeGroup.lift ![FreeGroup.lift ![FreeGroup.of 0,FreeGroup.of 1] c,FreeGroup.of 2] u
        · obtain ⟨c,u,shape⟩ := shaped
          exact ⟨1,erases c u shape zero F a b⟩
        · exact (WordGirth.single_test w).2 (hz w shaped witness linear zero localRoot)
      · exact (WordGirth.single_test w).2 (hp w covered witness linear pos localRoot)
    obtain ⟨t,ht⟩ := root
    let φ : F →* G := FreeGroup.lift ![x,y]
    refine ⟨φ t,?_⟩
    have h := congrArg φ ht
    rw [natural_eval,map_one] at h
    have hx : φ a = x := FreeGroup.lift_apply_of (f := ![x,y]) (x := 0)
    have hy : φ b = y := FreeGroup.lift_apply_of (f := ![x,y]) (x := 1)
    simpa only [hx,hy] using h
  · intro w h G _
    exact ⟨1,fun y z => erased_law w h G y z⟩

end OMA.R_mo_207887_R1
