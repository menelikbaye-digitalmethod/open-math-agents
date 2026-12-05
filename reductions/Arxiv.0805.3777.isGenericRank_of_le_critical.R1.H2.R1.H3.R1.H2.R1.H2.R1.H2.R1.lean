import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R1

-- Credit: @LordMike
-- Port of reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H3.R1.H2.R1.H2.R2.H4.R1.lean by its author onto the identical hypothesis statement Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.

/-!
Mix one-slice blocks and two-slice pencils on an odd axis. Only the
endpoints that pass neither test need new generic-rank arguments.
-/

open Arxiv.«0805.3777»


-- Declarations used by the ported file that live in an ancestor reduction of the source hypothesis and are
-- not in this hypothesis' chain. Copied from reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H3.R1.H2.R1.H2.R2.lean by @mattdorman (PR #23031) (credit to them); unchanged.
section
namespace CriticalHigher.Blocks
/-- Reindex a full tangent plus an external-product supplement onto any
finite point set, allowing the first two variations only on its marked set. -/
private theorem restricted_tangent_of_split {A B C P M N : Type*}
    [Fintype P] [Fintype M] [Fintype N] (active : P → Prop) [DecidablePred active]
    (e : (M ⊕ N) ≃ P) (marked : ∀ t : M, active (e (.inl t)))
    (one : ∃ x : M → A → ℂ, ∃ y : M → B → ℂ, ∃ z : M → C → ℂ,
      ∃ x' : N → A → ℂ, ∃ y' : N → B → ℂ,
      ∀ T : A → B → C → ℂ, ∃ u : M → A → ℂ, ∃ v : M → B → ℂ, ∃ w : M → C → ℂ,
      ∃ w' : N → C → ℂ, ∀ i j k,
        T i j k = (∑ t, (u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k))) +
          ∑ t, x' t i*(y' t j*w' t k)) :
    ∃ X : P → A → ℂ, ∃ Y : P → B → ℂ, ∃ Z : P → C → ℂ,
      ∀ T : A → B → C → ℂ, ∃ u : P → A → ℂ, ∃ v : P → B → ℂ, ∃ w : P → C → ℂ, ∀ i j k,
      T i j k = ∑ t, ((if active t then u t i*(Y t j*Z t k)+X t i*(v t j*Z t k) else 0) +
        X t i*(Y t j*w t k)) := by
  obtain ⟨x,y,z,x',y',hit⟩ := one
  let X (p : P) := (e.symm p).elim x x'
  let Y (p : P) := (e.symm p).elim y y'
  let Z (p : P) := (e.symm p).elim z 0
  refine ⟨X,Y,Z,?_⟩
  intro T
  obtain ⟨u,v,w,w',cover⟩ := hit T
  refine ⟨fun p => (e.symm p).elim u 0,fun p => (e.symm p).elim v 0,fun p => (e.symm p).elim w w',?_⟩
  intro i j k
  rw [cover i j k,← e.sum_comp,Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    simp only [X,Y,Z,Equiv.symm_apply_apply,Sum.elim_inl,if_pos (marked t)]
  · apply Finset.sum_congr rfl
    intro t _
    simp [X,Y,Z]
end CriticalHigher.Blocks
end

section
namespace CriticalHigher.Blocks
open MvPolynomial
/-- The open full-rank conditions for independent coordinate blocks
remain compatible when their dimensions differ. An unassigned point
contributes only its freely chosen last-factor variation. -/
theorem different_common_tangents {A B P G : Type*} {C : G → Type*}
    [Fintype A] [Fintype B] [Fintype P] [Fintype G] [∀ g,Fintype (C g)] [DecidableEq G]
    (label : P → Option G) :
    let D (g : G) (x : P→A→ℂ) (y : P→B→ℂ) (z : P→C g→ℂ) :=
      ∀ T : A→B→C g→ℂ, ∃ u : P→A→ℂ, ∃ v : P→B→ℂ, ∃ w : P→C g→ℂ, ∀ i j k,
        T i j k=∑ t, ((if label t=some g then u t i*(y t j*z t k)+x t i*(v t j*z t k) else 0)
          +x t i*(y t j*w t k))
    (∀ g,∃ x y z,D g x y z) → ∃ x y, ∃ z : ∀ g,P→C g→ℂ, ∀ g,D g x y (z g) := by
  classical
  intro D each
  let V := (P×A) ⊕ (P×B) ⊕ ((g : G) × (P×C g))
  let J (g : G) := P × (A ⊕ B ⊕ C g)
  let M (g : G) : Matrix ((A×B)×C g) (J g) (MvPolynomial V ℂ) := fun row col => col.2.elim
    (fun i => if label col.1=some g ∧ i=row.1.1 then
      X (.inr (.inl (col.1,row.1.2)))*X (.inr (.inr ⟨g,col.1,row.2⟩)) else 0)
    (Sum.elim (fun j => if label col.1=some g ∧ j=row.1.2 then
      X (.inl (col.1,row.1.1))*X (.inr (.inr ⟨g,col.1,row.2⟩)) else 0)
      (fun k => if k=row.2 then X (.inl (col.1,row.1.1))*X (.inr (.inl (col.1,row.1.2))) else 0))
  let x (p : V → ℂ) (t : P) (i : A) := p (.inl (t,i))
  let y (p : V → ℂ) (t : P) (j : B) := p (.inr (.inl (t,j)))
  let z (p : V → ℂ) (g : G) (t : P) (k : C g) := p (.inr (.inr ⟨g,t,k⟩))
  have action (g : G) (p : V→ℂ) (q : J g→ℂ) (i : A) (j : B) (k : C g) :
      ((M g).map (eval p)).mulVec q ((i,j),k)=∑ t,
        ((if label t=some g then q (t,.inl i)*(y p t j*z p g t k)+
           x p t i*(q (t,.inr (.inl j))*z p g t k) else 0)+
           x p t i*(y p t j*q (t,.inr (.inr k)))) := by
    change (∑ s : J g, eval p (M g ((i,j),k) s)*q s)=_
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    by_cases hit : label t=some g <;> simp [M,hit,x,y,z,apply_ite,ite_mul,Finset.sum_ite_eq'] <;> ring
  have full (g : G) : ∃ p : V→ℂ, Function.Surjective ((M g).map (eval p)).mulVec := by
    obtain ⟨X₀,Y₀,Z₀,good⟩ := each g
    let Zs : ∀ g,P→C g→ℂ := Function.update (fun _ _ _ => 0) g Z₀
    let p : V→ℂ := Sum.elim (fun t => X₀ t.1 t.2)
      (Sum.elim (fun t => Y₀ t.1 t.2) (fun t => Zs t.1 t.2.1 t.2.2))
    have back (t : P) (k : C g) : z p g t k=Z₀ t k := by simp [z,p,Zs]
    refine ⟨p,?_⟩
    intro T
    obtain ⟨u,v,w,repr⟩ := good fun i j k => T ((i,j),k)
    let q : J g→ℂ := fun s => s.2.elim (u s.1) (Sum.elim (v s.1) (w s.1))
    refine ⟨q,?_⟩
    funext ⟨⟨i,j⟩,k⟩
    rw [action]
    simpa only [back,q,x,y,p,Sum.elim_inl,Sum.elim_inr] using (repr i j k).symm
  obtain ⟨p,onto⟩ := common_surjective M full
  refine ⟨x p,y p,z p,?_⟩
  intro g T
  obtain ⟨q,hq⟩ := onto g fun row => T row.1.1 row.1.2 row.2
  exact ⟨fun t i => q (t,.inl i),fun t j => q (t,.inr (.inl j)),fun t k => q (t,.inr (.inr k)),
    fun i j k => (congrFun hq ((i,j),k)).symm.trans (action g p q i j k)⟩
/-- Spanning in each coordinate block gives a spanning tangent in the full
tensor. Both the block widths and the numbers of assigned points may vary. -/
theorem spans_of_different_blocks {A B P G : Type*} {C : G→Type*} [Fintype A] [Fintype B]
    [Fintype P] [Fintype G] [∀ g,Fintype (C g)] [DecidableEq G] (label : P→Option G)
    (one : ∀ g, ∃ x : P→A→ℂ, ∃ y : P→B→ℂ, ∃ z : P→C g→ℂ,
      ∀ T : A→B→C g→ℂ, ∃ u : P→A→ℂ, ∃ v : P→B→ℂ, ∃ w : P→C g→ℂ, ∀ i j k,
        T i j k=∑ t,((if label t=some g then u t i*(y t j*z t k)+x t i*(v t j*z t k) else 0)+
          x t i*(y t j*w t k))) :
    ∃ x : P→A→ℂ, ∃ y : P→B→ℂ, ∃ Z : P→((g : G) × C g)→ℂ,
      ∀ T : A→B→((g : G) × C g)→ℂ, ∃ u : P→A→ℂ, ∃ v : P→B→ℂ,
        ∃ w : P→((g : G) × C g)→ℂ, ∀ i j k,
          T i j k=∑ t,(u t i*(y t j*Z t k)+x t i*(v t j*Z t k)+x t i*(y t j*w t k)) := by
  classical
  obtain ⟨x,y,z,good⟩ := different_common_tangents label one
  let Z (t : P) (p : (g : G) × C g) := if label t=some p.1 then z p.1 t p.2 else 0
  refine ⟨x,y,Z,?_⟩
  intro T
  choose U V W repr using fun g => good g fun i j k => T i j ⟨g,k⟩
  refine ⟨fun t => (label t).elim 0 (fun g => U g t),fun t => (label t).elim 0 (fun g => V g t),
    fun t k => W k.1 t k.2,?_⟩
  rintro i j ⟨g,k⟩
  apply (repr g i j k).trans
  apply Finset.sum_congr rfl
  intro t _
  by_cases hit : label t=some g <;> simp [Z,hit]
end CriticalHigher.Blocks
end

section
namespace CriticalHigher.Blocks
/-- Enumerate the complement of any fixed embedded family of m marks.
Under the equivalence each initial mark keeps its specified image. -/
private theorem block_complement_fin {P : Type*} [Fintype P] (m r : ℕ)
    (points : Fintype.card P=r) (f : Fin m → P) (inj : Function.Injective f) :
    ∃ e : (Fin m ⊕ Fin (r-m)) ≃ P, ∀ j, e (.inl j)=f j := by
  classical
  let first := Equiv.ofInjective f inj
  have count : Fintype.card {p : P // p∈Set.range f}=m := by
    rw [← Fintype.card_congr first,Fintype.card_fin]
  let last : {p : P // p∉Set.range f} ≃ Fin (r-m) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl,count,points])
  exact ⟨(Equiv.sumCongr first last.symm).trans (Equiv.sumCompl (fun p => p ∈ Set.range f)),fun _ => rfl⟩
/-- Dissimilar blocks can be assembled using independent local tests, each
with its prescribed full marks and all remaining points as external products. -/
theorem different_block_tangent (a b g r : ℕ) (width mark : Fin g → ℕ)
    (slots : (∑ q, mark q) ≤ r)
    (each : ∀ q : Fin g,
      ∃ x : Fin (mark q) → Fin a → ℂ, ∃ y : Fin (mark q) → Fin b → ℂ, ∃ z : Fin (mark q) → Fin (width q) → ℂ,
      ∃ x' : Fin (r-mark q) → Fin a → ℂ, ∃ y' : Fin (r-mark q) → Fin b → ℂ,
      ∀ T : Fin a → Fin b → Fin (width q) → ℂ, ∃ u : Fin (mark q) → Fin a → ℂ, ∃ v : Fin (mark q) → Fin b → ℂ,
      ∃ w : Fin (mark q) → Fin (width q) → ℂ, ∃ w' : Fin (r-mark q) → Fin (width q) → ℂ, ∀ i j k,
        T i j k=(∑ t, (u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k))) +
          ∑ t, x' t i*(y' t j*w' t k)) :
    ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin (∑ q, width q) → ℂ,
      ∀ T : Fin a → Fin b → Fin (∑ q, width q) → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
      ∃ w : Fin r → Fin (∑ q, width q) → ℂ, ∀ i j k,
        T i j k=∑ t, (u t i*(Y t j*Z t k)+X t i*(v t j*Z t k)+X t i*(Y t j*w t k)) := by
  classical
  let P := (Σ q : Fin g, Fin (mark q)) ⊕ Fin (r-∑ q,mark q)
  let label : P → Option (Fin g) := Sum.elim (fun p => some p.1) (fun _ => none)
  have size : Fintype.card P=r := by
    simp only [P,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin]
    omega
  have localPoint (q : Fin g) :
      ∃ X : P → Fin a → ℂ, ∃ Y : P → Fin b → ℂ, ∃ Z : P → Fin (width q) → ℂ,
      ∀ T : Fin a → Fin b → Fin (width q) → ℂ, ∃ u : P → Fin a → ℂ, ∃ v : P → Fin b → ℂ,
      ∃ w : P → Fin (width q) → ℂ, ∀ i j k,
        T i j k=∑ t, ((if label t=some q then u t i*(Y t j*Z t k)+X t i*(v t j*Z t k) else 0) +
          X t i*(Y t j*w t k)) := by
    let f : Fin (mark q) → P := fun j => .inl ⟨q,j⟩
    have inject : Function.Injective f := by
      intro u v eq
      have pair : (⟨q,u⟩ : Σ i : Fin g, Fin (mark i)) = ⟨q,v⟩ := Sum.inl.inj eq
      exact eq_of_heq (Sigma.mk.inj_iff.mp pair).2
    obtain ⟨e,marked⟩ := block_complement_fin (mark q) r size f inject
    apply restricted_tangent_of_split (fun s => label s=some q) e _ (each q)
    intro j
    rw [marked]
    rfl
  obtain ⟨x,y,z,hit⟩ := spans_of_different_blocks (C:=fun q => Fin (width q)) label localPoint
  let points : P ≃ Fin r := Fintype.equivFinOfCardEq size
  let coords : (Σ q : Fin g, Fin (width q)) ≃ Fin (∑ q,width q) :=
    Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun t => x (points.symm t),fun t => y (points.symm t),
    fun t k => z (points.symm t) (coords.symm k),?_⟩
  intro T
  obtain ⟨u,v,w,cover⟩ := hit fun i j k => T i j (coords k)
  refine ⟨fun t => u (points.symm t),fun t => v (points.symm t),
    fun t k => w (points.symm t) (coords.symm k),?_⟩
  intro i j k
  have eq := cover i j (coords.symm k)
  simp only [Equiv.apply_symm_apply] at eq
  rw [eq,←points.sum_comp]
  simp only [Equiv.symm_apply_apply]
end CriticalHigher.Blocks
end

section
namespace CriticalHigher.Jacobian
open Polynomial
/-- Among the nonzero polynomial relations of an algebraic element in
characteristic zero, a least-degree relation has nonvanishing derivative
at that element. The coefficient domain need not be a field. -/
theorem separable_relation {R A : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [CommRing A] [Algebra R A] (faithful : Function.Injective (algebraMap R A))
    (x : A) (hx : IsAlgebraic R x) :
    ∃ p : R[X], aeval x p=0 ∧ aeval x p.derivative≠0 := by
  classical
  let relation (n : ℕ) := ∃ p : R[X], p.natDegree=n ∧ p≠0 ∧ aeval x p=0
  obtain ⟨p,nonzero,vanishes⟩ := hx
  have exists_rel : ∃ n, relation n := ⟨p.natDegree,p,rfl,nonzero,vanishes⟩
  obtain ⟨q,degree,nz,zero⟩ := Nat.find_spec exists_rel
  have pos : q.natDegree≠0 := by
    intro const
    have eq := Polynomial.eq_C_of_natDegree_eq_zero const
    have atC : algebraMap R A (q.coeff 0)=0 := by
      calc
        _ = aeval x (C (q.coeff 0)) := (Polynomial.aeval_C _ _).symm
        _ = 0 := eq ▸ zero
    have c0 : q.coeff 0=0 := faithful (atC.trans (map_zero _).symm)
    exact nz (eq.trans (by rw [c0,map_zero]))
  refine ⟨q,zero,?_⟩
  intro repeated
  have least := Nat.find_min' exists_rel (show relation q.derivative.natDegree from
    ⟨q.derivative,rfl,Polynomial.derivative_ne_zero.mpr pos,repeated⟩)
  have strict := Polynomial.natDegree_derivative_lt pos
  omega
/-- A derivation on an integral domain vanishes on elements algebraic
over a subalgebra on which it vanishes. -/
theorem derivation_zero_of_algebraic {k A : Type*} [Field k] [CommRing A] [IsDomain A] [CharZero A]
    [Algebra k A] (D : Derivation k A A) (S : Subalgebra k A)
    (kill : ∀ c : S, D (c:A)=0) (x : A) (hx : IsAlgebraic S x) : D x=0 := by
  let d : Derivation S A A := {
    toFun := D
    map_add' := map_add D
    map_smul' := by
      intro a b
      change D ((a:A)*b) = (a:A)*D b
      rw [D.leibniz,kill,smul_zero,add_zero,smul_eq_mul]
    map_one_eq_zero' := D.map_one_eq_zero
    leibniz' := D.leibniz }
  have embedding : Function.Injective (algebraMap S A) := Subtype.val_injective
  obtain ⟨p,zero,nz⟩ := separable_relation embedding x hx
  have eq := d.map_aeval p x
  rw [zero,map_zero,smul_eq_mul] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left nz
end CriticalHigher.Jacobian
end

section
namespace CriticalHigher.Jacobian
open MvPolynomial
/-- The ordinary square Jacobian of any polynomial transcendence basis
has nonzero determinant already in the polynomial ring. -/
theorem basis_jacobian_det_ne_zero {k J : Type*} [Field k] [CharZero k]
    [Fintype J] [DecidableEq J] (y : J → MvPolynomial J k) (basis : IsTranscendenceBasis k y) :
    (Matrix.of (fun i j : J => MvPolynomial.pderiv j (y i))).det ≠ 0 := by
  classical
  let A := MvPolynomial J k
  let M : Matrix J J A := Matrix.of fun i j => MvPolynomial.pderiv j (y i)
  intro singular
  obtain ⟨v,nz,kernel⟩ := (Matrix.exists_mulVec_eq_zero_iff (M:=M)).mpr singular
  let D : Derivation k A A := ∑ j, v j • MvPolynomial.pderiv j
  have action (p : A) : D p = ∑ j, v j * MvPolynomial.pderiv j p := by
    have by_finset (s : Finset J) : (∑ j ∈ s, v j • MvPolynomial.pderiv j : Derivation k A A) p =
        ∑ j ∈ s, v j * MvPolynomial.pderiv j p := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert j t hj ih => simp [hj,ih,smul_eq_mul]
    exact by_finset _
  let S := Algebra.adjoin k (Set.range y)
  have vanish (i : J) : D (y i)=0 := by
    rw [action]
    have he := congrFun kernel i
    simpa only [M,Matrix.mulVec, dotProduct,Matrix.of_apply,mul_comm,Pi.zero_apply] using he
  have killed : Set.EqOn D (0 : Derivation k A A) (Set.range y) := by
    rintro _ ⟨j,rfl⟩
    exact vanish j
  have kill (c : S) : D (c:A)=0 := Derivation.eqOn_adjoin killed c.property
  apply nz
  funext j
  have dx := derivation_zero_of_algebraic D S kill (MvPolynomial.X j) (basis.isAlgebraic.1 _)
  change v j = 0
  simpa [action,MvPolynomial.pderiv_X,Pi.single_apply,mul_ite] using dx
/-- Complete the specified output rows to the Jacobian of a polynomial
transcendence basis. The completion has a nonzero polynomial determinant. -/
theorem jacobian_completion {k I J : Type} [Field k] [CharZero k] [Fintype J] [DecidableEq J]
    (f : I → MvPolynomial J k) (hf : AlgebraicIndependent k f) :
    ∃ M : Matrix J J (MvPolynomial J k), M.det≠0 ∧ ∃ e : I ↪ J,
      ∀ i j, M (e i) j=MvPolynomial.pderiv j (f i) := by
  classical
  obtain ⟨s,incl,basis⟩ := exists_isTranscendenceBasis_superset hf.coe_range
  let q := Classical.choice (Cardinal.eq.mp (basis.cardinalMk_eq (IsTranscendenceBasis.mvPolynomial J k)))
  let y (j : J) : MvPolynomial J k := (q.symm j).val
  have hy : IsTranscendenceBasis k y := basis.comp_equiv q.symm
  let e : I ↪ J := ⟨fun i => q ⟨f i,incl (Set.mem_range_self i)⟩,by
    intro i j eq
    exact hf.injective (congrArg Subtype.val (q.injective eq))⟩
  have emb (i : I) : y (e i)=f i := by
    change (q.symm (q ⟨f i,incl (Set.mem_range_self i)⟩)).val = _
    rw [Equiv.symm_apply_apply]
  exact ⟨Matrix.of (fun i j : J => MvPolynomial.pderiv j (y i)),basis_jacobian_det_ne_zero y hy,
    e,fun i j => congrArg (MvPolynomial.pderiv j) (emb i)⟩
/-- Some actual scalar specialization has a surjective Jacobian. -/
theorem exists_surjective_jacobian {k I J : Type} [Field k] [CharZero k] [Fintype J]
    (f : I → MvPolynomial J k) (hf : AlgebraicIndependent k f) :
    ∃ x : J → k, Function.Surjective
      (Matrix.of (fun i j => MvPolynomial.eval x (MvPolynomial.pderiv j (f i)))).mulVec := by
  classical
  obtain ⟨M,hd,e,rows⟩ := jacobian_completion f hf
  obtain ⟨x,hx⟩ : ∃ x : J → k, MvPolynomial.eval x M.det ≠ 0 := by
    by_contra! vanishes
    exact hd (MvPolynomial.funext fun x => by rw [vanishes x,map_zero])
  have good : (M.map (MvPolynomial.eval x)).det ≠ 0 := by
    rwa [← RingHom.mapMatrix_apply,← RingHom.map_det]
  have surj := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr good))
  refine ⟨x,?_⟩
  intro b
  let values : J → k := Function.extend e b (fun _ => 0)
  obtain ⟨v,hv⟩ := surj values
  refine ⟨v,funext fun i => ?_⟩
  have row := congrFun hv (e i)
  simpa only [Matrix.mulVec,dotProduct,Matrix.of_apply,Matrix.map_apply,rows,values,
    e.injective.extend_apply] using row
end CriticalHigher.Jacobian
end

section
namespace CriticalHigher.GenericTangent
open MvPolynomial
open Set
open Arxiv.«0805.3777»
open Topology
/-- A polynomial relation among the coordinates vanishes on the whole image.
If the image contains an open set, the only such relation is zero. -/
private lemma independent_of_image_interior {I J : Type} (F : J → MvPolynomial I ℂ)
    (h : (interior (Set.range (fun x : I → ℂ => fun j => eval x (F j)))).Nonempty) :
    AlgebraicIndependent ℂ F := by
  apply algebraicIndependent_iff.mpr
  intro Q hQ
  by_contra hne
  have sub : Set.range (fun x : I → ℂ => fun j => eval x (F j)) ⊆
      {y : J → ℂ | eval y Q=0} := by
    rintro _ ⟨x,rfl⟩
    change eval (fun j => eval x (F j)) Q=0
    rw [← CriticalReduction.eval_substitution F x Q,hQ,map_zero]
  obtain ⟨y,hy⟩ := h
  have bad := interior_mono sub hy
  rw [CriticalReduction.interior_polynomial_zero_locus Q hne] at bad
  exact bad
/-- Contracting one Jacobian row with a variation differentiates each summand
in each of its three factors. The indices may repeat. -/
private lemma trilinear_jacobian_action {I J S : Type} [Fintype I] [Fintype S]
    (a b c : S → J → I) (base v : I → ℂ) (j : J) :
    let F (q : J) : MvPolynomial I ℂ := ∑ t, X (a t q) * (X (b t q) * X (c t q))
    (Matrix.of (fun q i => eval base (pderiv i (F q)))).mulVec v j =
      ∑ t : S, (v (a t j)*(base (b t j)*base (c t j)) +
        base (a t j)*(v (b t j)*base (c t j)) + base (a t j)*(base (b t j)*v (c t j))) := by
  classical
  intro F
  let D (p : MvPolynomial I ℂ) := ∑ i : I, eval base (pderiv i p) * v i
  have var (i : I) : D (X i) = v i := by
    have term (k : I) : eval base (pderiv k (X i : MvPolynomial I ℂ)) * v k =
        if k=i then v i else 0 := by
      by_cases eq : k=i
      · subst k
        simp
      · rw [pderiv_X_of_ne (Ne.symm eq),map_zero,zero_mul,if_neg eq]
    simp only [D,term]
    simp
  have prod (p q : MvPolynomial I ℂ) : D (p*q) = D p * eval base q + eval base p * D q := by
    dsimp only [D]
    rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [pderiv_mul,map_add,map_mul]
    ring
  have sum (f : S → MvPolynomial I ℂ) : D (∑ t, f t) = ∑ t, D (f t) := by
    simp only [D,map_sum,Finset.sum_mul]
    exact Finset.sum_comm
  change D (F j) = _
  dsimp only [F]
  rw [sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [prod,var,map_mul,eval_X]
  ring
/-- A generic complex CP rank gives a spanning tangent at the same number of
summands. The parametrization uses all three vectors of every summand. -/
lemma of_generic {a b n r : ℕ} (h : IsGenericRank [a,b,n] r) :
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin n → ℂ,
      ∀ T : Fin a → Fin b → Fin n → ℂ, ∃ u : Fin r → Fin a → ℂ,
        ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin n → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k)) := by
  classical
  obtain ⟨U,hopen,hdense,hrank⟩ := h
  obtain ⟨E,hE⟩ := CriticalReduction.rectangular_indices a b n
  let P := Fin r × (Fin a ⊕ (Fin b ⊕ Fin n))
  let first (t : Fin r) (q : HolorIndex [a,b,n]) : P := (t,.inl (E q).1)
  let second (t : Fin r) (q : HolorIndex [a,b,n]) : P := (t,.inr (.inl (E q).2.1))
  let third (t : Fin r) (q : HolorIndex [a,b,n]) : P := (t,.inr (.inr (E q).2.2))
  let F (q : HolorIndex [a,b,n]) : MvPolynomial P ℂ :=
    ∑ t : Fin r, X (first t q) * (X (second t q) * X (third t q))
  have covered : U ⊆ Set.range (fun x : P → ℂ => fun q => eval x (F q)) := by
    intro T hT
    obtain ⟨x,y,z,decomp⟩ := CriticalReduction.sum_coordinates E hE T r (hrank T hT).le
    let pack (p : P) := p.2.elim (x p.1) (Sum.elim (y p.1) (z p.1))
    refine ⟨pack,funext fun q => ?_⟩
    simpa only [F,map_sum,map_mul,eval_X,pack,first,second,third,Sum.elim_inl,Sum.elim_inr,mul_assoc] using decomp q
  have independent := independent_of_image_interior F (hdense.nonempty.mono (interior_maximal covered hopen))
  obtain ⟨base,onto⟩ := CriticalHigher.Jacobian.exists_surjective_jacobian F independent
  refine ⟨fun t i => base (t,.inl i), fun t j => base (t,.inr (.inl j)),
    fun t k => base (t,.inr (.inr k)), ?_⟩
  intro T
  obtain ⟨v,hv⟩ := onto (fun q => T (E q).1 (E q).2.1 (E q).2.2)
  refine ⟨fun t i => v (t,.inl i), fun t j => v (t,.inr (.inl j)),
    fun t k => v (t,.inr (.inr k)), ?_⟩
  intro i j k
  let q := E.symm (i,j,k)
  have eq := (congrFun hv q).symm.trans (trilinear_jacobian_action first second third base v q)
  simpa only [first,second,third,q,Equiv.apply_symm_apply] using eq
end CriticalHigher.GenericTangent
end


namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-- Residual endpoints of first dimension four or five. -/
def H1 : Prop :=
  ∀ a b r : ℕ, 4 ≤ a → a ≤ 5 → a ≤ b → 0 < r → r+1 < (a-1)*(b-1) →
    let d := a+b-2
    let N := r*d/(a*b-r)
    b+2 ≤ N → (r-1)*d/(a*b-(r-1)) < N →
    let pencil (u v w : ℕ) := ∃ h m, w=2*h ∧ h*m ≤ r ∧ 2 ≤ m ∧
      m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2)
    let mixed (u v w : ℕ) := ∃ h m s, w=2*h+1 ∧ h*m+s ≤ r ∧ 2 ≤ m ∧
      m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2) ∧
      s ≤ u ∧ s ≤ v ∧ s ≤ r ∧ (u-s)*(v-s) ≤ r-s
    ¬(pencil a b N ∨ pencil b N a ∨ pencil a N b) →
    ¬(mixed a b N ∨ mixed b N a ∨ mixed a N b) →
    IsGenericRank [a,b,N] r

/-- Residual endpoints of first dimension at least six. -/
def H2 : Prop :=
  ∀ a b r : ℕ, 6 ≤ a → a ≤ b → 0 < r → r+1 < (a-1)*(b-1) →
    let d := a+b-2
    let N := r*d/(a*b-r)
    b+2 ≤ N → (r-1)*d/(a*b-(r-1)) < N →
    let pencil (u v w : ℕ) := ∃ h m, w=2*h ∧ h*m ≤ r ∧ 2 ≤ m ∧
      m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2)
    let mixed (u v w : ℕ) := ∃ h m s, w=2*h+1 ∧ h*m+s ≤ r ∧ 2 ≤ m ∧
      m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2) ∧
      s ≤ u ∧ s ≤ v ∧ s ≤ r ∧ (u-s)*(v-s) ≤ r-s
    ¬(pencil a b N ∨ pencil b N a ∨ pencil a N b) →
    ¬(mixed a b N ∨ mixed b N a ∨ mixed a N b) →
    IsGenericRank [a,b,N] r

section Proof

/-- The active points give their rows and columns, and the exterior
rank-one products cover the remaining rectangle. -/
theorem local_singleton {a b s r : ℕ} (ha : s ≤ a) (hb : s ≤ b) (hr : s ≤ r)
    (room : (a-s)*(b-s) ≤ r-s) :
    ∃ x : Fin s → Fin a → ℂ, ∃ y : Fin s → Fin b → ℂ, ∃ z : Fin s → Fin 1 → ℂ,
    ∃ x' : Fin (r-s) → Fin a → ℂ, ∃ y' : Fin (r-s) → Fin b → ℂ,
    ∀ T : Fin a → Fin b → Fin 1 → ℂ,
      ∃ u : Fin s → Fin a → ℂ, ∃ v : Fin s → Fin b → ℂ,
      ∃ w : Fin s → Fin 1 → ℂ, ∃ w' : Fin (r-s) → Fin 1 → ℂ, ∀ i j k,
        T i j k = (∑ t, (u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k))) +
          ∑ t, x' t i*(y' t j*w' t k) := by
  classical
  let x (t : Fin s) (i : Fin a) : ℂ := if Fin.castLE ha t = i then 1 else 0
  let y (t : Fin s) (j : Fin b) : ℂ := if Fin.castLE hb t = j then 1 else 0
  let z (_ : Fin s) (_ : Fin 1) : ℂ := 1
  let Q := (Fin (a-s) × Fin (b-s)) ⊕ Fin (r-s-(a-s)*(b-s))
  let e : Q ≃ Fin (r-s) := Fintype.equivFinOfCardEq (by
    simp only [Q, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega)
  let row (i : Fin (a-s)) : Fin a := ⟨s+i.val, by omega⟩
  let col (j : Fin (b-s)) : Fin b := ⟨s+j.val, by omega⟩
  let x' (t : Fin (r-s)) (i : Fin a) : ℂ :=
    (e.symm t).elim (fun p => if row p.1 = i then 1 else 0) (fun _ => 0)
  let y' (t : Fin (r-s)) (j : Fin b) : ℂ :=
    (e.symm t).elim (fun p => if col p.2 = j then 1 else 0) (fun _ => 0)
  refine ⟨x, y, z, x', y', HigherPencil.augmented_span_of_annihilator _ _ _ _ _ ?_⟩
  intro H rows cols _ ext
  funext i j k
  by_cases hi : i.val < s
  · have e₁ : Fin.castLE ha (⟨i.val, hi⟩ : Fin s) = i := Fin.ext rfl
    have hc := cols ⟨i.val, hi⟩ j
    simp only [x, z, e₁, mul_one, Fin.sum_univ_one, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at hc
    simpa only [Pi.zero_apply, Subsingleton.elim (0 : Fin 1) k] using hc
  by_cases hj : j.val < s
  · have e₂ : Fin.castLE hb (⟨j.val, hj⟩ : Fin s) = j := Fin.ext rfl
    have hc := rows ⟨j.val, hj⟩ i
    simp only [y, z, e₂, mul_one, Fin.sum_univ_one, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at hc
    simpa only [Pi.zero_apply, Subsingleton.elim (0 : Fin 1) k] using hc
  let i₀ : Fin (a-s) := ⟨i.val-s, by omega⟩
  let j₀ : Fin (b-s) := ⟨j.val-s, by omega⟩
  have e₁ : row i₀ = i := Fin.ext (by dsimp [row, i₀]; omega)
  have e₂ : col j₀ = j := Fin.ext (by dsimp [col, j₀]; omega)
  simpa [x', y', e₁, e₂, ite_mul, Finset.sum_ite_eq'] using ext (e (.inl (i₀,j₀))) k

/-- Assemble any number of pencils and one singleton along the third axis. -/
theorem mixed_third (a b h m s r : ℕ) (slots : h*m+s ≤ r)
    (hm : 2 ≤ m) (hma : m ≤ a) (hmb : m ≤ b) (hmr : m ≤ r)
    (hp : 2*(a*b-r) ≤ m*(a+b-2)) (hsa : s ≤ a) (hsb : s ≤ b) (hsr : s ≤ r)
    (hs : (a-s)*(b-s) ≤ r-s) :
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin (2*h+1) → ℂ,
    ∀ T : Fin a → Fin b → Fin (2*h+1) → ℂ,
      ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin (2*h+1) → ℂ,
      ∀ i j k, T i j k = ∑ t, (u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k)) := by
  let width (q : Fin (h+1)) : ℕ := if q.val<h then 2 else 1
  let mark (q : Fin (h+1)) : ℕ := if q.val<h then m else s
  have hwidth : (∑ q, width q) = 2*h+1 := by
    rw [Fin.sum_univ_castSucc]
    simp [width, Nat.mul_comm]
  have hmark : (∑ q, mark q) = h*m+s := by
    rw [Fin.sum_univ_castSucc]
    simp [mark]
  have cover := CriticalHigher.Blocks.different_block_tangent a b (h+1) r width mark
    (hmark.symm ▸ slots)
  rw [hwidth] at cover
  let localProblem (w l : ℕ) : Prop :=
    ∃ x : Fin l → Fin a → ℂ, ∃ y : Fin l → Fin b → ℂ, ∃ z : Fin l → Fin w → ℂ,
      ∃ x' : Fin (r-l) → Fin a → ℂ, ∃ y' : Fin (r-l) → Fin b → ℂ,
      ∀ T : Fin a → Fin b → Fin w → ℂ,
        ∃ u : Fin l → Fin a → ℂ, ∃ v : Fin l → Fin b → ℂ,
        ∃ s : Fin l → Fin w → ℂ, ∃ s' : Fin (r-l) → Fin w → ℂ, ∀ i j k,
          T i j k=(∑ t,(u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*s t k))) +
            ∑ t,x' t i*(y' t j*s' t k)
  have need : ∀ q, localProblem (width q) (mark q) := by
    intro q
    by_cases hq : q.val<h
    · rw [show width q = 2 from if_pos hq, show mark q = m from if_pos hq]
      exact HigherPencil.local_pencil_fin hm hma hmb hmr hp
    · rw [show width q = 1 from if_neg hq, show mark q = s from if_neg hq]
      exact local_singleton hsa hsb hsr hs
  exact cover need

/-- One may use the mixed blocks on any of the three axes. -/
theorem mixed_screen {a b n r : ℕ}
    (screen :
      let mixed (u v w : ℕ) := ∃ h m s, w=2*h+1 ∧ h*m+s ≤ r ∧ 2 ≤ m ∧
        m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2) ∧
        s ≤ u ∧ s ≤ v ∧ s ≤ r ∧ (u-s)*(v-s) ≤ r-s
      mixed a b n ∨ mixed b n a ∨ mixed a n b) :
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin n → ℂ,
    ∀ T : Fin a → Fin b → Fin n → ℂ,
      ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin n → ℂ,
      ∀ i j k, T i j k = ∑ t, (u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k)) := by
  rcases screen with ⟨h,m,s,rfl,hslot,hm,hma,hmb,hmr,hp,hsa,hsb,hsr,hs⟩ |
    ⟨h,m,s,rfl,hslot,hm,hma,hmb,hmr,hp,hsa,hsb,hsr,hs⟩ |
    ⟨h,m,s,rfl,hslot,hm,hma,hmb,hmr,hp,hsa,hsb,hsr,hs⟩
  · exact mixed_third a b h m s r hslot hm hma hmb hmr hp hsa hsb hsr hs
  · exact CriticalHigher.Blocks.tangent_cycle
      (mixed_third b n h m s r hslot hm hma hmb hmr hp hsa hsb hsr hs)
  · exact CriticalHigher.Blocks.tangent_swap_last
      (mixed_third a n h m s r hslot hm hma hmb hmr hp hsa hsb hsr hs)

/-- A family of odd endpoints supplied by one singleton and (5t) pencils. -/
theorem rank_odd_family (t : ℕ) (ht : 1 ≤ t) :
    IsGenericRank [4,6*t+2,10*t+1] (15*t+2) := by
  let b := 6*t+2
  let N := 10*t+1
  let r := 15*t+2
  have ha : 3 ≤ (4 : ℕ) := by decide
  have hab : 4 ≤ b := by dsimp [b]; omega
  have hbn : b ≤ N := by dsimp [b,N]; omega
  have hd : 0 < 4+b-2 := by omega
  have hr : 0 < r := by dsimp [r]; omega
  have hproper : r < 4*b := by dsimp [r,b]; omega
  have hden : 4*b-r = 9*t+6 := by dsimp [b,r]; omega
  have hprev : 4*b-(r-1) = 9*t+7 := by dsimp [b,r]; omega
  have hd' : 4+b-2 = 6*t+4 := by dsimp [b]; omega
  have up : N ≤ r*(4+b-2)/(4*b-r) := by
    rw [hden, hd', Nat.le_div_iff_mul_le (by omega : 0 < 9*t+6)]
    dsimp [N,r]
    nlinarith
  have lo : (r-1)*(4+b-2)/(4*b-(r-1)) < N := by
    rw [hprev, hd', Nat.div_lt_iff_lt_mul (by omega : 0 < 9*t+7)]
    have hr' : r-1 = 15*t+1 := rfl
    rw [hr']
    dsimp [N]
    nlinarith
  have count := (CriticalHigher.count_interval hd hr hproper).mpr ⟨lo,up⟩
  have hsum : (4+b-2)+N = 4+b+N-2 := by omega
  rw [hsum] at count
  have witness := mixed_third 4 b (5*t) 3 2 r
    (by dsimp [r]; omega) (by decide) (by decide) (by omega)
    (by dsimp [r]; omega) (by rw [hden,hd']; omega) (by decide) (by omega)
    (by dsimp [r]; omega) (by dsimp [b,r]; omega)
  have hn : 2*(5*t)+1 = N := by dsimp [N]; omega
  rw [hn] at witness
  exact CriticalLastSlice.TwoPlanes.generic_rank_of_witness ha hab hbn count.symm witness

/-- The family lies in the registered endpoint range and is missed by every
uniform pencil test. -/
theorem odd_family_endpoints (t : ℕ) (ht : 1 ≤ t) :
    let a := 4
    let b := 6*t+2
    let N := 10*t+1
    let r := 15*t+2
    let pencil (u v w : ℕ) := ∃ h m : ℕ, w=2*h ∧ h*m ≤ r ∧ 2 ≤ m ∧
      m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2)
    r+1 < (a-1)*(b-1) ∧ b+2 ≤ N ∧
      (r-1)*(a+b-2)/(a*b-(r-1)) < N ∧ r*(a+b-2)/(a*b-r) = N ∧
      ¬(pencil a b N ∨ pencil b N a ∨ pencil a N b) := by
  intro a b N r pencil
  have hd : a+b-2 = 6*t+4 := by dsimp [a,b]; omega
  have hden : a*b-r = 9*t+6 := by dsimp [a,b,r]; omega
  have hprev : a*b-(r-1) = 9*t+7 := by dsimp [a,b,r]; omega
  have hr' : r-1 = 15*t+1 := rfl
  refine ⟨by dsimp [a,b,r]; omega, by dsimp [b,N]; omega, ?_, ?_, ?_⟩
  · rw [hprev, hd, hr', Nat.div_lt_iff_lt_mul (by omega : 0 < 9*t+7)]
    dsimp [N]
    nlinarith
  · rw [hd, hden]
    apply Nat.le_antisymm
    · apply Nat.lt_succ_iff.mp
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 9*t+6)]
      dsimp [r,N]
      nlinarith
    · rw [Nat.le_div_iff_mul_le (by omega : 0 < 9*t+6)]
      dsimp [r,N]
      nlinarith
  · rintro (⟨h,m,hw,_,_,_,_,_,_⟩ | ⟨h,m,_,_,_,hm,_,_,hP⟩ | ⟨h,m,_,_,_,hm,_,_,hP⟩)
    · dsimp [N] at hw
      omega
    · have he : b+N-2 = 16*t+1 := by dsimp [b,N]; omega
      have hrb : r ≤ b*N := by dsimp [r,b,N]; nlinarith
      have sub := Nat.sub_add_cancel hrb
      have hprod := Nat.mul_le_mul_right (16*t+1) hm
      rw [he] at hP
      have sq : t ≤ t*t := by simpa using Nat.mul_le_mul_left t ht
      dsimp [r,b,N] at sub hprod hP
      nlinarith only [sub,hprod,hP,sq,ht]
    · have hright : a+N-2 = 10*t+3 := by dsimp [a,N]; omega
      have hleft : a*N-r = 25*t+2 := by dsimp [a,N,r]; omega
      rw [hright, hleft] at hP
      have hprod := Nat.mul_le_mul_right (10*t+3) hm
      dsimp [a] at hprod
      omega

/-- The first endpoint of the family. -/
theorem rank_4_8_11 : IsGenericRank [4,8,11] 17 := rank_odd_family 1 (by decide)

theorem criterion_equiv : (H1 ∧ H2) ↔
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  constructor
  · rintro ⟨small,large⟩ a b r ha hab hr level A d N start present pencil unscreened D
    let mixed (u v w : ℕ) := ∃ h m s, w=2*h+1 ∧ h*m+s ≤ r ∧ 2 ≤ m ∧
      m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2) ∧
      s ≤ u ∧ s ≤ v ∧ s ≤ r ∧ (u-s)*(v-s) ≤ r-s
    by_cases h : mixed a b N ∨ mixed b N a ∨ mixed a N b
    · exact CriticalReduction.bounded_of_witness (mixed_screen h)
    · have rank : IsGenericRank [a,b,N] r := by
        by_cases asmall : a ≤ 5
        · exact small a b r ha asmall hab hr level start present unscreened h
        · exact large a b r (by omega) hab hr level start present unscreened h
      exact CriticalReduction.bounded_of_witness (CriticalHigher.GenericTangent.of_generic rank)
  · intro h
    have rank (a b r : ℕ) (ha : 4 ≤ a) (hab : a ≤ b) (hr : 0<r)
        (level : r+1 < (a-1)*(b-1)) :
        let d := a+b-2
        let N := r*d/(a*b-r)
        b+2 ≤ N → (r-1)*d/(a*b-(r-1)) < N →
        let pencil (u v w : ℕ) := ∃ h m, w=2*h ∧ h*m ≤ r ∧ 2 ≤ m ∧
          m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2)
        ¬(pencil a b N ∨ pencil b N a ∨ pencil a N b) → IsGenericRank [a,b,N] r := by
      intro d N hstart present pencil hno
      have hproper := (CriticalHigher.available_normals (by omega : 3 ≤ a) hab level).1
      have hcount := (CriticalHigher.count_interval (by dsimp [d]; omega : 0<d) hr hproper).mpr
        ⟨present, show N ≤ r*d/(a*b-r) from le_rfl⟩
      have count : r = a*b*N ⌈/⌉ (a+b+N-2) := by
        have hd : d+N = a+b+N-2 := by dsimp [d]; omega
        rw [hd] at hcount
        exact hcount.symm
      obtain ⟨x,y,z,witness⟩ := h a b r ha hab hr level hstart present hno
      exact CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by omega) hab (by omega) count
        ⟨fun t i => (x t i).val, fun t j => (y t j).val, fun t k => (z t k).val, witness⟩
    constructor
    · intro a b r ha _ hab hr level d N hstart present pencil mixed hp _
      exact rank a b r ha hab hr level hstart present hp
    · intro a b r ha hab hr level d N hstart present pencil mixed hp _
      exact rank a b r (by omega) hab hr level hstart present hp

theorem main : H1 → H2 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 => criterion_equiv.mp ⟨h1,h2⟩

end Proof

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
