import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H1_R2

/-!
# The exceptional ordinary marking for complex tensor rank

The `CriticalExtreme` completion below is retained verbatim from mattdorman's
accepted proof in PR #22605,
`proofs/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H3.R1.H2.R1.H1.lean`,
Git blob 37250556f254f7b2cfe1e87e3203990bfee4546f.
The shared constructions preceding it are provided by the registered immediate
parent (PR #22377). Credit: @mattdorman.

The final adapter specializes `extreme_marked_batch` to a >= 5 and identifies
the registered half-sum count with 2*a-1. No new mathematical assumption is used.
-/

namespace CriticalExtreme

open MvPolynomial

/-- A left inverse at one point gives a polynomial sufficient for injectivity at other points. -/
private lemma rank_polynomial {I J V : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J (MvPolynomial V ℂ)) (p : V → ℂ) (hi : Function.Injective (M.map (eval p)).mulVec) :
    ∃ Q : MvPolynomial V ℂ, Q≠0 ∧ ∀ u : V → ℂ, eval u Q≠0 → Function.Injective (M.map (eval u)).mulVec := by
  classical
  let A := M.map (eval p)
  obtain ⟨L,hL⟩ := A.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let B := LinearMap.toMatrix' L
  have left : B*A=1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_one]
    change (Matrix.toLin' (LinearMap.toMatrix' L)).comp A.mulVecLin=LinearMap.id
    rw [Matrix.toLin'_toMatrix']
    exact hL
  let P := B.map (MvPolynomial.C : ℂ →+* MvPolynomial V ℂ)
  have spec (u : V → ℂ) : eval u (P*M).det = (B*M.map (eval u)).det := by
    have hP : P.map (eval u)=B := by ext; simp [P,Matrix.map_apply]
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,hP]
  have one : eval p (P*M).det=1 := (spec p).trans ((congrArg Matrix.det left).trans Matrix.det_one)
  refine ⟨(P*M).det,fun h => zero_ne_one (by simpa only [h,map_zero] using one),?_⟩
  intro u hu
  have nz : (B*M.map (eval u)).det≠0 := (spec u) ▸ hu
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr nz))
  intro x y he
  apply hinj
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,he]

/-- Independence of the old normal spaces holds off a polynomial
hypersurface in the shared factor coordinates. -/
private lemma old_polynomial {A B P Q : Type*} [Fintype A] [Fintype B] [Fintype P] [Fintype Q]
    (e : Q ↪ P) (one : ∃ x : P → A → ℂ, ∃ y : P → B → ℂ, ∀ H : Q → A×B → ℂ,
      (∀ t s, (∑ ij, (x s ij.1*y s ij.2)*H t ij)=0) →
      (∀ t i, (∑ j, y (e t) j*H t (i,j))=0) → (∀ t j, (∑ i, x (e t) i*H t (i,j))=0) →
      (∑ t,H t)=0 → H=0) :
    ∃ C : MvPolynomial (P × (A ⊕ B)) ℂ, C≠0 ∧ ∀ p, eval p C≠0 →
      ∀ H : Q → A×B → ℂ,
        (∀ t s, (∑ ij, (p (s,.inl ij.1)*p (s,.inr ij.2))*H t ij)=0) →
        (∀ t i, (∑ j, p (e t,.inr j)*H t (i,j))=0) →
        (∀ t j, (∑ i, p (e t,.inl i)*H t (i,j))=0) → (∑ t,H t)=0 → H=0 := by
  classical
  let V := P × (A ⊕ B)
  let Row := (Q × (P ⊕ (A ⊕ B))) ⊕ (A × B)
  let Col := Q × (A × B)
  let M : Matrix Row Col (MvPolynomial V ℂ) := fun row col => row.elim
    (fun te => if col.1=te.1 then te.2.elim
      (fun s => X (s,.inl col.2.1)*X (s,.inr col.2.2))
      (Sum.elim (fun i => if col.2.1=i then X (e te.1,.inr col.2.2) else 0)
        (fun j => if col.2.2=j then X (e te.1,.inl col.2.1) else 0)) else 0)
    (fun ij => if col.2=ij then 1 else 0)
  let D (x : P → A → ℂ) (y : P → B → ℂ) : Prop := ∀ H : Q → A×B → ℂ,
      (∀ t s, (∑ ij : A×B, (x s ij.1*y s ij.2)*H t ij)=0) →
      (∀ t i, (∑ j, y (e t) j*H t (i,j))=0) → (∀ t j, (∑ i, x (e t) i*H t (i,j))=0) →
      (∑ t,H t)=0 → H=0
  have action (p : V → ℂ) : Function.Injective (M.map (eval p)).mulVec ↔
      D (fun s i => p (s,.inl i)) (fun s j => p (s,.inr j)) := by
    apply LastSliceBatch.stack_injective_iff e (fun s i => p (s,.inl i)) (fun s j => p (s,.inr j))
    intro row col
    change eval p (M row col) = _
    rcases row with ⟨t,s|i|j⟩|ij <;> rcases col with ⟨l,u,v⟩
    · by_cases ht : l=t <;> simp [M,ht]
    · by_cases ht : l=t <;> by_cases hi : u=i <;> simp [M,ht,hi]
    · by_cases ht : l=t <;> by_cases hj : v=j <;> simp [M,ht,hj]
    · by_cases he : (u,v)=ij <;> simp [M,he]
  obtain ⟨x,y,h⟩ := one
  let w (p : V) := p.2.elim (x p.1) (y p.1)
  obtain ⟨C,nz,works⟩ := rank_polynomial M w ((action w).mpr h)
  exact ⟨C,nz,fun p hp => (action p).mp (works p hp)⟩

/-- The single marked normal becomes zero after pinning one entry exactly
when the sampled products, marked arms and pinned entry separate forms. -/
private lemma pin_polynomial {A B P : Type*} [Fintype A] [Fintype B] [Fintype P]
    (s₀ : P) (pin : A×B) (one : ∃ x : P → A → ℂ, ∃ y : P → B → ℂ, ∀ H : A×B → ℂ,
      (∀ s, (∑ ij, (x s ij.1*y s ij.2)*H ij)=0) →
      (∀ i, (∑ j, y s₀ j*H (i,j))=0) → (∀ j, (∑ i, x s₀ i*H (i,j))=0) → H pin=0 → H=0) :
    ∃ C : MvPolynomial (P × (A ⊕ B)) ℂ, C≠0 ∧ ∀ p, eval p C≠0 →
      ∀ H : A×B → ℂ, (∀ s, (∑ ij, (p (s,.inl ij.1)*p (s,.inr ij.2))*H ij)=0) →
        (∀ i, (∑ j, p (s₀,.inr j)*H (i,j))=0) →
        (∀ j, (∑ i, p (s₀,.inl i)*H (i,j))=0) → H pin=0 → H=0 := by
  classical
  let V := P × (A ⊕ B)
  let Row := P ⊕ (A ⊕ (B ⊕ Unit))
  let M : Matrix Row (A×B) (MvPolynomial V ℂ) := fun r ij => r.elim
    (fun s => X (s,.inl ij.1)*X (s,.inr ij.2))
    (Sum.elim (fun i => if ij.1=i then X (s₀,.inr ij.2) else 0)
      (Sum.elim (fun j => if ij.2=j then X (s₀,.inl ij.1) else 0)
        (fun _ => if ij=pin then 1 else 0)))
  let null (p : V → ℂ) := ∀ H : A×B → ℂ, (∀ s, (∑ ij, (p (s,.inl ij.1)*p (s,.inr ij.2))*H ij)=0) →
    (∀ i, (∑ j, p (s₀,.inr j)*H (i,j))=0) → (∀ j, (∑ i, p (s₀,.inl i)*H (i,j))=0) → H pin=0 → H=0
  have action (p : V → ℂ) : Function.Injective (M.map (eval p)).mulVec ↔ null p := by
    let N := M.map (eval p)
    have outer (s : P) (H : A×B → ℂ) :
        N.mulVec H (.inl s)=(∑ ij, (p (s,.inl ij.1)*p (s,.inr ij.2))*H ij) := by
      apply Finset.sum_congr rfl
      intro ij _
      change (eval p (M (.inl s) ij))*H ij=_
      rw [show M (.inl s) ij=X (s,.inl ij.1)*X (s,.inr ij.2) from rfl,map_mul,eval_X,eval_X]
    have row (i : A) (H : A×B → ℂ) : N.mulVec H (.inr (.inl i))=(∑ j, p (s₀,.inr j)*H (i,j)) := by
      change (∑ ij : A×B, eval p (if ij.1=i then X (s₀,.inr ij.2) else 0)*H ij)=_
      rw [Fintype.sum_prod_type]
      simp [apply_ite,ite_mul,Finset.sum_ite_irrel]
    have col (j : B) (H : A×B → ℂ) : N.mulVec H (.inr (.inr (.inl j)))=(∑ i, p (s₀,.inl i)*H (i,j)) := by
      change (∑ ij : A×B, eval p (if ij.2=j then X (s₀,.inl ij.1) else 0)*H ij)=_
      rw [Fintype.sum_prod_type]
      simp [apply_ite,ite_mul]
    have entry (H : A×B → ℂ) : N.mulVec H (.inr (.inr (.inr ())))=H pin := by
      change (∑ ij, eval p (if ij=pin then 1 else 0)*H ij)=_
      simp [apply_ite,ite_mul]
    change Function.Injective N.mulVecLin ↔ _
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    constructor
    · intro drop H pr le ri val
      apply drop H
      funext r
      rcases r with s|i|j|⟨⟩
      · exact (outer s H).trans (pr s)
      · exact (row i H).trans (le i)
      · exact (col j H).trans (ri j)
      · exact (entry H).trans val
    · intro cert H vanish
      exact cert H (fun s => (outer s H).symm.trans (congrFun vanish _))
        (fun i => (row i H).symm.trans (congrFun vanish _))
        (fun j => (col j H).symm.trans (congrFun vanish _)) ((entry H).symm.trans (congrFun vanish _))
  obtain ⟨x,y,h⟩ := one
  let w (p : V) := p.2.elim (x p.1) (y p.1)
  obtain ⟨C,nz,works⟩ := rank_polynomial M w ((action w).mpr h)
  exact ⟨C,nz,fun p hp => (action p).mp (works p hp)⟩

end CriticalExtreme

namespace CriticalExtreme

open MvPolynomial

/-- Put the distinguished product at the last row and column and place the
other products in every old coordinate except one. A normal left after both
marked arms is completely determined by that missing coordinate. -/
private lemma one_coordinate_free (d e : ℕ) (s₀ : Fin (d*e)) :
    ∃ pin : Fin (d+1) × Fin (e+1),
    ∃ x : Fin (d*e) → Fin (d+1) → ℂ, ∃ y : Fin (d*e) → Fin (e+1) → ℂ,
      ∀ H : Fin (d+1) × Fin (e+1) → ℂ, (∀ s, (∑ ij, (x s ij.1*y s ij.2)*H ij)=0) →
        (∀ i, (∑ j, y s₀ j*H (i,j))=0) → (∀ j, (∑ i, x s₀ i*H (i,j))=0) →
        H pin=0 → H=0 := by
  classical
  let pos : Fin (d*e) ≃ Fin d × Fin e := finProdFinEquiv.symm
  let a (s : Fin (d*e)) := if s=s₀ then Fin.last d else (pos s).1.castSucc
  let b (s : Fin (d*e)) := if s=s₀ then Fin.last e else (pos s).2.castSucc
  let x (s : Fin (d*e)) : Fin (d+1) → ℂ := Pi.single (a s) 1
  let y (s : Fin (d*e)) : Fin (e+1) → ℂ := Pi.single (b s) 1
  refine ⟨((pos s₀).1.castSucc,(pos s₀).2.castSucc),x,y,?_⟩
  intro H products rows cols pinned
  have val (s : Fin (d*e)) : H (a s,b s)=0 := by
    simpa [x,y,Fintype.sum_prod_type,Pi.single_apply,ite_mul,mul_ite,Finset.sum_ite_irrel] using products s
  have lastRow (j : Fin (e+1)) : H (Fin.last d,j)=0 := by
    simpa [x,a,Pi.single_apply,ite_mul] using cols j
  have lastCol (i : Fin (d+1)) : H (i,Fin.last e)=0 := by
    simpa [y,b,Pi.single_apply,ite_mul] using rows i
  have old (i : Fin d) (j : Fin e) : H (i.castSucc,j.castSucc)=0 := by
    let s := pos.symm (i,j)
    have loc : pos s=(i,j) := pos.apply_symm_apply _
    by_cases h : s=s₀
    · rwa [← h,loc] at pinned
    · simpa only [a,b,if_neg h,loc] using val s
  funext ⟨i,j⟩
  exact Fin.lastCases (lastRow j) (fun i => Fin.lastCases (lastCol i.castSucc) (old i) j) i

/-- A nonzero coordinate in every vector and nonzero two-coordinate minors
keep all the corresponding projective directions distinct. -/
private lemma projective_polynomial {P I V : Type*} [Fintype P] (coord : P → I → V)
    (i₀ i₁ : I) (p₀ : V → ℂ) (one : ∀ t, p₀ (coord t i₀)=1)
    (different : Function.Injective (fun t => p₀ (coord t i₁))) :
    ∃ C : MvPolynomial V ℂ, C≠0 ∧ ∀ p : V → ℂ, eval p C≠0 →
      (∀ t, (fun i => p (coord t i))≠0) ∧
      ∀ t s, t≠s → ∀ c : ℂ, (fun i => p (coord t i))≠c • (fun i => p (coord s i)) := by
  classical
  let U := {ts : P×P // ts.1≠ts.2}
  let delta (z : U) : MvPolynomial V ℂ :=
    X (coord z.val.1 i₀)*X (coord z.val.2 i₁)-X (coord z.val.1 i₁)*X (coord z.val.2 i₀)
  let C : MvPolynomial V ℂ := (∏ t : P, X (coord t i₀))*(∏ z : U, delta z)
  have goodDelta (z : U) : eval p₀ (delta z) ≠ 0 := by
    simp only [delta,map_sub,map_mul,eval_X,one,one_mul,mul_one]
    exact sub_ne_zero.mpr (different.ne (Ne.symm z.property))
  have nonzero : eval p₀ C≠0 := by
    simp only [C,map_mul,map_prod,eval_X,one,Finset.prod_const_one,one_mul]
    exact Finset.prod_ne_zero_iff.mpr fun z _ => goodDelta z
  refine ⟨C,fun h => nonzero (by rw [h,map_zero]),?_⟩
  intro p hp
  simp only [C,map_mul,map_prod,eval_X] at hp
  obtain ⟨lead,pairs⟩ := mul_ne_zero_iff.mp hp
  refine ⟨fun t ht => Finset.prod_ne_zero_iff.mp lead t (Finset.mem_univ _) (congrFun ht i₀),?_⟩
  intro t s hts c eq
  apply Finset.prod_ne_zero_iff.mp pairs (⟨(t,s),hts⟩ : U) (Finset.mem_univ _)
  have h₀ : p (coord t i₀)=c*p (coord s i₀) := congrFun eq i₀
  have h₁ : p (coord t i₁)=c*p (coord s i₁) := congrFun eq i₁
  simp only [delta,map_sub,map_mul,eval_X,h₀,h₁]
  ring

end CriticalExtreme

namespace CriticalExtreme

open MvPolynomial

/-- A direct family may be extended by one marked point at the cost of
pinning a single coefficient of its normal. All marked vectors can be
chosen projectively distinct on both axes. -/
private lemma prepare_one_more {d e m : ℕ} (hd : 0<d) (he : 0<e) (room : m<d*e)
    (old : ∃ mark : Fin m ↪ Fin (d*e), ∃ x : Fin (d*e) → Fin (d+1) → ℂ,
      ∃ y : Fin (d*e) → Fin (e+1) → ℂ, ∀ H : Fin m → Fin (d+1) × Fin (e+1) → ℂ,
        (∀ t s, (∑ ij, (x s ij.1*y s ij.2)*H t ij)=0) →
        (∀ t i, (∑ j, y (mark t) j*H t (i,j))=0) →
        (∀ t j, (∑ i, x (mark t) i*H t (i,j))=0) → (∑ t,H t)=0 → H=0) :
    ∃ first : Fin (m+1) ↪ Fin (d*e), ∃ x : Fin (d*e) → Fin (d+1) → ℂ,
    ∃ y : Fin (d*e) → Fin (e+1) → ℂ, ∃ t₀ : Fin (m+1), ∃ ij₀ : Fin (d+1) × Fin (e+1),
      (∀ t, x (first t)≠0) ∧ (∀ t s, t≠s → ∀ c : ℂ, x (first t)≠c • x (first s)) ∧
      (∀ t, y (first t)≠0) ∧ (∀ t s, t≠s → ∀ c : ℂ, y (first t)≠c • y (first s)) ∧
      ∀ H : Fin (m+1) → Fin (d+1) × Fin (e+1) → ℂ,
        (∀ t s, (∑ ij, (x s ij.1*y s ij.2)*H t ij)=0) →
        (∀ t i, (∑ j, y (first t) j*H t (i,j))=0) →
        (∀ t j, (∑ i, x (first t) i*H t (i,j))=0) →
        (∑ t,H t)=0 → H t₀ ij₀=0 → H=0 := by
  classical
  obtain ⟨mark,initial⟩ := old
  obtain ⟨s₀,unused⟩ : ∃ s : Fin (d*e), s ∉ Set.range mark := by
    by_contra! all
    have onto : Function.Surjective mark := all
    have bad := Fintype.card_le_of_surjective mark onto
    simp only [Fintype.card_fin] at bad
    omega
  let first : Fin (m+1) ↪ Fin (d*e) := Fin.Embedding.cons mark unused
  have newLabel : first 0=s₀ := rfl
  have oldLabel (i : Fin m) : first i.succ=mark i := rfl
  obtain ⟨P,Pnz,oldGood⟩ := old_polynomial mark initial
  obtain ⟨ij₀,extra⟩ := one_coordinate_free d e s₀
  obtain ⟨Q,Qnz,pinGood⟩ := pin_polynomial s₀ ij₀ extra
  let V := Fin (d*e) × (Fin (d+1) ⊕ Fin (e+1))
  let xi (s : Fin (d*e)) (i : Fin (d+1)) : V := (s,.inl i)
  let yi (s : Fin (d*e)) (j : Fin (e+1)) : V := (s,.inr j)
  let i₁ : Fin (d+1) := ⟨1,by omega⟩
  let j₁ : Fin (e+1) := ⟨1,by omega⟩
  let test (q : V) : ℂ := q.2.elim (fun i => if i.val=0 then 1 else (q.1.val : ℂ))
    (fun j => if j.val=0 then 1 else (q.1.val : ℂ))
  have inj : Function.Injective (fun (s : Fin (d*e)) => (s.val : ℂ)) :=
    fun _ _ h => Fin.ext (Nat.cast_injective h)
  obtain ⟨S,Snz,xGood⟩ := projective_polynomial xi 0 i₁ test (fun _ => by simp [test,xi]) (by
    simpa [test,xi,i₁] using inj)
  obtain ⟨T,Tnz,yGood⟩ := projective_polynomial yi 0 j₁ test (fun _ => by simp [test,yi]) (by
    simpa [test,yi,j₁] using inj)
  obtain ⟨p,hp⟩ : ∃ p : V → ℂ, eval p (P*Q*S*T)≠0 := by
    by_contra! vanish
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero Pnz Qnz) Snz) Tnz)
      (MvPolynomial.funext fun p => by rw [vanish p,map_zero])
  simp only [map_mul,mul_ne_zero_iff] at hp
  obtain ⟨⟨⟨pP,pQ⟩,pS⟩,pT⟩ := hp
  obtain ⟨xn,xd⟩ := xGood p pS
  obtain ⟨yn,yd⟩ := yGood p pT
  let x (s : Fin (d*e)) (i : Fin (d+1)) := p (xi s i)
  let y (s : Fin (d*e)) (j : Fin (e+1)) := p (yi s j)
  refine ⟨first,x,y,0,ij₀,fun t => xn (first t),
    fun t s h => xd (first t) (first s) (fun z => h (first.injective z)),
    fun t => yn (first t),fun t s h => yd (first t) (first s) (fun z => h (first.injective z)),?_⟩
  intro H products rows cols total pinned
  have zero₀ := pinGood p pQ (H 0) (products 0)
    (fun i => by simpa only [newLabel,y,yi] using rows 0 i)
    (fun j => by simpa only [newLabel,x,xi] using cols 0 j) pinned
  have sumOld : (∑ t : Fin m, H t.succ)=0 := by
    rwa [Fin.sum_univ_succ,zero₀,zero_add] at total
  have zeroOld := oldGood p pP (fun t : Fin m => H t.succ) (fun t => products t.succ)
    (fun t i => by simpa only [oldLabel,y,yi] using rows t.succ i)
    (fun t j => by simpa only [oldLabel,x,xi] using cols t.succ j) sumOld
  funext t
  change H t=0
  exact Fin.cases zero₀ (fun j => congrFun zeroOld j) t

/-- On the short rectangular core, the ordinary relation space for all
`2a-1` selected points is detected by one prescribed scalar entry. -/
lemma pinned_core (a : ℕ) (ha : 5 ≤ a) :
    let p := (a-2)*(a-1)
    let m := 2*a-1
    ∃ first : Fin m ↪ Fin p, ∃ x : Fin p → Fin (a-1) → ℂ, ∃ y : Fin p → Fin a → ℂ,
    ∃ t₀ : Fin m, ∃ ij₀ : Fin (a-1) × Fin a,
      (∀ t, x (first t)≠0) ∧ (∀ t s, t≠s → ∀ c : ℂ, x (first t)≠c • x (first s)) ∧
      (∀ t, y (first t)≠0) ∧ (∀ t s, t≠s → ∀ c : ℂ, y (first t)≠c • y (first s)) ∧
      ∀ H : Fin m → Fin (a-1) × Fin a → ℂ,
        (∀ t s, (∑ ij, (x s ij.1*y s ij.2)*H t ij)=0) →
        (∀ t i, (∑ j, y (first t) j*H t (i,j))=0) →
        (∀ t j, (∑ i, x (first t) i*H t (i,j))=0) →
        (∑ t,H t)=0 → H t₀ ij₀=0 → H=0 := by
  obtain ⟨k,rfl⟩ : ∃ k, a=k+5 := ⟨a-5,by omega⟩
  dsimp only
  rw [show 2*(k+5)-1=2*(k+4)+1 by omega]
  apply prepare_one_more (d:=k+3) (e:=k+4) (m:=2*(k+4)) (by omega) (by omega)
    (by nlinarith only [Nat.zero_le k,Nat.zero_le (k*k)])
  obtain ⟨mark,x,y,direct,_,_⟩ := LastSliceTwo.exists_finite_batch_separated
    (a:=k+4) (b:=k+5) (m:=2*(k+4)) (by omega) (by omega) (by omega) (by omega)
  exact ⟨mark,x,y,direct⟩

end CriticalExtreme

namespace CriticalLastSlice.TwoPlanes

/-- Restriction to a basis of a hyperplane, together with one transverse
value, determines a linear form on the enlarged row. -/
theorem tilted_row_iff {K V J : Type*} [Field K] [AddCommGroup V] [Module K V]
    (h ell g : V →ₗ[K] K) (B : Module.Basis J K h.ker) (y : V) (hy : h y ≠ 0) (c : K) :
    (g y = 0 ∧ ∀ j, g (B j : V) = -c*ell (B j : V)) ↔
      g = (-c) • ell + (c*ell y / h y) • h := by
  constructor
  · rintro ⟨gy,gb⟩
    let L : h.ker →ₗ[K] K := (g + c • ell).comp h.ker.subtype
    have hz : L = 0 := B.ext fun j => by
      change g (B j : V) + c*ell (B j : V) = 0
      rw [gb]
      ring
    ext p
    let q := p - (h p / h y) • y
    have hq : q ∈ h.ker := by
      change h (p - (h p/h y) • y) = 0
      rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hy,sub_self]
    have eq : g q + c*ell q = 0 := LinearMap.congr_fun hz ⟨q,hq⟩
    simp only [q,map_sub,map_smul,smul_eq_mul,gy,mul_zero,sub_zero,div_eq_mul_inv] at eq
    change g p = -c*ell p + (c*ell y / h y)*h p
    rw [div_eq_mul_inv]
    linear_combination eq
  · rintro rfl
    constructor
    · change -c*ell y + (c*ell y / h y)*h y = 0
      rw [div_mul_cancel₀ _ hy]
      ring
    · intro j
      have hb := (B j).property
      change h (B j : V) = 0 at hb
      change -c*ell (B j : V) + (c*ell y / h y)*h (B j : V) = _
      rw [hb,mul_zero,add_zero]

/-- Every bilinear form on the extended first factor has this unique
decomposition into its old rows and its last row. -/
theorem tilted_form_decompose {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] (H : (U × K) →ₗ[K] (V →ₗ[K] K)) (x : U) (a : K) :
    H (x,a) = H (x,0) + a • H (0,1) := by
  have split : (x,a) = (x,0) + a • ((0,1) : U × K) := by ext <;> simp
  rw [split,map_add,map_smul]

/-- Conversely all pairs of old rows and a last row admit a linear lift. -/
theorem tilted_form_exists {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] (F : U →ₗ[K] (V →ₗ[K] K)) (g : V →ₗ[K] K) :
    ∃ H : (U × K) →ₗ[K] (V →ₗ[K] K), ∀ p, H p = F p.1 + p.2 • g := by
  refine ⟨F.comp (LinearMap.fst K U K) + (LinearMap.snd K U K).smulRight g,?_⟩
  intro p
  rfl

/-- After extending the first factor by one coordinate, sample a basis of
the right hyperplane against the new row. Tilt just its distinguished
basis product by u. At each old marked point the normal has a unique
possible last row, recovered by a divided evaluation. -/
theorem tilted_normal_iff {K U V I J : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [DecidableEq J]
    (x : I → U) (y : I → V) (t : I) (h ell : V →ₗ[K] K) (B : Module.Basis J K h.ker)
    (j₀ : J) (dual : ∀ j, ell (B j : V) = if j=j₀ then 1 else 0)
    (hy : h (y t) ≠ 0) (u : U) (F : U →ₗ[K] (V →ₗ[K] K)) (g : V →ₗ[K] K) :
    let X : I ⊕ J → U × K := Sum.elim (fun i => (x i,0)) (fun j => ((if j=j₀ then u else 0),1))
    let Y : I ⊕ J → V := Sum.elim y (fun j => (B j : V))
    let b := fun (p : U × K) (v : V) => F p.1 v + p.2*g v
    ((∀ i, b (X i) (Y i) = 0) ∧ (∀ p, b p (y t) = 0) ∧ (∀ v, b (x t,0) v = 0)) ↔
      (∀ i, F (x i) (y i) = 0) ∧ (∀ p, F p (y t) = 0) ∧ (∀ v, F (x t) v = 0) ∧
      g = (-(F u (B j₀ : V))) • ell + (F u (B j₀ : V)*ell (y t)/h (y t)) • h := by
  intro X Y b
  let c := F u (B j₀ : V)
  have split (j : J) :
      b (X (.inr j)) (Y (.inr j))=0 ↔ g (B j : V) = -c*ell (B j : V) := by
    by_cases atZero : j=j₀
    · subst j
      simp [X,Y,b,dual,c]
      constructor <;> intro eq <;> linear_combination eq
    · simp [X,Y,b,atZero,dual]
  constructor
  · rintro ⟨points,atY,atX⟩
    refine ⟨fun i => by simpa [X,Y,b] using points (.inl i),
      fun p => by simpa [b] using atY (p,0), fun v => by simpa [b] using atX v,?_⟩
    apply (tilted_row_iff h ell g B (y t) hy c).mp
    exact ⟨by simpa [b] using atY (0,1),fun j => (split j).mp (points (.inr j))⟩
  · rintro ⟨points,atY,atX,row⟩
    obtain ⟨gy,gb⟩ := (tilted_row_iff h ell g B (y t) hy c).mpr row
    refine ⟨?_,?_,?_⟩
    · rintro (i|j)
      · simpa only [X,Y,b,Sum.elim_inl,zero_mul,add_zero] using points i
      · exact (split j).mpr (gb j)
    · intro p
      simp [b,atY,gy]
    · intro v
      simp [b,atX]

/-- On an old relation, the entire sum of new rows is a scalar multiple
of h. Its coefficient is the divided evaluation of the tilted sample. -/
theorem tilted_bottom_sum {K U V T : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [Fintype T] (h ell : V →ₗ[K] K) (u : U) (z : V)
    (y : T → V) (F : T → U →ₗ[K] (V →ₗ[K] K)) (g : T → V →ₗ[K] K) (w : T → K)
    (row : ∀ t, g t = (-(F t u z)) • ell + (F t u z*ell (y t)/h (y t)) • h)
    (old : ∑ t, w t • F t = 0) :
    (∑ t, w t • g t) = (∑ t, w t * (F t u z*ell (y t)/h (y t))) • h := by
  have cancel : ∑ t, w t * F t u z = 0 := by
    have he := LinearMap.congr_fun (LinearMap.congr_fun old u) z
    simpa only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.zero_apply] using he
  calc
    _ = ∑ t, ((-(w t*F t u z)) • ell + (w t*(F t u z*ell (y t)/h (y t))) • h) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [row t,smul_add,smul_smul,smul_smul,mul_neg]
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_smul,← Finset.sum_smul,Finset.sum_neg_distrib,cancel,
        neg_zero,zero_smul,zero_add]

/-- Restoring the last row imposes precisely one extra scalar equation on
a weighted relation between the marked old normals. -/
theorem tilted_relations_iff {K U V T : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [Fintype T] (h ell : V →ₗ[K] K) (hh : h ≠ 0)
    (u : U) (z : V) (y : T → V) (F : T → U →ₗ[K] (V →ₗ[K] K)) (g : T → V →ₗ[K] K) (w : T → K)
    (row : ∀ t, g t = (-(F t u z)) • ell + (F t u z*ell (y t)/h (y t)) • h) :
    ((∑ t, w t • F t) = 0 ∧ (∑ t, w t • g t) = 0) ↔
      ((∑ t, w t • F t) = 0 ∧ ∑ t, w t * (F t u z*ell (y t)/h (y t)) = 0) := by
  constructor
  · rintro ⟨old,bot⟩
    rw [tilted_bottom_sum h ell u z y F g w row old] at bot
    exact ⟨old,(smul_eq_zero.mp bot).resolve_right hh⟩
  · rintro ⟨old,value⟩
    exact ⟨old,(tilted_bottom_sum h ell u z y F g w row old).trans (by rw [value,zero_smul])⟩

theorem tilted_unweighted_iff {K U V T : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [Fintype T] (h ell : V →ₗ[K] K) (hh : h ≠ 0)
    (u : U) (z : V) (y : T → V) (F : T → U →ₗ[K] (V →ₗ[K] K)) (g : T → V →ₗ[K] K)
    (row : ∀ t, g t = (-(F t u z)) • ell + (F t u z*ell (y t)/h (y t)) • h) :
    ((∑ t, F t) = 0 ∧ (∑ t, g t) = 0) ↔
      ((∑ t, F t) = 0 ∧ ∑ t, F t u z*ell (y t)/h (y t) = 0) := by
  simpa only [one_smul,one_mul] using tilted_relations_iff h ell hh u z y F g (fun _ => 1) row

end CriticalLastSlice.TwoPlanes

namespace CriticalLastSlice.TwoPlanes

/-- A prescribed z in the hyperplane and a linear form taking value one
there extend to a basis of the hyperplane with exactly the required
Kronecker evaluations. The number of new samples is dim(V) minus one. -/
theorem tilted_adapted_basis {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (h ell : V →ₗ[K] K) (hh : h ≠ 0)
    (z : V) (hz : h z = 0) (unit : ell z = 1) :
    ∃ (B : Module.Basis (Fin (Module.finrank K V - 1)) K h.ker) (j₀ : Fin (Module.finrank K V - 1)),
      (B j₀ : V) = z ∧ (∀ j, ell (B j : V) = if j=j₀ then 1 else 0) := by
  classical
  let z₀ : h.ker := ⟨z,hz⟩
  let l := ell.comp h.ker.subtype
  have lz : l z₀=1 := unit
  have nonzero : l≠0 := by
    intro eq
    rw [eq,LinearMap.zero_apply] at lz
    exact zero_ne_one lz
  let lift : K × l.ker →ₗ[K] h.ker := (LinearMap.fst K K l.ker).smulRight z₀ +
      l.ker.subtype.comp (LinearMap.snd K K l.ker)
  have act (p : K × l.ker) : lift p = p.1 • z₀ + (p.2 : h.ker) := rfl
  have left (p : K × l.ker) : l (lift p) = p.1 := by
    rw [act,map_add,map_smul,smul_eq_mul,lz,mul_one,LinearMap.mem_ker.mp p.2.property,add_zero]
  have inj : Function.Injective lift := by
    intro p q eq
    have h1 := (left p).symm.trans ((congrArg l eq).trans (left q))
    refine Prod.ext h1 (Subtype.ext ?_)
    rw [act,act,h1] at eq
    exact add_left_cancel eq
  have sur : Function.Surjective lift := by
    intro w
    have hk : w - l w • z₀ ∈ l.ker := by
      rw [LinearMap.mem_ker,map_sub,map_smul,smul_eq_mul,lz,mul_one,sub_self]
    exact ⟨(l w, ⟨_,hk⟩),(act _).trans (by simp)⟩
  let E := LinearEquiv.ofBijective lift ⟨inj,sur⟩
  let bp := Module.Basis.singleton Unit K
  let bq := Module.finBasis K l.ker
  let b₀ := (bp.prod bq).map E
  let j₁ : Unit ⊕ Fin (Module.finrank K l.ker) := .inl ()
  have zval : b₀ j₁ = z₀ := by
    rw [show b₀ j₁ = lift ((bp.prod bq) (.inl ())) from rfl,act]
    simp [bp]
  have dval (j : Unit ⊕ Fin (Module.finrank K l.ker)) :
      l (b₀ j) = if j=j₁ then 1 else 0 := by
    change l (lift ((bp.prod bq) j)) = _
    rw [left]
    rcases j with a|b <;> simp [bp,j₁]
  have dim1 := Module.Dual.finrank_ker_add_one_of_ne_zero nonzero
  have dim2 := Module.Dual.finrank_ker_add_one_of_ne_zero hh
  let ids : (Unit ⊕ Fin (Module.finrank K l.ker)) ≃ Fin (Module.finrank K V - 1) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]; omega)
  refine ⟨b₀.reindex ids,ids j₁,?_ ,?_⟩
  · rw [Module.Basis.reindex_apply,Equiv.symm_apply_apply,zval]
  · intro j
    obtain ⟨i,rfl⟩ := ids.surjective j
    rw [Module.Basis.reindex_apply,Equiv.symm_apply_apply]
    change l (b₀ i) = _
    simpa only [Equiv.apply_eq_iff_eq] using dval i

/-- A nonzero restriction of a scalar test cuts the relation space by
exactly one dimension. -/
theorem tilted_cut_dimension {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (R : Submodule K W) [FiniteDimensional K R] (f : W →ₗ[K] K)
    (nonzero : ∃ w ∈ R, f w ≠ 0) :
    Module.finrank K (R ⊓ f.ker : Submodule K W) + 1 = Module.finrank K R := by
  let g := f.comp R.subtype
  have hg : g≠0 := by
    rintro eq
    obtain ⟨w,hw,hn⟩ := nonzero
    exact hn (LinearMap.congr_fun eq ⟨w,hw⟩)
  let incl : g.ker →ₗ[K] (R ⊓ f.ker : Submodule K W) :=
    (R.subtype.comp g.ker.subtype).codRestrict _ (fun x => ⟨x.val.property,x.property⟩)
  have inj : Function.Injective incl := by
    intro x y eq
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun q : (R ⊓ f.ker : Submodule K W) => (q : W)) eq
  have sur : Function.Surjective incl := fun w => ⟨⟨⟨w.val,w.property.1⟩,w.property.2⟩,Subtype.ext rfl⟩
  have dims := (LinearEquiv.ofBijective incl ⟨inj,sur⟩).finrank_eq
  rw [← dims]
  exact Module.Dual.finrank_ker_add_one_of_ne_zero hg

end CriticalLastSlice.TwoPlanes

namespace CriticalLastSlice.TwoPlanes

/-- A surviving relation is exactly in the kernel of the divided-evaluation
functional on the original relation space. One nonzero witness therefore
certifies a drop of exactly one dimension. -/
theorem tilted_relation_rank_step {K U V T D : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [AddCommGroup D] [Module K D] [FiniteDimensional K D]
    [Fintype T] (h ell : V →ₗ[K] K) (hh : h≠0) (u : U) (z : V) (y : T → V)
    (F : D →ₗ[K] (T → U →ₗ[K] (V →ₗ[K] K))) (old : ∀ v, ∑ t, F v t=0)
    (witness : ∃ v, ∑ t, F v t u z*ell (y t)/h (y t) ≠ 0) :
    let row (v : D) (t : T) :=
      (-(F v t u z)) • ell + (F v t u z*ell (y t)/h (y t)) • h
    ∃ R : Submodule K D, (∀ v, v∈R ↔ ∑ t, row v t=0) ∧
      Module.finrank K R + 1 = Module.finrank K D := by
  intro row
  let L : D →ₗ[K] K := {
    toFun := fun v => ∑ t, F v t u z*ell (y t)/h (y t)
    map_add' := by
      intro v w
      simp only [map_add,Pi.add_apply,LinearMap.add_apply,add_mul,add_div,Finset.sum_add_distrib]
    map_smul' := by
      intro c v
      simp only [map_smul,Pi.smul_apply,LinearMap.smul_apply,smul_eq_mul,RingHom.id_apply,
        ← Finset.mul_sum,div_eq_mul_inv,mul_assoc] }
  have hL : L≠0 := by
    intro zero
    obtain ⟨v,hv⟩ := witness
    exact hv (LinearMap.congr_fun zero v)
  refine ⟨L.ker,?_,Module.Dual.finrank_ker_add_one_of_ne_zero hL⟩
  intro v
  have eq := tilted_unweighted_iff h ell hh u z y (F v) (row v) (fun _ => rfl)
  constructor
  · intro hv
    exact (eq.mpr ⟨old v,LinearMap.mem_ker.mp hv⟩).2
  · intro hv
    exact LinearMap.mem_ker.mpr (eq.mp ⟨old v,hv⟩).2

end CriticalLastSlice.TwoPlanes

namespace CriticalLastSlice.TwoPlanes

/-- Vanishing on both summands is equivalent to vanishing of a weighted
sum of the enlarged bilinear forms themselves. -/
theorem tilted_sum_forms {K U V T : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [Fintype T]
    (H : T → (U × K) →ₗ[K] (V →ₗ[K] K)) (F : T → U →ₗ[K] (V →ₗ[K] K))
    (g : T → V →ₗ[K] K) (w : T → K) (split : ∀ t p, H t p = F t p.1 + p.2 • g t) :
    (∑ t, w t • H t) = 0 ↔ (∑ t, w t • F t) = 0 ∧ (∑ t, w t • g t) = 0 := by
  have parts (p : U × K) : (∑ t, w t • H t) p = (∑ t, w t • F t) p.1 + p.2 • ∑ t, w t • g t := by
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,split,smul_add,Finset.sum_add_distrib,
      Finset.smul_sum,smul_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    rw [mul_comm]
  constructor
  · intro zero
    refine ⟨LinearMap.ext fun u => ?_,?_⟩
    · simpa only [zero,LinearMap.zero_apply,zero_smul,add_zero] using (parts (u,0)).symm
    · simpa only [zero,LinearMap.zero_apply,map_zero,one_smul,zero_add] using (parts (0,1)).symm
  · rintro ⟨old,last⟩
    exact LinearMap.ext fun p => by simp [parts,old,last]

/-- A linear relation among the enlarged normals is exactly an old
relation satisfying the one divided-evaluation equation. -/
theorem tilted_lifted_relation_iff {K U V T : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [Fintype T] (h ell : V →ₗ[K] K) (hh : h≠0)
    (u : U) (z : V) (y : T → V) (F : T → U →ₗ[K] (V →ₗ[K] K)) (g : T → V →ₗ[K] K)
    (H : T → (U × K) →ₗ[K] (V →ₗ[K] K)) (w : T → K)
    (split : ∀ t p, H t p=F t p.1 + p.2 • g t)
    (row : ∀ t, g t = (-(F t u z)) • ell + (F t u z*ell (y t)/h (y t)) • h) :
    (∑ t, w t • H t) = 0 ↔ (∑ t, w t • F t)=0 ∧
      ∑ t, w t*(F t u z*ell (y t)/h (y t))=0 :=
  (tilted_sum_forms H F g w split).trans (tilted_relations_iff h ell hh u z y F g w row)

end CriticalLastSlice.TwoPlanes

namespace CriticalLastSlice.Poles

open Polynomial

/-- A pole appearing in exactly one term prevents a reciprocal combination
from vanishing at every common regular evaluation point. -/
theorem reciprocal_polynomials {K I : Type*} [Field K] [Infinite K] [Fintype I]
    (d : I → K[X]) (v : I → K) (p : I) (t₀ : K) (vp : v p ≠ 0)
    (regular : ∀ i, d i ≠ 0) (pole : (d p).eval t₀=0)
    (other : ∀ i, i ≠ p → (d i).eval t₀ ≠ 0) :
    ∃ t : K, (∀ i, (d i).eval t ≠ 0) ∧ (∑ i, v i/(d i).eval t) ≠ 0 := by
  classical
  let N : K[X] := ∑ i, C (v i) * ∏ j ∈ Finset.univ.erase i, d j
  have evalN (t : K) : N.eval t = ∑ i, v i * ∏ j ∈ Finset.univ.erase i, (d j).eval t := by
    simp only [N,eval_finsetSum,eval_mul,eval_C,eval_prod]
  have atPole : N.eval t₀ = v p * ∏ j ∈ Finset.univ.erase p, (d j).eval t₀ := by
    rw [evalN, Finset.sum_eq_single p]
    · intro i _ hi
      have mem : p ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hi,Finset.mem_univ p⟩
      rw [Finset.prod_eq_zero mem pole,mul_zero]
    · simp
  have survives : N.eval t₀ ≠ 0 := by
    rw [atPole]
    exact mul_ne_zero vp (Finset.prod_ne_zero_iff.mpr fun j hj => other j (Finset.ne_of_mem_erase hj))
  have num : N ≠ 0 := fun zero => survives (by rw [zero,eval_zero])
  have joint : N*(∏ i,d i) ≠ 0 := mul_ne_zero num (Finset.prod_ne_zero_iff.mpr fun i _ => regular i)
  obtain ⟨t,ht⟩ : ∃ t : K, (N*(∏ i,d i)).eval t ≠ 0 := by
    by_contra! vanishes
    exact joint (Polynomial.funext fun u => by rw [vanishes u,eval_zero])
  rw [eval_mul,eval_prod] at ht
  have nz (i : I) : (d i).eval t ≠ 0 := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).2 i (Finset.mem_univ i)
  refine ⟨t,nz,?_⟩
  have clear : N.eval t = (∑ i, v i/(d i).eval t) * (∏ j, (d j).eval t) := by
    rw [evalN,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    let E := ∏ j ∈ Finset.univ.erase i, (d j).eval t
    have product : E*(d i).eval t = ∏ j, (d j).eval t :=
      Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)
    rw [← product]
    change v i*E = v i/(d i).eval t*(E*(d i).eval t)
    calc
      _ = (v i/(d i).eval t*(d i).eval t)*E := by rw [div_mul_cancel₀ _ (nz i)]
      _ = _ := by ring
  intro zero
  exact (mul_ne_zero_iff.mp ht).1 (by rw [clear,zero,zero_mul])

/-- Along `a+t*b`, only the slope of the marked denominator must be nonzero. -/
theorem reciprocal_on_line {K I : Type*} [Field K] [Infinite K] [Fintype I]
    (a b v : I → K) (p : I) (vp : v p ≠ 0) (pole : a p=0)
    (other : ∀ i, i≠p → a i≠0) (slope : b p≠0) :
    ∃ t : K, (∀ i, a i+t*b i≠0) ∧ (∑ i, v i/(a i+t*b i))≠0 := by
  let d (i : I) : K[X] := C (a i)+X*C (b i)
  have ev (i : I) (t : K) : (d i).eval t = a i+t*b i := by
    simp only [d,eval_add,eval_mul,eval_X,eval_C]
  have regular (i : I) : d i ≠ 0 := by
    intro zero
    by_cases eq : i=p
    · subst i
      apply slope
      have atOne := ev p 1
      simpa only [zero,eval_zero,pole,one_mul,zero_add] using atOne.symm
    · apply other i eq
      have atZero := ev i 0
      simpa only [zero,eval_zero,zero_mul,add_zero] using atZero.symm
  obtain ⟨t,ht,nonzero⟩ := reciprocal_polynomials d v p 0 vp regular
    (by simpa only [ev,zero_mul,add_zero] using pole)
    (fun i hi => by simpa only [ev,zero_mul,add_zero] using other i hi)
  exact ⟨t,fun i => by simpa only [ev] using ht i, by simpa only [ev] using nonzero⟩

end CriticalLastSlice.Poles

namespace CriticalLastSlice.Poles

open Module

private lemma quotient_form {K E J : Type*} [Field K] [Infinite K] [AddCommGroup E]
    [Module K E] [Finite J] (W : Submodule K E) (y : J → E) (off : ∀ j, y j ∉ W) :
    ∃ f : Dual K E, W ≤ f.ker ∧ ∀ j, f (y j) ≠ 0 := by
  have nz (j : J) : W.mkQ (y j) ≠ 0 := fun h => off j ((Submodule.Quotient.mk_eq_zero W).mp h)
  obtain ⟨g,hg⟩ := Module.exists_dual_forall_apply_ne_zero (K:=K) (fun j => W.mkQ (y j)) nz
  refine ⟨g.comp W.mkQ,?_,hg⟩
  intro w hw
  change g (W.mkQ w)=0
  rw [show W.mkQ w=0 from (Submodule.Quotient.mk_eq_zero W).mpr hw,map_zero]

/-- In the annihilator of `W`, the reciprocal sum has a nonzero value
if the marked line at `p` is distinct from all the others in the quotient. -/
theorem reciprocal_on_annihilator {K E I : Type*} [Field K] [Infinite K] [AddCommGroup E]
    [Module K E] [Fintype I] (W : Submodule K E) (y : I → E) (v : I → K) (p : I)
    (vp : v p ≠ 0) (off : ∀ i, y i ∉ W)
    (apart : ∀ i, i≠p → y i ∉ W ⊔ Submodule.span K {y p}) :
    ∃ f : Dual K E, W ≤ f.ker ∧ (∀ i, f (y i) ≠ 0) ∧ (∑ i, v i/f (y i)) ≠ 0 := by
  classical
  let U := W ⊔ Submodule.span K {y p}
  obtain ⟨f₀,ker₀,off₀⟩ := quotient_form U (fun i : {i : I // i≠p} => y i.val)
    (fun i => apart i.val i.property)
  obtain ⟨f₁,ker₁,off₁⟩ := quotient_form W y off
  have pole : f₀ (y p)=0 := ker₀ ((show Submodule.span K {y p} ≤ U from le_sup_right)
    (Submodule.subset_span (Set.mem_singleton _)))
  obtain ⟨t,regular,nonzero⟩ := reciprocal_on_line (fun i => f₀ (y i)) (fun i => f₁ (y i)) v p vp
    pole (fun i hi => off₀ ⟨i,hi⟩) (off₁ p)
  refine ⟨f₀+t • f₁,?_,regular,nonzero⟩
  intro w hw
  change f₀ w+t*f₁ w=0
  rw [show f₀ w=0 from ker₀ ((show W ≤ U from le_sup_left) hw),show f₁ w=0 from ker₁ hw,mul_zero,add_zero]

/-- A reciprocal witness annihilating the given vector `z`. -/
theorem reciprocal_at_z {K E I : Type*} [Field K] [Infinite K] [AddCommGroup E]
    [Module K E] [Fintype I] (z : E) (y : I → E) (v : I → K) (p : I) (vp : v p ≠ 0)
    (off : ∀ i, y i ∉ Submodule.span K {z})
    (apart : ∀ i, i≠p → y i ∉ Submodule.span K {z,y p}) :
    ∃ f : Dual K E, f z=0 ∧ (∀ i, f (y i) ≠ 0) ∧ (∑ i, v i/f (y i)) ≠ 0 := by
  have sep (i : I) (hi : i≠p) : y i ∉ Submodule.span K {z} ⊔ Submodule.span K {y p} := by
    rw [← Submodule.span_insert]
    exact apart i hi
  obtain ⟨f,hf,regular,nonzero⟩ := reciprocal_on_annihilator (Submodule.span K {z}) y v p vp off sep
  exact ⟨f,hf (Submodule.subset_span (Set.mem_singleton _)),regular,nonzero⟩

end CriticalLastSlice.Poles

namespace CriticalLastSlice.Poles

open Module

/-- In dimension at least three, a single vector avoids an additional
proper subspace and every plane spanned by two marked vectors. -/
theorem exists_outside_pairs {K E I : Type*} [Field K] [Infinite K] [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] [Finite I] (dim : 3 ≤ finrank K E)
    (y : I → E) (bad : Submodule K E) (proper : bad≠⊤) :
    ∃ z : E, z ∉ bad ∧ ∀ i j, z ∉ Submodule.span K {y i,y j} := by
  classical
  let avoid : Unit ⊕ (I × I) → Submodule K E := Sum.elim (fun _ => bad)
    (fun t => Submodule.span K {y t.1,y t.2})
  have small (t : Unit ⊕ (I × I)) : avoid t ≠ ⊤ := by
    rcases t with u | ⟨i,j⟩
    · exact proper
    · apply (span_lt_top_of_card_lt_finrank (s:={y i,y j}) ?_).ne
      have two : ({y i,y j} : Set E).toFinset.card ≤ 2 := by
        rw [Set.toFinset_insert,Set.toFinset_singleton]
        exact Finset.card_le_two
      omega
  obtain ⟨z,away⟩ := Submodule.exists_forall_notMem_of_forall_ne_top avoid small
  exact ⟨z,away (.inl ()),fun i j => away (.inr (i,j))⟩

/-- Avoiding the spans of pairs preserves all the distinct nonzero marked
lines after projection modulo the prescribed vector `z`. -/
theorem projected_lines {K E I : Type*} [Field K] [AddCommGroup E] [Module K E]
    (z : E) (y : I → E) (nonzero : ∀ i, y i ≠ 0)
    (distinct : ∀ i j, i≠j → y i ∉ Submodule.span K {y j})
    (planes : ∀ i j, z ∉ Submodule.span K {y i,y j}) :
    (∀ i, y i ∉ Submodule.span K {z}) ∧ (∀ i p, i≠p → y i ∉ Submodule.span K {z,y p}) := by
  have off (i : I) : y i ∉ Submodule.span K {z} := by
    intro mem
    obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp mem
    by_cases zero : a=0
    · exact nonzero i (by simpa only [zero,zero_smul] using eq.symm)
    · apply planes i i
      apply (Submodule.smul_mem_iff _ zero).mp
      rw [eq]
      exact Submodule.subset_span (Set.mem_insert _ _)
  have apart (i p : I) (hi : i≠p) : y i ∉ Submodule.span K {z,y p} := by
    intro mem
    obtain ⟨a,b,eq⟩ := Submodule.mem_span_pair.mp mem
    by_cases zero : a=0
    · apply distinct i p hi
      exact Submodule.mem_span_singleton.mpr ⟨b,by simpa only [zero,zero_smul,zero_add] using eq⟩
    · let W := Submodule.span K {y i,y p}
      have first : y i ∈ W := Submodule.subset_span (Set.mem_insert _ _)
      have last : y p ∈ W := Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have az : a • z = y i-b • y p := eq_sub_of_add_eq eq
      have inside : a • z ∈ W := az ▸ W.sub_mem first (W.smul_mem b last)
      exact planes i p ((W.smul_mem_iff zero).mp inside)
  exact ⟨off,apart⟩

/-- Every nonzero array can be detected with a functional annihilating a
previously chosen `z` outside the pair spans. -/
theorem reciprocal_of_avoids_pairs {K E I : Type*} [Field K] [Infinite K] [AddCommGroup E]
    [Module K E] [Fintype I] (z : E) (y : I → E) (nonzero : ∀ i, y i ≠ 0)
    (distinct : ∀ i j, i≠j → y i ∉ Submodule.span K {y j})
    (planes : ∀ i j, z ∉ Submodule.span K {y i,y j}) (v : I → K) (hv : v≠0) :
    ∃ f : Dual K E, f z=0 ∧ (∀ i, f (y i) ≠ 0) ∧ (∑ i, v i/f (y i)) ≠ 0 := by
  obtain ⟨off,apart⟩ := projected_lines z y nonzero distinct planes
  obtain ⟨p,vp⟩ : ∃ p, v p ≠ 0 := by
    by_contra! all
    exact hv (funext all)
  exact reciprocal_at_z z y v p vp off (fun i hi => apart i p hi)

/-- The same `z` works for every nonzero coefficient array. The annihilating
functional may depend on that array. -/
theorem exists_z_reciprocal {K E I : Type*} [Field K] [Infinite K] [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] [Fintype I] (dim : 3 ≤ finrank K E)
    (y : I → E) (nonzero : ∀ i, y i ≠ 0)
    (distinct : ∀ i j, i≠j → y i ∉ Submodule.span K {y j}) (bad : Submodule K E) (proper : bad≠⊤) :
    ∃ z : E, z ∉ bad ∧ (∀ i j, z ∉ Submodule.span K {y i,y j}) ∧
      ∀ v : I → K, v≠0 → ∃ f : Dual K E, f z=0 ∧ (∀ i, f (y i) ≠ 0) ∧ (∑ i, v i/f (y i)) ≠ 0 := by
  obtain ⟨z,safe,planes⟩ := exists_outside_pairs dim y bad proper
  exact ⟨z,safe,planes,reciprocal_of_avoids_pairs z y nonzero distinct planes⟩

end CriticalLastSlice.Poles

namespace CriticalLastSlice.TwoPlanes

/-- A nonzero tuple of bilinear forms is detected by a one-row tilt that
is transverse to every old marked right line. -/
theorem exists_tilt_detecting {K U V T : Type*} [Field K] [Infinite K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype T]
    (dim : 3 ≤ Module.finrank K V) (y : T → V) (nz : ∀ t, y t≠0)
    (apart : ∀ t s, t≠s → y t ∉ Submodule.span K {y s})
    (F : T → U →ₗ[K] (V →ₗ[K] K)) (nonzero : F≠0) :
    ∃ (u : U) (z : V) (h ell : V →ₗ[K] K), h≠0 ∧ h z=0 ∧ ell z=1 ∧
      (∀ t, h (y t)≠0) ∧ (∑ t, F t u z * ell (y t)/h (y t))≠0 := by
  classical
  obtain ⟨p,hp⟩ : ∃ p, F p ≠ 0 := by
    by_contra! none
    exact nonzero (funext none)
  obtain ⟨u,hu⟩ : ∃ u, F p u ≠ 0 := by
    by_contra! none
    exact hp (LinearMap.ext fun u => none u)
  have proper : (F p u).ker≠⊤ := fun eq => hu (LinearMap.ker_eq_top.mp eq)
  obtain ⟨z,hz,planes⟩ := CriticalLastSlice.Poles.exists_outside_pairs dim y (F p u).ker proper
  have value : F p u z≠0 := fun eq => hz (LinearMap.mem_ker.mpr eq)
  have zne : z≠0 := fun eq => value (by rw [eq,map_zero])
  let two : Fin 2 → V := ![z,y p]
  have exclude (i : Fin 2) : two i ≠ 0 := by
    fin_cases i
    · exact zne
    · exact nz p
  obtain ⟨w,hw⟩ := Module.exists_dual_forall_apply_ne_zero (K:=K) two exclude
  have wz : w z≠0 := hw 0
  have wp : w (y p)≠0 := hw 1
  let ell := (w z)⁻¹ • w
  have unit : ell z=1 := inv_mul_cancel₀ wz
  have ellp : ell (y p)≠0 := mul_ne_zero (inv_ne_zero wz) wp
  let coeff (t : T) := F t u z * ell (y t)
  have not_all : coeff≠0 := fun eq => mul_ne_zero value ellp (congrFun eq p)
  obtain ⟨h,ker,transverse,detected⟩ :=
    CriticalLastSlice.Poles.reciprocal_of_avoids_pairs z y nz apart planes coeff not_all
  have hn : h≠0 := fun eq => transverse p (by rw [eq,LinearMap.zero_apply])
  exact ⟨u,z,h,ell,hn,ker,unit,transverse,detected⟩

/-- Select the tilt, construct its dim(V)−1 new right basis vectors, and
identify the surviving parameters of the old relation space. -/
theorem exists_tilt_decreasing {K U V T D : Type*} [Field K] [Infinite K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup D] [Module K D] [FiniteDimensional K D] [Fintype T]
    (dim : 3 ≤ Module.finrank K V) (y : T → V) (nz : ∀ t, y t≠0)
    (apart : ∀ t s, t≠s → y t ∉ Submodule.span K {y s})
    (F : D →ₗ[K] (T → U →ₗ[K] (V →ₗ[K] K))) (old : ∀ v, ∑ t, F v t=0)
    (active : ∃ v, F v≠0) :
    ∃ (u : U) (z : V) (h ell : V →ₗ[K] K), h≠0 ∧ h z=0 ∧ ell z=1 ∧
      (∀ t, h (y t)≠0) ∧
      (∃ (B : Module.Basis (Fin (Module.finrank K V - 1)) K h.ker)
         (j₀ : Fin (Module.finrank K V - 1)),
         (B j₀ : V)=z ∧ ∀ j, ell (B j : V)=if j=j₀ then 1 else 0) ∧
      ∃ R : Submodule K D, (∀ v, v ∈ R ↔
        (∑ t, ((-(F v t u z)) • ell + (F v t u z*ell (y t)/h (y t)) • h))=0) ∧
        Module.finrank K R + 1 = Module.finrank K D := by
  obtain ⟨v,hv⟩ := active
  obtain ⟨u,z,h,ell,hh,hz,unit,transverse,witness⟩ := exists_tilt_detecting dim y nz apart (F v) hv
  obtain ⟨B,j₀,first,other⟩ := tilted_adapted_basis h ell hh z hz unit
  obtain ⟨R,survives,count⟩ := tilted_relation_rank_step h ell hh u z y F old ⟨v,witness⟩
  exact ⟨u,z,h,ell,hh,hz,unit,transverse,⟨B,j₀,first,other⟩,R,survives,count⟩

end CriticalLastSlice.TwoPlanes

namespace CriticalLastSlice.TwoPlanes

/-- Varying the old normal tuple linearly varies its canonical tilted
extension. Restriction to the old coordinates recovers the original map. -/
theorem tilted_linear_lift {K U V T D : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [AddCommGroup D] [Module K D]
    (F : D →ₗ[K] (T → U →ₗ[K] (V →ₗ[K] K))) (inj : Function.Injective F)
    (h ell : V →ₗ[K] K) (u : U) (z : V) (y : T → V) :
    let row (d : D) (t : T) := (-(F d t u z)) • ell + (F d t u z*ell (y t)/h (y t)) • h
    ∃ H : D →ₗ[K] (T → (U × K) →ₗ[K] (V →ₗ[K] K)), Function.Injective H ∧
      ∀ d t p, H d t p = F d t p.1 + p.2 • row d t := by
  intro row
  choose L act using fun (d : D) (t : T) => tilted_form_exists (F d t) (row d t)
  let H : D →ₗ[K] (T → (U × K) →ₗ[K] (V →ₗ[K] K)) := {
    toFun := L
    map_add' := by
      intro a b
      funext t
      apply LinearMap.ext
      intro p
      apply LinearMap.ext
      intro v
      change L (a+b) t p v = L a t p v + L b t p v
      rw [act,act,act]
      simp only [row,map_add,Pi.add_apply,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
        div_eq_mul_inv]
      ring
    map_smul' := by
      intro c a
      funext t
      apply LinearMap.ext
      intro p
      apply LinearMap.ext
      intro v
      change L (c • a) t p v = c * L a t p v
      rw [act,act]
      simp only [row,map_smul,Pi.smul_apply,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
        div_eq_mul_inv]
      ring }
  refine ⟨H,?_,act⟩
  intro a b eq
  apply inj
  funext t
  apply LinearMap.ext
  intro x
  have result := congrArg (fun W : T → (U × K) →ₗ[K] (V →ₗ[K] K) => W t (x,0)) eq
  change L a t (x,0) = L b t (x,0) at result
  simpa only [act,zero_smul,add_zero] using result

/-- A convenient version of the normal test for the genuine enlarged
bilinear form rather than its two coordinate evaluations. -/
theorem tilted_actual_normal_iff {K U V I J : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [DecidableEq J]
    (x : I → U) (y : I → V) (t : I) (h ell : V →ₗ[K] K) (B : Module.Basis J K h.ker)
    (j₀ : J) (dual : ∀ j, ell (B j : V) = if j=j₀ then 1 else 0)
    (hy : h (y t) ≠ 0) (u : U) (F : U →ₗ[K] (V →ₗ[K] K)) (g : V →ₗ[K] K)
    (L : (U × K) →ₗ[K] (V →ₗ[K] K)) (split : ∀ p, L p=F p.1+p.2 • g) :
    let X : I ⊕ J → U × K := Sum.elim (fun i => (x i,0)) (fun j => ((if j=j₀ then u else 0),1))
    let Y : I ⊕ J → V := Sum.elim y (fun j => (B j : V))
    ((∀ i, L (X i) (Y i) = 0) ∧ (∀ p, L p (y t) = 0) ∧ (∀ v, L (x t,0) v = 0)) ↔
      (∀ i, F (x i) (y i) = 0) ∧ (∀ p, F p (y t) = 0) ∧ (∀ v, F (x t) v = 0) ∧
      g = (-(F u (B j₀ : V))) • ell + (F u (B j₀ : V)*ell (y t)/h (y t)) • h := by
  simpa only [split,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] using
    tilted_normal_iff x y t h ell B j₀ dual hy u F g

end CriticalLastSlice.TwoPlanes

namespace CriticalLastSlice.TwoPlanes

/-- The row lift with the exact new sample set. The range of the
returned injective map is precisely the new space of relations. -/
theorem tilted_iterable_step {K U V I T D : Type*} [Field K] [Infinite K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup D] [Module K D] [FiniteDimensional K D] [Fintype T]
    (dim : 3 ≤ Module.finrank K V) (x : I → U) (y : I → V) (mark : T → I)
    (nz : ∀ t, y (mark t)≠0) (apart : ∀ t s, t≠s → y (mark t) ∉ Submodule.span K {y (mark s)})
    (F : D →ₗ[K] (T → U →ₗ[K] (V →ₗ[K] K))) (inj : Function.Injective F)
    (complete : ∀ f : T → U →ₗ[K] (V →ₗ[K] K),
      ((∀ t i, f t (x i) (y i)=0) ∧ (∀ t p, f t p (y (mark t))=0) ∧
       (∀ t v, f t (x (mark t)) v=0) ∧ (∑ t, f t)=0) ↔ ∃ d, F d=f)
    (active : ∃ d, F d≠0) :
    ∃ (X : I ⊕ Fin (Module.finrank K V-1) → U × K) (Y : I ⊕ Fin (Module.finrank K V-1) → V)
      (R : Submodule K D) (H : R →ₗ[K] (T → (U × K) →ₗ[K] (V →ₗ[K] K))),
      (∀ i, X (.inl i)=(x i,0)) ∧ (∀ i, Y (.inl i)=y i) ∧
      Module.finrank K R + 1 = Module.finrank K D ∧ Function.Injective H ∧
      ∀ G : T → (U × K) →ₗ[K] (V →ₗ[K] K),
        ((∀ t i, G t (X i) (Y i)=0) ∧ (∀ t p, G t p (Y (.inl (mark t)))=0) ∧
         (∀ t v, G t (X (.inl (mark t))) v=0) ∧ (∑ t, G t)=0) ↔ ∃ d, H d=G := by
  classical
  have old d := (complete (F d)).mpr ⟨d,rfl⟩
  obtain ⟨u,z,h,ell,_,_,_,hy,⟨B,j₀,hz,dual⟩,R,survives,count⟩ :=
    exists_tilt_decreasing dim (fun t => y (mark t)) nz apart F (fun d => (old d).2.2.2) active
  let X : I ⊕ Fin (Module.finrank K V-1) → U × K :=
    Sum.elim (fun i => (x i,0)) (fun j => ((if j=j₀ then u else 0),1))
  let Y : I ⊕ Fin (Module.finrank K V-1) → V := Sum.elim y (fun j => (B j : V))
  let row (d : D) (t : T) := (-(F d t u z)) • ell + (F d t u z*ell (y (mark t))/h (y (mark t))) • h
  obtain ⟨H,hH,lift⟩ := tilted_linear_lift F inj h ell u z (fun t => y (mark t))
  have lift' (d : D) (t : T) (p : U × K) : H d t p = F d t p.1 + p.2 • row d t := lift d t p
  have norms (t : T) (f : U →ₗ[K] (V →ₗ[K] K)) (g : V →ₗ[K] K)
      (G : (U × K) →ₗ[K] (V →ₗ[K] K)) (sp : ∀ p, G p=f p.1+p.2 • g) :
      ((∀ i, G (X i) (Y i)=0) ∧ (∀ p, G p (y (mark t))=0) ∧ (∀ v, G (x (mark t),0) v=0)) ↔
        (∀ i, f (x i) (y i)=0) ∧ (∀ p, f p (y (mark t))=0) ∧ (∀ v, f (x (mark t)) v=0) ∧
        g=(-(f u z)) • ell + (f u z*ell (y (mark t))/h (y (mark t))) • h := by
    simpa only [X,Y,hz] using tilted_actual_normal_iff x y (mark t) h ell B j₀ dual (hy t) u f g G sp
  refine ⟨X,Y,R,H.comp R.subtype,fun _ => rfl,fun _ => rfl,count,hH.comp Subtype.val_injective,?_⟩
  intro G
  constructor
  · rintro ⟨points,left,right,total⟩
    let f (t : T) := (G t).comp (LinearMap.inl K U K)
    let g (t : T) := G t (0,1)
    have sp (t : T) (p : U × K) : G t p = f t p.1+p.2 • g t :=
      tilted_form_decompose (G t) p.1 p.2
    have facts (t : T) := (norms t (f t) (g t) (G t) (sp t)).mp ⟨points t,left t,right t⟩
    have splitSum : (∑ t, f t)=0 ∧ (∑ t, g t)=0 := by
      simpa only [one_smul] using (tilted_sum_forms G f g (fun _ => 1) sp).mp (by simpa only [one_smul] using total)
    obtain ⟨d,hd⟩ := (complete f).mp
      ⟨fun t => (facts t).1,fun t => (facts t).2.1,fun t => (facts t).2.2.1,splitSum.1⟩
    have hg (t : T) : g t=row d t := by
      dsimp only [row]
      rw [hd]
      exact (facts t).2.2.2
    have hr : d ∈ R := (survives d).mpr (by simpa only [← show (fun t => row d t) = g from funext (fun t => (hg t).symm)] using splitSum.2)
    refine ⟨⟨d,hr⟩,?_⟩
    funext t
    apply LinearMap.ext
    intro p
    change H d t p=G t p
    rw [lift',sp,hd,hg]
  · rintro ⟨d,rfl⟩
    have good := old d.val
    have fs (t : T) := (norms t (F d.val t) (row d.val t) (H d.val t) (lift' d.val t)).mpr
      ⟨good.1 t,good.2.1 t,good.2.2.1 t,rfl⟩
    refine ⟨fun t => (fs t).1,fun t => (fs t).2.1,fun t => (fs t).2.2,?_⟩
    change (∑ t, H d.val t)=0
    have both : (∑ t, F d.val t)=0 ∧ (∑ t, row d.val t)=0 := ⟨good.2.2.2,(survives d.val).mp d.property⟩
    simpa only [one_smul] using (tilted_sum_forms (H d.val) (F d.val) (row d.val) (fun _ => 1) (lift' d.val)).mpr
      (by simpa only [one_smul] using both)

end CriticalLastSlice.TwoPlanes

namespace CriticalLastSlice.TwoPlanes

/-- A direct collection of marked normals stays direct after adjoining one
un-tilted row and a basis of a hyperplane transverse to every marked right
vector. This allows padding after the relation dimension reaches zero. -/
theorem tilted_padding_zero {K U V I T : Type*} [Field K] [Infinite K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype T]
    (dim : 3 ≤ Module.finrank K V) (x : I → U) (y : I → V) (mark : T → I) (nz : ∀ t, y (mark t)≠0)
    (direct : ∀ f : T → U →ₗ[K] (V →ₗ[K] K),
      (∀ t i, f t (x i) (y i)=0) → (∀ t p, f t p (y (mark t))=0) →
      (∀ t v, f t (x (mark t)) v=0) → (∑ t, f t)=0 → f=0) :
    ∃ (X : I ⊕ Fin (Module.finrank K V-1) → U × K) (Y : I ⊕ Fin (Module.finrank K V-1) → V),
      (∀ i, X (.inl i)=(x i,0)) ∧ (∀ i, Y (.inl i)=y i) ∧
      ∀ G : T → (U × K) →ₗ[K] (V →ₗ[K] K),
        (∀ t i, G t (X i) (Y i)=0) → (∀ t p, G t p (Y (.inl (mark t)))=0) →
        (∀ t v, G t (X (.inl (mark t))) v=0) → (∑ t, G t)=0 → G=0 := by
  classical
  let _ : Nontrivial V := Module.nontrivial_of_finrank_pos (R:=K) (by omega)
  obtain ⟨p,hp⟩ := exists_ne (0 : V)
  let pts : Option T → V := fun j => j.elim p (fun t => y (mark t))
  have unique (j : Option T) : pts j ≠ 0 := by cases j with | none => exact hp | some t => exact nz t
  obtain ⟨h,all⟩ := Module.exists_dual_forall_apply_ne_zero (K:=K) pts unique
  have hh : h ≠ 0 := fun zero => all .none (by rw [zero,LinearMap.zero_apply])
  have regular (t : T) : h (y (mark t))≠0 := all (.some t)
  have rank := Module.Dual.finrank_ker_add_one_of_ne_zero hh
  let B := (Module.finBasis K h.ker).reindex (finCongr (show Module.finrank K h.ker = Module.finrank K V-1 by omega))
  let X : I ⊕ Fin (Module.finrank K V-1) → U × K := Sum.elim (fun i => (x i,0)) (fun _ => (0,1))
  let Y : I ⊕ Fin (Module.finrank K V-1) → V := Sum.elim y (fun j => (B j : V))
  refine ⟨X,Y,fun _ => rfl,fun _ => rfl,?_⟩
  intro G products left right total
  let f (t : T) := (G t).comp (LinearMap.inl K U K)
  let g (t : T) := G t (0,1)
  have sp (t : T) (p : U × K) : G t p = f t p.1 + p.2 • g t := tilted_form_decompose (G t) p.1 p.2
  have both : (∑ t, f t)=0 ∧ (∑ t, g t)=0 := by
    simpa only [one_smul] using (tilted_sum_forms G f g (fun _ => 1) sp).mp (by simpa only [one_smul] using total)
  have hf := direct f (fun t i => products t (.inl i)) (fun t p => left t (p,0))
    (fun t v => right t v) both.1
  have hg (t : T) : g t=0 := by
    have eq := (tilted_row_iff h h (g t) B (y (mark t)) (regular t) 0).mp
      ⟨left t (0,1),fun j => by simpa only [neg_zero,zero_mul,g,X,Y,Sum.elim_inr] using products t (.inr j)⟩
    simpa only [neg_zero,zero_smul,zero_mul,zero_div,add_zero] using eq
  funext t
  apply LinearMap.ext
  intro p
  rw [sp,hg,hf]
  simp

/-- A row may always be added. At positive relation dimension it removes
one dimension; at zero it preserves directness. -/
theorem tilted_iterable_step_any {K U V I T D : Type*} [Field K] [Infinite K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup D] [Module K D] [FiniteDimensional K D] [Fintype T]
    (dim : 3 ≤ Module.finrank K V) (x : I → U) (y : I → V) (mark : T → I)
    (nz : ∀ t, y (mark t)≠0) (apart : ∀ t s, t≠s → y (mark t) ∉ Submodule.span K {y (mark s)})
    (F : D →ₗ[K] (T → U →ₗ[K] (V →ₗ[K] K))) (inj : Function.Injective F)
    (complete : ∀ f : T → U →ₗ[K] (V →ₗ[K] K),
      ((∀ t i, f t (x i) (y i)=0) ∧ (∀ t p, f t p (y (mark t))=0) ∧
       (∀ t v, f t (x (mark t)) v=0) ∧ (∑ t, f t)=0) ↔ ∃ d, F d=f) :
    ∃ (X : I ⊕ Fin (Module.finrank K V-1) → U × K) (Y : I ⊕ Fin (Module.finrank K V-1) → V)
      (R : Submodule K D) (H : R →ₗ[K] (T → (U × K) →ₗ[K] (V →ₗ[K] K))),
      (∀ i, X (.inl i)=(x i,0)) ∧ (∀ i, Y (.inl i)=y i) ∧
      Module.finrank K R = Module.finrank K D - 1 ∧ Function.Injective H ∧
      ∀ G : T → (U × K) →ₗ[K] (V →ₗ[K] K),
        ((∀ t i, G t (X i) (Y i)=0) ∧ (∀ t p, G t p (Y (.inl (mark t)))=0) ∧
         (∀ t v, G t (X (.inl (mark t))) v=0) ∧ (∑ t, G t)=0) ↔ ∃ d, H d=G := by
  classical
  by_cases active : ∃ d, F d≠0
  · obtain ⟨X,Y,R,H,hx,hy,rank,inj',complete'⟩ := tilted_iterable_step dim x y mark nz apart F inj complete active
    exact ⟨X,Y,R,H,hx,hy,by omega,inj',complete'⟩
  push Not at active
  have : Subsingleton D := ⟨fun i j => inj ((active i).trans (active j).symm)⟩
  have oldzero (f : T → U →ₗ[K] (V →ₗ[K] K)) (points : ∀ t i, f t (x i) (y i)=0)
      (left : ∀ t p, f t p (y (mark t))=0) (right : ∀ t v, f t (x (mark t)) v=0)
      (sum : (∑ t, f t)=0) : f=0 := by
    obtain ⟨d,hd⟩ := (complete f).mp ⟨points,left,right,sum⟩
    exact hd.symm.trans (active d)
  obtain ⟨X,Y,hx,hy,none⟩ := tilted_padding_zero dim x y mark nz oldzero
  refine ⟨X,Y,⊥,0,hx,hy,?_,fun a b _ => Subsingleton.elim a b,?_⟩
  · simp only [Module.finrank_zero_of_subsingleton,Nat.zero_sub]
  · intro G
    constructor
    · rintro ⟨pts,lr,rr,ss⟩
      exact ⟨0,(none G pts lr rr ss).symm⟩
    · rintro ⟨d,rfl⟩
      simp

end CriticalLastSlice.TwoPlanes

namespace CriticalExtreme

/-- The coordinate array of a bilinear form and the form evaluate identically
on arbitrary vectors in the two finite coordinate spaces. -/
theorem coordinate_form {A B : Type*} [Fintype A] [Fintype B] :
    ∃ E : (A×B→ℂ) ≃ₗ[ℂ] ((A→ℂ) →ₗ[ℂ] ((B→ℂ) →ₗ[ℂ] ℂ)),
      ∀ H x y,E H x y=∑ ij,(x ij.1*y ij.2)*H ij := by
  classical
  let curry : (A×B→ℂ) ≃ₗ[ℂ] Matrix A B ℂ :=
    { toFun := fun H => Matrix.of fun i j => H (i,j)
      invFun := fun M p => M p.1 p.2
      left_inv := fun H => funext (fun ⟨_,_⟩ => rfl)
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let E := curry.trans (Matrix.toLinearMap₂' ℂ (S₁:=ℂ) (S₂:=ℂ))
  refine ⟨E,?_⟩
  intro H x y
  change Matrix.toLinearMap₂' ℂ (curry H) x y=_
  rw [Matrix.toLinearMap₂'_apply,Fintype.sum_prod_type]
  simp only [smul_eq_mul,mul_assoc]
  rfl

/-- The raw sample, left, right and total constraints are exactly the
four bilinear-form relations used in the iterable tilt. -/
theorem coordinate_relations {A B T I : Type*} [Fintype A] [Fintype B] [Fintype T]
    (E : (A×B→ℂ) ≃ₗ[ℂ] ((A→ℂ) →ₗ[ℂ] ((B→ℂ) →ₗ[ℂ] ℂ)))
    (eval : ∀ H x y,E H x y=∑ ij,(x ij.1*y ij.2)*H ij)
    (x : I→A→ℂ) (y : I→B→ℂ) (first : T→I) (H : T→A×B→ℂ) :
    ((∀ t s,(∑ ij,(x s ij.1*y s ij.2)*H t ij)=0) ∧
     (∀ t i,(∑ j,y (first t) j*H t (i,j))=0) ∧
     (∀ t j,(∑ i,x (first t) i*H t (i,j))=0) ∧ (∑ t,H t)=0) ↔
    ((∀ t s,E (H t) (x s) (y s)=0) ∧
     (∀ t p,E (H t) p (y (first t))=0) ∧
     (∀ t v,E (H t) (x (first t)) v=0) ∧ (∑ t,E (H t))=0) := by
  classical
  have rowEval (t : T) (p : A→ℂ) :
      E (H t) p (y (first t))=∑ i,p i*(∑ j,y (first t) j*H t (i,j)) := by
    rw [eval,Fintype.sum_prod_type]
    simp only [Finset.mul_sum,mul_assoc]
  have colEval (t : T) (v : B→ℂ) :
      E (H t) (x (first t)) v=∑ j,v j*(∑ i,x (first t) i*H t (i,j)) := by
    rw [eval,Fintype.sum_prod_type,Finset.sum_comm]
    simp only [Finset.mul_sum,mul_assoc,mul_left_comm]
  constructor
  · rintro ⟨prod,row,col,tot⟩
    exact ⟨fun t s => (eval _ _ _).trans (prod t s),
      (fun t p => by rw [rowEval];simp [row]),(fun t v => by rw [colEval];simp [col]),
      (by rw [← map_sum,tot,map_zero])⟩
  · rintro ⟨prod,row,col,tot⟩
    refine ⟨fun t s => (eval _ _ _).symm.trans (prod t s),?_,?_,?_⟩
    · intro t i
      have z := row t (Pi.single i 1)
      rw [rowEval] at z
      simpa [Pi.single_apply,ite_mul] using z
    · intro t j
      have z := col t (Pi.single j 1)
      rw [colEval] at z
      simpa [Pi.single_apply,ite_mul] using z
    · apply E.injective
      simpa only [map_sum,map_zero] using tot

end CriticalExtreme

namespace CriticalExtreme

/-- A space of old relations of dimension at most one has an independent
tilted marking after the dimension drop. -/
private theorem tilt_small_space {U V I T D : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup D] [Module ℂ D]
    [FiniteDimensional ℂ D] [Fintype T] (dim : 3≤Module.finrank ℂ V)
    (x : I→U) (y : I→V) (first : T→I) (nz : ∀ t,y (first t)≠0)
    (apart : ∀ t s,t≠s → y (first t)∉Submodule.span ℂ {y (first s)})
    (F : D →ₗ[ℂ] (T → U →ₗ[ℂ] (V →ₗ[ℂ] ℂ))) (inj : Function.Injective F)
    (rank : Module.finrank ℂ D≤1)
    (complete : ∀ f : T → U →ₗ[ℂ] (V →ₗ[ℂ] ℂ),
      ((∀ t i,f t (x i) (y i)=0) ∧ (∀ t p,f t p (y (first t))=0) ∧
       (∀ t v,f t (x (first t)) v=0) ∧ (∑ t,f t)=0) ↔ ∃ d,F d=f) :
    ∃ X : I ⊕ Fin (Module.finrank ℂ V-1) → U × ℂ,
    ∃ Y : I ⊕ Fin (Module.finrank ℂ V-1) → V,
      (∀ i,X (.inl i)=(x i,0)) ∧ (∀ i,Y (.inl i)=y i) ∧
      ∀ G : T → (U × ℂ) →ₗ[ℂ] (V →ₗ[ℂ] ℂ),
        (∀ t i,G t (X i) (Y i)=0) → (∀ t p,G t p (Y (.inl (first t)))=0) →
        (∀ t v,G t (X (.inl (first t))) v=0) → (∑ t,G t)=0 → G=0 := by
  obtain ⟨X,Y,R,H,hx,hy,count,_,exactR⟩ := CriticalLastSlice.TwoPlanes.tilted_iterable_step_any
    dim x y first nz apart F inj complete
  have r0 : Module.finrank ℂ R=0 := by omega
  have trivialR : Subsingleton R := (Module.finrank_zero_iff (R:=ℂ) (M:=↥R)).mp r0
  refine ⟨X,Y,hx,hy,?_⟩
  intro G p l r s
  obtain ⟨d,e⟩ := (exactR G).mp ⟨p,l,r,s⟩
  rw [← e,show d=0 from @Subsingleton.elim R trivialR d 0,map_zero]

/-- A scalar observation that detects all old relations bounds their
dimension by one. The iterable tilt therefore gives directness after one
row increase, including when the old family was already direct. -/
theorem tilt_of_pinned_relation {U V I T : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [Fintype T]
    (dim : 3 ≤ Module.finrank ℂ V) (x : I→U) (y : I→V) (first : T→I)
    (nz : ∀ t,y (first t)≠0)
    (apart : ∀ t s,t≠s → y (first t)∉Submodule.span ℂ {y (first s)})
    (pin : (T → U →ₗ[ℂ] (V →ₗ[ℂ] ℂ)) →ₗ[ℂ] ℂ)
    (detect : ∀ F : T → U →ₗ[ℂ] (V →ₗ[ℂ] ℂ),
      (∀ t i,F t (x i) (y i)=0) → (∀ t p,F t p (y (first t))=0) →
      (∀ t v,F t (x (first t)) v=0) → (∑ t,F t)=0 → pin F=0 → F=0) :
    ∃ X : I ⊕ Fin (Module.finrank ℂ V-1) → U × ℂ,
    ∃ Y : I ⊕ Fin (Module.finrank ℂ V-1) → V,
      (∀ i,X (.inl i)=(x i,0)) ∧ (∀ i,Y (.inl i)=y i) ∧
      ∀ G : T → (U × ℂ) →ₗ[ℂ] (V →ₗ[ℂ] ℂ),
        (∀ t i,G t (X i) (Y i)=0) → (∀ t p,G t p (Y (.inl (first t)))=0) →
        (∀ t v,G t (X (.inl (first t))) v=0) → (∑ t,G t)=0 → G=0 := by
  classical
  let D : Submodule ℂ (T → U →ₗ[ℂ] (V →ₗ[ℂ] ℂ)) :=
    { carrier := {F | (∀ t i,F t (x i) (y i)=0) ∧ (∀ t p,F t p (y (first t))=0) ∧
          (∀ t v,F t (x (first t)) v=0) ∧ (∑ t,F t)=0}
      zero_mem' := by simp
      add_mem' := by
        rintro f g ⟨fp,fl,fr,fs⟩ ⟨gp,gl,gr,gs⟩
        exact ⟨(fun t i => by change f t (x i) (y i)+g t (x i) (y i)=0; rw [fp,gp,add_zero]),
          (fun t p => by change f t p (y (first t))+g t p (y (first t))=0;rw [fl,gl,add_zero]),
          (fun t v => by change f t (x (first t)) v+g t (x (first t)) v=0;rw [fr,gr,add_zero]),
          (by change (∑ t,(f t+g t))=0; rw [Finset.sum_add_distrib,fs,gs,add_zero])⟩
      smul_mem' := by
        rintro c f ⟨fp,fl,fr,fs⟩
        exact ⟨(fun t i => by change c*(f t (x i) (y i))=0;rw [fp,mul_zero]),
          (fun t p => by change c*(f t p (y (first t)))=0;rw [fl,mul_zero]),
          (fun t v => by change c*(f t (x (first t)) v)=0;rw [fr,mul_zero]),
          (by change (∑ t,c • f t)=0; rw [← Finset.smul_sum,fs,smul_zero])⟩ }
  have inj : Function.Injective (pin.comp D.subtype) := by
    intro f g eq
    change pin f.val=pin g.val at eq
    have z : pin (f-g).val=0 := by change pin (f.val-g.val)=0;rw [map_sub,eq,sub_self]
    obtain ⟨p,l,r,s⟩ := (f-g).property
    have dz : f-g=0 := Subtype.ext (detect (f-g).val p l r s z)
    exact sub_eq_zero.mp dz
  have small : Module.finrank ℂ D ≤ 1 := by
    simpa only [Module.finrank_self] using LinearMap.finrank_le_finrank_of_injective inj
  have complete (f : T → U →ₗ[ℂ] (V →ₗ[ℂ] ℂ)) : ((∀ t i,f t (x i) (y i)=0) ∧ (∀ t p,f t p (y (first t))=0) ∧
      (∀ t v,f t (x (first t)) v=0) ∧ (∑ t,f t)=0) ↔ ∃ d : D,D.subtype d=f :=
    ⟨fun hf => ⟨⟨f,hf⟩,rfl⟩,fun ⟨d,e⟩ => e ▸ d.property⟩
  have into : Function.Injective D.subtype := fun _ _ e => Subtype.ext e
  exact tilt_small_space (D:=↥D) dim x y first nz apart D.subtype into small complete

end CriticalExtreme

namespace CriticalExtreme

/-- A scalar pin on the old (a−1)-by-a coordinates gives a square batch
of 2a−1 marks on (a−1)² samples. The marked first factors stay separated. -/
theorem square_of_pinned (a : ℕ) (ha : 5≤a) :
    let p := (a-2)*(a-1)
    let m := 2*a-1
    ∀ first : Fin m ↪ Fin p, ∀ x : Fin p→Fin (a-1)→ℂ, ∀ y : Fin p→Fin a→ℂ,
    ∀ t₀ : Fin m, ∀ ij₀ : Fin (a-1) × Fin a,
      (∀ t,x (first t)≠0) → (∀ t s,t≠s → ∀ c : ℂ,x (first t)≠c • x (first s)) →
      (∀ t,y (first t)≠0) → (∀ t s,t≠s → ∀ c : ℂ,y (first t)≠c • y (first s)) →
      (∀ H : Fin m→Fin (a-1) × Fin a→ℂ,
        (∀ t s,(∑ ij,(x s ij.1*y s ij.2)*H t ij)=0) →
        (∀ t i,(∑ j,y (first t) j*H t (i,j))=0) →
        (∀ t j,(∑ i,x (first t) i*H t (i,j))=0) → (∑ t,H t)=0 → H t₀ ij₀=0 → H=0) →
      ∃ newMark : Fin m ↪ Fin ((a-1)*(a-1)), ∃ X : Fin ((a-1)*(a-1))→Fin a→ℂ,
      ∃ Y : Fin ((a-1)*(a-1))→Fin a→ℂ,
        (∀ H : Fin m→Fin a × Fin a→ℂ,
          (∀ t s,(∑ ij,(X s ij.1*Y s ij.2)*H t ij)=0) →
          (∀ t i,(∑ j,Y (newMark t) j*H t (i,j))=0) →
          (∀ t j,(∑ i,X (newMark t) i*H t (i,j))=0) → (∑ t,H t)=0 → H=0) ∧
        (∀ t,X (newMark t)≠0) ∧ (∀ t s,t≠s → ∀ c : ℂ,X (newMark t)≠c • X (newMark s)) := by
  classical
  intro p m first x y t₀ ij₀ xnz xsep ynz ysep pinned
  let U := Fin (a-1)→ℂ
  let V := Fin a→ℂ
  obtain ⟨E,ev⟩ := coordinate_form (A:=Fin (a-1)) (B:=Fin a)
  let pin : (Fin m → U →ₗ[ℂ] (V →ₗ[ℂ] ℂ)) →ₗ[ℂ] ℂ :=
    (LinearMap.proj ij₀).comp (E.symm.toLinearMap.comp (LinearMap.proj t₀))
  have detects (f : Fin m → U →ₗ[ℂ] (V →ₗ[ℂ] ℂ)) (pts : ∀ t i,f t (x i) (y i)=0)
      (lr : ∀ t p,f t p (y (first t))=0) (rr : ∀ t v,f t (x (first t)) v=0)
      (total : (∑ t,f t)=0) (zero : pin f=0) : f=0 := by
    let H (t : Fin m) := E.symm (f t)
    obtain ⟨outer,row,col,sum⟩ := (coordinate_relations E ev x y first H).mpr (by
      simpa only [H,E.apply_symm_apply] using And.intro pts (And.intro lr (And.intro rr total)))
    have all := pinned H outer row col sum zero
    funext t
    change f t=0
    have hv := congrFun all t
    change E.symm (f t)=0 at hv
    exact E.symm.injective (hv.trans (map_zero _).symm)
  have rankV : Module.finrank ℂ V=a := by simp only [V,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have apart (t s : Fin m) (ne : t≠s) : y (first t)∉Submodule.span ℂ {y (first s)} := by
    intro member
    obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp member
    exact ysep t s ne c e.symm
  obtain ⟨X,Y,hx,_,direct⟩ := tilt_of_pinned_relation
    (by rw [rankV];omega) x y first ynz apart pin detects
  let S := Fin p ⊕ Fin (Module.finrank ℂ V-1)
  have size : p+(Module.finrank ℂ V-1)=(a-1)*(a-1) := by
    rw [rankV]
    dsimp only [p]
    have id := congrArg (fun t : ℕ => t*(a-1)) (show a-2+1=a-1 by omega)
    nlinarith only [id]
  let ep : S ≃ Fin ((a-1)*(a-1)) := finSumFinEquiv.trans (finCongr size)
  have dim : Module.finrank ℂ (U × ℂ)=a := by
    simp only [U,Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,Module.finrank_self]
    omega
  let coord := ((Module.finBasis ℂ (U × ℂ)).reindex (finCongr dim)).equivFun
  let tag : Fin m ↪ Fin ((a-1)*(a-1)) := (first.trans Function.Embedding.inl).trans ep.toEmbedding
  let XX (s : Fin ((a-1)*(a-1))) := coord (X (ep.symm s))
  let YY (s : Fin ((a-1)*(a-1))) := Y (ep.symm s)
  have back (t : Fin m) : ep.symm (tag t)=Sum.inl (first t) := ep.symm_apply_apply _
  refine ⟨tag,XX,YY,?_,?_,?_⟩
  · intro H outer row col sum
    obtain ⟨N,evN⟩ := coordinate_form (A:=Fin a) (B:=Fin a)
    let f (t : Fin m) := N (H t)
    obtain ⟨fpt,fl,fr,ft⟩ := (coordinate_relations N evN XX YY tag H).mp ⟨outer,row,col,sum⟩
    let G (t : Fin m) := (f t).comp coord.toLinearMap
    have zero : G=0 := direct G (by
      intro t i
      simpa only [G,f,XX,YY,LinearMap.comp_apply,LinearEquiv.coe_coe,ep.symm_apply_apply] using fpt t (ep i))
      (by
        intro t q
        simpa only [G,f,YY,LinearMap.comp_apply,LinearEquiv.coe_coe,back] using fl t (coord q))
      (by
        intro t v
        simpa only [G,f,XX,LinearMap.comp_apply,LinearEquiv.coe_coe,back] using fr t v)
      (by
        apply LinearMap.ext
        intro q
        have z := congrArg (fun L : (Fin a→ℂ) →ₗ[ℂ] ((Fin a→ℂ) →ₗ[ℂ] ℂ) => L (coord q)) ft
        simpa only [G,f,LinearMap.sum_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearMap.zero_apply] using z)
    funext t
    change H t=0
    apply N.injective
    rw [map_zero]
    apply LinearMap.ext
    intro p
    have v := congrArg (fun fs : Fin m → (U × ℂ) →ₗ[ℂ] ((Fin a→ℂ) →ₗ[ℂ] ℂ) =>
      fs t (coord.symm p)) zero
    simpa only [G,f,LinearMap.comp_apply,LinearEquiv.coe_coe,coord.apply_symm_apply,
      Pi.zero_apply,LinearMap.zero_apply] using v
  · intro t h
    have pre : X (.inl (first t))=0 := coord.injective ((by simpa only [XX,back] using h : coord (X (.inl (first t)))=0).trans (map_zero _).symm)
    have hfst := congrArg Prod.fst pre
    exact xnz t (by simpa only [hx,Prod.fst_zero] using hfst)
  · intro t s ne c eq
    have pre : coord (X (.inl (first t)))=coord (c • X (.inl (first s))) := by
      simpa only [XX,back,map_smul] using eq
    have hpre := coord.injective pre
    rw [hx,hx] at hpre
    exact xsep t s ne c (congrArg Prod.fst hpre)

end CriticalExtreme

namespace CriticalExtreme

/-- Square batches of size 2a−1 with pairwise distinct marked row lines.
At a=4 use the explicit square witness; larger squares use a pinned tilt. -/
theorem separated_square (a : ℕ) (ha : 4≤a) :
    let m := 2*a-1
    let r := (a-1)*(a-1)
    ∃ first : Fin m ↪ Fin r, ∃ x : Fin r→Fin a→ℂ, ∃ y : Fin r→Fin a→ℂ,
      (∀ H : Fin m→Fin a × Fin a→ℂ,
        (∀ t s,(∑ ij,(x s ij.1*y s ij.2)*H t ij)=0) →
        (∀ t i,(∑ j,y (first t) j*H t (i,j))=0) →
        (∀ t j,(∑ i,x (first t) i*H t (i,j))=0) → (∑ t,H t)=0 → H=0) ∧
      (∀ t,x (first t)≠0) ∧ (∀ t s,t≠s → ∀ c : ℂ,x (first t)≠c • x (first s)) := by
  by_cases four : a=4
  · subst a
    exact four_square_marked
  have large : 5≤a := by omega
  obtain ⟨first,x,y,t₀,ij₀,xnz,xsep,ynz,ysep,pinned⟩ := pinned_core a large
  exact square_of_pinned a large first x y t₀ ij₀ xnz xsep ynz ysep pinned

/-- The extreme rectangle b=3a−2 attains the optimal batch size
(a+b)/2=2a−1 throughout the second normal level. -/
theorem extreme_marked_batch (a : ℕ) (ha : 4≤a) :
    let b := 3*a-2
    let m := 2*a-1
    let r := (a-1)*(b-1)-1
    ∃ first : Fin m ↪ Fin r, ∃ x : Fin r→Fin a→ℂ, ∃ y : Fin r→Fin b→ℂ,
    ∀ H : Fin m→Fin a × Fin b→ℂ,
      (∀ t s,(∑ ij,(x s ij.1*y s ij.2)*H t ij)=0) →
      (∀ t i,(∑ j,y (first t) j*H t (i,j))=0) →
      (∀ t j,(∑ i,x (first t) i*H t (i,j))=0) → (∑ t,H t)=0 → H=0 := by
  obtain ⟨mark,x,y,old,nz,apart⟩ := separated_square a ha
  have noSpan (i j : Fin (2*a-1)) (ne : i≠j) : x (mark i)∉Submodule.span ℂ {x (mark j)} := by
    intro h
    obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp h
    exact apart i j ne c e.symm
  have done := CriticalLastSlice.TwoPlanes.Cross.split_marked (a:=a) (b:=a) (w:=2*a-2) (m:=2*a-1)
    (by omega) (by omega) (by omega) (by omega) mark x y old nz noSpan
  rwa [show a+(2*a-2)=3*a-2 by omega] at done

end CriticalExtreme

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H1_R2.H1 := by
  intro a ha
  dsimp only
  rw [show (a + (3*a-2))/2 = 2*a-1 by omega]
  exact CriticalExtreme.extreme_marked_batch a (by omega)
