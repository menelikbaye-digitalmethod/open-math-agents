import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H1_R1_H2_R1

/-! Uniform propagation by two coordinates on each long axis for six slices. -/

namespace CriticalTensor

def q106 (a b c r : ℕ) : Prop :=
  ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
      ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))

/-- Two independent regular groups interact through one partial variation
of each point in the opposite group. -/
def q107 (a h extra : ℕ) : Prop :=
  ∃ x₁ x₂ : Fin extra → Fin a → ℂ, ∃ y z : Fin extra → Fin h → ℂ,
    ∀ T : Fin a → Fin h → Fin h → ℂ, ∃ v w : Fin extra → Fin h → ℂ, ∀ i j k,
      T i j k = ∑ t, (x₂ t i*(v t j*z t k) + x₁ t i*(y t j*w t k))

end CriticalTensor

namespace CriticalTensor

/-- A q60 witness on the two width-h q87 of a rectangular d-by-e base. -/
def q29 (a d e h base extra : ℕ) : Prop :=
  ∃ X : Fin extra → Fin a → ℂ,
    ∃ Y : Fin extra → (Fin h ⊕ Fin d) → ℂ, ∃ Z : Fin extra → (Fin h ⊕ Fin e) → ℂ,
    ∃ x : Fin base → Fin a → ℂ, ∃ y : Fin base → Fin d → ℂ, ∃ z : Fin base → Fin e → ℂ,
    ∀ T : Fin a → (Fin h ⊕ Fin d) → (Fin h ⊕ Fin e) → ℂ,
    ∃ U : Fin extra → Fin a → ℂ, ∃ V : Fin extra → (Fin h ⊕ Fin d) → ℂ,
    ∃ W : Fin extra → (Fin h ⊕ Fin e) → ℂ, ∃ v w : Fin base → Fin h → ℂ,
      ∀ i j k, (j.isLeft=true ∨ k.isLeft=true) →
        T i j k =
          (∑ t, (U t i*(Y t j*Z t k) + X t i*(V t j*Z t k) + X t i*(Y t j*W t k))) +
          ∑ t, (x t i*(j.elim (v t) (fun _ => 0) * k.elim (fun _ => 0) (z t)) +
            x t i*(j.elim (fun _ => 0) (y t) * k.elim (w t) (fun _ => 0)))

end CriticalTensor

namespace CriticalTensor.RectGrowth

open MvPolynomial

/-- A single surjective specialization gives a polynomial whose nonvanishing
guarantees surjectivity. Its determinant uses a fixed right inverse at that point. -/
lemma q3 {I J V : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (M : Matrix I J (MvPolynomial V ℂ)) (x₀ : V → ℂ)
    (h₀ : Function.Surjective (M.map (eval x₀)).mulVec) :
    ∃ Q : MvPolynomial V ℂ, Q ≠ 0 ∧ ∀ x : V → ℂ,
      eval x Q ≠ 0 → Function.Surjective (M.map (eval x)).mulVec := by
  obtain ⟨B, hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h₀
  let D := M * B.map (C : ℂ →+* MvPolynomial V ℂ)
  have specialize (x : V → ℂ) : eval x D.det = (M.map (eval x) * B).det := by
    have hconst : (B.map (C : ℂ →+* MvPolynomial V ℂ)).map (eval x) = B := by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, show D = _ from rfl, Matrix.map_mul, hconst]
  have hvalue : eval x₀ D.det = 1 := by rw [specialize, hB, Matrix.det_one]
  refine ⟨D.det, ?_, ?_⟩
  · intro he
    rw [he, map_zero] at hvalue
    exact zero_ne_one hvalue
  · intro x hx
    rw [specialize] at hx
    have hprod : Function.Surjective (M.map (eval x) * B).mulVec :=
      Matrix.mulVec_surjective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx))
    intro y
    obtain ⟨z, hz⟩ := hprod y
    refine ⟨B.mulVec z, ?_⟩
    rw [Matrix.mulVec_mulVec]
    exact hz

lemma q38 {V : Type} {P Q : MvPolynomial V ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ∃ x : V → ℂ, eval x P ≠ 0 ∧ eval x Q ≠ 0 := by
  by_contra! h
  apply (mul_ne_zero hP hQ)
  apply MvPolynomial.funext
  intro x
  rw [map_mul, map_zero]
  by_cases hx : eval x P = 0
  · exact mul_eq_zero.mpr (Or.inl hx)
  · exact mul_eq_zero.mpr (Or.inr (h x hx))

/-- Separate specializations can verify blocks depending on the same parameters:
the product of their certificate polynomials is nonzero over the complex numbers. -/
lemma q1 {K V : Type} [Fintype K] {I J : K → Type}
    [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)] [∀ k, Fintype (J k)]
    (M : ∀ k, Matrix (I k) (J k) (MvPolynomial V ℂ))
    (h : ∀ k, ∃ x : V → ℂ, Function.Surjective ((M k).map (eval x)).mulVec)
    (P : MvPolynomial V ℂ) (hP : P ≠ 0) :
    ∃ x : V → ℂ, eval x P ≠ 0 ∧ ∀ k, Function.Surjective ((M k).map (eval x)).mulVec := by
  classical
  choose z hz using h
  choose Q hQ hgood using fun k => q3 (M k) (z k) (hz k)
  have hprod : (∏ k, Q k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hQ k
  obtain ⟨x, hx, hrest⟩ := q38 hP hprod
  have hvals : (∏ k, eval x (Q k)) ≠ 0 := by simpa only [map_prod] using hrest
  exact ⟨x, hx, fun k => hgood k x (Finset.prod_ne_zero_iff.mp hvals k (Finset.mem_univ k))⟩

/-- A priority for each sector is enough. Distinct sectors at the same priority
are disjoint on their diagonal rows and columns. -/
lemma q5 {R C S : Type} [Fintype R] [Fintype C] [Fintype S] [DecidableEq S]
    (f : R → S) (g : C → S) (priority : S → Fin 3) (A : Matrix R C ℂ)
    (zero_above : ∀ i j, f i ≠ g j → priority (f i) ≤ priority (g j) → A i j=0)
    (local_maps : ∀ s : S, Function.Surjective
      (A.submatrix (fun i : {i // f i=s} => i.val) (fun j : {j // g j=s} => j.val)).mulVec) :
    Function.Surjective A.mulVec := by
  classical
  have hpre (j : R) : ∃ v : {k // g k=f j} → ℂ, ∀ i : {i // f i=f j},
      (∑ k, A i.val k.val * v k) = if i.val=j then 1 else 0 := by
    obtain ⟨v,hv⟩ := local_maps (f j) fun i => if i.val=j then 1 else 0
    exact ⟨v,fun i => congrFun hv i⟩
  choose v hv using hpre
  let B : Matrix C R ℂ := fun k j => if h : g k=f j then v j ⟨k,h⟩ else 0
  let L := A*B
  have entries (i j : R) : L i j = ∑ k : {k // g k=f j}, A i k.val*v j k := by
    change (∑ k : C, A i k*(if h : g k=f j then v j ⟨k,h⟩ else 0)) = _
    let F (k : C) := A i k * (if h : g k=f j then v j ⟨k,h⟩ else 0)
    have e := (Equiv.sumCompl (fun k : C => g k=f j)).sum_comp F
    rw [Fintype.sum_sum_type] at e
    have hp (q : {k // g k=f j}) : g q.val=f j := q.property
    have hn (q : {k // g k≠f j}) : g q.val≠f j := q.property
    simpa [F,hp,hn] using e.symm
  have off (i j : R) (h : f i ≠ f j) (hle : priority (f i) ≤ priority (f j)) : L i j=0 := by
    rw [entries]
    apply Finset.sum_eq_zero
    intro k _
    rw [zero_above i k.val (by simpa only [k.property] using h)
      (by simpa only [k.property] using hle),zero_mul]
  have triangular : L.BlockTriangular (fun i => OrderDual.toDual (priority (f i))) := by
    intro i j h
    change priority (f i) < priority (f j) at h
    exact off i j (fun he => (ne_of_lt h) (congrArg priority he)) (le_of_lt h)
  have diag (s : (Fin 3)ᵒᵈ) : L.toSquareBlock (fun i => OrderDual.toDual (priority (f i))) s = 1 := by
    ext i j
    obtain ⟨i,hi⟩ := i
    obtain ⟨j,hj⟩ := j
    have hlev : priority (f i)=priority (f j) := hi.trans hj.symm
    change L i j = _
    by_cases hij : f i=f j
    · rw [entries,hv j ⟨i,hij⟩,Matrix.one_apply]
      simp only [Subtype.mk.injEq]
    · rw [off i j hij (le_of_eq hlev),Matrix.one_apply]
      simp [show i ≠ j from fun h => hij (congrArg f h)]
  have detL : L.det=1 := by rw [triangular.det_fintype]; simp [diag]
  have hL : Function.Surjective L.mulVec := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (by rw [detL]; exact isUnit_one))
  intro y
  obtain ⟨z,hz⟩ := hL y
  refine ⟨B.mulVec z,?_⟩
  rw [Matrix.mulVec_mulVec]
  exact hz

/-- Transfer the row equations of a finite template to a global sector. Every
row needed by the sector has a local representative. Coincident selected
columns can be combined by summing their coefficients. -/
lemma q16 {R C I J : Type} [Fintype C] [DecidableEq C] [Fintype J]
    (A : Matrix R C ℂ) (L : Matrix I J ℂ) (rmap : I → R) (cmap : J → C)
    (hR : Function.Surjective rmap) (hM : ∀ i j, A (rmap i) (cmap j)=L i j)
    (hs : Function.Surjective L.mulVec) : Function.Surjective A.mulVec := by
  classical
  let E : Matrix C J ℂ := fun k j => if k=cmap j then 1 else 0
  have hcols (i j) : (A*E) (rmap i) j=L i j := by
    rw [Matrix.mul_apply]
    simpa [E,mul_ite,Finset.sum_ite_eq'] using hM i j
  intro y
  obtain ⟨z,hz⟩ := hs (fun i => y (rmap i))
  refine ⟨E.mulVec z,?_⟩
  rw [Matrix.mulVec_mulVec]
  funext r
  obtain ⟨i,rfl⟩ := hR r
  change (∑ j, (A*E) (rmap i) j*z j) = _
  simpa only [hcols,Matrix.mulVec,dotProduct] using congrFun hz i

end CriticalTensor.RectGrowth

namespace CriticalTensor.RectGrowth

open MvPolynomial

structure q30 where
  a : ℕ
  d : ℕ
  e : ℕ
  h : ℕ
  base : ℕ
  extra : ℕ

variable (p : q30)

abbrev Pt (G : Type) := Fin p.base ⊕ (G × Fin p.extra)
abbrev Axis (n : ℕ) (G : Type) := Fin n ⊕ (G × Fin p.h)
abbrev q39 (n : ℕ) := Fin p.h ⊕ Fin n
abbrev Dir (I J : Type) := Fin p.a ⊕ (I ⊕ J)
abbrev V (G : Type) := (Fin p.base × Dir p (Fin p.d) (Fin p.e)) ⊕ (G × Fin p.extra × Dir p (q39 p p.d) (q39 p p.e))
abbrev RR (G : Type) := Fin p.a × Axis p p.d G × Axis p p.e G
abbrev CC (G : Type) := Pt p G × Dir p (Axis p p.d G) (Axis p p.e G)
abbrev Pair (G : Type) := {z : G × G // z.1 ≠ z.2}
abbrev q88 (G : Type) := Unit ⊕ (G ⊕ Pair G)
abbrev Arm := (Fin p.h × Fin p.e) ⊕ ((Fin p.d × Fin p.h) ⊕ (Fin p.h × Fin p.h))

def arms : Arm p → q39 p p.d × q39 p p.e
  | .inl (j,k) => (.inl j,.inr k)
  | .inr (.inl (j,k)) => (.inr j,.inl k)
  | .inr (.inr (j,k)) => (.inl j,.inl k)

def loc {G : Type} {n : ℕ} (g : G) : q39 p n → Axis p n G
  | .inl u => .inr (g,u)
  | .inr j => .inl j

def Row {G : Type} : q88 G → Type
  | .inl _ => Fin p.a × Fin p.d × Fin p.e
  | .inr (.inl _) => Fin p.a × Arm p
  | .inr (.inr _) => Fin p.a × Fin p.h × Fin p.h

def Col {G : Type} : q88 G → Type
  | .inl _ => Fin p.base × Dir p (Fin p.d) (Fin p.e)
  | .inr (.inl _) => (Fin p.extra × Dir p (q39 p p.d) (q39 p p.e)) ⊕ (Fin p.base × (Fin p.h ⊕ Fin p.h))
  | .inr (.inr _) => Fin p.extra × (Fin p.h ⊕ Fin p.h)

instance {G : Type} (s : q88 G) : Fintype (Row p s) := by rcases s with u|g|z <;> dsimp [Row] <;> infer_instance
instance {G : Type} (s : q88 G) : DecidableEq (Row p s) := by rcases s with u|g|z <;> dsimp [Row] <;> infer_instance
instance {G : Type} (s : q88 G) : Fintype (Col p s) := by rcases s with u|g|z <;> dsimp [Col] <;> infer_instance
instance {G : Type} (s : q88 G) : DecidableEq (Col p s) := by rcases s with u|g|z <;> dsimp [Col] <;> infer_instance

def row {G : Type} : (s : q88 G) → Row p s → RR p G
  | .inl _,(i,j,k) => (i,.inl j,.inl k)
  | .inr (.inl g),(i,z) => (i,loc p g (arms p z).1,loc p g (arms p z).2)
  | .inr (.inr q),(i,j,k) => (i,.inr (q.val.1,j),.inr (q.val.2,k))

def col {G : Type} : (s : q88 G) → Col p s → CC p G
  | .inl _,(t,h) => (.inl t,h.map id (Sum.map Sum.inl Sum.inl))
  | .inr (.inl g),.inl (t,h) => (.inr (g,t),h.map id (Sum.map (loc p g) (loc p g)))
  | .inr (.inl g),.inr (t,.inl h) => (.inl t,.inr (.inl (.inr (g,h))))
  | .inr (.inl g),.inr (t,.inr h) => (.inl t,.inr (.inr (.inr (g,h))))
  | .inr (.inr q),(t,.inl h) => (.inr (q.val.2,t),.inr (.inl (.inr (q.val.1,h))))
  | .inr (.inr q),(t,.inr h) => (.inr (q.val.1,t),.inr (.inr (.inr (q.val.2,h))))

def lev {G : Type} : q88 G → Fin 3
  | .inl _ => 2
  | .inr (.inl _) => 1
  | .inr (.inr _) => 0

section
variable {G K : Type} [DecidableEq G] [CommSemiring K]

def A (x : V p G → K) : Pt p G → Fin p.a → K
  | .inl t,i => x (.inl (t,.inl i))
  | .inr (g,t),i => x (.inr (g,t,.inl i))

def tail {n : ℕ} (b : Fin p.base → Fin n → K) (B : G → Fin p.extra → q39 p n → K) : Pt p G → Axis p n G → K
  | .inl t,.inl j => b t j
  | .inl _,.inr _ => 0
  | .inr (g,t),.inl j => B g t (.inr j)
  | .inr (g,t),.inr (h,i) => if h=g then B g t (.inl i) else 0

def B (x : V p G → K) := tail p (n:=p.d) (fun t j => x (.inl (t,.inr (.inl j)))) (fun g t j => x (.inr (g,t,.inr (.inl j))))
def Cc (x : V p G → K) := tail p (n:=p.e) (fun t k => x (.inl (t,.inr (.inr k)))) (fun g t k => x (.inr (g,t,.inr (.inr k))))

def q60 (x : V p G → K) (r : RR p G) : CC p G → K
  | (t,.inl h) => if h=r.1 then B p x t r.2.1 * Cc p x t r.2.2 else 0
  | (t,.inr (.inl h)) => if h=r.2.1 then A p x t r.1 * Cc p x t r.2.2 else 0
  | (t,.inr (.inr h)) => if h=r.2.2 then A p x t r.1 * B p x t r.2.1 else 0

def full (x : V p G → K) : Matrix (Σ s : q88 G, Row p s) (Σ s : q88 G, Col p s) K :=
  fun r c => q60 p x (row p r.1 r.2) (col p c.1 c.2)

def q108 (x : V p G → K) (s : q88 G) : Matrix (Row p s) (Col p s) K :=
  fun r c => q60 p x (row p s r) (col p s c)

lemma q49 {n : ℕ} (b : Fin p.base → Fin n → K) (H : G → Fin p.extra → q39 p n → K)
    (g : G) (t : Fin p.extra) (j : q39 p n) : tail p b H (.inr (g,t)) (loc p g j) = H g t j := by
  cases j <;> simp [tail,loc]

omit [DecidableEq G] in
lemma q89 {n : ℕ} (g : G) (j k : q39 p n) : loc p g j=loc p g k ↔ j=k := by cases j <;> cases k <;> simp [loc]

private lemma q50 {L : Type} [CommSemiring L] {n : ℕ} (φ : K →+* L) (b : Fin p.base → Fin n → K)
    (H : G → Fin p.extra → q39 p n → K) (t : Pt p G) (j : Axis p n G) :
    φ (tail p b H t j) = tail p (fun t j => φ (b t j)) (fun g t j => φ (H g t j)) t j := by
  rcases t with t|⟨g,t⟩ <;> rcases j with j|⟨h,j⟩ <;> simp only [tail,map_zero]
  by_cases he : h=g <;> simp [he]

lemma q31 (x : V p G → ℂ) (s : q88 G) :
    (q108 p (MvPolynomial.X : V p G → MvPolynomial (V p G) ℂ) s).map (eval x) = q108 p x s := by
  ext r j
  change eval x (q60 p MvPolynomial.X (row p s r) (col p s j)) = q60 p x (row p s r) (col p s j)
  generalize hc : col p s j = z
  rcases z with ⟨t,h|h|h⟩ <;> rcases t with t|⟨g,t⟩ <;>
    simp only [q60,A,B,Cc,apply_ite,q50,map_mul,map_zero,eval_X]
  all_goals split <;> simp_all

end

lemma q51 {G : Type} [DecidableEq G] : Function.Surjective (fun z : Σ s : q88 G, Row p s => row p z.1 z.2) := by
  rintro ⟨i,j|⟨g,j⟩,k|⟨l,k⟩⟩
  · exact ⟨⟨.inl (),i,j,k⟩,rfl⟩
  · exact ⟨⟨.inr (.inl l),i,.inr (.inl (j,k))⟩,rfl⟩
  · exact ⟨⟨.inr (.inl g),i,.inl (j,k)⟩,rfl⟩
  · by_cases h : g=l
    · subst l
      exact ⟨⟨.inr (.inl g),i,.inr (.inr (j,k))⟩,rfl⟩
    · exact ⟨⟨.inr (.inr ⟨(g,l),h⟩),i,j,k⟩,rfl⟩

end CriticalTensor.RectGrowth

namespace CriticalTensor.RectGrowth

variable (p : q30) {G : Type} [DecidableEq G]

def q109 (a : Fin p.base → Fin p.a → ℂ) (b : Fin p.base → Fin p.d → ℂ) (c : Fin p.base → Fin p.e → ℂ)
    (A : G → Fin p.extra → Fin p.a → ℂ) (B : G → Fin p.extra → q39 p p.d → ℂ)
    (C : G → Fin p.extra → q39 p p.e → ℂ) : V p G → ℂ
  | .inl (t,.inl i) => a t i
  | .inl (t,.inr (.inl j)) => b t j
  | .inl (t,.inr (.inr k)) => c t k
  | .inr (g,t,.inl i) => A g t i
  | .inr (g,t,.inr (.inl j)) => B g t j
  | .inr (g,t,.inr (.inr k)) => C g t k

lemma q40 (hb : q106 p.a p.d p.e p.base) :
    ∃ x : V p G → ℂ, Function.Surjective (q108 p x (.inl ())).mulVec := by
  classical
  obtain ⟨a,b,c,hb⟩ := hb
  let x : V p G → ℂ := q109 p a b c 0 0 0
  refine ⟨x,?_⟩
  intro y
  obtain ⟨u,v,w,hu⟩ := hb fun i j k => y (i,j,k)
  let z : Fin p.base × Dir p (Fin p.d) (Fin p.e) → ℂ := fun (t,h) => h.elim (u t) (Sum.elim (v t) (w t))
  refine ⟨z,?_⟩
  funext r
  obtain ⟨i,j,k⟩ := r
  change (∑ s : Fin p.base × Dir p (Fin p.d) (Fin p.e), q60 p x (i,.inl j,.inl k) (col p (.inl ()) s) * z s) = y (i,j,k)
  rw [hu,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [q60,col,x,q109,A,B,Cc,tail,z,ite_mul,Finset.sum_ite_eq']
  ring

def q90 (y : Fin p.a × Arm p → ℂ) (i : Fin p.a) : q39 p p.d → q39 p p.e → ℂ
  | .inl j,.inl k => y (i,.inr (.inr (j,k)))
  | .inl j,.inr k => y (i,.inl (j,k))
  | .inr j,.inl k => y (i,.inr (.inl (j,k)))
  | .inr _,.inr _ => 0

lemma q20 (y : Fin p.a × Arm p → ℂ) (i : Fin p.a) (r : Arm p) :
    q90 p y i (arms p r).1 (arms p r).2=y (i,r) := by
  rcases r with ⟨j,k⟩|⟨j,k⟩|⟨j,k⟩ <;> rfl

lemma q52 (r : Arm p) : (arms p r).1.isLeft=true ∨ (arms p r).2.isLeft=true := by
  rcases r with ⟨j,k⟩|⟨j,k⟩|⟨j,k⟩ <;> simp [arms]

lemma q21 (g : G) (hr : q29 p.a p.d p.e p.h p.base p.extra) :
    ∃ x : V p G → ℂ, Function.Surjective (q108 p x (.inr (.inl g))).mulVec := by
  classical
  obtain ⟨aa,bb,cc,a,b,c,hr⟩ := hr
  let x : V p G → ℂ := q109 p a b c (fun _ => aa) (fun _ => bb) (fun _ => cc)
  refine ⟨x,?_⟩
  intro y
  obtain ⟨u,v,w,vb,wb,hu⟩ := hr (q90 p y)
  let z : (Fin p.extra × Dir p (q39 p p.d) (q39 p p.e)) ⊕ (Fin p.base × (Fin p.h ⊕ Fin p.h)) → ℂ
    | .inl (t,h) => h.elim (u t) (Sum.elim (v t) (w t))
    | .inr (t,h) => h.elim (vb t) (wb t)
  refine ⟨z,?_⟩
  funext r
  obtain ⟨i,r⟩ := r
  change (∑ s : (Fin p.extra × Dir p (q39 p p.d) (q39 p p.e)) ⊕ (Fin p.base × (Fin p.h ⊕ Fin p.h)),
    q60 p x (i,loc p g (arms p r).1,loc p g (arms p r).2) (col p (.inr (.inl g)) s) * z s) = y (i,r)
  rw [← q20 p y i r,hu i _ _ (q52 p r),Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [q60,col,x,q109,A,B,Cc,z,q49,q89,ite_mul,Finset.sum_ite_eq']
    ring
  · apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type]
    rcases r with ⟨j,k⟩|⟨j,k⟩|⟨j,k⟩ <;>
      simp [q60,col,x,q109,A,B,Cc,tail,z,arms,loc,ite_mul,Finset.sum_ite_eq'] <;> ring

lemma q32 (q : Pair G) (hc : q107 p.a p.h p.extra) :
    ∃ x : V p G → ℂ, Function.Surjective (q108 p x (.inr (.inr q))).mulVec := by
  classical
  obtain ⟨x₁,x₂,b,c,hc⟩ := hc
  let x : V p G → ℂ := q109 p 0 0 0 (fun g => if g=q.val.1 then x₁ else x₂)
    (fun _ t => Sum.elim (b t) 0) (fun _ t => Sum.elim (c t) 0)
  refine ⟨x,?_⟩
  intro y
  obtain ⟨v,w,hw⟩ := hc fun i j k => y (i,j,k)
  let z : Fin p.extra × (Fin p.h ⊕ Fin p.h) → ℂ := fun (t,h) => h.elim (v t) (w t)
  refine ⟨z,?_⟩
  funext r
  obtain ⟨i,j,k⟩ := r
  change (∑ s : Fin p.extra × (Fin p.h ⊕ Fin p.h),
    q60 p x (i,.inr (q.val.1,j),.inr (q.val.2,k)) (col p (.inr (.inr q)) s)*z s)=y (i,j,k)
  rw [hw,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type]
  simp [q60,col,x,q109,A,B,Cc,tail,z,ite_mul,Finset.sum_ite_eq',q.property.symm]
  ring

end CriticalTensor.RectGrowth

namespace CriticalTensor.RectGrowth

variable (p : q30) {G : Type} [DecidableEq G] (x : V p G → ℂ)

private lemma q53 (g : G) (r : Row p (.inr (.inl g))) (z : Col p (G:=G) (.inl ())) :
    q60 p x (row p (.inr (.inl g)) r) (col p (.inl ()) z)=0 := by
  rcases r with ⟨i,⟨j,k⟩|⟨j,k⟩|⟨j,k⟩⟩ <;> rcases z with ⟨t,h|h|h⟩ <;>
    simp [row,col,q60,arms,loc,B,Cc,tail]

private lemma q41 (g h : G) (gh : g ≠ h) (r : Row p (.inr (.inl g))) (z : Col p (.inr (.inl h))) :
    q60 p x (row p (.inr (.inl g)) r) (col p (.inr (.inl h)) z)=0 := by
  rcases r with ⟨i,⟨j,k⟩|⟨j,k⟩|⟨j,k⟩⟩ <;> rcases z with ⟨t,u|(u|u)|(u|u)⟩|⟨t,u|u⟩ <;>
    simp [row,col,q60,arms,loc,B,Cc,tail,gh,gh.symm]

private lemma q42 (q : Pair G) (r : Row p (.inr (.inr q))) (z : Col p (G:=G) (.inl ())) :
    q60 p x (row p (.inr (.inr q)) r) (col p (.inl ()) z)=0 := by
  rcases r with ⟨i,j,k⟩
  rcases z with ⟨t,h|h|h⟩ <;> simp [row,col,q60,B,Cc,tail]

private lemma q54 (q : Pair G) (h : G) (r : Row p (.inr (.inr q))) (z : Col p (.inr (.inl h))) :
    q60 p x (row p (.inr (.inr q)) r) (col p (.inr (.inl h)) z)=0 := by
  rcases q with ⟨⟨g,l⟩,hg⟩
  change g≠l at hg
  rcases r with ⟨i,j,k⟩
  rcases z with ⟨t,u|(u|u)|(u|u)⟩|⟨t,u|u⟩ <;>
    by_cases he : g=h <;> by_cases hf : l=h <;>
    simp_all [row,col,q60,loc,B,Cc,tail]
  all_goals grind

private lemma q33 (q q' : Pair G) (hpq : q≠q') (r : Row p (.inr (.inr q))) (z : Col p (.inr (.inr q'))) :
    q60 p x (row p (.inr (.inr q)) r) (col p (.inr (.inr q')) z)=0 := by
  rcases q with ⟨⟨a,b⟩,hab⟩
  rcases q' with ⟨⟨c,d⟩,hcd⟩
  have h : a=c → b≠d := by rintro rfl rfl; exact (hpq rfl).elim
  rcases r with ⟨i,j,k⟩
  rcases z with ⟨t,v|v⟩ <;> by_cases hac : a=c <;> by_cases hbd : b=d <;>
    simp_all [row,col,q60,B,Cc,tail,eq_comm]

lemma off (s t : q88 G) (h : s≠t) (hl : lev s≤lev t) (r : Row p s) (z : Col p t) :
    q60 p x (row p s r) (col p t z)=0 := by
  rcases s with ⟨⟩|g|q <;> rcases t with ⟨⟩|h'|q'
  · exact (h rfl).elim
  · exact (by decide : ¬((2:Fin 3)≤1)) hl |>.elim
  · exact (by decide : ¬((2:Fin 3)≤0)) hl |>.elim
  · exact q53 p x g r z
  · exact q41 p x g h' (fun e => h (e ▸ rfl)) r z
  · exact (by decide : ¬((1:Fin 3)≤0)) hl |>.elim
  · exact q42 p x q r z
  · exact q54 p x q h' r z
  · exact q33 p x q q' (fun e => h (e ▸ rfl)) r z

end CriticalTensor.RectGrowth

namespace CriticalTensor.RectGrowth

open MvPolynomial

variable (p : q30) {G : Type} [Fintype G] [DecidableEq G]

def q91 (x : V p G → ℂ) : Matrix (RR p G) (CC p G) ℂ := q60 p x

lemma q92 (hb : q106 p.a p.d p.e p.base) (hr : q29 p.a p.d p.e p.h p.base p.extra)
    (hc : q107 p.a p.h p.extra) : ∃ x : V p G → ℂ, Function.Surjective (q91 p x).mulVec := by
  classical
  have each (s : q88 G) : ∃ x : V p G → ℂ, Function.Surjective (q108 p x s).mulVec := by
    rcases s with ⟨⟩|g|q
    · exact q40 p hb
    · exact q21 p g hr
    · exact q32 p q hc
  let M (s : q88 G) := q108 p (MvPolynomial.X : V p G → MvPolynomial (V p G) ℂ) s
  have openSet (s : q88 G) : ∃ x : V p G → ℂ, Function.Surjective ((M s).map (eval x)).mulVec := by
    obtain ⟨x,h⟩ := each s
    exact ⟨x,by simpa only [M,q31] using h⟩
  obtain ⟨x,_,hx⟩ := q1 M openSet 1 one_ne_zero
  have hs (s : q88 G) : Function.Surjective (q108 p x s).mulVec := by simpa only [M,q31] using hx s
  have hfull : Function.Surjective (full p x).mulVec := by
    apply q5 (fun r => r.1) (fun j => j.1) lev (full p x)
    · rintro ⟨s,i⟩ ⟨t,j⟩ h ht
      exact off p x s t h ht i j
    · intro s
      apply q16 _ (q108 p x s) (fun i => ⟨⟨s,i⟩,rfl⟩) (fun j => ⟨⟨s,j⟩,rfl⟩)
      · rintro ⟨⟨t,i⟩,ht⟩
        change t=s at ht
        subst t
        exact ⟨i,rfl⟩
      · intro i j; rfl
      · exact hs s
  exact ⟨x,q16 (q91 p x) (full p x) (fun r => row p r.1 r.2) (fun j => col p j.1 j.2)
    (q51 p) (fun _ _ => rfl) hfull⟩

lemma q93 (x : V p G → ℂ) (z : CC p G → ℂ) (i : Fin p.a) (j : Axis p p.d G) (k : Axis p p.e G) :
    (q91 p x).mulVec z (i,j,k) = ∑ t : Pt p G,
      (z (t,.inl i)*(B p x t j*Cc p x t k) + A p x t i*(z (t,.inr (.inl j))*Cc p x t k) +
      A p x t i*(B p x t j*z (t,.inr (.inr k)))) := by
  classical
  change (∑ w : CC p G, q60 p x (i,j,k) w*z w)=_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [q60,ite_mul,Finset.sum_ite_eq']
  ring

end CriticalTensor.RectGrowth

namespace CriticalTensor

open RectGrowth

/-- A base q108, its border with one regular q108, and an ordered pair of regular
blocks suffice to q100 both axes by the same number of regular blocks. -/
lemma q43 (a d e h base extra t : ℕ) (hb : q106 a d e base)
    (hr : q29 a d e h base extra) (hc : q107 a h extra) :
    q106 a (d+h*t) (e+h*t) (base+extra*t) := by
  classical
  let p : q30 := ⟨a,d,e,h,base,extra⟩
  let G := Fin t
  let left : Fin (d+h*t) ≃ Axis p p.d G := Fintype.equivOfCardEq (by simp [G,p,Axis,Nat.mul_comm])
  let right : Fin (e+h*t) ≃ Axis p p.e G := Fintype.equivOfCardEq (by simp [G,p,Axis,Nat.mul_comm])
  let f : Fin (base+extra*t) ≃ Pt p G := Fintype.equivOfCardEq (by simp [G,p,Pt,Nat.mul_comm])
  obtain ⟨x,hx⟩ := q92 p (G:=G) hb hr hc
  refine ⟨fun t i => A p x (f t) i,fun t j => B p x (f t) (left j),fun t k => Cc p x (f t) (right k),?_⟩
  intro T
  obtain ⟨z,hz⟩ := hx fun r => T r.1 (left.symm r.2.1) (right.symm r.2.2)
  refine ⟨fun t i => z (f t,.inl i),fun t j => z (f t,.inr (.inl (left j))),
    fun t k => z (f t,.inr (.inr (right k))),?_⟩
  intro i j k
  have hw := (congrFun hz (i,left j,right k)).symm
  simp only [Equiv.symm_apply_apply] at hw
  rw [q93] at hw
  exact hw.trans (f.sum_comp (fun t => z (t,Sum.inl i)*(B p x t (left j)*Cc p x t (right k)) +
    A p x t i*(z (t,Sum.inr (Sum.inl (left j)))*Cc p x t (right k)) +
    A p x t i*(B p x t (left j)*z (t,Sum.inr (Sum.inr (right k)))))).symm

end CriticalTensor

namespace CriticalTensor

/-- Independent crossed blocks on complementary first-axis subspaces may be combined. -/
lemma q44 {a b h n m : ℕ} (hl : q107 a h n) (hr : q107 b h m) : q107 (a+b) h (n+m) := by
  classical
  obtain ⟨xl,ul,yl,zl,hl⟩ := hl
  obtain ⟨xr,ur,yr,zr,hr⟩ := hr
  let e : Fin a ⊕ Fin b ≃ Fin (a+b) := finSumFinEquiv
  let p : Fin n ⊕ Fin m ≃ Fin (n+m) := finSumFinEquiv
  let first (f : Fin n → Fin a → ℂ) (g : Fin m → Fin b → ℂ) (t : Fin (n+m)) (i : Fin (a+b)) : ℂ :=
    (p.symm t).elim (fun s => (e.symm i).elim (f s) 0) (fun s => (e.symm i).elim 0 (g s))
  let second (f : Fin n → Fin h → ℂ) (g : Fin m → Fin h → ℂ) (t : Fin (n+m)) := (p.symm t).elim f g
  refine ⟨first xl xr,first ul ur,second yl yr,second zl zr,?_⟩
  intro T
  obtain ⟨v₁,w₁,h₁⟩ := hl (fun i => T (e (.inl i)))
  obtain ⟨v₂,w₂,h₂⟩ := hr (fun i => T (e (.inr i)))
  refine ⟨second v₁ v₂,second w₁ w₂,?_⟩
  intro i j k
  obtain ⟨s,rfl⟩ := e.surjective i
  let term (t : Fin (n+m)) := first ul ur t (e s)*(second v₁ v₂ t j*second zl zr t k) +
    first xl xr t (e s)*(second yl yr t j*second w₁ w₂ t k)
  change T (e s) j k = ∑ t,term t
  rw [← p.sum_comp term,Fintype.sum_sum_type]
  cases s with
  | inl i => simpa [term,first,second] using h₁ i j k
  | inr i => simpa [term,first,second] using h₂ i j k

private lemma q8 : q107 2 2 2 := by
  let q (t j : Fin 2) : ℂ := if t=j then 1 else 0
  refine ⟨fun _ i => if i=0 then 1 else 0,fun _ i => if i=1 then 1 else 0,q,q,?_⟩
  intro T
  refine ⟨fun t j => T 1 j t,fun t k => T 0 t k,?_⟩
  intro i j k
  fin_cases i <;> simp [q,ite_mul,mul_ite,Finset.sum_ite_eq']

/-- The two crossed groups on three first coordinates give a unimodular twelve-by-twelve q96. -/
private lemma q6 : q107 3 2 3 := by
  let x₁ : Fin 3 → Fin 3 → ℂ := ![![1,0,0],![0,1,0],![0,0,1]]
  let x₂ : Fin 3 → Fin 3 → ℂ := ![![1,0,1],![0,1,1],![1,1,1]]
  let b : Fin 3 → Fin 2 → ℂ := ![![1,0],![0,1],![1,1]]
  refine ⟨x₁,x₂,b,b,?_⟩
  intro T
  let v : Fin 3 → Fin 2 → ℂ := ![
    ![T 0 1 0 - T 1 0 0 + T 2 0 0 - T 2 1 0, T 0 1 0 - T 0 1 1],
    ![-T 1 0 0 + T 1 0 1, -T 0 1 1 + T 1 0 1 - T 2 0 1 + T 2 1 1],
    ![T 1 0 0, T 0 1 1]]
  let w : Fin 3 → Fin 2 → ℂ := ![
    ![T 0 0 0 - T 0 1 0 - T 2 0 0 + T 2 1 0, T 0 0 1 - T 1 0 0],
    ![-T 0 1 1 + T 1 1 0, -T 1 0 1 + T 1 1 1 + T 2 0 1 - T 2 1 1],
    ![-T 0 1 0 + T 2 1 0, -T 1 0 1 + T 2 0 1]]
  refine ⟨v,w,?_⟩
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [Fin.sum_univ_three,Matrix.cons_val_two,x₁,x₂,b,v,w] <;> ring_nf <;> rfl

/-- At width two, two groups with one point per first coordinate span all crossed rows. -/
lemma q9 (a : ℕ) (ha : 2 ≤ a) : q107 a 2 a := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases h₂ : a=2
    · simpa [h₂] using q8
    by_cases h₃ : a=3
    · simpa [h₃] using q6
    have hsmall : q107 (a-2) 2 (a-2) := ih (a-2) (by omega) (by omega)
    simpa only [show a-2+2=a by omega] using q44 hsmall q8

end CriticalTensor

namespace CriticalTensor.ConsecutiveBorder.Binary

def q94 (b : Bool) : ℤ := if b then 1 else 0
def q55 (b : Bool) : ZMod 2 := if b then 1 else 0

lemma q22 (b : Bool) : ((q94 b : ℤ) : ZMod 2) = q55 b := by cases b <;> rfl

lemma q17 (a b : Bool) : q55 (a ^^ b) = q55 a + q55 b := by
  cases a <;> cases b <;> decide

/-- XOR of the columns whose index occurs in the mask. -/
def q34 (cols : ℕ → ℕ) (mask : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => q34 cols mask m ^^^ (if mask.testBit m then cols m else 0)

lemma q7 (cols : ℕ → ℕ) (mask row m : ℕ) :
    q55 ((q34 cols mask m).testBit row) =
      ∑ j ∈ Finset.range m, q55 ((cols j).testBit row) * q55 (mask.testBit j) := by
  induction m with
  | zero => simp [q34, q55]
  | succ m ih =>
    rw [q34, Nat.testBit_xor, q17, ih, Finset.sum_range_succ]
    cases mask.testBit m <;> simp [q55]

lemma q4 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι κ ℤ) (B : Matrix κ ι ℤ)
    (hab : A.map (Int.castRingHom (ZMod 2)) * B.map (Int.castRingHom (ZMod 2)) = 1) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  let C := A * B
  have h2 : ((C.det : ℤ) : ZMod 2) = 1 := by
    change (Int.castRingHom (ZMod 2)) C.det = 1
    rw [RingHom.map_det, RingHom.mapMatrix_apply, show C = A * B from rfl, Matrix.map_mul, hab,
      Matrix.det_one]
  have hne : C.det ≠ 0 := by
    intro he
    rw [he, Int.cast_zero] at h2
    exact zero_ne_one h2
  have hu : IsUnit (C.map (Int.castRingHom ℂ)).det := by
    apply isUnit_iff_ne_zero.mpr
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    change (C.det : ℂ) ≠ 0
    exact_mod_cast hne
  have hsurj : Function.Surjective (C.map (Int.castRingHom ℂ)).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hu)
  intro y
  obtain ⟨x, hx⟩ := hsurj y
  refine ⟨(B.map (Int.castRingHom ℂ)).mulVec x, ?_⟩
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul]
  exact hx

lemma q2 {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℤ) (cols masks : ℕ → ℕ)
    (hcols : ∀ i j, A i j = q94 ((cols j.val).testBit i.val))
    (hcheck : ∀ i : Fin d, q34 cols (masks i.val) m = 2 ^ i.val) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  let B : Matrix (Fin m) (Fin d) ℤ := fun j i => q94 ((masks i.val).testBit j.val)
  apply q4 A B
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  calc
    _ = ∑ k : Fin m, q55 ((cols k.val).testBit i.val) * q55 ((masks j.val).testBit k.val) := by
      apply Finset.sum_congr rfl
      intro k _
      change ((A i k : ℤ) : ZMod 2) * ((q94 ((masks j.val).testBit k.val) : ℤ) : ZMod 2) = _
      rw [hcols, q22, q22]
    _ = ∑ k ∈ Finset.range m, q55 ((cols k).testBit i.val) * q55 ((masks j.val).testBit k) := by
      exact Fin.sum_univ_eq_sum_range (fun k => q55 ((cols k).testBit i.val) *
        q55 ((masks j.val).testBit k)) m
    _ = q55 ((q34 cols (masks j.val) m).testBit i.val) := (q7 _ _ _ _).symm
    _ = _ := by
      rw [hcheck j, Nat.testBit_two_pow]
      by_cases h : i = j
      · subst j; simp [q55]
      · have hji : j.val ≠ i.val := fun hv => h (Fin.ext hv.symm)
        simp [h, hji, q55]

end CriticalTensor.ConsecutiveBorder.Binary

namespace CriticalTensor.ConsecutiveBorder

abbrev Side (d : ℕ) := Fin 2 ⊕ Fin d
abbrev Rows (a d e : ℕ) := (Fin 2 × Side e × Fin a) ⊕ (Fin d × Fin 2 × Fin a)
abbrev Cols (a d e r : ℕ) := (Fin a × (Side d ⊕ (Side e ⊕ Fin a))) ⊕ (Fin r × (Fin 2 ⊕ Fin 2))

def q95 {a d e : ℕ} : Rows a d e → Side d × Side e × Fin a
  | .inl (j,k,i) => (.inl j,k,i)
  | .inr (j,k,i) => (.inr j,.inl k,i)

def q96 {a d e r : ℕ} {K : Type} [CommSemiring K]
    (X : Fin a → Fin a → K) (Y : Fin a → Side d → K) (Z : Fin a → Side e → K)
    (x : Fin r → Fin a → K) (y : Fin r → Fin d → K) (z : Fin r → Fin e → K) :
    Matrix (Rows a d e) (Cols a d e r) K := fun row col =>
  let (j,k,i) := q95 row
  match col with
  | .inl (t,.inl h) => if h=j then X t i * Z t k else 0
  | .inl (t,.inr (.inl h)) => if h=k then X t i * Y t j else 0
  | .inl (t,.inr (.inr h)) => if h=i then Y t j * Z t k else 0
  | .inr (t,.inl h) => if Sum.inl h=j then x t i * k.elim (fun _ => 0) (z t) else 0
  | .inr (t,.inr h) => if Sum.inl h=k then x t i * j.elim (fun _ => 0) (y t) else 0

lemma q23 {a d e r : ℕ} (X : Fin a → Fin a → ℤ) (Y : Fin a → Side d → ℤ)
    (Z : Fin a → Side e → ℤ) (x : Fin r → Fin a → ℤ) (y : Fin r → Fin d → ℤ) (z : Fin r → Fin e → ℤ) :
    (q96 X Y Z x y z).map (Int.castRingHom ℂ) = q96 (fun t i => (X t i : ℂ)) (fun t j => (Y t j : ℂ))
      (fun t k => (Z t k : ℂ)) (fun t i => (x t i : ℂ)) (fun t j => (y t j : ℂ)) (fun t k => (z t k : ℂ)) := by
  have ec (P : Prop) [Decidable P] (v : ℤ) (w : ℂ) (hv : (v : ℂ)=w) :
      ((if P then v else 0 : ℤ) : ℂ) = (if P then w else 0) := by by_cases hp : P <;> simp [hp,hv]
  ext row col
  change ((q96 X Y Z x y z row col : ℤ) : ℂ) = _
  rcases row with ⟨j,k|k,i⟩|⟨j,k,i⟩ <;> rcases col with ⟨t,v|v|v⟩|⟨t,v|v⟩ <;>
    simp only [q96,q95,Sum.elim_inl,Sum.elim_inr]
  all_goals apply ec
  all_goals simp

def q61 {I J : Type} {n k : ℕ} (ei : I ≃ Fin n) (ej : J ≃ Fin k) : I × J ≃ Fin (n*k) :=
  (ei.prodCongr ej).trans finProdFinEquiv

def q97 {I J : Type} {n k : ℕ} (ei : I ≃ Fin n) (ej : J ≃ Fin k) : I ⊕ J ≃ Fin (n+k) :=
  (Equiv.sumCongr ei ej).trans finSumFinEquiv

def rows (a d e : ℕ) : Rows a d e ≃ Fin (2*((2+e)*a)+d*(2*a)) :=
  q97 (q61 (Equiv.refl _) (q61 finSumFinEquiv (Equiv.refl _))) (q61 (Equiv.refl _) finProdFinEquiv)

def cols (a d e r : ℕ) : Cols a d e r ≃ Fin (a*((2+d)+((2+e)+a))+r*(2+2)) :=
  q97 (q61 (Equiv.refl _) (q97 finSumFinEquiv (q97 finSumFinEquiv (Equiv.refl _))))
    (q61 (Equiv.refl _) finSumFinEquiv)

def q110 {n m : ℕ} (a : Array ℕ) (t : Fin n) (u : Fin m) : ℤ := Binary.q94 ((a[t.val]?.getD 0).testBit u.val)

end CriticalTensor.ConsecutiveBorder

namespace CriticalTensor.ConsecutiveBorder

open Binary

lemma q10 {I J : Type} [Fintype J] [DecidableEq J] {n k : ℕ} (M : Matrix I J ℤ)
    (er : I ≃ Fin n) (ec : J ≃ Fin k) (cols masks : ℕ → ℕ)
    (he : ∀ (i : Fin n) (j : Fin k), M (er.symm i) (ec.symm j) = q94 ((cols j.val).testBit i.val))
    (hc : ∀ i : Fin n, q34 cols (masks i.val) k=2^i.val) :
    Function.Surjective (M.map (Int.castRingHom ℂ)).mulVec := by
  let N := M.submatrix er.symm ec.symm
  have hs := q2 N cols masks he hc
  have hm : M.map (Int.castRingHom ℂ) = (N.map (Int.castRingHom ℂ)).submatrix er ec := by
    ext i j
    simp [N,Matrix.submatrix,Matrix.map_apply]
  rw [hm]
  intro T
  obtain ⟨v,hv⟩ := hs (T ∘ er.symm)
  refine ⟨v ∘ ec,?_⟩
  rw [Matrix.submatrix_mulVec_equiv]
  have hec : (v ∘ ec) ∘ ec.symm=v := by ext; simp
  rw [hec,hv]
  ext
  simp

def q98 (f : ℕ → Bool) (q111 : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => q98 f q111 n && f (q111+n)

def q99 (f : ℕ → Bool) (b : ℕ) := ∀ i < b, f i = true

lemma q24 (f : ℕ → Bool) : q99 f 0 := fun _ h => by omega

lemma q100 {f : ℕ → Bool} {b n : ℕ} (earlier : q99 f b) (h : q98 f b n = true) :
    q99 f (b+n) := by
  induction n with
  | zero => simpa using earlier
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    intro i hi
    by_cases h' : i < b+n
    · exact ih h₁ i h'
    · have he : i=b+n := by omega
      exact he ▸ h₂

structure q45 (f : ℕ → Bool) (n : ℕ) : Type where
  verified : q99 f n

def q111 (f : ℕ → Bool) : q45 f 0 := ⟨q24 f⟩

def q35 {f : ℕ → Bool} {b : ℕ} (prev : q45 f b) (n : ℕ)
    (h : q98 f b n = true) : q45 f (b+n) := ⟨q100 prev.verified h⟩

def q25 {I J : Type} {n k : ℕ} [NeZero n] (M : Matrix I J ℤ) (er : I ≃ Fin n)
    (ec : J ≃ Fin k) (a b : ℕ → ℕ) (i : ℕ) : Bool :=
  (List.finRange k).all (fun j => M (er.symm (Fin.ofNat n i)) (ec.symm j) == q94 ((a j.val).testBit i)) &&
    (q34 a (b i) k == 2^i)

lemma q62 {I J : Type} [Fintype J] [DecidableEq J] {n k : ℕ} [NeZero n]
    (M : Matrix I J ℤ) (er : I ≃ Fin n) (ec : J ≃ Fin k) (a b : ℕ → ℕ)
    (h : q99 (q25 M er ec a b) n) : Function.Surjective (M.map (Int.castRingHom ℂ)).mulVec := by
  apply q10 M er ec a b
  · intro i j
    have hv := (Bool.and_eq_true_iff.mp (h i.val i.isLt)).1
    have hj := List.all_eq_true.mp hv j (List.mem_finRange _)
    have he : Fin.ofNat n i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    simpa only [beq_iff_eq,he] using hj
  · intro i
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (h i.val i.isLt)).2

end CriticalTensor.ConsecutiveBorder


namespace CriticalTensor.ConsecutiveBorder

/-- Each stored word contains eight fixed-width natural numbers. -/
def q26 (t : Array ℕ) (width i : ℕ) : ℕ := (t[i/8]?.getD 0 >>> (width*(i%8))) % 2^width

end CriticalTensor.ConsecutiveBorder

namespace CriticalTensor.SixConsecutiveBorder

/-- The two-face condition with the factors fixed and the two base axes allowed to differ. -/
def q112 {D E N : Type} [Fintype N] (X : Fin 6 → Fin 6 → ℂ)
    (Y : Fin 6 → (Fin 2 ⊕ D) → ℂ) (Z : Fin 6 → (Fin 2 ⊕ E) → ℂ)
    (x : N → Fin 6 → ℂ) (y : N → D → ℂ) (z : N → E → ℂ) : Prop :=
  ∀ T : Fin 6 → (Fin 2 ⊕ D) → (Fin 2 ⊕ E) → ℂ,
    ∃ U : Fin 6 → Fin 6 → ℂ, ∃ V : Fin 6 → (Fin 2 ⊕ D) → ℂ, ∃ W : Fin 6 → (Fin 2 ⊕ E) → ℂ,
    ∃ v w : N → Fin 2 → ℂ, ∀ i j k, (j.isLeft=true ∨ k.isLeft=true) →
      T i j k = (∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))) +
        ∑ t, (x t i*(j.elim (v t) (fun _ => 0)*k.elim (fun _ => 0) (z t)) +
          x t i*(j.elim (fun _ => 0) (y t)*k.elim (w t) (fun _ => 0)))

def q63 (D E N : Type) [Fintype N] : Prop :=
  ∃ X : Fin 6 → Fin 6 → ℂ, ∃ Y : Fin 6 → (Fin 2 ⊕ D) → ℂ, ∃ Z : Fin 6 → (Fin 2 ⊕ E) → ℂ,
    ∃ x : N → Fin 6 → ℂ, ∃ y : N → D → ℂ, ∃ z : N → E → ℂ, q112 X Y Z x y z

/-- On each new interior coordinate the remaining rows form one 6-by-2 rectangle. -/
def Wing (O : Fin 6 → Fin 2 → ℂ) (X : Fin 6 → Fin 6 → ℂ) (pair : Fin 3 → Fin 6 → ℂ) : Prop :=
  ∀ T : Fin 6 → Fin 2 → ℂ, ∃ p : Fin 6 → ℂ, ∃ v : Fin 3 → Fin 2 → ℂ, ∀ i j,
    T i j = (∑ t, X t i*(p t*O t j)) + ∑ t, pair t i*v t j

private def join {D L : Type} (old : Fin 2 ⊕ D → ℂ) (new : L → ℂ) : Fin 2 ⊕ (D ⊕ L) → ℂ :=
  Sum.elim (fun j => old (.inl j)) (Sum.elim (fun j => old (.inr j)) new)

private def q113 {D L : Type} : Fin 2 ⊕ D → Fin 2 ⊕ (D ⊕ L) := Sum.map id Sum.inl

/-- Add one copy of a pair of narrow faces for each new coordinate; padding labels carry zero factors. -/
lemma q100 {D E N : Type} [Fintype N] (X : Fin 6 → Fin 6 → ℂ)
    (Y : Fin 6 → (Fin 2 ⊕ D) → ℂ) (Z : Fin 6 → (Fin 2 ⊕ E) → ℂ)
    (x : N → Fin 6 → ℂ) (y : N → D → ℂ) (z : N → E → ℂ) (base : q112 X Y Z x y z)
    (pair : Fin 3 → Fin 6 → ℂ) (left : Wing (fun t j => Z t (.inl j)) X pair)
    (right : Wing (fun t j => Y t (.inl j)) X pair) (L Q : Type) [Fintype L] [DecidableEq L] [Fintype Q] :
    q63 (D ⊕ L) (E ⊕ L) (N ⊕ ((L × Fin 3) ⊕ Q)) := by
  classical
  let unit (p l : L) : ℂ := if p=l then 1 else 0
  refine ⟨X,fun t => join (Y t) 0,fun t => join (Z t) 0,
    Sum.elim x (Sum.elim (fun p => pair p.2) 0),
    Sum.elim (fun t => Sum.elim (y t) 0) (Sum.elim (fun p => Sum.elim 0 (unit p.1)) 0),
    Sum.elim (fun t => Sum.elim (z t) 0) (Sum.elim (fun p => Sum.elim 0 (unit p.1)) 0),?_⟩
  intro T
  obtain ⟨U,V,W,v,w,core⟩ := base fun i j k => T i (q113 j) (q113 k)
  choose p vL hl using fun l : L => left (fun i k => T i (.inr (.inr l)) (.inl k))
  choose q vR hr using fun l : L => right (fun i j => T i (.inl j) (.inr (.inr l)))
  refine ⟨U,fun t => join (V t) (fun l => p l t),fun t => join (W t) (fun l => q l t),
    Sum.elim v (Sum.elim (fun g => vR g.1 g.2) 0), Sum.elim w (Sum.elim (fun g => vL g.1 g.2) 0),?_⟩
  rintro i (j|j|l) (k|k|g) he
  · simpa [join,q113,Fintype.sum_sum_type] using core i (.inl j) (.inl k) (Or.inl rfl)
  · simpa [join,q113,Fintype.sum_sum_type] using core i (.inl j) (.inr k) (Or.inl rfl)
  · simpa [join,unit,Fintype.sum_sum_type,Fintype.sum_prod_type,ite_mul,mul_ite,Finset.sum_ite_irrel,
      mul_comm,mul_left_comm,mul_assoc] using hr g i j
  · simpa [join,q113,Fintype.sum_sum_type] using core i (.inr j) (.inl k) (Or.inr rfl)
  · simp at he
  · simp at he
  · simpa [join,unit,Fintype.sum_sum_type,Fintype.sum_prod_type,ite_mul,mul_ite,Finset.sum_ite_irrel,
      mul_comm,mul_left_comm,mul_assoc] using hl l i k
  · simp at he
  · simp at he

lemma q64 {D E N : Type} [Fintype N] {d e r : ℕ} (ed : Fin d ≃ D) (ee : Fin e ≃ E)
    (en : Fin r ≃ N) (hs : q63 D E N) : q29 6 d e 2 r 6 := by
  classical
  obtain ⟨X,Y,Z,x,y,z,hs⟩ := hs
  let jd := Equiv.sumCongr (Equiv.refl (Fin 2)) ed
  let ke := Equiv.sumCongr (Equiv.refl (Fin 2)) ee
  refine ⟨X,fun t j => Y t (jd j),fun t k => Z t (ke k),fun t => x (en t),fun t j => y (en t) (ed j),
    fun t k => z (en t) (ee k),?_⟩
  intro T
  obtain ⟨U,V,W,v,w,hu⟩ := hs (fun i j k => T i (jd.symm j) (ke.symm k))
  refine ⟨U,fun t j => V t (jd j),fun t k => W t (ke k),fun t => v (en t),fun t => w (en t),?_⟩
  intro i j k he
  have edge : (jd j).isLeft=true ∨ (ke k).isLeft=true := by cases j <;> cases k <;> exact he
  have h := hu i (jd j) (ke k) edge
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at h
  rw [h]
  congr 1
  let term (t : N) := x t i*((jd j).elim (v t) (fun _ => 0)*(ke k).elim (fun _ => 0) (z t)) +
    x t i*((jd j).elim (fun _ => 0) (y t)*(ke k).elim (w t) (fun _ => 0))
  change (∑ t, term t) = _
  rw [← en.sum_comp term]
  apply Finset.sum_congr rfl
  intro t _
  cases j <;> cases k <;> rfl

end CriticalTensor.SixConsecutiveBorder

namespace CriticalTensor.SixConsecutiveBorder

open CriticalTensor.ConsecutiveBorder

lemma q13 {d e r : ℕ} (X : Fin 6 → Fin 6 → ℤ) (Y : Fin 6 → Side d → ℤ)
    (Z : Fin 6 → Side e → ℤ) (x : Fin r → Fin 6 → ℤ) (y : Fin r → Fin d → ℤ) (z : Fin r → Fin e → ℤ)
    (hs : Function.Surjective ((q96 X Y Z x y z).map (Int.castRingHom ℂ)).mulVec) :
    q112 (fun t i => (X t i : ℂ)) (fun t j => (Y t j : ℂ)) (fun t k => (Z t k : ℂ))
      (fun t i => (x t i : ℂ)) (fun t j => (y t j : ℂ)) (fun t k => (z t k : ℂ)) := by
  classical
  rw [q23] at hs
  intro T
  obtain ⟨v,hv⟩ := hs fun row => T (q95 row).2.2 (q95 row).1 (q95 row).2.1
  refine ⟨fun t i => v (.inl (t,.inr (.inr i))),fun t j => v (.inl (t,.inl j)),
    fun t k => v (.inl (t,.inr (.inl k))),fun t h => v (.inr (t,.inl h)),fun t h => v (.inr (t,.inr h)),?_⟩
  intro i j k hij
  obtain ⟨u,hu⟩ : ∃ u : Rows 6 d e,q95 u=(j,k,i) := by
    rcases j with j|j
    · exact ⟨.inl (j,k,i),rfl⟩
    · rcases k with k|k
      · exact ⟨.inr (j,k,i),rfl⟩
      · simp at hij
  have hh := (congrFun hv u).symm
  simp only [hu] at hh
  rw [hh]
  change (∑ q : Cols 6 d e r, q96 (fun t i => (X t i : ℂ)) (fun t j => (Y t j : ℂ))
    (fun t k => (Z t k : ℂ)) (fun t i => (x t i : ℂ)) (fun t j => (y t j : ℂ)) (fun t k => (z t k : ℂ))
    u q*v q) = _
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    rcases j with j|j <;> rcases k with k|k <;>
      simp [q96,hu,ite_mul,Fintype.sum_sum_type,Finset.sum_ite_eq'] <;> ring
  · apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type]
    rcases j with j|j <;> rcases k with k|k <;> simp [q96,hu,ite_mul,Finset.sum_ite_eq'] <;> ring

end CriticalTensor.SixConsecutiveBorder

namespace CriticalTensor.SixConsecutiveBorder

open CriticalTensor.ConsecutiveBorder

def q36 (O : Fin 6 → Fin 2 → ℤ) (X : Fin 6 → Fin 6 → ℤ) (pair : Fin 3 → Fin 6 → ℤ) :
    Matrix (Fin 6 × Fin 2) ((Fin 6) ⊕ (Fin 3 × Fin 2)) ℤ
  | (i,j),.inl t => X t i * O t j
  | (i,j),.inr (t,k) => if k=j then pair t i else 0

private lemma q18 (O : Fin 6 → Fin 2 → ℤ) (X : Fin 6 → Fin 6 → ℤ) (pair : Fin 3 → Fin 6 → ℤ)
    (hs : Function.Surjective ((q36 O X pair).map (Int.castRingHom ℂ)).mulVec) :
    Wing (fun t j => (O t j : ℂ)) (fun t i => (X t i : ℂ)) (fun t i => (pair t i : ℂ)) := by
  intro T
  obtain ⟨p,hp⟩ := hs fun ij => T ij.1 ij.2
  refine ⟨fun t => p (.inl t),fun t j => p (.inr (t,j)),?_⟩
  intro i j
  refine (congrFun hp (i,j)).symm.trans ?_
  change (∑ c : Fin 6 ⊕ (Fin 3 × Fin 2), ((q36 O X pair (i,j) c : ℤ):ℂ)*p c) = _
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro l _
    simp only [q36,Int.cast_mul]
    ring
  · apply Finset.sum_congr rfl
    intro l _
    simp [q36,apply_ite,ite_mul,Finset.sum_ite_eq']

end CriticalTensor.SixConsecutiveBorder

namespace CriticalTensor.SixConsecutiveBorder

open CriticalTensor.ConsecutiveBorder

def q114 (s : Fin 6) (i : Fin 6) : ℤ := q110 #[1,2,4,8,16,32] s i
def q115 (s : Fin 6) (i : Side 2) : ℤ := q110 #[2,7,15,13,5,14] s (finSumFinEquiv i)
def q116 (s : Fin 6) (i : Side 3) : ℤ := q110 #[31,1,18,23,14,5] s (finSumFinEquiv i)
def q117 (s : Fin 2) (i : Fin 6) : ℤ := q110 #[59,14] s i
def q118 (s : Fin 2) (i : Fin 2) : ℤ := q110 #[2,1] s i
def q119 (s : Fin 2) (i : Fin 3) : ℤ := q110 #[5,4] s i
def pair (s : Fin 3) (i : Fin 6) : ℤ := q110 #[3,12,48] s i

private def M := q96 q114 q115 q116 q117 q118 q119
private def q27 := q26 #[
    0x1000000000000000000000040000000000000000000001000000000000000000000040000000041000000000000000000000041000000000000000000000041041040000000000000000000001041041,
    0x2000000820820800000000000000410410400000000000000208208200000000000000104104100000000000000082082080000000000000041041040000000000000040000000000000,
    0x80000002000000000000002000000080000000000000080000002000000080000002000000080000002000000080000002002000000000000000000000002000000000000000000000000000080000000,
    0x100004000000000000000000000004000100000020000000800000020000010000000400000010000008000000200000008000004000000100000004000002000000080000002000001000000040000001,
    0x40040040001001000040000000100000004000000000000004000000100000000000000100000004000100100000004000000100004004000000100000004100000000000000000000000100000000000000000,
    0x208000000000000000000000200208200000000000000000000008008208800800800020020000800400400400010010000400200200200008008000200100100100004004000100080080080002002000080,
    0x82082000000002002082041041000000001001041000000000000008000000000000000000000200000000000000000000008000200200000000000000200008008000000000000008208000000000000000000,
    0x400000000000000000000000400000000000000000000000010410000000000000000000000000410400820820000000020020820410410000000010010410208208000000008008208104104000000004004104,
    0x100000000000104100000080000000000082080000040000000000041040000000000000010000000000000000000000400000000000000000000010000000400000000000000400000010000000000000010,
    0x20020000000800000000020000000000000000000000020000000000000000000000000800800000000000000000000000020020000800000000000820800000400000000000410400000200000000000208200,
    0x8008000200200000000004004000100100000000002002000080080000000001001000040040000000000000800000000000000000000020000000000000000000000800000000000800800000020000000000,
    0x38000000000000000000000000000e000000ec000000000000000000003b000000000000000000000000ec0ec000000000000000000000003b03b000020020000800800000000010010000400400000000,
    0x38000000000000000000000e000000000000000] 84
private def q14 := q26 #[
    0x802800500025994040102100000100020000000800100009b0000300000000000080000000c928f156a41b440bc8f624b20020000000027900000000000404000c0010fa02280f10c00000000000000000000002000010104117841d000001040040,
    0x20000000000000400000c0010fa03680f10c0000080000000000000009c000010004117845d0080010400c2050a6258e116ac2008348135c000000024000000000000000002000000003990000000000040000040000fa00040f10400,
    0x9081b5d2216e86000118137c00000006500000000000000000000000000400000000000000000000001000037c000080000000000002000400019e100000000000004000000000000d0000320000000000080000000000000040000000000000000,
    0x4000000000000000000000000001005082258e116a82008348135c000000100000000000000000000000000003e80000000000040000040000fa00000f104000000001000000000003c41000000000200000000001000015,
    0x3000000000010102f0200000040000040000fa00b40f1040000080010002000400014210000000000000000000000000200000380000000000000000000000000010000000010000000000000400007c000020000000400000c0000fa031c0f10c00,
    0x3c0000000000000000000c828f141201b440bd8f624b20000004000053900020000000400000c0010fa02680f10c0000080000000000000001c000000000000000000000000004000021a000200040000000000000000013a000080010002000,
    0x1000000000001c410000000000000000000000000f200001e0002000400000010000c828f152a01b4c0bc8f604b200000000000010000000040000000000001000017c000080000000000002000400009e1000000000000000000000000080,
    0x2000400005b900000000000004000000100001344000000000000000000000000008000010104117841d0000000400500002000000000000000000000000000012000000010002000300000000003e802f0200000040000040000fa00bc0f10400,
    0xc024a05c30044400025000200000000040000000000000000020004000059900000000000000000000000000100000000802000400005990040000000010104117841d0000000400540000080000000000000000000c928f157a41b440bc8f624b2,
    0x4000240000010004117841d00000004000800001000000000000000000000000001784000000000000000000004000074000000000000000000000000000404000000000000000000000000010000010004117841d000000040000,
    0xc001005c10040400025000200000000080000000000000000000004000070000000000000000000000000000200000000] 98
private def q56 := q25 M (rows 6 2 3) (cols 6 2 3 2) q27 q14
private def q101 : q45 q56 4 := q35 (q111 q56) 4 (by decide +kernel)
private def q102 : q45 q56 8 := q35 q101 4 (by decide +kernel)
private def q65 : q45 q56 12 := q35 q102 4 (by decide +kernel)
private def q66 : q45 q56 16 := q35 q65 4 (by decide +kernel)
private def q67 : q45 q56 20 := q35 q66 4 (by decide +kernel)
private def q68 : q45 q56 24 := q35 q67 4 (by decide +kernel)
private def q69 : q45 q56 28 := q35 q68 4 (by decide +kernel)
private def q70 : q45 q56 32 := q35 q69 4 (by decide +kernel)
private def q71 : q45 q56 36 := q35 q70 4 (by decide +kernel)
private def q72 : q45 q56 40 := q35 q71 4 (by decide +kernel)
private def q73 : q45 q56 44 := q35 q72 4 (by decide +kernel)
private def q74 : q45 q56 48 := q35 q73 4 (by decide +kernel)
private def q75 : q45 q56 52 := q35 q74 4 (by decide +kernel)
private def q76 : q45 q56 56 := q35 q75 4 (by decide +kernel)
private def q77 : q45 q56 60 := q35 q76 4 (by decide +kernel)
private def q78 : q45 q56 64 := q35 q77 4 (by decide +kernel)
private def q79 : q45 q56 68 := q35 q78 4 (by decide +kernel)
private def q80 : q45 q56 72 := q35 q79 4 (by decide +kernel)
private def q81 : q45 q56 76 := q35 q80 4 (by decide +kernel)
private def q82 : q45 q56 80 := q35 q81 4 (by decide +kernel)
private def q83 : q45 q56 84 := q35 q82 4 (by decide +kernel)

lemma seed : q112 (fun t i => (q114 t i : ℂ)) (fun t j => (q115 t j : ℂ)) (fun t k => (q116 t k : ℂ))
    (fun t i => (q117 t i : ℂ)) (fun t j => (q118 t j : ℂ)) (fun t k => (q119 t k : ℂ)) :=
  q13 q114 q115 q116 q117 q118 q119 (q62 M (rows 6 2 3) (cols 6 2 3 2) q27 q14 q83.verified)

private def q120 := q36 (fun t j => q116 t (.inl j)) q114 pair
private def q28 := q26 #[
    0xa0054002000c0020004003,
    0xa005000a0050] 12
private def q15 := q26 #[
    0x20420c00430c0c3002043042,
    0x810020010420] 12
private def q57 := q25 q120 (finProdFinEquiv) (q97 (Equiv.refl (Fin 6)) finProdFinEquiv) q28 q15
private def q103 : q45 q57 4 := q35 (q111 q57) 4 (by decide +kernel)
private def q104 : q45 q57 8 := q35 q103 4 (by decide +kernel)
private def q84 : q45 q57 12 := q35 q104 4 (by decide +kernel)

lemma q46 : Wing (fun t j => (q116 t (.inl j) : ℂ)) (fun t i => (q114 t i : ℂ)) (fun t i => (pair t i : ℂ)) :=
  q18 (fun t j => q116 t (.inl j)) q114 pair (q62 q120 (finProdFinEquiv) (q97 (Equiv.refl (Fin 6)) finProdFinEquiv) q28 q15 q84.verified)

private def q105 := q36 (fun t j => q115 t (.inl j)) q114 pair
private def q19 := q26 #[
    0xa00580010004003000c002,
    0xa005000a0050] 12
private def q11 := q26 #[
    0x30c00810c1080810830010c3,
    0x20410820010] 12
private def q47 := q25 q105 (finProdFinEquiv) (q97 (Equiv.refl (Fin 6)) finProdFinEquiv) q19 q11
private def q85 : q45 q47 4 := q35 (q111 q47) 4 (by decide +kernel)
private def q86 : q45 q47 8 := q35 q85 4 (by decide +kernel)
private def q58 : q45 q47 12 := q35 q86 4 (by decide +kernel)

lemma q37 : Wing (fun t j => (q115 t (.inl j) : ℂ)) (fun t i => (q114 t i : ℂ)) (fun t i => (pair t i : ℂ)) :=
  q18 (fun t j => q115 t (.inl j)) q114 pair (q62 q105 (finProdFinEquiv) (q97 (Equiv.refl (Fin 6)) finProdFinEquiv) q19 q11 q58.verified)

end CriticalTensor.SixConsecutiveBorder

namespace CriticalTensor.SixConsecutiveBorder

open CriticalTensor.ConsecutiveBorder

/-- Starting with the 2-by-3 base, each additional interior coordinate on both axes
requires three more old points. Further zero old summands may be adjoined. -/
lemma q87 (k padding : ℕ) : q29 6 (2+k) (3+k) 2 (2+(k*3+padding)) 6 := by
  let w := q100 (fun t i => (q114 t i : ℂ)) (fun t j => (q115 t j : ℂ)) (fun t j => (q116 t j : ℂ))
    (fun t i => (q117 t i : ℂ)) (fun t j => (q118 t j : ℂ)) (fun t j => (q119 t j : ℂ)) seed
    (fun t i => (pair t i : ℂ)) q46 q37 (Fin k) (Fin padding)
  exact q64 finSumFinEquiv.symm finSumFinEquiv.symm
    (q97 (Equiv.refl (Fin 2)) (q97 finProdFinEquiv (Equiv.refl (Fin padding)))).symm w

end CriticalTensor.SixConsecutiveBorder

namespace CriticalTensor.SixConsecutive

/-- The two-column border admits every old point count at least 3m−4. -/
theorem q12 (m r : ℕ) (hm : 6 ≤ m) (hr : 3 * m - 4 ≤ r) :
    q29 6 m (m + 1) 2 r 6 := by
  let k := m - 2
  let padding := r - (3 * m - 4)
  have left : 2 + k = m := by dsimp only [k]; omega
  have right : 3 + k = m + 1 := by omega
  have points : 2 + (k * 3 + padding) = r := by dsimp only [k,padding]; omega
  simpa only [left,right,points] using SixConsecutiveBorder.q87 k padding

/-- Any spanning six-slice configuration above the border threshold extends
by two coordinates on each long axis at the cost of six new points. -/
theorem q48 (m r : ℕ) (hm : 6 ≤ m) (hr : 3 * m - 4 ≤ r)
    (span : q106 6 m (m + 1) r) : q106 6 (m + 2) (m + 3) (r + 6) := by
  simpa only [Nat.mul_one,Nat.add_assoc] using
    q43 6 m (m + 1) 2 r 6 1 span (q12 m r hm hr) (q9 6 (by decide))

end CriticalTensor.SixConsecutive

theorem OMA.solution :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 :=
  CriticalTensor.SixConsecutive.q48
