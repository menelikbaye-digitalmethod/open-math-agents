import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R2_H1_R1
import Mathlib

/-!
Friedland conjecture, the width-two extension for format (5,m,m+1).
The base witnesses at m = 7 and m = 8 reuse Genbox's proof in PR #36721.
The block extension reuses mattdorman's proof in PR #7157.
The two new border witnesses are certified modulo 7 and lifted to the complex numbers.
-/

/-! Width-two growth for rectangular tensors with a spanning base and border. -/

namespace CriticalTensor

def Spans (a b c r : ℕ) : Prop :=
  ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
      ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))

/-- A diagonal block with a regular coordinate part of length h and a base of length d. -/
def Border (a d h base extra : ℕ) : Prop :=
  ∃ X : Fin extra → Fin a → ℂ, ∃ Y Z : Fin extra → (Fin h ⊕ Fin d) → ℂ,
  ∃ x : Fin base → Fin a → ℂ, ∃ y z : Fin base → Fin d → ℂ,
    ∀ T : Fin a → (Fin h ⊕ Fin d) → (Fin h ⊕ Fin d) → ℂ,
    ∃ U : Fin extra → Fin a → ℂ, ∃ V W : Fin extra → (Fin h ⊕ Fin d) → ℂ,
    ∃ v w : Fin base → Fin h → ℂ, ∀ i j k, (j.isLeft=true ∨ k.isLeft=true) →
      T i j k =
        (∑ t, (U t i*(Y t j*Z t k) + X t i*(V t j*Z t k) + X t i*(Y t j*W t k))) +
        ∑ t, (x t i*(j.elim (v t) (fun _ => 0) * k.elim (fun _ => 0) (z t)) +
          x t i*(j.elim (fun _ => 0) (y t) * k.elim (w t) (fun _ => 0)))

/-- Two independent regular groups interact through one partial variation
of each point in the opposite group. -/
def Cross (a h extra : ℕ) : Prop :=
  ∃ x₁ x₂ : Fin extra → Fin a → ℂ, ∃ y z : Fin extra → Fin h → ℂ,
    ∀ T : Fin a → Fin h → Fin h → ℂ, ∃ v w : Fin extra → Fin h → ℂ, ∀ i j k,
      T i j k = ∑ t, (x₂ t i*(v t j*z t k) + x₁ t i*(y t j*w t k))

end CriticalTensor

namespace CriticalTensor

/-- A tangent witness on the two width-h borders of a rectangular d-by-e base. -/
def RectBorder (a d e h base extra : ℕ) : Prop :=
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
lemma surjectivity_polynomial {I J V : Type} [Fintype I] [DecidableEq I] [Fintype J]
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

lemma avoid_two {V : Type} {P Q : MvPolynomial V ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0) :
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
lemma simultaneous_surjectivity {K V : Type} [Fintype K] {I J : K → Type}
    [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)] [∀ k, Fintype (J k)]
    (M : ∀ k, Matrix (I k) (J k) (MvPolynomial V ℂ))
    (h : ∀ k, ∃ x : V → ℂ, Function.Surjective ((M k).map (eval x)).mulVec)
    (P : MvPolynomial V ℂ) (hP : P ≠ 0) :
    ∃ x : V → ℂ, eval x P ≠ 0 ∧ ∀ k, Function.Surjective ((M k).map (eval x)).mulVec := by
  classical
  choose z hz using h
  choose Q hQ hgood using fun k => surjectivity_polynomial (M k) (z k) (hz k)
  have hprod : (∏ k, Q k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hQ k
  obtain ⟨x, hx, hrest⟩ := avoid_two hP hprod
  have hvals : (∏ k, eval x (Q k)) ≠ 0 := by simpa only [map_prod] using hrest
  exact ⟨x, hx, fun k => hgood k x (Finset.prod_ne_zero_iff.mp hvals k (Finset.mem_univ k))⟩

/-- A priority for each sector is enough. Distinct sectors at the same priority
are disjoint on their diagonal rows and columns. -/
lemma graded_surjective {R C S : Type} [Fintype R] [Fintype C] [Fintype S] [DecidableEq S]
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
lemma cover_matrix {R C I J : Type} [Fintype C] [DecidableEq C] [Fintype J]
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

structure Dimensions where
  a : ℕ
  d : ℕ
  e : ℕ
  h : ℕ
  base : ℕ
  extra : ℕ

variable (p : Dimensions)

abbrev Pt (G : Type) := Fin p.base ⊕ (G × Fin p.extra)
abbrev Axis (n : ℕ) (G : Type) := Fin n ⊕ (G × Fin p.h)
abbrev LocalAxis (n : ℕ) := Fin p.h ⊕ Fin n
abbrev Dir (I J : Type) := Fin p.a ⊕ (I ⊕ J)
abbrev V (G : Type) := (Fin p.base × Dir p (Fin p.d) (Fin p.e)) ⊕ (G × Fin p.extra × Dir p (LocalAxis p p.d) (LocalAxis p p.e))
abbrev RR (G : Type) := Fin p.a × Axis p p.d G × Axis p p.e G
abbrev CC (G : Type) := Pt p G × Dir p (Axis p p.d G) (Axis p p.e G)
abbrev Pair (G : Type) := {z : G × G // z.1 ≠ z.2}
abbrev Sector (G : Type) := Unit ⊕ (G ⊕ Pair G)
abbrev Arm := (Fin p.h × Fin p.e) ⊕ ((Fin p.d × Fin p.h) ⊕ (Fin p.h × Fin p.h))

def arms : Arm p → LocalAxis p p.d × LocalAxis p p.e
  | .inl (j,k) => (.inl j,.inr k)
  | .inr (.inl (j,k)) => (.inr j,.inl k)
  | .inr (.inr (j,k)) => (.inl j,.inl k)

def loc {G : Type} {n : ℕ} (g : G) : LocalAxis p n → Axis p n G
  | .inl u => .inr (g,u)
  | .inr j => .inl j

def Row {G : Type} : Sector G → Type
  | .inl _ => Fin p.a × Fin p.d × Fin p.e
  | .inr (.inl _) => Fin p.a × Arm p
  | .inr (.inr _) => Fin p.a × Fin p.h × Fin p.h

def Col {G : Type} : Sector G → Type
  | .inl _ => Fin p.base × Dir p (Fin p.d) (Fin p.e)
  | .inr (.inl _) => (Fin p.extra × Dir p (LocalAxis p p.d) (LocalAxis p p.e)) ⊕ (Fin p.base × (Fin p.h ⊕ Fin p.h))
  | .inr (.inr _) => Fin p.extra × (Fin p.h ⊕ Fin p.h)

instance {G : Type} (s : Sector G) : Fintype (Row p s) := by rcases s with u|g|z <;> dsimp [Row] <;> infer_instance
instance {G : Type} (s : Sector G) : DecidableEq (Row p s) := by rcases s with u|g|z <;> dsimp [Row] <;> infer_instance
instance {G : Type} (s : Sector G) : Fintype (Col p s) := by rcases s with u|g|z <;> dsimp [Col] <;> infer_instance
instance {G : Type} (s : Sector G) : DecidableEq (Col p s) := by rcases s with u|g|z <;> dsimp [Col] <;> infer_instance

def row {G : Type} : (s : Sector G) → Row p s → RR p G
  | .inl _,(i,j,k) => (i,.inl j,.inl k)
  | .inr (.inl g),(i,z) => (i,loc p g (arms p z).1,loc p g (arms p z).2)
  | .inr (.inr q),(i,j,k) => (i,.inr (q.val.1,j),.inr (q.val.2,k))

def col {G : Type} : (s : Sector G) → Col p s → CC p G
  | .inl _,(t,h) => (.inl t,h.map id (Sum.map Sum.inl Sum.inl))
  | .inr (.inl g),.inl (t,h) => (.inr (g,t),h.map id (Sum.map (loc p g) (loc p g)))
  | .inr (.inl g),.inr (t,.inl h) => (.inl t,.inr (.inl (.inr (g,h))))
  | .inr (.inl g),.inr (t,.inr h) => (.inl t,.inr (.inr (.inr (g,h))))
  | .inr (.inr q),(t,.inl h) => (.inr (q.val.2,t),.inr (.inl (.inr (q.val.1,h))))
  | .inr (.inr q),(t,.inr h) => (.inr (q.val.1,t),.inr (.inr (.inr (q.val.2,h))))

def lev {G : Type} : Sector G → Fin 3
  | .inl _ => 2
  | .inr (.inl _) => 1
  | .inr (.inr _) => 0

section
variable {G K : Type} [DecidableEq G] [CommSemiring K]

def A (x : V p G → K) : Pt p G → Fin p.a → K
  | .inl t,i => x (.inl (t,.inl i))
  | .inr (g,t),i => x (.inr (g,t,.inl i))

def tail {n : ℕ} (b : Fin p.base → Fin n → K) (B : G → Fin p.extra → LocalAxis p n → K) : Pt p G → Axis p n G → K
  | .inl t,.inl j => b t j
  | .inl _,.inr _ => 0
  | .inr (g,t),.inl j => B g t (.inr j)
  | .inr (g,t),.inr (h,i) => if h=g then B g t (.inl i) else 0

def B (x : V p G → K) := tail p (n:=p.d) (fun t j => x (.inl (t,.inr (.inl j)))) (fun g t j => x (.inr (g,t,.inr (.inl j))))
def Cc (x : V p G → K) := tail p (n:=p.e) (fun t k => x (.inl (t,.inr (.inr k)))) (fun g t k => x (.inr (g,t,.inr (.inr k))))

def tangent (x : V p G → K) (r : RR p G) : CC p G → K
  | (t,.inl h) => if h=r.1 then B p x t r.2.1 * Cc p x t r.2.2 else 0
  | (t,.inr (.inl h)) => if h=r.2.1 then A p x t r.1 * Cc p x t r.2.2 else 0
  | (t,.inr (.inr h)) => if h=r.2.2 then A p x t r.1 * B p x t r.2.1 else 0

def full (x : V p G → K) : Matrix (Σ s : Sector G, Row p s) (Σ s : Sector G, Col p s) K :=
  fun r c => tangent p x (row p r.1 r.2) (col p c.1 c.2)

def block (x : V p G → K) (s : Sector G) : Matrix (Row p s) (Col p s) K :=
  fun r c => tangent p x (row p s r) (col p s c)

lemma tail_loc {n : ℕ} (b : Fin p.base → Fin n → K) (H : G → Fin p.extra → LocalAxis p n → K)
    (g : G) (t : Fin p.extra) (j : LocalAxis p n) : tail p b H (.inr (g,t)) (loc p g j) = H g t j := by
  cases j <;> simp [tail,loc]

omit [DecidableEq G] in
lemma loc_eq {n : ℕ} (g : G) (j k : LocalAxis p n) : loc p g j=loc p g k ↔ j=k := by cases j <;> cases k <;> simp [loc]

private lemma tail_map {L : Type} [CommSemiring L] {n : ℕ} (φ : K →+* L) (b : Fin p.base → Fin n → K)
    (H : G → Fin p.extra → LocalAxis p n → K) (t : Pt p G) (j : Axis p n G) :
    φ (tail p b H t j) = tail p (fun t j => φ (b t j)) (fun g t j => φ (H g t j)) t j := by
  rcases t with t|⟨g,t⟩ <;> rcases j with j|⟨h,j⟩ <;> simp only [tail,map_zero]
  by_cases he : h=g <;> simp [he]

lemma block_eval (x : V p G → ℂ) (s : Sector G) :
    (block p (MvPolynomial.X : V p G → MvPolynomial (V p G) ℂ) s).map (eval x) = block p x s := by
  ext r j
  change eval x (tangent p MvPolynomial.X (row p s r) (col p s j)) = tangent p x (row p s r) (col p s j)
  generalize hc : col p s j = z
  rcases z with ⟨t,h|h|h⟩ <;> rcases t with t|⟨g,t⟩ <;>
    simp only [tangent,A,B,Cc,apply_ite,tail_map,map_mul,map_zero,eval_X]
  all_goals split <;> simp_all

end

lemma row_surj {G : Type} [DecidableEq G] : Function.Surjective (fun z : Σ s : Sector G, Row p s => row p z.1 z.2) := by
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

variable (p : Dimensions) {G : Type} [DecidableEq G]

def param (a : Fin p.base → Fin p.a → ℂ) (b : Fin p.base → Fin p.d → ℂ) (c : Fin p.base → Fin p.e → ℂ)
    (A : G → Fin p.extra → Fin p.a → ℂ) (B : G → Fin p.extra → LocalAxis p p.d → ℂ)
    (C : G → Fin p.extra → LocalAxis p p.e → ℂ) : V p G → ℂ
  | .inl (t,.inl i) => a t i
  | .inl (t,.inr (.inl j)) => b t j
  | .inl (t,.inr (.inr k)) => c t k
  | .inr (g,t,.inl i) => A g t i
  | .inr (g,t,.inr (.inl j)) => B g t j
  | .inr (g,t,.inr (.inr k)) => C g t k

lemma base_rank (hb : Spans p.a p.d p.e p.base) :
    ∃ x : V p G → ℂ, Function.Surjective (block p x (.inl ())).mulVec := by
  classical
  obtain ⟨a,b,c,hb⟩ := hb
  let x : V p G → ℂ := param p a b c 0 0 0
  refine ⟨x,?_⟩
  intro y
  obtain ⟨u,v,w,hu⟩ := hb fun i j k => y (i,j,k)
  let z : Fin p.base × Dir p (Fin p.d) (Fin p.e) → ℂ := fun (t,h) => h.elim (u t) (Sum.elim (v t) (w t))
  refine ⟨z,?_⟩
  funext r
  obtain ⟨i,j,k⟩ := r
  change (∑ s : Fin p.base × Dir p (Fin p.d) (Fin p.e), tangent p x (i,.inl j,.inl k) (col p (.inl ()) s) * z s) = y (i,j,k)
  rw [hu,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [tangent,col,x,param,A,B,Cc,tail,z,ite_mul,Finset.sum_ite_eq']
  ring

def target (y : Fin p.a × Arm p → ℂ) (i : Fin p.a) : LocalAxis p p.d → LocalAxis p p.e → ℂ
  | .inl j,.inl k => y (i,.inr (.inr (j,k)))
  | .inl j,.inr k => y (i,.inl (j,k))
  | .inr j,.inl k => y (i,.inr (.inl (j,k)))
  | .inr _,.inr _ => 0

lemma target_arms (y : Fin p.a × Arm p → ℂ) (i : Fin p.a) (r : Arm p) :
    target p y i (arms p r).1 (arms p r).2=y (i,r) := by
  rcases r with ⟨j,k⟩|⟨j,k⟩|⟨j,k⟩ <;> rfl

lemma arms_hit (r : Arm p) : (arms p r).1.isLeft=true ∨ (arms p r).2.isLeft=true := by
  rcases r with ⟨j,k⟩|⟨j,k⟩|⟨j,k⟩ <;> simp [arms]

lemma border_rank (g : G) (hr : RectBorder p.a p.d p.e p.h p.base p.extra) :
    ∃ x : V p G → ℂ, Function.Surjective (block p x (.inr (.inl g))).mulVec := by
  classical
  obtain ⟨aa,bb,cc,a,b,c,hr⟩ := hr
  let x : V p G → ℂ := param p a b c (fun _ => aa) (fun _ => bb) (fun _ => cc)
  refine ⟨x,?_⟩
  intro y
  obtain ⟨u,v,w,vb,wb,hu⟩ := hr (target p y)
  let z : (Fin p.extra × Dir p (LocalAxis p p.d) (LocalAxis p p.e)) ⊕ (Fin p.base × (Fin p.h ⊕ Fin p.h)) → ℂ
    | .inl (t,h) => h.elim (u t) (Sum.elim (v t) (w t))
    | .inr (t,h) => h.elim (vb t) (wb t)
  refine ⟨z,?_⟩
  funext r
  obtain ⟨i,r⟩ := r
  change (∑ s : (Fin p.extra × Dir p (LocalAxis p p.d) (LocalAxis p p.e)) ⊕ (Fin p.base × (Fin p.h ⊕ Fin p.h)),
    tangent p x (i,loc p g (arms p r).1,loc p g (arms p r).2) (col p (.inr (.inl g)) s) * z s) = y (i,r)
  rw [← target_arms p y i r,hu i _ _ (arms_hit p r),Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [tangent,col,x,param,A,B,Cc,z,tail_loc,loc_eq,ite_mul,Finset.sum_ite_eq']
    ring
  · apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type]
    rcases r with ⟨j,k⟩|⟨j,k⟩|⟨j,k⟩ <;>
      simp [tangent,col,x,param,A,B,Cc,tail,z,arms,loc,ite_mul,Finset.sum_ite_eq'] <;> ring

lemma cross_rank (q : Pair G) (hc : Cross p.a p.h p.extra) :
    ∃ x : V p G → ℂ, Function.Surjective (block p x (.inr (.inr q))).mulVec := by
  classical
  obtain ⟨x₁,x₂,b,c,hc⟩ := hc
  let x : V p G → ℂ := param p 0 0 0 (fun g => if g=q.val.1 then x₁ else x₂)
    (fun _ t => Sum.elim (b t) 0) (fun _ t => Sum.elim (c t) 0)
  refine ⟨x,?_⟩
  intro y
  obtain ⟨v,w,hw⟩ := hc fun i j k => y (i,j,k)
  let z : Fin p.extra × (Fin p.h ⊕ Fin p.h) → ℂ := fun (t,h) => h.elim (v t) (w t)
  refine ⟨z,?_⟩
  funext r
  obtain ⟨i,j,k⟩ := r
  change (∑ s : Fin p.extra × (Fin p.h ⊕ Fin p.h),
    tangent p x (i,.inr (q.val.1,j),.inr (q.val.2,k)) (col p (.inr (.inr q)) s)*z s)=y (i,j,k)
  rw [hw,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type]
  simp [tangent,col,x,param,A,B,Cc,tail,z,ite_mul,Finset.sum_ite_eq',q.property.symm]
  ring

end CriticalTensor.RectGrowth

namespace CriticalTensor.RectGrowth

variable (p : Dimensions) {G : Type} [DecidableEq G] (x : V p G → ℂ)

private lemma arm_base (g : G) (r : Row p (.inr (.inl g))) (z : Col p (G:=G) (.inl ())) :
    tangent p x (row p (.inr (.inl g)) r) (col p (.inl ()) z)=0 := by
  rcases r with ⟨i,⟨j,k⟩|⟨j,k⟩|⟨j,k⟩⟩ <;> rcases z with ⟨t,h|h|h⟩ <;>
    simp [row,col,tangent,arms,loc,B,Cc,tail]

private lemma arm_other (g h : G) (gh : g ≠ h) (r : Row p (.inr (.inl g))) (z : Col p (.inr (.inl h))) :
    tangent p x (row p (.inr (.inl g)) r) (col p (.inr (.inl h)) z)=0 := by
  rcases r with ⟨i,⟨j,k⟩|⟨j,k⟩|⟨j,k⟩⟩ <;> rcases z with ⟨t,u|(u|u)|(u|u)⟩|⟨t,u|u⟩ <;>
    simp [row,col,tangent,arms,loc,B,Cc,tail,gh,gh.symm]

private lemma pair_base (q : Pair G) (r : Row p (.inr (.inr q))) (z : Col p (G:=G) (.inl ())) :
    tangent p x (row p (.inr (.inr q)) r) (col p (.inl ()) z)=0 := by
  rcases r with ⟨i,j,k⟩
  rcases z with ⟨t,h|h|h⟩ <;> simp [row,col,tangent,B,Cc,tail]

private lemma pair_arm (q : Pair G) (h : G) (r : Row p (.inr (.inr q))) (z : Col p (.inr (.inl h))) :
    tangent p x (row p (.inr (.inr q)) r) (col p (.inr (.inl h)) z)=0 := by
  rcases q with ⟨⟨g,l⟩,hg⟩
  change g≠l at hg
  rcases r with ⟨i,j,k⟩
  rcases z with ⟨t,u|(u|u)|(u|u)⟩|⟨t,u|u⟩ <;>
    by_cases he : g=h <;> by_cases hf : l=h <;>
    simp_all [row,col,tangent,loc,B,Cc,tail]
  all_goals grind

private lemma pair_other (q q' : Pair G) (hpq : q≠q') (r : Row p (.inr (.inr q))) (z : Col p (.inr (.inr q'))) :
    tangent p x (row p (.inr (.inr q)) r) (col p (.inr (.inr q')) z)=0 := by
  rcases q with ⟨⟨a,b⟩,hab⟩
  rcases q' with ⟨⟨c,d⟩,hcd⟩
  have h : a=c → b≠d := by rintro rfl rfl; exact (hpq rfl).elim
  rcases r with ⟨i,j,k⟩
  rcases z with ⟨t,v|v⟩ <;> by_cases hac : a=c <;> by_cases hbd : b=d <;>
    simp_all [row,col,tangent,B,Cc,tail,eq_comm]

lemma off (s t : Sector G) (h : s≠t) (hl : lev s≤lev t) (r : Row p s) (z : Col p t) :
    tangent p x (row p s r) (col p t z)=0 := by
  rcases s with ⟨⟩|g|q <;> rcases t with ⟨⟩|h'|q'
  · exact (h rfl).elim
  · exact (by decide : ¬((2:Fin 3)≤1)) hl |>.elim
  · exact (by decide : ¬((2:Fin 3)≤0)) hl |>.elim
  · exact arm_base p x g r z
  · exact arm_other p x g h' (fun e => h (e ▸ rfl)) r z
  · exact (by decide : ¬((1:Fin 3)≤0)) hl |>.elim
  · exact pair_base p x q r z
  · exact pair_arm p x q h' r z
  · exact pair_other p x q q' (fun e => h (e ▸ rfl)) r z

end CriticalTensor.RectGrowth

namespace CriticalTensor.RectGrowth

open MvPolynomial

variable (p : Dimensions) {G : Type} [Fintype G] [DecidableEq G]

def actual (x : V p G → ℂ) : Matrix (RR p G) (CC p G) ℂ := tangent p x

lemma common (hb : Spans p.a p.d p.e p.base) (hr : RectBorder p.a p.d p.e p.h p.base p.extra)
    (hc : Cross p.a p.h p.extra) : ∃ x : V p G → ℂ, Function.Surjective (actual p x).mulVec := by
  classical
  have each (s : Sector G) : ∃ x : V p G → ℂ, Function.Surjective (block p x s).mulVec := by
    rcases s with ⟨⟩|g|q
    · exact base_rank p hb
    · exact border_rank p g hr
    · exact cross_rank p q hc
  let M (s : Sector G) := block p (MvPolynomial.X : V p G → MvPolynomial (V p G) ℂ) s
  have openSet (s : Sector G) : ∃ x : V p G → ℂ, Function.Surjective ((M s).map (eval x)).mulVec := by
    obtain ⟨x,h⟩ := each s
    exact ⟨x,by simpa only [M,block_eval] using h⟩
  obtain ⟨x,_,hx⟩ := simultaneous_surjectivity M openSet 1 one_ne_zero
  have hs (s : Sector G) : Function.Surjective (block p x s).mulVec := by simpa only [M,block_eval] using hx s
  have hfull : Function.Surjective (full p x).mulVec := by
    apply graded_surjective (fun r => r.1) (fun j => j.1) lev (full p x)
    · rintro ⟨s,i⟩ ⟨t,j⟩ h ht
      exact off p x s t h ht i j
    · intro s
      apply cover_matrix _ (block p x s) (fun i => ⟨⟨s,i⟩,rfl⟩) (fun j => ⟨⟨s,j⟩,rfl⟩)
      · rintro ⟨⟨t,i⟩,ht⟩
        change t=s at ht
        subst t
        exact ⟨i,rfl⟩
      · intro i j; rfl
      · exact hs s
  exact ⟨x,cover_matrix (actual p x) (full p x) (fun r => row p r.1 r.2) (fun j => col p j.1 j.2)
    (row_surj p) (fun _ _ => rfl) hfull⟩

lemma action (x : V p G → ℂ) (z : CC p G → ℂ) (i : Fin p.a) (j : Axis p p.d G) (k : Axis p p.e G) :
    (actual p x).mulVec z (i,j,k) = ∑ t : Pt p G,
      (z (t,.inl i)*(B p x t j*Cc p x t k) + A p x t i*(z (t,.inr (.inl j))*Cc p x t k) +
      A p x t i*(B p x t j*z (t,.inr (.inr k)))) := by
  classical
  change (∑ w : CC p G, tangent p x (i,j,k) w*z w)=_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [tangent,ite_mul,Finset.sum_ite_eq']
  ring

end CriticalTensor.RectGrowth

namespace CriticalTensor

open RectGrowth

/-- A base block, its border with one regular block, and an ordered pair of regular
blocks suffice to extend both axes by the same number of regular blocks. -/
lemma grow_rect (a d e h base extra t : ℕ) (hb : Spans a d e base)
    (hr : RectBorder a d e h base extra) (hc : Cross a h extra) :
    Spans a (d+h*t) (e+h*t) (base+extra*t) := by
  classical
  let p : Dimensions := ⟨a,d,e,h,base,extra⟩
  let G := Fin t
  let left : Fin (d+h*t) ≃ Axis p p.d G := Fintype.equivOfCardEq (by simp [G,p,Axis,Nat.mul_comm])
  let right : Fin (e+h*t) ≃ Axis p p.e G := Fintype.equivOfCardEq (by simp [G,p,Axis,Nat.mul_comm])
  let f : Fin (base+extra*t) ≃ Pt p G := Fintype.equivOfCardEq (by simp [G,p,Pt,Nat.mul_comm])
  obtain ⟨x,hx⟩ := common p (G:=G) hb hr hc
  refine ⟨fun t i => A p x (f t) i,fun t j => B p x (f t) (left j),fun t k => Cc p x (f t) (right k),?_⟩
  intro T
  obtain ⟨z,hz⟩ := hx fun r => T r.1 (left.symm r.2.1) (right.symm r.2.2)
  refine ⟨fun t i => z (f t,.inl i),fun t j => z (f t,.inr (.inl (left j))),
    fun t k => z (f t,.inr (.inr (right k))),?_⟩
  intro i j k
  have hw := (congrFun hz (i,left j,right k)).symm
  simp only [Equiv.symm_apply_apply] at hw
  rw [action] at hw
  exact hw.trans (f.sum_comp (fun t => z (t,Sum.inl i)*(B p x t (left j)*Cc p x t (right k)) +
    A p x t i*(z (t,Sum.inr (Sum.inl (left j)))*Cc p x t (right k)) +
    A p x t i*(B p x t (left j)*z (t,Sum.inr (Sum.inr (right k)))))).symm

end CriticalTensor

namespace CriticalTensor

/-- Independent crossed blocks on complementary first-axis subspaces may be combined. -/
lemma cross_add {a b h n m : ℕ} (hl : Cross a h n) (hr : Cross b h m) : Cross (a+b) h (n+m) := by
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

private lemma cross_small_two : Cross 2 2 2 := by
  let q (t j : Fin 2) : ℂ := if t=j then 1 else 0
  refine ⟨fun _ i => if i=0 then 1 else 0,fun _ i => if i=1 then 1 else 0,q,q,?_⟩
  intro T
  refine ⟨fun t j => T 1 j t,fun t k => T 0 t k,?_⟩
  intro i j k
  fin_cases i <;> simp [q,ite_mul,mul_ite,Finset.sum_ite_eq']

/-- The two crossed groups on three first coordinates give a unimodular twelve-by-twelve matrix. -/
private lemma cross_small_three : Cross 3 2 3 := by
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
lemma cross_width_two (a : ℕ) (ha : 2 ≤ a) : Cross a 2 a := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases h₂ : a=2
    · simpa [h₂] using cross_small_two
    by_cases h₃ : a=3
    · simpa [h₃] using cross_small_three
    have hsmall : Cross (a-2) 2 (a-2) := ih (a-2) (by omega) (by omega)
    simpa only [show a-2+2=a by omega] using cross_add hsmall cross_small_two

end CriticalTensor

/-! Packed evaluation and field transfer for tangent matrices. -/

namespace OMA.TangentSpan

open Finset Matrix

def pack (base : ℕ) (digit : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => digit 0 + base * pack base (fun i => digit (i+1)) n

theorem pack_sum (base : ℕ) (digit : ℕ → ℕ) (n : ℕ) :
    pack base digit n = ∑ i : Fin n, digit i.val * base^i.val := by
  induction n generalizing digit with
  | zero => simp [pack]
  | succ n ih =>
      rw [pack, ih, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]
      ring

theorem digit_read {base n i : ℕ} (hb : 0 < base) (digit : ℕ → ℕ)
    (bounded : ∀ j < n, digit j < base) (hi : i < n) :
    pack base digit n / base^i % base = digit i := by
  induction n generalizing digit i with
  | zero => omega
  | succ n ih =>
      have h₀ := bounded 0 (by omega)
      have ht : ∀ j < n, digit (j+1) < base := fun j hj => bounded _ (by omega)
      cases i with
      | zero =>
          simp [pack, Nat.add_mod, Nat.mod_eq_of_lt h₀]
      | succ i =>
          rw [pack, pow_succ', ← Nat.div_div_eq_div_mul,
            Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt h₀, zero_add]
          exact ih _ ht (by omega)

theorem pack_smul (b n s : ℕ) (f : ℕ → ℕ) :
    s * pack b f n = pack b (fun i => s * f i) n := by
  simp only [pack_sum, Finset.mul_sum, mul_assoc]

theorem distribute3 {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (f : I → ℕ) (g : J → ℕ) (h : K → ℕ) :
    (∑ i, f i) * (∑ j, g j) * (∑ k, h k) = ∑ i, ∑ j, ∑ k, f i * g j * h k := by
  have hf : (∑ i, f i) * (∑ j, g j) = ∑ i, f i * (∑ j, g j) :=
    Finset.sum_mul _ _ _
  rw [hf, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hh : f i * (∑ j, g j) = ∑ j, f i * g j :=
    Finset.mul_sum _ _ _
  rw [hh, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.mul_sum _ _ _

theorem pack_congr (b n : ℕ) (f g : ℕ → ℕ) (h : ∀ i < n, f i = g i) :
    pack b f n = pack b g n := by
  simp only [pack_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [h i.val i.isLt]

theorem pack_lt (b n : ℕ) (f : ℕ → ℕ) (h : ∀ i < n, f i < b) :
    pack b f n < b^n := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
      rw [pack, pow_succ']
      have ht := ih (fun i => f (i+1)) (fun i hi => h (i+1) (by omega))
      calc
        _ < b + b * pack b (fun i => f (i+1)) n :=
          Nat.add_lt_add_right (h 0 (by omega)) _
        _ = b * (pack b (fun i => f (i+1)) n + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem pack_read {b : ℕ} (hb : 0 < b) (n w : ℕ) (hw : w < b^n) :
    pack b (fun i => w / b^i % b) n = w := by
  induction n generalizing w with
  | zero => simpa [pack] using (show 0 = w by simp at hw; omega)
  | succ n ih =>
      rw [pack, pow_zero, Nat.div_one]
      have hq : w / b < b^n := (Nat.div_lt_iff_lt_mul hb).mpr (by simpa [pow_succ] using hw)
      have ht : pack b (fun i => w / b^(i+1) % b) n =
          pack b (fun i => (w/b) / b^i % b) n := by
        apply pack_congr
        intro i _
        rw [pow_succ', Nat.div_div_eq_div_mul]
      rw [ht, ih (w/b) hq, Nat.mod_add_div]

theorem and_read (s i a c : ℕ) :
    (a &&& c) / (2^s)^i % 2^s =
      (a / (2^s)^i % 2^s) &&& (c / (2^s)^i % 2^s) := by
  simp only [← pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib,
    Nat.and_mod_two_pow]

theorem pack_and (s n : ℕ) (f g : ℕ → ℕ)
    (hf : ∀ i < n, f i < 2^s) (hg : ∀ i < n, g i < 2^s) :
    (pack (2^s) f n &&& pack (2^s) g n) =
      pack (2^s) (fun i => f i &&& g i) n := by
  have hb : 0 < (2 : ℕ)^s := pow_pos (by decide) _
  let w := pack (2^s) f n &&& pack (2^s) g n
  have hw : w < (2^s)^n := Nat.and_le_right.trans_lt (pack_lt _ _ g hg)
  calc
    w = pack (2^s) (fun i => w / (2^s)^i % 2^s) n := (pack_read hb n _ hw).symm
    _ = _ := by
      apply pack_congr
      intro i hi
      rw [show w = _ from rfl, and_read, digit_read hb f hf hi, digit_read hb g hg hi]

def geom (s n : ℕ) : ℕ := ((1 <<< (s*n)) - 1) / ((1 <<< s) - 1)

theorem geom_eq (s n : ℕ) (hs : 0 < s) :
    geom s n = pack (2^s) (fun _ => 1) n := by
  have hb : 1 < (2 : ℕ)^s := one_lt_pow₀ (by decide) (by omega)
  have hsum := geom_sum_mul_of_one_le (le_of_lt hb) n
  rw [geom, Nat.one_shiftLeft, Nat.one_shiftLeft, pow_mul, ← hsum,
    Nat.mul_div_cancel _ (by omega), pack_sum]
  simp only [one_mul]
  exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => ((2 : ℕ)^s)^i) n).symm

theorem read_mod (w bits off len : ℕ) (h : off+len ≤ bits) :
    w / 2^off % 2^len = (w % 2^bits) / 2^off % 2^len := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [← Nat.shiftRight_eq_div_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hi : i < len
  · have hl : off+i < bits := by omega
    simp [hi, hl]
  · simp [hi]

def spread (w n step : ℕ) : ℕ :=
  (w * geom (step-3) n) &&& (7 * geom step n)

theorem spread_eq (w n step : ℕ) (hs : 3 ≤ step) (hpos : 0 < step-3)
    (hspace : 3*n ≤ step-3) (hw : w < 2^(3*n)) :
    spread w n step = pack (2^step) (fun i => w / 8^i % 8) n := by
  have hwb : w < 2^(step-3) :=
    hw.trans_le (Nat.pow_le_pow_right (by decide) hspace)
  have hb : 0 < (2:ℕ)^step := pow_pos (by decide) _
  have hb' : 0 < (2:ℕ)^(step-3) := pow_pos (by decide) _
  have h₇ : 7 < (2:ℕ)^step := lt_of_lt_of_le (by decide : 7 < (2:ℕ)^3)
    (Nat.pow_le_pow_right (by decide) hs)
  let wrep := w * geom (step-3) n
  let mask := 7 * geom step n
  have hwm : wrep = pack (2^(step-3)) (fun _ => w) n := by
    simp only [wrep, geom_eq _ _ hpos, pack_smul, mul_one]
  have hm : mask = pack (2^step) (fun _ => 7) n := by
    simp only [mask, geom_eq _ _ (by omega : 0 < step), pack_smul, mul_one]
  have hbound : (wrep &&& mask) < (2^step)^n :=
    Nat.and_le_right.trans_lt (hm.symm ▸ pack_lt _ _ _ (fun _ _ => h₇))
  change (wrep &&& mask) = _
  rw [← pack_read hb n _ hbound]
  apply pack_congr
  intro i hi
  rw [and_read, hm, digit_read hb _ (fun _ _ => h₇) hi]
  have hpow : (2:ℕ)^step = 2^(step-3) * 2^3 := by
    rw [← pow_add]
    congr 1
    omega
  have hdvd : (2:ℕ)^3 ∣ 2^step := pow_dvd_pow 2 hs
  change (wrep / (2^step)^i % 2^step &&& (2^3-1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ hdvd]
  have hsplit : ((2:ℕ)^step)^i = (2^(step-3))^i * 2^(3*i) := by
    rw [hpow, mul_pow, pow_mul]
  rw [hsplit, ← Nat.div_div_eq_div_mul]
  have hcut : 3*i+3 ≤ step-3 := by omega
  rw [read_mod _ _ _ _ hcut]
  have hread : wrep/(2^(step-3))^i % 2^(step-3) = w := by
    rw [hwm]
    exact digit_read hb' _ (fun _ _ => hwb) hi
  rw [hread, pow_mul]
  rfl

def read (word i : ℕ) : ℕ := word / 8^i % 8

def slice (word start size : ℕ) : ℕ := (word / 8^start) % 2^(3*size)

theorem slice_read (word start size i : ℕ) (hi : i < size) :
    read (slice word start size) i = read word (start+i) := by
  have he : (8:ℕ)^i = 2^(3*i) := by rw [pow_mul]; rfl
  change (word / 8^start % 2^(3*size)) / 8^i % (2^3) = word / 8^(start+i) % (2^3)
  rw [he, ← read_mod _ _ _ _ (by omega : 3*i+3 ≤ 3*size), ← he,
    Nat.div_div_eq_div_mul, ← pow_add]

theorem slice_spread (w start n step : ℕ) (hs : 3 ≤ step)
    (hpos : 0 < step-3) (hspace : 3*n ≤ step-3) :
    spread (slice w start n) n step =
      pack (2^step) (fun i => read w (start+i)) n := by
  have hw : slice w start n < 2^(3*n) := Nat.mod_lt _ (pow_pos (by decide) _)
  rw [spread_eq _ _ _ hs hpos hspace hw]
  exact pack_congr _ _ _ _ fun i hi => slice_read w start n i hi

theorem complexLift {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I]
    (A : Matrix I V ℤ) (b : I → V → ZMod 2)
    (hb : ∀ i j, (A.map (fun z : ℤ => (z : ZMod 2))).mulVec (b i) j =
      if j = i then 1 else 0) :
    Function.Surjective (A.map (fun z : ℤ => (z : ℂ))).mulVec := by
  let B : Matrix V I ℤ := Matrix.of fun v i => ((b i v).val : ℤ)
  have hmod : (A * B).map (fun z : ℤ => (z : ZMod 2)) = 1 := by
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Int.cast_sum, Int.cast_mul, B,
      Matrix.of_apply, Int.cast_natCast, ZMod.natCast_zmod_val, Matrix.one_apply]
    exact hb j i
  have hdet : ((A * B).det : ZMod 2) = 1 := by
    rw [Int.cast_det, hmod, Matrix.det_one]
  have hInt : (A * B).det ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at hdet
    exact (by decide : (0 : ZMod 2) ≠ 1) hdet
  let AC := A.map fun z : ℤ => (z : ℂ)
  let BC := B.map fun z : ℤ => (z : ℂ)
  have hcast : ((A * B).det : ℂ) = (AC * BC).det := by
    rw [Int.cast_det]
    change ((A * B).map (Int.castRingHom ℂ)).det =
      (A.map (Int.castRingHom ℂ) * B.map (Int.castRingHom ℂ)).det
    rw [Matrix.map_mul]
  have hComplex : (AC * BC).det ≠ 0 := by
    rw [← hcast]
    exact Int.cast_ne_zero.mpr hInt
  have hUnit : IsUnit (AC*BC) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hComplex)
  intro T
  obtain ⟨v,hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hUnit T
  exact ⟨BC.mulVec v, (Matrix.mulVec_mulVec v AC BC).trans hv⟩

end OMA.TangentSpan

namespace OMA.TangentSpan

open Finset Matrix

structure Layout where
  a : ℕ
  b : ℕ
  c : ℕ
  samples : ℕ
  positiveB : 0 < b
  positiveC : 0 < c
  fitsX : 3*a ≤ 32*(b*c)-3
  fitsY : 3*b ≤ 32*c-3
  fitsZ : 3*c ≤ 29
  small : samples ≤ 25

def Layout.rows (d : Layout) : ℕ := d.a*(d.b*d.c)
def Layout.width (d : Layout) : ℕ := d.a+d.b+d.c

abbrev Axes (d : Layout) := Fin d.a × Fin d.b × Fin d.c
abbrev XT (d : Layout) := Fin d.samples → Fin d.a → ℕ
abbrev YT (d : Layout) := Fin d.samples → Fin d.b → ℕ
abbrev ZT (d : Layout) := Fin d.samples → Fin d.c → ℕ
abbrev Words := ℕ → ℕ

def index (d : Layout) (q : Axes d) : ℕ :=
  (d.b*d.c)*q.1.val+d.c*q.2.1.val+q.2.2.val

def axisWord {n : ℕ} (step : ℕ) (f : Fin n → ℕ) : ℕ :=
  ∑ i, f i * ((2 : ℕ)^32)^(step*i.val)

theorem separable (d : Layout) (x : Fin d.a → ℕ) (y : Fin d.b → ℕ) (z : Fin d.c → ℕ) :
    axisWord (d.b*d.c) x * axisWord d.c y * axisWord 1 z =
      ∑ q : Axes d, (x q.1 * y q.2.1 * z q.2.2) * ((2:ℕ)^32)^(index d q) := by
  simp only [axisWord]
  rw [distribute3]
  simp only [index, Fintype.sum_prod_type, pow_add, one_mul]
  refine sum_congr rfl (fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_)
  ac_rfl

def coefficients (d : Layout) (x : XT d) (y : YT d) (z : ZT d)
    (u : XT d) (v : YT d) (w : ZT d) (q : Axes d) : ℕ :=
  ∑ t, (u t q.1*y t q.2.1*z t q.2.2+x t q.1*v t q.2.1*z t q.2.2+
    x t q.1*y t q.2.1*w t q.2.2)

def packedProduct (d : Layout) (x : XT d) (y : YT d) (z : ZT d)
    (u : XT d) (v : YT d) (w : ZT d) : ℕ :=
  ∑ t, (axisWord (d.b*d.c) (u t)*axisWord d.c (y t)*axisWord 1 (z t)+
    axisWord (d.b*d.c) (x t)*axisWord d.c (v t)*axisWord 1 (z t)+
    axisWord (d.b*d.c) (x t)*axisWord d.c (y t)*axisWord 1 (w t))

theorem packedProduct_eq (d : Layout) (x : XT d) (y : YT d) (z : ZT d)
    (u : XT d) (v : YT d) (w : ZT d) :
    packedProduct d x y z u v w =
      ∑ q : Axes d, (coefficients d x y z u v w q) * ((2:ℕ)^32)^(index d q) := by
  unfold packedProduct coefficients
  simp only [separable, ← sum_add_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  simp only [sum_mul, add_mul]

def rowIndex (d : Layout) : Axes d ≃ Fin d.rows :=
  (Equiv.prodCongr (Equiv.refl (Fin d.a)) (@finProdFinEquiv d.b d.c)).trans finProdFinEquiv

theorem rowIndex_val (d : Layout) (q : Axes d) : (rowIndex d q).val = index d q := by
  rcases q with ⟨i,j,k⟩
  change k.val+d.c*j.val+(d.b*d.c)*i.val = (d.b*d.c)*i.val+d.c*j.val+k.val
  ac_rfl

def rowCoeff (d : Layout) (x : XT d) (y : YT d) (z : ZT d)
    (u : XT d) (v : YT d) (w : ZT d) (i : ℕ) : ℕ :=
  if hi : i < d.rows then coefficients d x y z u v w ((rowIndex d).symm ⟨i,hi⟩) else 0

theorem packed_rows (d : Layout) (x : XT d) (y : YT d) (z : ZT d)
    (u : XT d) (v : YT d) (w : ZT d) :
    packedProduct d x y z u v w = pack (2^32) (rowCoeff d x y z u v w) d.rows := by
  rw [packedProduct_eq, pack_sum, ← Equiv.sum_comp (rowIndex d)]
  apply sum_congr rfl
  intro q _
  rw [← rowIndex_val d q, rowCoeff, dif_pos (rowIndex d q).isLt]
  rw [show (⟨(rowIndex d q).val,(rowIndex d q).isLt⟩ : Fin d.rows) = rowIndex d q from rfl,
    Equiv.symm_apply_apply]

def expandAxis (size step word start : ℕ) : ℕ :=
  spread (slice word start size) size (32*step)

theorem expandAxis_eq (size step word start : ℕ) (h : 0 < step) (space : 3*size ≤ 32*step-3) :
    expandAxis size step word start = axisWord step (fun i : Fin size => read word (start+i.val)) := by
  rw [expandAxis, slice_spread _ _ _ _ (by omega) (by omega) space, pack_sum, axisWord]
  apply sum_congr rfl
  intro i _
  rw [← pow_mul, ← pow_mul, Nat.mul_assoc]

def tangentTerm (d : Layout) (X Y Z : Words) (v t : ℕ) : ℕ :=
  let x := expandAxis d.a (d.b*d.c) (X t) 0
  let y := expandAxis d.b d.c (Y t) 0
  let z := expandAxis d.c 1 (Z t) 0
  let u' := expandAxis d.a (d.b*d.c) v (d.width*t)
  let v' := expandAxis d.b d.c v (d.width*t+d.a)
  let w' := expandAxis d.c 1 v (d.width*t+d.a+d.b)
  u'*y*z+x*v'*z+x*y*w'

def fastProduct (d : Layout) (X Y Z : Words) (v : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => fastProduct d X Y Z v n + tangentTerm d X Y Z v n

def xAt (d : Layout) (X : Words) (t : Fin d.samples) (i : Fin d.a) : ℕ := read (X t.val) i.val
def yAt (d : Layout) (Y : Words) (t : Fin d.samples) (i : Fin d.b) : ℕ := read (Y t.val) i.val
def zAt (d : Layout) (Z : Words) (t : Fin d.samples) (i : Fin d.c) : ℕ := read (Z t.val) i.val
def uAt (d : Layout) (v : ℕ) (t : Fin d.samples) (i : Fin d.a) : ℕ := read v (d.width*t.val+i.val)
def vAt (d : Layout) (v : ℕ) (t : Fin d.samples) (i : Fin d.b) : ℕ := read v (d.width*t.val+d.a+i.val)
def wAt (d : Layout) (v : ℕ) (t : Fin d.samples) (i : Fin d.c) : ℕ := read v (d.width*t.val+d.a+d.b+i.val)

theorem fastProduct_eq (d : Layout) (X Y Z : Words) (v : ℕ) :
    fastProduct d X Y Z v d.samples = packedProduct d (xAt d X) (yAt d Y) (zAt d Z)
      (uAt d v) (vAt d v) (wAt d v) := by
  have h (n : ℕ) : fastProduct d X Y Z v n = ∑ t ∈ range n, tangentTerm d X Y Z v t := by
    induction n with
    | zero => simp [fastProduct]
    | succ n ih => rw [fastProduct, sum_range_succ, ih]
  rw [h, ← Fin.sum_univ_eq_sum_range (tangentTerm d X Y Z v) d.samples, packedProduct]
  apply sum_congr rfl
  intro t _
  have hprod := Nat.mul_pos d.positiveB d.positiveC
  simp only [tangentTerm,
    expandAxis_eq d.a (d.b*d.c) _ _ hprod d.fitsX,
    expandAxis_eq d.b d.c _ _ d.positiveC d.fitsY,
    expandAxis_eq d.c 1 _ _ (by decide) d.fitsZ, Nat.zero_add]
  rfl

end OMA.TangentSpan

namespace OMA.TangentSpan

open Finset Matrix

private theorem read_le (w i : ℕ) : read w i ≤ 7 :=
  Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))

private theorem correction {n : ℕ} (r : Fin n) :
    pack (2^32) (fun i => if i = r.val then 1 else 0) n = ((2:ℕ)^32)^r.val := by
  rw [pack_sum]
  simp only [← Fin.ext_iff, ite_mul, zero_mul, one_mul, sum_ite_eq', mem_univ, if_true]

private theorem coefficients_bound (d : Layout) (X Y Z : Words) (word : ℕ) (a : Axes d) :
    coefficients d (xAt d X) (yAt d Y) (zAt d Z) (uAt d word) (vAt d word) (wAt d word) a ≤ 25725 := by
  unfold coefficients
  calc
    _ ≤ ∑ _ : Fin d.samples, 1029 := by
      apply sum_le_sum
      intro t _
      simp only [xAt, yAt, zAt, uAt, vAt, wAt]
      calc
        _ ≤ (7*7*7 + 7*7*7 + 7*7*7 : ℕ) := by gcongr <;> exact read_le _ _
        _ = _ := by decide
    _ = d.samples*1029 := by simp
    _ ≤ _ := by have h := d.small; omega

def verified (d : Layout) (word r : ℕ) : Prop :=
  word &&& geom 32 d.rows = ((2:ℕ)^32)^r

private theorem modularBasis (d : Layout) (X Y Z : Words) (r : Fin d.rows) (word : ℕ)
    (h : verified d (fastProduct d X Y Z word d.samples) r.val) (q : Axes d) :
      (coefficients d (xAt d X) (yAt d Y) (zAt d Z) (uAt d word) (vAt d word) (wAt d word) q :
        ZMod 2) = if rowIndex d q = r then 1 else 0 := by
  let f := rowCoeff d (xAt d X) (yAt d Y) (zAt d Z) (uAt d word) (vAt d word) (wAt d word)
  have hb j (hj : j < d.rows) : f j < (2:ℕ)^32 := by
    change rowCoeff d _ _ _ _ _ _ j < _
    rw [rowCoeff, dif_pos hj]
    exact (coefficients_bound d X Y Z word ((rowIndex d).symm ⟨j,hj⟩)).trans_lt (by decide)
  unfold verified at h
  rw [fastProduct_eq, packed_rows, geom_eq _ _ (by decide), ← correction r,
    pack_and 32 d.rows f _ hb (fun _ _ => by decide)] at h
  let i := rowIndex d q
  have e := congrArg (fun t : ℕ => t / ((2:ℕ)^32)^i.val % 2^32) h
  have hc : ∀ j < d.rows, f j &&& 1 < (2:ℕ)^32 :=
    fun j hj => Nat.and_le_left.trans_lt (hb j hj)
  have hd : ∀ j < d.rows, (if j = r.val then 1 else 0) < (2:ℕ)^32 := by
    intro j _
    split <;> decide
  rw [digit_read (by decide) _ hc i.isLt, digit_read (by decide) _ hd i.isLt,
    show f i.val &&& 1 = f i.val % 2 from Nat.and_two_pow_sub_one_eq_mod _ 1] at e
  have hfe : f i.val = coefficients d (xAt d X) (yAt d Y) (zAt d Z) (uAt d word)
      (vAt d word) (wAt d word) q := by
    change rowCoeff d _ _ _ _ _ _ i.val = _
    rw [rowCoeff, dif_pos i.isLt,
      show (⟨i.val,i.isLt⟩ : Fin d.rows) = i from rfl, show i = rowIndex d q from rfl,
      Equiv.symm_apply_apply]
  have eq := congrArg (fun a : ℕ => (a : ZMod 2)) e
  simpa only [ZMod.natCast_mod, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ← Fin.ext_iff,
    hfe, i] using eq

abbrev Var (d : Layout) := Fin d.samples × (Fin d.a ⊕ Fin d.b ⊕ Fin d.c)

def entry (d : Layout) (X Y Z : Words) (q : Axes d) (j : Var d) : ℕ :=
  match j.2 with
  | .inl i => if q.1 = i then yAt d Y j.1 q.2.1*zAt d Z j.1 q.2.2 else 0
  | .inr (.inl i) => if q.2.1 = i then xAt d X j.1 q.1*zAt d Z j.1 q.2.2 else 0
  | .inr (.inr i) => if q.2.2 = i then xAt d X j.1 q.1*yAt d Y j.1 q.2.1 else 0

def mat (d : Layout) (X Y Z : Words) : Matrix (Axes d) (Var d) ℤ :=
  Matrix.of fun i j => (entry d X Y Z i j : ℤ)

private theorem mat_eval (R : Type*) [CommRing R] (d : Layout) (X Y Z : Words)
    (v : Var d → R) (q : Axes d) :
    ((mat d X Y Z).map (fun z : ℤ => (z : R))).mulVec v q =
      ∑ t, (v (t,.inl q.1)*((yAt d Y t q.2.1 : R)*(zAt d Z t q.2.2 : R)) +
        (xAt d X t q.1 : R)*(v (t,.inr (.inl q.2.1))*(zAt d Z t q.2.2 : R)) +
        (xAt d X t q.1 : R)*((yAt d Y t q.2.1 : R)*v (t,.inr (.inr q.2.2)))) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type]
  apply sum_congr rfl
  intro t _
  simp only [mat, Matrix.map_apply, Matrix.of_apply, entry, Int.cast_ite, Int.cast_mul, Int.cast_zero,
    Int.cast_natCast, Nat.cast_ite, Nat.cast_mul, Nat.cast_zero, ite_mul, zero_mul, sum_ite_eq,
    mem_univ, if_true]
  ring

def asBasis (d : Layout) (a : ℕ) (j : Var d) : ZMod 2 :=
  match j.2 with
  | .inl i => uAt d a j.1 i
  | .inr (.inl i) => vAt d a j.1 i
  | .inr (.inr i) => wAt d a j.1 i

private theorem basis_eval (d : Layout) (X Y Z : Words) (w : ℕ) (r : Axes d) :
    ((mat d X Y Z).map (fun z : ℤ => (z : ZMod 2))).mulVec (asBasis d w) r =
      (coefficients d (xAt d X) (yAt d Y) (zAt d Z) (uAt d w) (vAt d w) (wAt d w) r : ZMod 2) := by
  rw [mat_eval]
  simp only [asBasis, coefficients, Nat.cast_sum, Nat.cast_add, Nat.cast_mul, mul_assoc, mul_left_comm]

theorem exactWitness (d : Layout) (X Y Z : Words) (words : ℕ → ℕ)
    (hp : ∀ r : Fin d.rows, verified d (fastProduct d X Y Z (words r.val) d.samples) r.val) :
    ∃ x : Fin d.samples → Fin d.a → ℂ, ∃ y : Fin d.samples → Fin d.b → ℂ,
    ∃ z : Fin d.samples → Fin d.c → ℂ,
      ∀ T : Fin d.a → Fin d.b → Fin d.c → ℂ, ∃ u : Fin d.samples → Fin d.a → ℂ,
        ∃ v : Fin d.samples → Fin d.b → ℂ, ∃ w : Fin d.samples → Fin d.c → ℂ,
          ∀ i j k, T i j k = ∑ t, (u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k)) := by
  let v (p : Axes d) := asBasis d (words (rowIndex d p).val)
  have modEq (p q : Axes d) :
      ((mat d X Y Z).map (fun z : ℤ => (z : ZMod 2))).mulVec (v p) q =
        if q = p then 1 else 0 := by
    change ((mat d X Y Z).map (fun z : ℤ => (z : ZMod 2))).mulVec
      (asBasis d (words (rowIndex d p).val)) q = _
    rw [basis_eval, modularBasis d X Y Z (rowIndex d p) _ (hp (rowIndex d p))]
    simp [(rowIndex d).injective.eq_iff]
  have surj := complexLift (mat d X Y Z) v modEq
  refine ⟨fun t i => (xAt d X t i : ℂ), fun t j => (yAt d Y t j : ℂ), fun t k => (zAt d Z t k : ℂ), ?_⟩
  intro T
  obtain ⟨v,hv⟩ := surj (fun r => T r.1 r.2.1 r.2.2)
  refine ⟨fun t i => v (t,.inl i), fun t j => v (t,.inr (.inl j)), fun t k => v (t,.inr (.inr k)), ?_⟩
  intro i j k
  have h := congrFun hv (i,j,k)
  rw [mat_eval] at h
  exact h.symm

end OMA.TangentSpan

namespace OMA.TangentSpan

def asWords (a : Array ℕ) : Words := fun i => a[i]!

namespace M7

def shape : Layout := ⟨5, 7, 8, 16, by decide, by decide, by decide, by decide, by decide, by decide⟩

def X : Array ℕ := #[
0x1,
0x248,
0x1048,
0x208,
0x48,
0x8,
0x241,
0x1240,
0x1209,
0x49,
0x1041,
0x1249,
0x9,
0x1000,
0x41,
0x1208
]

def Y : Array ℕ := #[
0x1249,
0x9001,
0x40040,
0x40008,
0x240,
0x48041,
0x49040,
0x41009,
0x49249,
0x9049,
0x40249,
0x1,
0x40201,
0x41000,
0x49,
0x49049
]

def Z : Array ℕ := #[
0x9248,
0x201240,
0x49001,
0x8,
0x9241,
0x49248,
0x209041,
0x48041,
0x249,
0x48,
0x201001,
0x49000,
0x241200,
0x249248,
0x200001,
0x1
]

def inv : Array ℕ := #[
0x40009001040240009248008041001049200049200241000201001201008008008001209240041009001049240049049049040241001209009040000040201049208040000000001041240000008000248048200001049049041001008001049041048241201248208240000200049001,
0x40009200048201000000001200001049249001041041209001049040040049240000009249248208201008201201008048248000000000009041240008200001040009000000041208008040009200201241040240001200209209009049209048041249001209249240000200048001,
0x41248049049009009248009241001001040001201048209201200040241040000000008040241201201240008049001048248049001209001201248008201049200201001209048001248200001000241240248240000008000008200001049240008201001048048240000201241001,
0x48008249000000009248008209000008001048241209009240048240209009248001209048001001200049049248041049209200001209000009248048001000008241001209008001240200008200041241049200048241248008248048241041009241200049000000000000009000,
0x9209200040048009248001040000040040049209248009001001201248040200001201241049009200049041001008001048249000000040241248000041049200200001209049200008240048248201001001241049041041009209048001040049249201240048000000001209000,
0x40040200041240009248001208000000248001208048000041200041240040208000009000041001000248201001040048241000000000048008008048041001048249001209048008008200048248200241240041000008000200248048000209009040001048249000000000001000,
0x49249000001208000000000248000040208048001200009040201240009000008001208241008008200201240000048049209249000000008249240048000048248049000000001208000040000000001240241200049049041209041000001249040209200208201000000001208000,
0x9240200040240000000000248001041201001041048209240049040049001001000001249041201201000248000001000248248000000009041240008200049200201000000041208008200000200209209249201001208209009240049208000041000200048040240000200040001,
0x8001049248248049248009248049048001040241049208000201241248200040000048001208040240209001209041040009000248201001209001201240009041001049008000000008241248000000000000049201041000001041209240001040040049049201248009240000201249001,
0x1049241209008041000000049048000040040049048201000240241001008008048009209249248008209008049208049049208248200209000001209048248048241008200008048001008040008048008000249240009040048009040040001209000240209241008000009040040001,
0x40040000008049048001041041240000040040041241040241048008040000041041040201001041009208040248208008048208240041008041041209001008240041009048009240000201201041048200200048000208000001200008248240208001000041048008009208200200040049241209001,
0x40040000000048001009201000008000040048008240000041000009209208240240200201048040000249008241200000201048009041041008200008249041208008049000009248000001041041201201040040248241209049200000009049000208041001209048208000249049200208001209001,
0x40040000000048009048040008200009208040201240049241001048008001041049040248000249008248248240200009000009049000008201248208040000008040049001008209008201049008240208040048200248048249241041208249201000000049041040048009200008201008041240000,
0x40040000008048009201009041009009208001200241049001000001040209000009201240041200008000049001200208241200008049008040241209001049041200041201040040000201201040008201240048000209241048001040009008000249001008009000009008008249041240241240001,
0x8000000001000008240000000000240000040009000009041008200000000009049040000001041041001200208040000000001049209001209000249240000201048248208000000009049249000000000001048209001000000208009008048008000049200000240049040000000040001,
0x8000040001041041201009248040049001000201041201001009200009201209041001008001240000009009209200048040049048009200209008248040008201049048000009249049049008200008200041208008040041201201009208040009200048249008009209040000240049001,
0x8001049248048001249009248041249001008249048241209208201000240241008000000001001201008001048248200000000240040001209009048000040208000008000000000048249240000000200041240000040000000209009241001041209008248000000208240000001209001,
0x1040001208049249000000041009001040241000001048208001009200201040240008008208201008209001001009009000008009200209001041209008008049201240200008049209008040009048001001208200009049201000249009049200001001008000040240009040200000,
0x40040000008049049208209000048000040048240241008041001040248000040209241048040041009048000009201209049201201041040049001209001008008049008000008041249200008048000200240048200008241208240040009001201200000201240009001008009048040049040209001,
0x40040000000048049201249009041009208048240240009209000240000000040208201040041041000009008008209000200249241000041249241008249049041240000008009008000000248009049209040049248240048008001048248209008001041000000001041000248248200208201240001,
0x40040000000048008009040008201000040048000240040201001048000001200049040240000240008240240049000208000009040008009009249209249040240048040001040200200200240001209048040009248008241008241009040040209001000209009041241009049008201008240241000,
0x40040000008048048001208048041009208009009240001208000249200209201041200049041000009209040249000208248040009040008201000208208000248048040001008048209200008009049049200001248241049000200008248049000049048041049048200009208248201240041208000,
0x8000000001000008240000000000240000009241000009041008200000000009000208000001041041001200208040000000000001048001209000249240000048048248208000000009209249000000000001048209001000000208009241049041048049200000240049040000000200001,
0x8000009248040009201000000040041001040208008009001209201209000049040040008000208041000209001001241001000248241201000000000040009049048001249009249049208248000000200041240240241009041201201041008249008000209208041240040000040000001,
0x8001040009049048249009248041249001048008049040248001200200200248049241000008201008009201000040208048049208201001209001041240048200001201249000000048249240200009200208209208000049040001208249001201209000049200201008240000000009001,
0x1049240209000249000000041009001000000001200009001000209240208001001008001008008009009049209001041049040248200209009048049000000048008009200008049209008240000048248049000240040009009201241009209200009200208201240240009040200000,
0x40040000008049040049208049048000040048240241048200000241209209041009201041001200009041200200200008201009209009009001240209001000001209000008009248000200008048000200040009200241209000200009049209000208000041240001200208208248040049040209001,
0x40040000000048040041249009000009208048008240008000000241041209041208200001000200000000208248209201048041249048040209040009040041049240049049040209001000248009200049040240248009001200201001208209209008009001001001208000241041200208200040001,
0x40040000000048041241040008009009208040049241040200049200248001040001200001009041009041000008209008201041009040040200049209249040008048049248040200249200240000241048241009248008049240241040001209208008001001241048048209001048041008041008001,
0x40040000008048008009208048208000040001208241000000048000009000040009041249009040008001000048209208001200048040040048001209001008008048000209041249241200008008248209001240248008208040000008249200200049001248200041240209249001041240240041001,
0x8000009241001041208009248009241001000200049040248000201248200248001200001209001041000001049240209008048001240000000009041240009209048241249000000008240009200001000248049200241000001249008049048249249048009000000208200000200249000,
0x8000049241040008048000000040041001001240008248040000041040001048008209008001041000201208041249241000001200241201000009041200009048001049041009249049040248200000200208049249240008249201208049040009008049241208201209040000040000001,
0x8001000000248040008000000041009000049200001209200008041049041041049201000008000008201200208009001008000240201000000000248000041248049048201000000009200008200001000001048209000000008208009240000249001009009200201001000001000000000,
0x1000009008009240000000048248001049048049208201000240008001041000049009209200209201208048040001009048008009200209001049209048040048008248200008009209000200008248040209001040041200049001041009048241049208008249041240001240008000,
0x40040000008049000008009041249009208049200240001040048008049000241041040049000200009209200200008008040008201008009241249208208001048049009241041249048200008009049048200008000200208041000041200048001209001248208008009009049048200009040048000,
0x40040000000048040241048000049009208040049240009249048249041008001208041049000049001049240000201001000209249048009241201008249049209240048040040041240000248049049201240241048049001208200001208201209049041241249041200200209240200008000000001,
0x40040000000048049009240048040009208049208241009200000009008008200000001241049248008248249248000009248000001040040040201208040040001208040209041009241200240040008200001000048049241000000041208041209200049240249000008008008000040008241200001,
0x40040000008048009249209000000009208008209240048041049040201000200241001200049048009201009241008208240241048009008048240208208009209208049048008209201200008009201049241241248240241248240040000241000001000201049000009209001249200008040008001,
0x8000040008001040000009248009009001009240001041048009241049040241048040000001240049008201248000209040000240248000000001208000041040000009200000000009208009240001000249209041041049048208201241049201048008200200208009240000201201000,
0x8000009248241000208009248040201000000048040001008009200209240241008249008001240000009209249200048040048248241200209008248040000000049200009009249008009000200008000001208248240041201008009040041041200040201208201200000000040009000,
0x1009240001040048009248001208000000041001048248201200248040241001049000248241241200000009240241049001041200001209048241240041048048009008000000000009240040009200208001209041001201241009048000000049041048001048009000001001209000,
0x8001000009241008048000000001048000048049049208009201000241000201049209008241048248009208040040048040001209249200209040248049009248001200248200008001049008000000000000241001201008248249000040008008040048201009048241000001000000000,
0x40040000000049009200240041249000040008201240000249048249209009041041041048049008009201240040200209208241240008041248241209001049201209009240040040241200008000240200200009248009001001241041208049201009001240000040201009041249200009000009001,
0x40040000008048049200201000000000040001048240001000048001048008000009041208049008000240049040008001001200009009041241041009040009209240040009009248000000248000248041240009248241048049040000001241200041041248209009241201248009200008001209001,
0x40040000008048009200041041009009208009241240040048048240041201200201241248048008009049001240001209041200200048040201209208040009041200008049008209209201049000000200001200248240048001241040009208200241048201208008208009200009200008001200001,
0x40040000008048049209241008208009208001040240009248001200209001241008241209001201008249240008200209208201001009041001240208208009201200048048040201200201201001041049041200248008240048241009048249201249000201041009049208041008200008040000001,
0x9240001049048009248009001001040209049049209008001248200241001008001208040000001201241200209008048000208001209009208000009241000009041000000040249249200001000249001009240000001041001208001208201001209000240241240000241249001,
0x40001240040009000000000008001048040009049249209201009040241001209008000241040001208049008248040048241249200209001049200008249001208049009249040001000240000000001048001000041201200209208008000248041041008249200240000241240001,
0x8001049249048008201000000040041001048049048008000200000048240009048208000240040249209201009200049001048249001000000049200000009248049208241000000048240000240000000000208001041048241240201201001201240041001201249001240000001200001,
0x1049241209008041000000049048000040040049048201000240241001008008048009209249248008209008049208049049208248200209000001209048248048241008200008048001008040008048008000249240009040049009040040001209000240209241008000009040040001,
0x40040000008049040249241000201009208049040240040201001041240009001209241209001009009049048248209009249008048009008201208209001041208049001249008049009200008009040208200201248241240040001008249209009248001008208008240209240009200049040040000,
0x40040000000048009008201009208000040049040241001049048009041208000041040008009009001048241240009001008000249049009001209008249040008000041200009001241000248008249209000200000209241048241001208200209049008208041009208001041008040208001209000,
0x40040000000048000240040000249009208048240241008049049208208200241001200209001009008000208009008008049209049049009001240208040009049208008040041249201200240040008200041001048048001208041009041009001008049241040048000009040000041008240000001,
0x40040000008048000240209001201000040001208240009241049208208001000008000000001041009208248249200209200248040040041009009209001008248048000241008040041200008009200209201008248008000049041009040049208249000040000049208008000009201240041209000,
0x8000040008001040000009248009009001009240001041048009241049040241001208000001240049008201248000209040001208009000000001208000041209000009200000000048248001240001000249209041041049048208201008048248000008200200208009200000000049000,
0x8000009248241000208009248040201001000048040001008009200209240241041001008001240000009209249200048040049200000200209008248040000249049200009009249049049008200008000001208248240041201008009209040008248040201208201200040000040009001,
0x49248000009048000000000008000049049048008241001240201241200049201001209200049009000009200000048049208208001209008000000001049000000241000000001041240040000000000208048201049049249200200048001008040008200048248000000001200000,
0x40009200048201000000001200001049249001041041209001049040040049009048008040248200201008201000009000249041000000009041240008208001040009000000041208008040009200201241040240049048048209009049209048041241001201001240000200048001,
0x48008048001000009248009009001049009000240009001241249001041009201049048040048209001208200000009000241048000000009201248008001049040000001209049048008040000000008241040040001200248201001049049200049241001049241240000200041001,
0x8001248049201009248008209000000240001201048208240200041009040208001040000200009200200001000000000008009000000000240008000209048000009001209008248000000009200209000000200048248200008008000240248008000000248240000000000009000,
0x9208200041249000000009241001008240049040209201041248201000048208048241201248001001041209001001049209201001209049209248041009000248200001209048249248040041248200240041241048249001001200049049049000040200041201240000201240001,
0x49201009208009248000008000040249000241000208001249000040041009001049248248001200200009249049048249040001209040008008048249001208048001209049041248200040248049208048241049048009209200000001201048008001041208000000001201000,
0x9241001048041009248009249001048009049201209009040001201048009201049208049000000201241200248048001040241000000009201240009240001040248000000001208000240001000249048009000001201008208000049048248048048201000009240000200041001,
0x9240200041009000000001048001009041049040241200200248200040049240001208049049209001201008000049049041001000000001208000040200001048248000000040008008000009200208001008001048241248000048049208201001209000240241240000201240001,
0x8040009049049200009248048248000001000049200241200201249001249040200001049200208200000000040000048001041249001209040240000009241000248201000000049201240240008200208240241241001208008200208000241001049048000001200000000001209000,
0x41048008008001048048208000201000201000241009001249048008240200240000041201001249041000249001000008041240208040001009240009009049201200000201041248000001049000249241041049208048209049200048009049009249041000208041248208000000001241241209048,
0x40008000001208009001049041041041200049040001041249040048040000041248200201040048049201009201001001041201209049008041048009241008040000009208041248009000040001009200000249200008048001000049201040009040008209248049001208001001201240241208009,
0x41048000008049001041240001001001240049041008009208041249248008200041041040000200009248049001001209040041241049049008041008201009000040000208049208049001241009040009201049248001048248040041008209201208009000000040009201008049240000201241248,
0x41048000000049049009041000001001240048001001040208000000201000000208041000001009041249041208001008048001041009000049000008201048049208009201049048049001248000008009041041000200048241200008200000008049009249048049000000008241241200241201240,
0x1040008009209049000241041208048249049209000048049049201048008040200001248000241009000241048209008209049248008008240000001041001001208001240001040201008248048049209001209040201241209001001201048209248048001000008000001048040041201201248041,
0x8000040001201001048009248001048001041049000008201200041201240208040249049200009041208200201048049041048249249001209001209240001240001200208009248040201248200001200040000248041049201248000200001041008009240200049249240000241209008,
0x40008200041201009248048008009001041001048009000040248201001001208001200040208200201009209241000000000040000000009041240000248001201008200000040208000240009200208001240201000009248008049048241008009040000249240240000001209001,
0x8040009249000249000000049200001000040000001200008241200201240041000001041001040000001048241008001048009001001209049209240041009000009001000000008009248200008000249049241200048248201200009048001048048008001208040240000001200001,
0x41048008008001048049208008009000201008200008041201000240048201000048200001008049040208240241009208000000001048049240049009009040248040048041041001001001049001041241241049208208240200200048008008201048008208201048208008208248241241241049049,
0x40008000001208001049201000048048048049208000001041009001200209041000000000009040049049000241001001048040000041040200248009241001249248041241009001001001249008041200200240000041001248200001048201209249041241009048041008041009041240241041008,
0x41048000008049049249209040201008008048009008001000008048200001000008241048049200008208208049009209208208001008000041040008201001001208009049000009249000048040008001201048248000049240001040208200001048008208040041248000248249240000000008248,
0x41048000000049041209040048048001240049049000041040049209009008240209241209008048040048200001209008209201001048048200201009008001008040009049000001009000041008241249201001048209209009200009001040208048040041248000249201249000001200240249241,
0x1040008009209001041040048041041001049049000000208049048240201240248001009000009008200249001000209208041208048008248001000248041249200049041001049040009041001008041201249208000241201040049048009209001048240009040241000001201041201200049041,
0x8000040001200048249000000009001000000008001048201200041001201249040248049201001049208201241008209001049049041001209000241240040241049041200009248040041248240009200040240000241049201040008200049040009001009201249209000000040200009,
0x200040201000000048000009040009049201048009040248040248000049001209008040200201249200249048049201001001209009200000009249000008201200000040049240240000200041001200040048241040208000001208248049201201248009240000201240001,
0x8040009248048000009248041249000001248001208241200201200201048041048001048241241001200040009049048001209209001209040240000000048000000201000000008009248240008000248240201040001208201200209001209008040241000001209000000201249000,
0x41048008008001048049208008009000201008200008041201000240048201000048200001008049008209201241009208000000200049049240201009009040248040048041041001001001049001041241241041208208240200200049208240201048008208201048200209048000241241241049049,
0x40008000001208001048200048249048048048240000009009041240000200001048240040049241000240041249000200049200041049008048241008048009001248009248008208248001249008208040240208000040249009240000249200009249009001248049208208241208041240241041008,
0x41048000008049049248208009048001240040208009009001008041248209040208200208049248008201048201009009000040040041001249208009008008049208009041000000208000048040241241241249248001249200001009248008001249009241001049248201249241000000200041249,
0x41048000000049001201040049041008008040048001001049048001000208041009201001000209008049201241000208241201001040000209249008201001001200048000048009208000041009040009240008048041208208200008201000208049009249241008209201008048241200041000240,
0x1040008009209041049041000249048249041248001041040001201040008001200240209048049009008209200209209041201249048040001000001041049009200001048048248249009041000209201200009208249009241240049049240009001001049240049201000248209201201001200040,
0x8000040001201000000009248001048001001200000241240008001001201041040200001209200248209000249240049049000249001001209009208000001200049048000009248041241248200001200041041040001001041208008000000248049009248001200208240000240249008,
0x49248201008240009248040049008040008049048009201241201001048009009001208201009001201249008200048048001048001209001201240040201048240040200000040201240000008200040048041241049049248000200000000208000201000000009000000000009000,
0x40009049049200009248048248000001000049200241200201249001249040200001049200208200000000040000048001041249001209040240000009241000248201000001049201240240008200208240241241001208008200208000241001049048000001200000000001209000,
0x8000000008249001208000000049200001001001000000208201240249001240049009049049041041200000008000248048001200201000000041201240041208049208000000008008240008200008248040048000241001048208001001001040201001009001209048240000240008000,
0x8000001001048009240000000049048001009249001049240009200200040049009208049040241248200000000200208040048000041000000009049248040209001209049001249041048000040240000241201240000048008208201049049201209049200000000209240000241208000,
0x1241248049001000000041009001001001000009041008201248200048048208000240040040001001041049048041048008040001209001049248040000048000249001009000009248000009048241040248000048241049008208001209008008048000241049240000201240001,
0x8000001248001041209009248040201000048248000009240208040249001040000240049040008000209201000241009048000000041000000008001240041248048249240001000048008000001240248049049249241049200001200008000248209001240201241040000000041249001,
0x48240249001000000000001208000049249049049200009240248201249041249001209009009001000001008040040001201209000000040241240049208048001200008000040248008241009248201009040201048241040200248048001009008048001209009000000000008000,
0x8000049240201001240009248000248001008248048000049001041200041048049000048000241240209200048000041041000009048001209001041240049041000249240009248049041248000008200208249201201000240008208000001201200049049201000241240000241201000,
0x9241000001249000000041009000048240049200241201040249000248008040000001200001201000240201009040049208040000000008241240001000048241041200000009200008200009000248001201041049048000208248000001249049048200208201000000001200000,
0x49249001048041009248001200000048048049041048009041249241041009009001048241001208200048248249049001201249000000048248000040208001208248000001001048000000001200041240049200001208200008240048241048001040201009048000000001209000,
0x40008200040009000000009241000009201049209249208241001201240040209049200049008209001049041209001048000248000000000008000040048001209008000008040000008240009200041208209240049049001001208000001041048201201009249000000200208000,
0x41049001048041000000009009000001049048240201000201048240049000008049209249201209001209249249009001200008000000048240008041049049208041001249009208000000241048240041049001000009001201240048240049000008200200008000000201008000,
0x1040200049041009248001040000009249000000241200241001041040000009000248241241201200201240209009001209201001209008000008040240049209040001009009201240200249048240201241240001201049008008048001040009241000248041000000001209000,
0x8200200049201000000000248001049200048009201008001201241248040009048241048208001000249209041009000240008000000009209248000200000241049000209008248000001049048009048248041001201201200208049049248041241001040048240000001048001,
0x8201200040041000000009009000040241048249049208240249241209000249000008208041201001200009048040001049009001209040008008000000001040240009209048241248001040248049201209200001200000008048000001240008048200048249000000000000000,
0x1048249009248008049001008040001209041208040000000208000048048008201201001201008248240048049200040000000009049240041041000009200009248040000000040008000001201040240048240248000200049208040008241200049001240000001041001,
0x1000000041000000008041000001208049041048008200249240040041249000000241008208200208009240041049048040001209000249240048049049201008200000041049248040000000001001009000049048208000200048001200001040001200049000000001200000,
0x8040008248041240009248048008001001041001048009000040248201001001208001200040008201201009209241000000000040000000009041240000248001201008000000008000008240009200208001240201000009248008049048241008009040000249240240000001209001,
0x41048008008001048048208000201000201000241009001249048008240200240000041201001249041000249001000008041240208040001009240009009049201200000201041248000001049000249241041049208048209049200048009041009249041000208041248208000000001241241209048,
0x40008000001208008008248049009041200049208001049001041001008208001201241008000249049208209008001001049009249041041241208009241040208008008209009249040001249048201208240001048209201241241000241048209008040048240001208209208240201240240008009,
0x41048000008049040208241040041008008041240008008009009249009009001209241001009001009000049008201209209049208001001240248009008009241208049000001200200000048041041241001208000049248001041009241049001048040049248040009000248048240000001208248,
0x41048000000049040201040040000001240040040000000000048240001201200240201041000249040048049041209009001201041040001249008008201041008040048240000008240000041048240001240009248000001200000040049240009040040041049041048000248249001200040041241,
0x1040008009209009209041001208048249040048000000200001040209201001248240240041249009241209208200008208041009041041048048000248041249200001208001201248009041000208041000249208000248040001001200000008249048240048000201201008240041201201248041,
0x8000049240200048041000000008201000040041049040049001041000000009049001048001249248209201008040201001001209240001209000009240008040048008248009248001249240040000200208009049001000240200200000049200201041200200200201000000241200009,
0x9241000001249000000041009008048240049200241201040249000248008040000001200001201000240201009040049208040000000008241240001000048241041200000041008000200009000248001201041049048000208248000001249049048200208201000000001200000,
0x8000040009001040240009248008041001049200049200241000200001201008008008001209240041009001049240049049049040241001209009040000040201049208040000000001041240000008000248048200001049049041001008001049041048241201248208240000200049001,
0x249048001209000000000000000201001048001041000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000008000008248000000000000000,
0x9240001048009000000000248000048049001041041208040049041200049201049040000209000200040208049008048009001001209008000000000208000240201000000001049240240001000249001208200049048009209201048000040041040000001209000000001200000,
0x8000049249000008249009248008209001001249048241200208001048240208041048000241008248009201009048000049001048049000000001040000040009049048241000000000008000240009000001049008201000001048208209049049001009040000000040240000201249001,
0x49249201008000009248008209000008001048241209008040048241041009009049201200000208200049008248049049208009001209000001240048001000008241000000040249248200008200041241049200048241248008248048241041009000001200000000000000009000,
0x49249000001208000000000248000040208048009200209000201241249000241001200241201001200209209000048001208208000000008241240048000000008241000000001200000040000000001240048241049041041209041000001249040040200200201000000001200000,
0x201009208009248008041000048209000248009201040249000248009248048001041201209000240201248001048000201001209008240000000001000000000000000041049248240008200040001001041001200209201209048240208049040201000201000000001209000,
0x8000009240200048240000000000248001041201001041048209241049040049001001000001249041201201000248000001000248248000000009041240008200049200201000000041208008200000200209209249201001208209009240049208000041000200048040240000200040001,
0x40040008201009209000000009009000048240000001200208240248200049009208001201041209208000001041041000000008009001209000009240008048049049240000000040249248040008200209241200040000009248001208049200241049200200041048000000200040000,
0x41040000008049001209009009208000209000249008001240048001241208041000041009049008009000240209000008201240040048049000049009000048001200049200008200241001049041049249041041248009001008001040201049001041009001001041009208008201241241200049000,
0x40008009208041000000001249041248040041241041041041001200008041048241200001200001200209009201200201040009049001201048000040001001248001009049201240001249049240000240201208249240208241040201248200209000248200041009209048008001200001201041,
0x1008008008008009040201009200048201048009209009249009009009008040049040209001249008209200000000009240048048041048009240001009048201208001208041000241000201049240040001241000009001041000008048201209248009241049049200200201000000040201248248,
0x40048000008049048240208000209041049001209241000208048001209209201208041209000049009240048249200209200009201048001240240009201041049208049208041009208001248048008009000248000041049200040009248208009249009000049041240201240200041009200040000,
0x48008009200008248248049000048201049209201041040001208000201040009240009008008008201040201201208000208040009000241201000048000008048049241040041040008001001048048200240200248000209241041008200208241009009240001209000000209201008201240249,
0x8000008040000000009008041000008000008040040049048008000200241049040009001209000009240249201001200248201000048249041001201009200000049040001200049009249000009200000000240208208249241008040001000009000241200049241201241200200001000000040,
0x41049241008041240000000000008000008200008008201000201009201200048241008008241049008008001200049049049208201200209009040040009208001048248009249001041008240000000248000009041041209008201240008249001048000009200248200000241240000,
0x8040040009001041208000000001208000000248001048009201201000240248001240000008000248009000240248201009000000248001209008240000041201048008248000000000241240040008000248048001041000008000201209049201008008001001209249000000000000000,
0x41040000008049048048208000201000209009008008048208000009049209201201200240048209040209241008208209200009241001000049249009000040000040001240008200000001049001049241001049048201241009201041000009201241009240040001009008048248241241000241000,
0x40008009208008241200041041048000041249240040248008209001009201049041008049001048008209200009000000249048040049048040000040008048008008048001040009001249009240008240201008041240041241041000000008009049041208009240008208001241200000240040,
0x1008008000008040209000008000041049048241208009249009240209001001001041049040048009001240000001008201248048008000009048000200041001208040208008200241000201009001208041249200048048041200008049241001000008048200000248000249241240040200041249,
0x40048000008049008241209048240048201000241241041209049049240208001241001008049249041248001009201008200040041001048208001009201041041208008248040208041001248048008009040249000041000009001040200208000209009000000000200001049248041009000241000,
0x48008009200048241249000000041049040040200049209048241008008200040041209048241008201208209001008048040040008049049248001241009048048048000009009241008001001201208000241200001209049240040200200201248008041240000000200048240041008000009248,
0x8000008040009249208000041009240008201040001200000241209008241001200248041201049200040040000201241209049049048008248000008009209240001208049048000009249040008048200008040249049009000040209249008008049049209040008200049200200001000241040,
0x8041000009009001201009248000000000048209041200201200201209000040049200008009209008001208209001240008000008049201000001208040008040000001001009249001200248040008000248048241240009049008009009040009209000040209248201200000041209000,
0x8040040009000009041009248009241001001040000241048009241000240040001208000001240049008201248000240040049200040001209001209240000240048001048000000000241240000009000249241041201049048000201009000009048000248000000000240000200049001,
0x41040000008049048048208000201000209009008008048208000009049209201201200240048209008208200008208209200009040000000049001009000040000040001240008200000001049001049241001049048201241009201040200241201241009240040001001209208000241241000241000,
0x40008009208008240201009240048000040201240048200040048201000241001201048009200001201248208008201001009009048001200049001249000200008040041000249240001249009009248200209008040008200201040201001208009001201049008009208008200241200000240040,
0x1008008000008040208001041249048201040040209001248009249241209041201000209040000009008000248001208009000009041001201200001009048049208040200008209200000201009248048001248200049248001200041009049001201009001241008248201248249000040000008248,
0x40048000008049048249209049249041049009240240001200048241249008200041041200041008009249000249008208248040041009000201049008008041048048049201008200240001248049209249000240000209001208001041000248000208040208009008240001208200201009201008001,
0x48008009200008249248048208048201048241201008041000008208201041008200009000201009009248008208008201200001008001200249000048001208048000009040208048008001000000048000240200248009009040040201049001248041248009009040200201248201008201240249,
0x8000008040009249209048208000008000248041000008001048248200201001200040041249001208241241001000249041209001001208208000008000240000040249049041200009249041208048200000040248248049240008049001008208000241249048249000000201040001200208041,
0x8041049241008049240000000008049001048208041049240008000240041240040240008008000041200208209209209008001208000201000009209200041008048249240009249001048248000000000249001000041008241200201209041201249049040008000201040000240040001,
0x8000000049248049049001009248049048000040001001040009000241048241240041240000248000009201000249008201009048249209001208040000000041209000248040000001048001240040001200040000241000048249241201200000240248009241001048208000000000009000,
0x8000000000009241001049000000008000000000040249001201041209001200040009041249000009200209009200048208008040049048241000008008009240008008001209249000008000000000200001000249048208040008040041201000000240000008209200201200000000000000000,
0x40048000008048008249201009041009200001200241000009001048241001040200040208001201000000000009200008048040248049041001241008009040240008048208040049000001249049048040040249000208200008241041000040001200040201041001201200208048040008201240000,
0x40040008008049041000048008200000040049200240001040049200248200041009201209041209001201240249008009241001249000048209248009208041041248000040008041049001241040240041040249000208249209200049041248201241009248241040209201241241200009000009001,
0x40048000008049041001000009241009200000000240048200001048009001040040240040001201001209249009201209201001049009000041201009201041041208040240009009248001248009040001240249200248209048240040209000001000008049001040200200201248200009001200001,
0x40040000008048048241201008249009208000248241001001049040009200200001201240040240000240009249001008201008040008041248001009208000240048048209008040200008000048249240240240240248201048000000001241009048041240049009041000008240040008200040000,
0x8008000000049249048001240009240049200000049201000001041209000001200040000248000248000209008000241240041040001048049001200048009240040001001209209009248049049200200000040249008009241009249008000200000008040008009201240201000000001209000,
0x8000001040000048009201000000048240000009249040248201001000208040040000208008241240001009009208201248041000241249201001048000040000041000000248009248049208248040008200040240200240009040041201000041048049040049009048009000001040000000,
0x8008000000001048008201009248041241001008201000249048209040001041041008200001208201248000001041048200048049048248000001001048000041241000008241000001049208000040000200041048001240049049040209041048248208048240200048040240000000009001,
0x8000000000009241001049000000008000000000040249001201041209001200040009041000048008009209009200048208209041001049200000008008009240008008001209249000008000000000200001000249048208040040040041201000000240000008209200209048000000000000000,
0x40048000008048001009201008249000048009001240000201001209209209000049040049001000049041001208200209208248041001008208048009200049208008009001008048209001249048001200240240000041041048241040040241200001041249048048000201009201200008001209001,
0x40040008000049008249048000208000040041009241009009001041041209040208201041049241000000009240200008048049008048000049241008001000249248001201041240209001241041049201240249000209040049041048240001000201041001041000200001201040040009000009000,
0x40048000008049008248201001000000048008209240009008001048000201200040241048001041048249001249201209041240241000001000240009201009041208008209041000249001248049208009040241000208000241040040041008209040040048248041208000008209200009001209001,
0x40040000008048008248200041041009208001048241041208000008040001040048001008008248000240201241201009249048208001040208240008001000241208000049008208048008000048000000200248240000200041200001209241209049009000000000248200201208040008200040000,
0x8008000000000000248040041009240040209000009008049041001008201201241209009048048240201249209201009048248009000241048001200040248000048041048248248009248008001208000009240209040041201009001201208049001041200000009200041240000000200049000,
0x8008001049240249008240000000040041000040200008248049201041240041041008040009040201049201209001200209041000248201201001048240040008040049209200009248009200240240009000248001209201009049001009201040248009048249209249249000001240040000,
0x8040009241200049041009248008049000049008049040009200040200041008049000001040000241009000000009208001048249041000000040241240009000048009249000000040240008000009200208209241240048248008209248049040248048041201000241000000000009000,
0x41040000008049001209009009208000209000249008001240048001241208041000041009049008009000240209000008201240040048049000049009000048001200049200008200241001049041049249041041248009001008001040201009001041009001001041009208008201241241200049000,
0x40008009208048241001048240048000049208240049249009001048209041249001001041049001048001200200001048048241009048241041000040000201248008209000009200001249048040000000200208001249009201009240240201008049040048009049209201040241200201248040,
0x1008008000008040208201001240041049049201209041009008200041200201049040249000041008200248249209209048048240040049201008001009008208048040000009001048000201049000040241241000008201000041040200201208008041001201049049201249208000040001201248,
0x40048000008049008248008041048041049001049240049049048249209209001041041008049040008208249248209208000208001000049000240009201008009208008009009249208001248009040001200248200249049240201008040048209208008048208008208201249248201009000000001,
0x48008009200048240248048009048201049041201048048000008009201040209201041008008008201040201201008040208040009000009208000048000008048041209040209049008001001048048200240200000009248201041008008208240009008208009241000248200201008201240249,
0x8000008040040009209049009000008009249040041041001200241201240248201240049001001208040200208001209048000041048009240000008001200000040041049208040009249041208048200009040000041201040041001209200040049209249001201000240248200001201240040,
0x8041049240209041048000000008209000001009041049001009240041041240040209009201200008209008240009209040049200040200209001209200000001048001001009249041049000040001200209209008041041208240001240008249240049241208048040200000041200000,
0x40009001040240009248008041001049200049200241000200001200040008008001209240041009001049240049049049040241001209009040000040201049208040000000001041240000008000248048200001049049041001008001041041048241201248208240000200049001,
0x40009200048201000000001200001049249001041041209001049040040049009048008040248200201008201000009000249041000000009041240008208001040009000000041208008040009200201241040240049040048209009049209048041241001201001240000200048001,
0x48008048001000009248009009001049009000240009001241249001041009201049048040048209201240041000009000241048000000009201248008049049040000001209049048008040000000008241040000001208040201001049049200049241001049241240000200041001,
0x1240249000009000000000240001000009000009048209041000000249001240001049001208009001208200248008000241249000000001200008041009001208208001209008248000040001200041240248040048240200209200049200201000249200209009240000201240001,
0x48201008201009248001040000001248048241248209041048241000040049048241241201000200209209249009049049000000000048000008049208001208209001209048000008000049248049048000040048241001209249048001241008008000240001000000000009000,
0x49201009208009248000008000040249000241000009000249000040041009001041248041008000248201249049048249040001209040008008048201049040240001209049041248200040248049208241240049040201209200000001201048008001041208000000001201000,
0x1000001009000000001048000041001048000248200041201241240001040049200009240008200041008000040001200040001209008008000001009048248049000000001041240200009000000240241200001201200000049048000040040000001201209000000001208000,
0x9241200041249000000001200001000200049049200008241248201200000208001200049008208201009048201040049049249001209001041240009249049200040000000040241248000009200209049201000048249040009209001200040001008201241001240000201240001,
0x200049249048000201000000048000000041201000009041009200001200049001248001200241008008000241240048040049200049001209008248000041209001208208000000049049240040000200041240201000049041248209040049201240048008200041249000000201240000,
0x41048008008001048048208000201000201000241009001249048008240200240000041201001249041000249001000008041240208040001009240009009049201200000201041248000001049000249241041049208048209049200048049049009249041000208041248208000000001241241209048,
0x40040000008208041241049049241048001000049000041040040048040001041248200009040249048241040240201200201241249040041001040208001001240240008248040201201201200009241208000000048208001201001049249049201049009249208000048001001201041240040041008,
0x41000000001241000201240008040008208009049008049048009008041201240240200200040049008041240248201009001208040008009040248208001049249040008041001040240200001040000201241040000200240240001040201248208049000200200049249008000240240249000008248,
0x40040000009048000208240000201000249000208000048041000000001200240048241001048049040049249041201009249009241009041240040209040009000040048200049200240201049008241208240001248248241249240009041040208049001000249048008209240200001201041241241,
0x40008000009049048208209040008040200041209241001049040000200201040040201200000240008201200201009008248041000048008000040209241001009049009208001001008200048001249048240241048000241248200008040009000240000201040000248201240040001040201248249,
0x48000001049041009201009241040049009001240001209009040208000001249001001049008048001048241208200248049040049001009208000049049048249040041049001241001249009241008200248200000240001040049248209208201001248049001240208040008200009241209008,
0x40008000000001009248000009240040008000049200009041041208201201241009201048040041008008208040009209249209009041049041048008240000248040008241000008241009248040200040000001240208241000041000201009208249040008248049208008240248000001040000208,
0x200049249249001209009248049048001001040048008000201240248200049000048001208040240208001209041040009000248201001209001201240001240049041240000000008241248200001000000049201040000001041209240001040049041249001040000240000201249001,
0x41048008008001048049208008009000201008200008041201000240048201000048200001008049040208240241009208000000001048049240049009009040248040048041041001001001049001041241241049208208240200200048208008201048008208201048208008208248241241241049049,
0x40040000008208049209200041049048001008248000049009008201209208041200041249040241048008048208201201008208200008008040048208001009001008001200040209201200009000209208240001248241208200001001240000009240009249000009209200241249041240241041008,
0x41000000001241048008208001041008208000200009009248041009000208040009200208040049009000000241009008049200040009040248241209208040201048009049000000048201208009201049201049000201001000240041001049000040000200048040040208040000000249000008249,
0x40040000009048008008240001049009001009209000001048048009200208000249000249008008041249009240009008208001041008008209049208249049240048009049048008208200240000008048040049200241240248000008000208001008001241240009040009201001001201241040241,
0x40008000009049009009008049200040200048048240048001008000009201000241041209048048009000001240000009201049249048009049049209241048201041048049001241009201241048041040040201200048048049240041001048200040001009001041200200209241241040001200248,
0x48000001049048249200041241049201000000241048001040249200209241200041240048049048000248249008000040201249009000048200001240048241009041200001240249001249009248248000249200249049240001048200209009209001248241000200008248041040009040200009,
0x40008000000001040000000009041040008008240201000200009040201001240009200208049041008009200241008008241200249001000000208008240001200040001240048249209009248040208040240001240208049001000048041201200248008008040009200209248208240001041200209,
0x200009241248048241009248048000001008049049049048008001200041249048008001208040049001201241200040008000009240000000009209240040009049201200000000008240008240008000249049040000000001249001208000001249000201201248009240000201249001,
0x41048008008001048049208008009000201008200008041201000240048201000048200001008049008209201241009208000000200049049240201009009040248040048041041001001001049001041241241041208208240200200048208240201048008208201048200209048000241241241049049,
0x40040000008208040049200041200048001008000000008240009009209008000000000208048241001208048040209201241240009009041009248209208009240248048000041240008200009000040048240041248009201249001001249209001040041248209009201200000241041240241041008,
0x41000000001241008000209049041001040008001008000208041008041200201008001249001240008201240208201209208049241048009049209208001049009048048040001040041201208008000209201241000048249009240008040200008209048048048048209209009200240249200041248,
0x40040000009048001248240001200009001009041000008040049201209008041049041208000008008049009008001008041049248009041240249209040049001208040249000249008200240000241208041049200009001201000008009001009208049240049001249008240241001201241040241,
0x40008000009049009009008048248049048041201241000209009040009000000208001048041201008201241000001008008041048008040009040209241049001041048209049249049201241049241040001040200048248201200008040009000241048200201000200000248200001040201249249,
0x48000001049041009200041008049201000248241009248008249041009200000000201040049001200248001000000209249040008049001000000049048000249040241000209201001249009001008040249200001040209001048209000001009049249048040248009209201040009040200009,
0x40008000000001000008001041041049240000041200041001009041249009001008001249008248009208040208200209000049048040049201240009049008008040040249000001209009248041009200040009240041049008000001000048208001040240040009248208201240000001241249208,
0x8009000000001201000009000001008201000000249000240009000241001201240041049000008241049008000000000041048049209249001209000001240000241001049209000001041209248240001000000049000001049040000009040001049249000248000009209000000001200000,
0x8000000008249001208000000049200001001001000000208201240249001240049009049049041041200000008000248048001200201000000041201240041208049208000000008008240008200008248040048000241009048208001001001040201001009001209048240000240008000,
0x40040000009048040001048001001000041000209241008201049200208201200001200248041009048009249040200209208008200009041008000209209008241008001209009241001200009049040040000001000048008208001040008008201040040200248040241008241209040008240001001,
0x40040008008048049000001041008009208048049241040248000000241000000001201208001001000241048009209208249201200001041241201208249040000248000201009241041200249000008248240240248240040008000000001049201048049008201040241009041240040008200040000,
0x40040000009048049008000000000000041001241241040208049041249008040248201241040200048009040241208009008208249009009248201209040008001208008001041241201200240040249200001009248009048241041041200009008048000048008000249009201240040008241209001,
0x1001048241248041241000001040008001001248009040248001240048241240008009001048249041008209248049208048009201240201208009200201008209041041240201241040009008041009208048200200001049048009208208041049040048240000001241240001200048001,
0x40040008001049048248048000209000041048008240049209009209240008041049040201000240048249048200009200249008041009049241208008001009200249009041048208048001249049049040240240040041008009240041201249000040048048201049201009040240200009040041000,
0x8000001000008049041009000000040008000040001041040201000200241000009008009008249001249008009048049209009049209041000208040240040041001049041209009248040008000200009200208209048201040000041209000041049048048048209009240000001041200000,
0x8009000009240248049000000001049048001048048049200000001040249001001008001000240201048208201249048209040001040000000000041041240048209000249200000001009208008040009000248209000001001209240009049049048248049248200049041240000000000001,
0x40008200040009000000009241000009201049209249208241001201240040209049200049008209001049041209001048000248000000000008000040048001209008000008040000008240009200041208209240009049001001208000001041048201201009249000000200208000,
0x40040000001048000049000009001009209048201241048240001209240208201049041209001209048241240001209009249200001000009008241209209048000248041000009001001200009001200040000008048049008249240040009201209249008209041001248209241048040008001048000,
0x40040008008048040040048008001000040000049241041049001201048008241201241000041248001200009041208008201209048040041001240209040008241008000009041009048200249008001000040001248009201001040048249248009209048040001000048009049240040008000009000,
0x40040000001048049200200041201000041049009241001041048001049008201048241000001041049049008240209209200009009000041001001209040040001200041200040208241201049000241200041208048201209041040041200049000009048041049041208208208009040008000241000,
0x1001001040200048200000001049241001008241009201248009001201240201001240001041001009000209240009048009009201009201208001209049041209040008001200048049049008201048208049249201040048248200009048041208009009009201249248240001201240001,
0x40040008009049041001248048241000041049040241048009008009240008200000000248041001048240208240201001001041049040049001201009208000000249001249048201248001249040240208200249240001201049000008249201009249048200201001001008009040040009201001000,
0x8000001009249048009240000000001241001008040008249249008201240200009001001009040248208009008001048200000049200009000208041200040041200000240201009248009208000040001200041209209001041209208209248009049200048201209249200240001041200001,
0x200049248249008241000000048240001041240048241209209041000000201040240001049001208009201248009209008048241240000000041049240048200000241001000000008248008040001200041001200041048240008001201001201249008000200209209240000201240001,
0x41048008008001048048208000201000201000241009001249048008240200240000041201001249041000249001000008041240208040001009240009009049201200000201041248000001049000249241041049208048209049200048049249009249041000208041248208000000001241241209048,
0x40040000008208040248248041209048001000201000049208041001008209001201241200000048048248240049201200209049209048008201200208001049008248009249008200248200009040049200240248200009248041200000209041001001041008200048241000208040041240041241008,
0x41000000001241041048241049000001040001248008048249041008200200041008000241049248008209240241001009248200009040041208041209208049008208041249049048009201208008001049041201248248040009200008048008008209049249048049249209240241240249200041248,
0x40040000009048009000241040200000249008249001008249048240201001040000001040049209041248241208009008200209241040040040048209040000041208009241000240049200240040009200041049000048208209040041208200209040048208248040040209000208241201240001240,
0x40008000009049008001009000008040200048048241049200008241041008001008040208041248008040248041000008249049241001041208008208048041241041009240001240041201241049008200241201200201248009200008041041201241000040008008049001200240001040201248249,
0x48000001049048248200040248049201000248241000201040008040201001048241200040240049200208048209201041041208009048049201000049048248249049241000209201001249048209000040249200248249240000000209241008001049009240049200208209040040009241200009,
0x40008000000001040001200049208049240009048201040240009040049000241008000201049209009209048249008008000201241001000249048008240001048040009009049048208009248041000040040001040248241241201049240241008048008248009009200208201209240001040009209,
0x8000009241001049208009248008049001000249001208000001040200041240041209000000040008000001040040049001000248049000000001040000041248049208201000000000000000040008000248240248200000000208201208049040049008249001200040240000201249001,
0x40009200048201000000001200001049249001041041209001049040040049001048001001248208201008201201000048241209000000009041240008200001040009000000041208008040009200201241040240001208209209009049209048041008200040208240000200048001,
0x48008048001000009248009009001049009000240009001201249001041009201049048040048201201248041000009000241048000000009201248008041049040000001209049048008040000000008241040000049048201201001049049200049241001049241240000200041001,
0x8000008000248041041009248008049000009001001208009200240200041241009248001041041241008200048200000000048008009001209000009248049208000248201001209008009240000009200208048209241048248200001249048248009008048000008209000000000009000,
0x49200000001000009248001048001041049000249000008041249000209041048048000001000200201248049001049048000041000000041049248040241048248048001209009200000000048048009048009240001208209209008001208209048201000241248240000200049001,
0x9209200040048009248001040000040040049201248000040001200009040049001201241049009000009200001008049049208000000040249248000009049208200001209049208008240048248201001001201049041249009209048001040049000201248048000000001201000,
0x40009200041048000000000008001001009049048248008001248201200001001049201240049209201241249000041001049249000000001200000040248001040248000000040008008240000200208049008041048249040200201049209249001201201009200240000201248001,
0x8000000001000008240000000000248000009241000009041008040000001240049048000008000041001200208040201009000008248001209000249240049049048248208000000000249240000000000001048209001000008208009241048008241000201201001240000000000000000,
0x1000009240049048008009248048000000041208001201041209001200041001040200000248000200009200201249201009048008248000000048008000008241048000248000000048000000200008200209000049040048249049009249000001048040009001048208000000000009000,
0x8000008000009249248048208000000049200001041248001201249008241049041249008001001048009248201200040208240000048241249000000049208000049208048001249000000008240008000009248209000208201049248248200001001200201009041000241209240000240008000,
0x8000001000049240048001008000049008240001040201000240208001200000000248009041001208241240009200049040209000048240009200049009049008041000048241209200049049049248200000248040049049201000201200208208049048009000249209008241240000241208000,
0x8001040008049049009009048008240001000008049049041208201008001200001241001048208201200001200240040009009209201201241041040248040049049201200200201008240201040249000249048040040049048009201049009048249001040208209048240001200049001,
0x8000001001041208201009200001009001241000049241000248001001040240201209001240000009040201200001048040000008008008040200048000009248009049000000240200201041040041040201000248049249240049240049200009041209240048240208048201000001041240001,
0x40040000009049040208248040049001209048049240001009008008041208041248201240008040000009040241000201040241241000001001240200000041208241048208049248201208048041048240200201200000048240241000008001009208048048001000000200208249200009001208001,
0x40048000001049008241200040241049201008201240008209008248201008040248201001048241000001200241001200248000201048049240041000049049040249008001001009009008001000249000200249200000048041040000200048001048000200000049049008240249200009041248000,
0x8000009240000009201040000008249001041000048000241000201201241249041240001209240008209001049209049049049041200001209009040000001001001200208000000049208240200009000248048249001049049041001009048241200009041001040201240000200049001,
0x9000009241048000049009248048000000049008000001041209000000001008009201000248000200009200201249201009048008248000000048008000000040000008000000000048000000000009200209000000040048249049009248001209048048208201240201000000000009000,
0x8000008000040009049049009000000048000000048248001041249008241200041200000000049049001209000201000201248041049041240000000048240000049008048248009000000049048000240001048241209040001048049201208008048249249040001000009008000000040040001,
0x8000001000008048000000248000049008248001000000048009008208041048240040009041049209041040208000248208240040001049200201240009200240001041048249209201240001048000200000248201240049241000208040201208001048248009048209001201240000241200000,
0x1008201201009000000200001009001009200000241200008041009201000048000001040040009201001209001249000041040200201241041048240008009048000049201008001200201240249200209240249001048248200008009008240200049249008249009240001201240001,
0x8000001001009008201009241008241000209001008208000001001009001009201000040208048241041201000200200009001041040008001200048041040000049208048248208201008048240041040249048241001240000048048240009001040001049000041208209049240001241209000,
0x40040000009049001009048000248008041048041240001000009201041009001048241048048009000249008009008201200009049001048200001200000001209009000000001009049209241009040248240240048048241241200000009049201049000208208009040201248000200009001209001,
0x40048000001049048240001048040049201009241241008048008008201201041001201048049240048009249009209001240201008000048041241000049048008249008249049008041008001041041008040241000041209000241001009209000200049249048000009209249241040009241200001,
0x1000001208049248000048000040208048001200009200201241240000000001201200041208200201209201041049201001000000008249240001001048248049000000049041000040000000001240241200049041041209041048001008009208001049008000000001200000,
0x9000009241049048008009248048000000041209001201041209000200040049040201000248000200009200201249201009048008248000000048008000008241048000248000000048000000200009200209000049040048249049009248000009048040009001048208000000000009000,
0x8000008000049248048000009000000048000000008009000240208201240000001209041241001048201000001001048009240001048001001000000040249240041000049041240000000049048000040008048008241248041000208200009000048009249048041200209249000000040040001,
0x8000001000008048001048001009201001001000041201001041240208041200040009049001001200201001200201249209240001000008040201240008248240049241001041008201240001048000000041248201209201001048041249200048048001249008048208040209000000040049001,
0x1008201200041249000200000209001001048001201209209041040241241041249000240201241200201001008208048008000001201241041200240041049001041249201008000000201240041200209241200201001209241200240009201049008249008000001240001200040001,
0x8000001001009009201009001001009008008000041008000248040201041240201248049200001049001000008001208241001048008249049201241048008000008240001200208201008049209201241240048240240200000049240200000008041049040049248209008200000001041240001,
0x40040000009049001008049048049008041048209240009048040240241000041200040049041208000248049001009001001249008001048040008201209009041009048009000200200209241009209008041000048048048049240000009241001049048048049008048001049240200009001209001,
0x40048000001049048240001048040040049001208240041001040000040000041200041240000049001200248200200000049209049009000040200000049049208249009009049241040008001040241008200248000040209201201000201041209209000041200040009208041241200009041249000,
0x9240000000249040000009201001041201000008000001201000000000041048000009001041200001040009248008000240201000000001040000000048001200049000000048241000200000000248208201200000008208201040000249240049049000249240240000201249001,
0x9000040008248049209009249040049000001249049040248200040248200009001249001041041241208000000040041000048248000000000040241240009000001201008000000008008008000009200208209241240048248008209248001208248049200000008009000000000009000,
0x8000008000009249248048208000008049200001041248001201249008241049041249008001001048009248201200040208240000048241249000000049208000049208048001249000000008240008000009248209000208201049249248200001001200201009041000241209240000240008000,
0x8000001000041009248040008009241000209000041041001201249009241049041041008200000008040209001001201040200009001201241201240040008240048248049048041201240000008000000240000009049008240049241049008008000240241040008209241009000000041241001,
0x1001241048000000000000009200000048049000000241201240240200249048208001049209201201200041040248041009049048201241000001000048248048008209201008040248209240001248200208049200049048009201201009048009001209209249241000001001200000,
0x8000001001008009000008001000009008008000041008000248040201041240201248048200001201040000008001208241001048008249049201241048008000008240001200208201008049209201241240048240240200000049240200000008041049040049248209008200000001041240001,
0x40040000009049009240048001008000041048041241000249009040009200000201240049049000001208200208008000208241248009048040008201209008249009041040048041049209241008009008241241048049048201200049049248001209001241201040241200041001040009201241000,
0x40048000001049008241000001200000049009009241008240041041001209040249001200048209001201001048000201041008049008000200048000049040249009001201048201049008001001049000240249000040048241041049240009009049049248248001009008009201040009241201001,
0x40009000000009009248001249001001241048249209008241048240040001000001201001000001201241200008001000000049000000009209240001209048001209000000008249008000000000249001009000000009249001040001048040040240001209041240000201249001,
0x1000009240000001249009249008049001008049000008000001041000001249008208000000040008000001040040049001000248049000000001040000049049001200049000000000000000240009000248240201200000000208201209048248049000048201008049240000201249001,
0x8000000000009249001049000000008000000000040249001201041209001200040009041000000000009209009200048208209041049041200000000008009240008000001209249000000000000000200001000249048208040048201048201000000240000008048200208009000000000000000,
0x8000009000041040000008040000009040008000009001048009209209040201241041009000000009209209200200209041009040000008249200049000248240049040048001208201240009201248040249248049001240001001241048000008000009001009009208040001000000001200000,
0x8001048209200048001009248049001000009049049201048008240241001241049000000249041048201200200248240041041201208200048048008240041241001041009201008009201049200241048241000000040048249049000240041200001001041008249201000001000009000,
0x8000009001048201200048201009241040240000009201049041009008040008001009009209001208241001008200208049000000008240200200048000249248000048000008041200201008248041241048248049001000200049008008009248041040200000201009041040000001001209000,
0x40040000009049049201001040049009209049009240040049008008041201201248201001048008001041001209001201041249240040049241249200000009040241000008048041249208048001200248041208048201209209001048248009200240000209008001040201001240200009001200001,
0x40048000009049041009000008248000049009001241041241041201200208041249000241008249000001200240209000040248208049000040008001240048249009049000048201208008001048008240200249000040048200001049009048209000001241001048008009200200040009201249000,
0x8000040009000009041009248049241001048208000241048009001249000040048048000008201000208201248049008049049209200001209001209240049241048001048000000041040248040000000249209041201049040000201240001041209049249201241209240000200049001,
0x9000040008248049209009248040049000001249049040248200040248200009001249001041041241208000000040041000048248000000000040241240009000001201008000000008008008000009200208209241240048248008209248001208248049200000008009000000000009000,
0x8000008000009249248048208000000049200001041248001201249008241049041249008001001048009248201200040208240000048241249000000049208000049208048001249000000008240008000009248209000208201049249248200001001200201009041000241209240000240008000,
0x8000001000041009248040008009201000209000041041001201249009241049041041008200000008040209001001201040200009001201241201240040008240048248049048041201240000008000000240000009049008240049241049008008000240241040008209241009000000041241001,
0x1001241048000000000200009200000048049000000241201240240200249048208001049209201201200041040248041009049048201241000001000048248048008209201008040248209240001248200208049200049048009201201009048009001209209249241000001001200000,
0x8000001001008009000008001001009008008000041008000248040201041240201248048200001201040000008001208241001048008249049201241048008000008240001200208201008049209201241240048240240200000049240200000008041049040049248209008200000001041240001,
0x40040000009049009240048001008008041048041241000249009040009200000201240049049000001208200208008000208241248009048040008201209008249009041040048041049209241008009008241241048049048201200049049248001209001241201040241200041001040009201241000,
0x40048000001049008241000001200040049009009241008240041041001209040249001200048209001201001048000201041008049008000200048000049040249009001201048201049008001001049000240249000040048241041049240009009049049248248001009008009201040009241201001,
0x40009000000009040000001248001001241048249209008241048240040001000001201001000001201241200008001000000049000000009209240001209048001209000000008249008000000000249001009000000009249001040001048040040240001209041240000201249001
]

def check (i : ℕ) : Prop :=
  verified shape (fastProduct shape (asWords X) (asWords Y) (asWords Z) inv[i]! 16) i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block00 : ∀ i : Fin 8, check (0+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block01 : ∀ i : Fin 8, check (8+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block02 : ∀ i : Fin 8, check (16+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block03 : ∀ i : Fin 8, check (24+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block04 : ∀ i : Fin 8, check (32+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block05 : ∀ i : Fin 8, check (40+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block06 : ∀ i : Fin 8, check (48+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block07 : ∀ i : Fin 8, check (56+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block08 : ∀ i : Fin 8, check (64+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block09 : ∀ i : Fin 8, check (72+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block10 : ∀ i : Fin 8, check (80+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block11 : ∀ i : Fin 8, check (88+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block12 : ∀ i : Fin 8, check (96+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block13 : ∀ i : Fin 8, check (104+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block14 : ∀ i : Fin 8, check (112+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block15 : ∀ i : Fin 8, check (120+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block16 : ∀ i : Fin 8, check (128+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block17 : ∀ i : Fin 8, check (136+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block18 : ∀ i : Fin 8, check (144+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block19 : ∀ i : Fin 8, check (152+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block20 : ∀ i : Fin 8, check (160+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block21 : ∀ i : Fin 8, check (168+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block22 : ∀ i : Fin 8, check (176+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block23 : ∀ i : Fin 8, check (184+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block24 : ∀ i : Fin 8, check (192+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block25 : ∀ i : Fin 8, check (200+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block26 : ∀ i : Fin 8, check (208+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block27 : ∀ i : Fin 8, check (216+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block28 : ∀ i : Fin 8, check (224+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block29 : ∀ i : Fin 8, check (232+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block30 : ∀ i : Fin 8, check (240+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block31 : ∀ i : Fin 8, check (248+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block32 : ∀ i : Fin 8, check (256+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block33 : ∀ i : Fin 8, check (264+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block34 : ∀ i : Fin 8, check (272+i.val) := by
  unfold check verified
  decide +kernel

theorem allCheck (i : Fin 280) : check i.val := by
  have hi := i.isLt
  let j := i.val/8
  let r : Fin 8 := ⟨i.val%8, Nat.mod_lt _ (by decide)⟩
  have hq : j < 35 := by dsimp [j]; omega
  have e : i.val = 8*j+r.val := by dsimp [j,r]; omega
  rw [e]
  interval_cases j
  · exact block00 r
  · exact block01 r
  · exact block02 r
  · exact block03 r
  · exact block04 r
  · exact block05 r
  · exact block06 r
  · exact block07 r
  · exact block08 r
  · exact block09 r
  · exact block10 r
  · exact block11 r
  · exact block12 r
  · exact block13 r
  · exact block14 r
  · exact block15 r
  · exact block16 r
  · exact block17 r
  · exact block18 r
  · exact block19 r
  · exact block20 r
  · exact block21 r
  · exact block22 r
  · exact block23 r
  · exact block24 r
  · exact block25 r
  · exact block26 r
  · exact block27 r
  · exact block28 r
  · exact block29 r
  · exact block30 r
  · exact block31 r
  · exact block32 r
  · exact block33 r
  · exact block34 r

end M7

namespace M8

def shape : Layout := ⟨5, 8, 9, 18, by decide, by decide, by decide, by decide, by decide, by decide⟩

def X : Array ℕ := #[
0x1248,
0x241,
0x49,
0x1200,
0x249,
0x1049,
0x48,
0x208,
0x1041,
0x248,
0x1009,
0x8,
0x1000,
0x1249,
0x209,
0x41,
0x1008,
0x201
]

def Y : Array ℕ := #[
0x9249,
0x201048,
0x40009,
0x1208,
0x1040,
0x249248,
0x40040,
0x200201,
0x201240,
0x208248,
0x200001,
0x1241,
0x249208,
0x41240,
0x201208,
0x48240,
0x48201,
0x41200
]

def Z : Array ℕ := #[
0x209049,
0x1049248,
0x48041,
0x208049,
0x1000200,
0x1241041,
0x48008,
0x9041,
0x208008,
0x1008240,
0x40040,
0x200000,
0x1241241,
0x1048001,
0x1049008,
0x1041049,
0x1049,
0x41000
]

def inv : Array ℕ := #[
0x40048200041009208000240049009249008048200209008201200240001200008041208040040208001041000041048041008201000041209248040200241209048001040001001208248009048041008209240240008001049041009240008000201008249008241008200001040241200249201249049008000008009048048209240048249001048241040241200009040008,
0x201048201200040049201048009001248048240040241201000200048001049008041249001200240041240200209241248000041000049208009040248248200040008008009209248040048200009208001208241200041201040049049041241201008201201200008041209248000000041208000249000200009049249048009201048249200201200008249040009009249,
0x40240241248041240201048248049049248041240241240209208249248240009240240008248241000008240200209000048209008040008049008208240001000201209048009200009208249248049200200000001240041009041001241049008200208041000200209001001248008208040008008009008048249001000209008201200240001240001049009048201,
0x40240241009249200240008040208240048240241241208200008000249008201048240240049001041200040248000209201001249001209209009040200208241001001000248200000201040240040000000240009240208249000208009240000009001208208000041000209201249041009048248000049241049249049240209048248200209001048009249000201200,
0x208040000208248200200048249000040049000048040000248040201201008040208040008048240040240049000209008041008040201248008240208000240001049208208040000208040208241249248200008040008041000000000049240049001200248241240248209001048241200001000048249200040208049001241000048200040241248200209009049248,
0x241041001241241200040048009048048041208241041248201208200201001008040041041049241201241200009000209200041008000001008001240009248000048049009000001248008040201048000000241009241008001049001048209209049001201008208040049001241048208201201000008241041049041008040008008208009048201008249000001241201,
0x41209200000009049041001009249008048209240048241200200000000200048041040240000200041009008040009240208248209040040041040248009000001001048008208000000240248000240209208208201001048240008208008209249048209208041208001048249200241249001200040001241049008001000009040041000200240009040008009009209048,
0x200209000241249208240201041049041009009200241201000041048049249008041208240209240201201008049249009200040009041249201000248209000040009241200241209008040248201209041008049209008209249001001040040041041208209241208201000001241248041200008240040001249009200008249208000248208049000200249040009201209,
0x41000041208249208040041048041200009008041200240041048000048009000009041000249201201008240001001048008248248001040009009208248048048000008000000001040001000009208049040209008241240248049209040001009049000008241009041048249200048249009248241041240240048249048208200041249201240041248049209009200040,
0x241041200041201241040240000201008040200200249240040208200200248208040240241240209040241208209000008208208201000000248009248048040208049240201000048240241240240201008048040008001048041001240048209040041240001049009201009241201040240208041201041241001049241009008041040040008001049200209208201049208,
0x241200041000208200001208049041009001209041048048240209048040001240041040240200241240040208201008041008209248009241249049248249249200000249209208049008009040000000209040241009241000041009248008000008001249000049049200040008041209240201040041001249241041008041201240040201001009201248209049200000009,
0x1040201200208200241241009200200041200241241240200041208041201200048201040009040001000208000209000000200048001001240041008240040240040040200000040008249040048041008208008001001209048001001008009209008208000008249200041208040208000208249209001248048040048000241201008209209240000240049040201041200,
0x241208200201241208000049000240201049000241240241040241000001208249009001241040241000208048000000041201249000048040209009248049041001048240000041041048041200201049001008240201001201241008200049049248008000001041248200000248200048209008040201041200248049241008208048049009008201248040209241001041209,
0x240208000209040200041040000200241048041041248048041240040048000200001249040249041240041208040008041208201048041000240009008248249248041209009048041248208008201208001200200001209000000009200001040040041240208001248041209041240248041000008001009049241048209000240200041200009041008040041240008048200,
0x240001241001240049001201040208040041208000041008041049008209201008041041001241009001041000048008241200240000048240001008040208201200040041200240008248208008208000240200249200000001041040240008008009049048209249008000049240001000248201208040009240249001009041000208000240001201200240000000008001240,
0x240040001209248208041209041048208041209201049241041001000000201248000240001049208200200200001209040208248248041000241049208200048240008200009048009000240040249248001000208008049000001001209000000049001249201241240041241248201201208001001008049008200008240049000040009000201049241240001001000040008,
0x40240240209249248201040009200200000201201040041041208008049049000049248241209048041241048240208201208009201008041049041200008248049000000009208008048208200208001248200048000041241049049008041008009001200000240208200001049240249209001008048048008248041249008009009048008209208201200249040200240001,
0x40001008049200241209001200249041209240200248200249040009009049008249241009001200248040240008041200209241049000009041248009248049048200000000009008240200000001041008201209041240041001240049241048001241001001008041200208041009208200001248041241001040001000009041000049201201008240009049001248008,
0x201241000241001000000000041248000041248201001201200241008000001249041248041049040240200200001249001000048241048249008000248049049208009049201041201048208200240209009208008008248008009000009008200001049209000209008040241249240048240000200209008040240008041000008008001208008200249200209001209048041,
0x201241240241000249041201008048249040240240008041000201008040000248001049200040200240201048009209009200208209048241041041208048048000049241201248001240008208240048000040000000008200241000001048209241049200009009209041200000200008240201208209001241048048001040248208009201009009040200001009008008200,
0x240241041241001208200001001000000008241240241240241209040008048009000001001208048000001248008248041008249240008209041009008241001049040008009241208040249208009049041200000200040041240040001040041049040040009208008241048001000049200201049241048248009000041009240049008240200048001000248000008049200,
0x240241001040040001200041208049000000241009001001241040241048008001208000008200200201000000008008000040049049240001048008201248000049201001240009208249040009048208248201209009048009009248000049248009001208048241201208209200241001001049200008201249000241000009041008209000249009048208040001249200,
0x41240001249241048240008001009000001001201041249200001248209049001009049201248200000249208009201008000209209040000000000240241201201041240008208048240009040048200241240200001248049240040000041000208049048208001200040040209000040208000241009009209040000008000201208041049008009049008240000001000041,
0x48040249009040240208041249041008201000000048201241048200248241048008240048248201009208041048200000000041048248008041000200000200000208001041249200248040201041041240200201240001041001208041249009049248209240041000209209040240040001009200008048000000040049009008040200000049201208008200009249248,
0x41248001241001048040208008200241008008041200000040009248209001041009048000249209201001240040200248208241049009241000009048241000001040048208208049008001248208241201040208008241041000041248008041008040009000041041200049209040049000209049209041008241008241000000008001001201208009200209208208241209,
0x240209000048049208041041001048241008201200008008041208008241001241008241000201241200009000201008208200000041009201041000000248000001041001008200001040041248009201008200009009240000009001248040201249000201000200240201000001201248248200249201049240201008009049201040009008201209201040008241008040240,
0x200001001001048240200249001009000048200040040201040200040200048040000000201049241041249248000048041000241001001249008041248041248249048001200209200200201248249009009200200209241009249008249041049209049049201041041001009041201248200208241041008008248040241000001049049240208208001008240001001248041,
0x40009040209049049000248048041008009209240041201041241200040001049041241040049040200000248009001249200041048001201248049040208200241001208008048009200008008201208241240041008048208241001048041000040049001009248208240008049240248048008009008008048009009208048240240040248000240200048241040200248048,
0x240241040048201208040001048040249000001041241241201208240040000041040040040200240040041240048201009208000009048240001041248240001041049048208048048040209048240040241200048008040240049009200041249040008249008048049040241241001040248208240241040040200009001049248041040048009049009040009248208049249,
0x240200200240240009241001000248249001209001009200240048040200048049041240200209208040200048248208209208009200008000041000208248248001000049008208040200009040041009201200001000001241208000209009249209000049000209000040009249240248041208241001008001208000000000000001001209201001248208008208200240041,
0x40048240009009241000208000249200048201001240040201000208249048241001001200040009040041240000001241208208241041040009049208041248208041248208208040000001008041008208248049201209208208000240041200249041201001248208241241248001200201209048049048040209009008008248208041040209049040200049200008048000,
0x240009240200001249240249048201200000249041248001201048208248249009008208001049209001240248208201000200009249041240049041008209201249048209209048001240209048000001009240208209040041000009049041048000041209209249208041241001041240249201040200041209008000249009041209049209209200249200241009001001049,
0x240240000049008240200040000249200001200041040248040008008208248000048000240240208001208008041000209200008241001200040009248241000001009009209208008048240000048200048248249201000041041001209000248008049009000209049000040240041000201008209201049209008009209008201000001008209008048248249201000048249,
0x240001201041209209040049041008041009240201009248041040208248201049000009200048200200200200241200240008041009008001049048200209000049041201009048000008201240240040049040200200200240200040241008009248040048001209049201040001001249041008248000009008209040208000008040008049200001209008208201208240201,
0x41000000048201009240009048000000008209241249001040249008040249040008040001241040041201040009049000208240040008049009041240248248008040000001209248048200248240200240240241209249041249048001048048041049048009208008000008201201248240208000041000001200049201001040048001000200048240248240049009249201,
0x9041201049209040049040000000009201201009248201000248240248208008041000008249040248040040201249200040049049240001000248209000241040240201240000008248040009048208208000209240241240000041049208200048201208009241200208001041249008201009200001208201048049000000208008049000040240248040000201049000,
0x200249000041201000040040040201241000008041049000200241200240001008001009201049201040041240208000209208001009048241041001000208201249041001001040008048200040240048000000209008000208008008040049000200048001009048208200209200240001249001001048048048008000241049040249049001209209208200241249208209200,
0x1208240241201200200249049001249049241241249008241248200209048208049200041000249200209000041048000008200040048048249000240008049240041249201249209208249240000248001040200208241208048040009040001008008041209240008200248241241040049200049040008201209000008040009041048000009009049048049208008008048,
0x241240041208041001008009009208049008040009008001209040000201040040248201048209201000208001240241200241048048009001048048008049000048000001049200200201248240041201200001209201209209009041009000201001208000008001040041040201001249009041048041049209040049048040209041008001009040048209048208209040,
0x240049001240201000240209000248008049001000240048200001248049249209001009040000200201040200208000248208049209048041001049208201248048000249000000008048049208000001040008008009209001240040040009041008049048000040008000009000000208049209248248000249209000249009248209000048000048049208249041000248048,
0x1009240041208241241200009001041048240201049209240248248200201208049048001041049240048040201241008200048200009008241000008249049209041008208001248240009248048041248008009208009009041049248040041241000000008249200201209209200240000008040001008049201008201049048240040040208009049208009001201248040,
0x240048241049200209041201049240249049048200248200041241048208001208008241040208009000008248048040000208008249008048048000040049048249008200009041241040200000048049201240201208001249008048248008208241008000200040048201240048241208241209001009001249200040048008209248009048201008240240049248209009008,
0x241040201249040249240201009000241049008000249240240041000040001048008048040048000241209008240249009208240000009049009000208041201209008041008001209200041240009208209200008000248248249001240049209009009000209201249040240041001249000001040249008041009048209000209209008041209209249240209249200049048,
0x1000000241001009041249008001200009001241000208001000048248001209041009241249041040009048241208201208200008040001209041008209248049008240209248040000201248048208209048201009001248009048248048209249008041200249040000008201241248049208241000009240248048008040008200008240209208041008001248008008248,
0x40208241240209200041240040049041001201201209248241040248008249241000201241041241040008048208040201208248241000048008040048041248201001049201049201040001000240040241040009009041040000041041048041049009000009049208200208248001201249000040009000040208040249009240201041001208009041248201000000249209,
0x240241000241249248201009040240041001000201048241201048000000001240001208201241048240208000208008200000248248049040008000240048000001001041201200048200040008009201200048241209201008001041048008200249008008201208008241040001201040201208200240000000008041201009041048008200008201248048248248200249040,
0x1241041008041000240001001209241008241200000000000248040041048208040040241240249000208248009201008208049201048241209048200041248001008240201200048200208008240048209200048200240209209049201000248041040201001240008001040000000209201000200248009248041041208040041000048201001241009000008008209240241,
0x241009040040208009200241001000049009049001040048240048248041049048040248041201209240008000248001249208208248049000201008048241000241048208001240049208249248208241200248201209240041248000041049241009008241208208241000208249201240041000241048048040209048009048241241009200009201009008000241001008049,
0x249241049040241200041048001000008001001040048200200248208048049001049240249048000240240048200200008041040041200000048248008248049001248008208000008240200240200241200040209001209049040008000049008008249208200248041008209001248001009201200040240209041209048001248000248200001048048000241000208048,
0x40000241008240240241041008200249009241240048040240240040249048201000209041049040041200008241009009208040040041241249000200000200049001048008208000008001048249009200240201201248240240000009001241048009049009209049201200209001041041208240209000049240048001040201209001040009041049040200009209209049,
0x1209241209201008000040001248041049041240241248041001000201249248049040000209201000041008201048201208048209009048048008208208048249009201009201241200208240009200048208249000209249000040008040008209009249208200208041008209001249009000200209009241001009008041040241040040209209048248049248000209249,
0x40041000201249041001008049041000009241240249040040009248000249240040040001041049200200248240009000008001040041200001008048001248048048248208208048248008248208240241000201000240209200040249008041048008200000048008041040000241208241201009248001200008048201049208249041001001008209208048049001009041,
0x201248041249008000201240009001049049000241009009001040208048048209049000241001200000048008208008240200209248001000000049008008201201048009200040009248241008208249008240249000200201208000009000209041049209008200209240201248041208209008248041001041048009209041248208048049200201200208209001208008048,
0x1201249041049000009009041241048209241000240201208040000000009048248000241049040049208201000249208049240041201008041240040049200009001008208048248048000201048209040208009049048001009248001240000000041209001241001248248200208041209200001049200041000248049009240041200201009000008049001000200009,
0x201248241249201200040041048249049041240001041200041201208249048008048041241049008240208240209248048008009248048040048040240040001049048240009049240208009240248248048208200200208201248001048008041248009000009201209000208009041041009200041241041240240008001001040001041240008009001208249041008201209,
0x200009241001248000040041049049049008009000240040201040000000249209008048041048249241240240248049248208049241008040048040000241249001000001001241208040008048200048209040008201009048200041200041209201009048201008009041240009000249209000009049040049208040001040008001048049200040200208009241200201248,
0x241000201009049241241200049000249040000200049240201008248201248209000209040200049001048000041009249008049201048201008048208041248209048041001240040000048008041008209200200209001000040000009049200209040001208201009201041248001201000200009049040240249008001008200200009040009208009000200208001009000,
0x240249200048208249000008008009241001240240200208001049208008049249040009201208201200001048008248041208049208049248040049248009248009000249200209208240241200249008001008000201049241009040240049240248048241001241249200008000241209209000240240008048049040240040240049000009001000008200048049209201240,
0x241041200241240009041200008008008041041001009000000249040201001009040249240201209201048000248209241000248240041200001000048008049248048041008208048240208048208240241208000200201001209000200040001009048209008049209201249249240241249208200248049048001008200048040200008041008000000040208009201209241,
0x41048240040040240041241009248049001240241000249200041000008249048041009001000241000200240000208209000008240009208248040200048201248001000001048001040001200040248209000009009200249201000241040000049009041000241201000201008201209048001249049009009009008048041001209001249008209208200248209000048008,
0x1000200208200001240001001200049049200040048200240048208041249209009048000209249001249000240200000200008200008000249009040200000048008000008208008048248248009048240200009001200041201001000000208009040048001041001200001001001241041008008200001241008008249008248000001200000001240200041049009249001,
0x41048040041000001040201008200041048009200200249201241248048200001009201201209048200208208208201049008040040049248201008240048001041009201008000041240208248248249200040209201000249201000209040240041000009000248008201209200000208009200000049041208209008200048248048048000200008208240248008200248049,
0x48240248049240241040040201208009240241008040001209000249200041000000200040008200208048008040201208008208049209209049008049001049009001000209208240241040240201040040001209000049040008041008201000001248209049208041201040040009041209240041008241008008208009040248000209001240048000248001000201208,
0x241040241001241249241009040040000048200041248240241240240000200048041000040000209000049208041240249000008201001009048009200200241208000248008049249008049040000240209040249209000248041008208049201248001200000209208001048041041249041208249200041041040001008040049200048208208009209200208208009040008,
0x40209001000008201200000000049040009201240040248001249200048001200041248240008241041200008240000201200040048001240008008248048049249000040008240041048241248240041201248049000208240048008040008200241040000001201241001049041240249208201040001008208209041200049208000009008001040008048248008209040008,
0x41248241008208248201048009241241049249000209241040041000240201000041048000241248041041248209009041208041049041240249048240248208000009200209048008048001240000000048048209001248240248040008009240249040048208209200201009041040041200208248009040001240048008040249208049241209201001248008248209000249,
0x200009040008040201201008009249248041040040049008040041000048040000001040000049200241241048009009241001008001048240241049048209040008049009200041008248201200000241000248048000249008000000009048049041009201209008009001041001241009049001248048008040009009048041200000001008008249209240201241201200241,
0x1249200009048248001249009249249041241000241241241009000240200000008209041009048041049000049240200008240001001249208000240009249208001208200209209000049048249008048240008008041248240009008000208049040001008049008000241041000041008200249000041208200040040001209001000208201201001040241048009048041,
0x200240201241009001240041000249001009200200000049240008008048001209000249201208009041049048048249009008009200001208209040000201248201000040008049248048249008240201201008048209001000041001009008201008040048201008008241009249001041000201240240008200040041240040241241040209009240240240009008200249249,
0x1201249049240000248048240200048208201001241000048208009249208009248000249200241048248009200008000241049009240200041000049048001008049008208001248248200249008208040201200248048049041241000208049000041208209008000248209241048041001008041049249201008240041240041000040209201009048001208209241000,
0x208041201049240000240040000241040041041009208001049200040200049000249040249248001208208209048208000001048048248249000008248249241049200209209240208208048000001008200048008249008008009009040209241000009208240249041240208200000208209008001049001249001049001208001000040201249241000241240008249040,
0x201209240209201249001008049201208000241200249201240000208200009241041241241001240240249040040041249208009200009008048048240209200009040000008001248248009240048040209000209200040200040041009000040241041200008001009041249000201208000208041208048000001040208040249009001040201209209008009048008001240,
0x241008040209001008200000040008041009048000201009201040000209200001001000241049041000208048200001041208000201000001240048040049048241000249000000049208240248208001008008209201008201000000248049201008040001200009208000248240000001000001208209040041048008208001200241041048000000008000200049200041000,
0x200049201249008249200209001049041008048041001240041041000240201009049049201240041001041200248048209008200001049009001049200040001241041041201049248048009200048041201248009000009209008008049040000201009041000248200001049248200001041200248009008200048008048048000200001049000008248248040209208201200,
0x201001001049008248041009000048249049200000048209201000208249001200041249201208209201249200040041000200248040000248041009208001001049008241001049200008200200009208240048208208000208240048009040000048041209201200209040008201041040008201000240049200040040009048200009008248009209249248240009000001200,
0x40200201249040209201041000249241009241000040008240048040001249008049049000000041201000040248208208008009249009200248041240249248208009201008208008048008248249008240008208201249000248009209041200200041248001240240001040000001000200009009201001240240000201001009209041208209249201240249249200048049,
0x41240241049041209200209040048208009248240201240001201248009249208009208201200040040008248200049241008049249008209040009040008048248001000208001241048000240201208241240200208001040041040201000040000000200200200048001008040200208000009209048041001249048240040048208041001201249040000248009000241041,
0x41208240048241240201049048200200000041240249041241000248040201248041248040241208200008000040041041209041041040209249048008041249000049200208001248048040240041248241048209009209000008041240009049041001041009000041040240041241241200209000209009008201000048040041049048201009208041000209201208040048,
0x41241201240200241040200048008049000001241208040241249248240048200041209200048249000041208200000000200241049001240249049208208249040049049200000000000041200240041009200201201240208049001240000208049001008009249008201248001200249249000248008000241000008001041241248040240200048040040041208001209048,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x48241008049009241001008240000001241000000041040209208240249248008001200249200000041240041041248200008249008208040040240008248041008008008001200000000008240040209200209208009040209049049009049200040040001048041040000001201249041001000248040040241040241049009240049248000248240000001200009041248,
0x1040240209009000201049009241049040001000249208241001040040200209000000240241241040200048008041049001248008041248200049240201249008040041009241201040240200240201049048209200000200201008049000008040008208000041000201040000200000000209201208040008209008040008240200040208008209201008048200201248209,
0x200001041049009248001049001248041008041200241041200008040200200009048040001041008201241200240041040008001041049049240008048041249209040041000209208248240248000240049048001208048001041009249009209008041248209009040200201001040248049201200009048008201040041041248240009041208200241008049000008001008,
0x40200240248048048241208008200249048040000040000240048040200048049000241201009241041209040248209201201240201000200240001240209000040009241200000008240240000249249040008209201000201248009000040208208000249008248040000000248041200041009001000048200249048009049009040041249201001201048001000000241209,
0x40040001240049209241000041001008040208241240200241209000200249248000041201009249201200240001208248208200008041201041009208240200048008049009048000208209008240040041040208208048041009009241040241208049201001248000001040248200048008209249009009241240048200049001049000241208209000208041009200040040,
0x200249000009048001001008000009249040009241200248040249000241249008049000241248048241249200208041201009049201001249001049008200248249009201000209248040208008201049009240200008049040048008009041201000048209000249008200009000241201000201008000040249009048000041048040008201009049208000248049209248001,
0x241001000048200209201009008240200040249201248209201208000001049208041040001001041041248048001208209000201048009040041008200208200001041209009048040008200000048040040000208000048201041008208048040048041009200000209241040248040008249209208208000240248000201049008049048000209040248248248041201000249,
0x1049241201041240241041000240008040249040201209240249248248249240000041041049000001008008201241248209201000001049041041000241201000001040000209201248240240000241008200001000009240200008240041249200008208200248000200000001200048241008200201049208009048041009049001041248200041009040200240200201001,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1040040041249008040241001040000041241000249241200009040241048200040048041041249240241040248000008000000040048200241049048241200208008201201240000000000200249008248008008208048049241041008041240001008049201200201040009000000000208201008041000240048008048009241240001241200049240008249200209240200,
0x240201201049001240200248001041000009208241240201041048008048001009041008201240040040008000200049241000241000009048049049040240201000041248000209249008008048041009040040200009049209200000008008208008000008209001009041008040040208000000200249009208249040041001000249008208208249049000200008201008040,
0x1208201008240048240040048248041048041201208248240000248249248201040241041049040241048048001001009200200040041200249041240040249009008049000000008040201200249248001008000009248049201009240009241248008208200040009040201001240240000201249001001249201008000001001008000209200248249040049009009048048,
0x41209240048009000240241008249008001200041041240241200008249201008000201041208008201040248249001049000049248009040241041248048200209009049208208041248041008048200209208208200000248209001048049009000040001200240040200240209201049008000240209041201201000049009048201048240000208008200241201009201249,
0x240041208241001240001048248200001000001200048000249040048000049049200201049200040048008049048248008041041008008200000000009248249041248009241200200009248249008049208001009009201209049040041200009001208201000240001040001241249000201240040009201240048000000209241040248001009249208001208008001008,
0x1040040048049041201208040041041041201200008208240041000248048249049040001049248041200040009040208000009241040008041041248240200008001001008001241240208048048041248008001209008249200000049008048201049209201240248200240209041248241001000249009008249040008009240040008241200041001240200048009041200,
0x1208201008240048200001040200041048041201208248240000248249248201040241041049040241008008001001009200200009040000049041240040249009008049000000008040201200009209040008000009009009001009240009241248049209200040009040201001240240000200041201001249201008000001001008000209200248249040049009009048048,
0x1048040048201241001008049248200048208040249041000049000248000209049041200048241240048008040041048208041001009249041048040240001208000209208001240008200240208000208200209208249249240001201041009001040248009200009040249209001241049208208049041209048048240001201048041201209240041048249240200200048,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x41200200248200001241249049249208008041200048200201248208240000248040241201049208001000208240041208208008241048048040041248001200200041000200209240008048048041008001008008208000241249040009009200001040001201240008000201000201209241001201200048040249000201040249200049009009041048048240201001201201,
0x209001008009241240049040001241008001001001041240000040000049201009208201041009001209008208249008008040009001008009040208208001209040208008001208040048040009209249240209000208241000009249040241000008241208001208200009000040008208200209208040040209000209049000208009048209008240048049208008001048,
0x41248040009040049000040048200200008041201041009040249208209001048048209000040041240048208200001041008040008008200208049208240000000049008200000009000049248240040000008000008248041248001001009208208009008001241208001040249241049000200249201000001248000249000001201041200001208048248049041201009209,
0x240240201049208249000040049208008049200001248248001009208049200241009200041200248041049048249048208208000001041248000049240241000200048008009241208248048248000240000040009200040049209040040000048040049009001200000200041041040040249001009201041001249008008001208041001241208049208248008208008248209,
0x241200040209248000201049048248000009240240209049241008040040000240009200241208041001041200241040040008240009001009208040040040249240009008201049248240040048208001201248000200049240049049201000200240049048208048201040208001241240200200001201048241001048048040240209009249008008048200049009209000240,
0x40249001201201008001048008200249008249201248201200001248201201241048208240201209201041048208041248208040040000208200049200241000248040001201049241048048048041249249000201208048008241040201008041241040209001208249241040249041241249208208049008240200008201040248008040009001241209008048008201001008,
0x200200009201201200009040009241008248240241209041048040001049240001008041248008000249008241201048000208241041001049049040001200001040248201240041248008008208241249040000001040000209009048008249248001049009008241241200208200201208209201200000240209048248000209001000249009049241200241200001049200,
0x201200040209248200001201008040049009200041009041041200248240249241009240201248241040040240248208040208200008008240041048040041248049049200209048040008249240048040048200201209241249241048049000249000049240009240208000048040040208049001040249040248048040040000200049040040200049248248048241008001249,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x201048000048241200241009040241241001240240249000041249208201000000048248041041200200000000048209000000201009000001000041040201249009008201201240040208048208201049248040001209209200008009041048049240048240208240000001248000041009049208008248009041000008008008240240001209201009009040201040000009041,
0x1000240248009009240201001048200008241240040249000008048241248209049200241248008041009040208201208200201008008041200041208001248048001209008208008240200240240201201208200208249249200009009001248000048248201009009241249200000201208201201248009209008048040049200200040208001241201048049249009048008,
0x240009040248208248040209001001200048048041248001241208040200048240041001240249040000041040049048241200041049000009040041248240248248000000001049249008241248041249200248009001009201041000208040049241008241201049001040208000201208041201248209009048001000201049000009040040201048049040040241000240041,
0x48040048209001201208041009249001200040241201041209008049000049048248201200049041240000040008241008209209048040200001200208201040049200200000049008209040041248049200009208040009240009001009041008048201000240249040209049200049249200249248049000008048048040040249041249201048049200009000001048240,
0x201240200248049208240009000249041001001241049009001209040009249201009049040241200240009248040200000008248201000201240001200200249201041041200000040008041048208001008048209008209041008009048000200049009008008208201040208000001009000008248040040200001000249041040241008209200248000248201048001049201,
0x49200200209240000049008209000040200241041249041241000040000200008040040048001200249240001048201200200048048009201001008009248008040000001049241240240240208000240248000209041201000000049000049040009200000248049040208000200201008200001248040249200000049009040240009249000049248248000049208201249,
0x40200241049200009201041048009000040248201200000040048040208000209000001040040240041249000200241000008049209041208249040208000200008001001009241201240249048240200048000209001240009200041048008041041049201200048209241241248201200008200240208008001209040200041249040048241200009049240001008200041200,
0x241009201001249200040009009200200041009240048040200000000248201248001008201248249200049040008249008208000040000249249049208009000201000040201049200000008200000001249200209200248208048048008041048048008000009209209241049248241200249209000208001200000000201040240249041001209241249240240209209008249,
0x48200200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x240200041208008208241241001248049008040040201241200208208201249000000008040241208201041048249209040208201001040241000040048208201248041209009048000200000248000001040248200209200001048000001048200041048201008048049041049001041049249208209200001041008048048001000200001048208200201008040041008249008,
0x41248040248000049040001008241041009049001001041200049008240001248048240000249240201009008201049241008201008009008240009208008000008048241009241201240040000240200048048000009241000209000248049240201041209201241048000001049041040249008201000040209001008209048000200000000200241240248000240008241240,
0x40000041208248008001001001240249000000041200201040000208249048008000208241200240200041208200241241200209201001049048001248200201048041208200209240208208008048201008240000000001049049048009009040201049001008041048200201001200248249009201248049008208000241009048201008241001041009208040001001208201,
0x40040241249201001001041041240249040208241001248240209200040248008008201041049048040009248008041048008048248040049200040200209201049041041209241240008008208201049009008200200000048241001000009008000009041008200009241009008200201049009200048040008241008208000001248009009209240001000041249208048000,
0x41200000041241240001249001001049049200200241040200048208240048200001209201240040241248248249209249008000048009041049009200248049248001000208208048040240240041009200048009201001048049041241000209000008241008249049241200208240008049008009009040201249008249048209048049000208249000200049049009208200,
0x200008241040241208241241001208049001008001248241000040248041200200041240041001201200000000009008200008209241009000008001000248048241040001209048001040209240240040000240209008041000240001048001001249001200000208201040009248040009000008248041001208209008008000001208049240008048001208041009008008240,
0x41209040200008240040009041009200048009040048041040200208208249001041248041041248241208008209201048008201000040200040048000208000241049240009048009000201000009209040208000000248240240040208008041041040040200241009041008209001241208009248248048208241040041049009048000209201009048048040209008249049,
0x41048240241240008201201000201249008001000241048241201248249001248040008200201049200008200000209009000009249041240040049200248200048000041009048040200041200048041009200200009249209208049009040000241008200009249041241248000001008241001249001040241009008240049201009009208201240000200201249009201240,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1048201208200201041000009049241049009000201048041009040048248049049200241009048040248040200208049200240001008240049008040009249201048009208208041240200000208241248240208000201008049000001041049249048201009249008200249040241201241009009248048008240008040041048049009209209048048240240248208209048,
0x48241240049040040041041209049000041040209049040209208201049241041249041009041001009240009200200000241000000200048001000248201009008048201240009000009248009049201008209000208041200049248008041008001200000040201241201240040009249208048241049208240000201049009240008009008240041240209009009048049,
0x201208001249200249001241001000200041008000241009241240208049048200009249000048200240009048209040248208040008009009248009240049048040048200008001209208000048009209200240200208049240041008241009009040001200200201008201248001041041008208208001041009041040041048201241049049209209200048200249001040041,
0x41040041201200208000200048200000041008240249008241201040249001209000009040241248041249248200001209008200048009001200001048201049040041249208208009008208008009048209000000200249249208049048009008009041248200040001041048048001000200201008040008240241040041049001200049209008049201200049048001209008,
0x241208041249040040201000040201000009009240048001041208040049049241041249241049009200008048248208248208040001000201048009048041048049009200200000001040240248240040049040000201201008048049208040249241000049001249049041200209000040049001208241040240208008209008249009040048200241209040009248000249209,
0x41248040248241000240208009208008048249201240000001009040241201049049001200000000200049008241200009000209209048001241048000201249201040248200000001240200248000000049048209008241048201048248048048040041201209000000200048209240040249001208208001200000000209040248040040009000048049200208000208049200,
0x241001041240249040240209048241008041209000000001240240248209000008041209200249241041249000041249208008248209009249041040240208200041041000208001208240049208240040208240009000200249248001001049241240049001001008200001200040240208249200249200008041041040001000000201000040008001248048001000201000048,
0x41241000041248048200001008041008048009040008049001049040008048001001001000249200041248000208248008008249249008209048001040001249209009009008001241040249000201208241200000000241200249008041001241209049048208009201240201248200008208201041048008241048048200049000008008208008048009048048009000240041,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x41201040048041048200001049049241001008001041048040000208249201049008001040000200001208240241200248208048200048000241049200249048001048049001240041040048240201049201008208201201041049049009009048241001241008249000201040249240049200000200249040240241048000049000249000000201201049200209240208041208,
0x9241240009001240048049041008040008201248201001048000201000209049040041208040000208048201048000201008009001248241001240241049040000001201049209200040200249248248248208200200201040048241048200241041201000200000001240201201040241201209049040248040040241008248000048048200001249248040041000000249,
0x40240200000040000241040040040249009041240048041201209208008048048001241041009041201000040201241041008001001000048000008008000049241040209201049240008209040208000241000000001240209201041001048009001041209009001041240249208241208249200040008040208208000040009241248040009009049248240049008008249248,
0x240048240000001248000201049208249008001041049000041041248048048041049040240201241241048000248001201001240248009001200049240241201001049009008208000200200040009048209008009008200040200001041001201241000241009000249040049008040208049208008241008201001048240040040048008048201249048048209040001208041,
0x40208041240009240001249001048041001200040201209001240040001249041041201200249208040208000041041041008000000040048240008048000201001040209208001208040201200249249209200200000200000249001240001241049008000208049200000000001200208249200248040049009201048000048001200048248200240208040001049001201248,
0x201001201049209248201248000248208041200240040241201040040201248241048041241009049041200208048208249209041000048001241048208209000241049201001240009200040040240201249048008001000008209008248008248209008208000041241241049248200200008000201048041240009048200008248200041208209000000048200041201240048,
0x201001241201209009240200009209008001048041200240001248040208048209009040200008208000049240009248209208241001009048048009200001201000048048208001240008240000201209209200200008040000201008208001040241049209000249200201040001200048008209208208041000041008040001200001009241000249041008200000008008000,
0x208040209209241001008001248049041200200209249001208208041001041049000241041201040240008008040201001249241008009008009240048049000008201209241200208041040240201040240000001040040009048208041009240040040201049048201209208201001208009240009041240041000248049001209040040008008241240008241000000209,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1208000041209041200008041009049000249201208248040040000040048009001208040201208001249200208249201200200048049049040048208001201241040041000209208248008008240201000248000000200008001049009000240240049248008001001041049248000200208208009008040008009008248008241009040041208000041200209240008001008,
0x41008240009200048201041048200200001240241000240000208248240048241000200000240049001241040208240248200241248000241241000008048241001009200209041209008201208008040001048001209008241001040249009240048001049000201200200209040040201049200248049049241049000000000049248008240001041049040041209200200040,
0x41248241000208240041001009208009048241001241049001209008208048009000248041000200040041000209208000000249200048208201049240000201008041208208008048248200208200041248000200208209049248040209048040240040201200249200041000048240201008000009208040241041040240008200041008000001049240248049241001249241,
0x40000041000201040248001041200049000041049009000001200201249248040201201240041241009208241201201200000200008001049009000009209008049201008208040208200200048201249008200208040241240001240041248241048240008240209241209008240201208009009200001048040000248048001240041249001209248040009041201248241,
0x41200001041001048200048048040248041249041008000041201040008009049009049000240008241208008008208041209048009048041201040040208241208041000201201001248041248000000249240009001241201248000249008249248048048208201201001000041200209200209201048041041249001249041001248041008000241001008201000001240249,
0x41248001001001009040000049201208048241201041048241049000049200240009009201049209201201008200001001208248240041240240049208008049200049049208208009200200008240201248040001200201000041009200000040041049248009049049040001000200008049000000248049008201040209040248249009000009041009200241048208049000,
0x201040200201008208000008009249001048208201040048000241048000201001009040040208000201248008240048001201201049048041041049040049248041009201008201249008241000040241201240201000241209000009041049201200041201000048240041008200200200249008041041041241000048008001240008040040001040249048240248000048241,
0x40208201240249200000049001200200008041240241240040240040248201049040200040241200040201000041249249200048240008209241048200240048248009201009241201240049048009048000240000000008241201001201048008249008008200200209240049040201008249001048041000049208008249040240048041048209241240008001209000249200,
0x200209201208041049201248008009249040049001249240200040200201000200001240040009049241201200209209001200000040049048241049008248001201048048209248040200201040200200000248200201048241241048040048201209000241201201040200249048001008049200048241048208201048248008200208000000201000009000201041001208041,
0x240201241001009009000008009249241048009240000201000000040048241009008048000201048240049040001000200208041008008241041049000041049249048201209048001040049008009208000008000000209000240001048048241208008208000009009041201040200008008201040241049048041000040040240001001041001048041208009048208040040,
0x40240200048040049000009000241200048001001049248201048248001048048040048001001000241240208001001040009249008048209208008200209040009009240009008048040200008201248041048048201249240200009040000041049041009000249049001049249000248040201009240040041001049041008049240040248209241008240248001200009200,
0x201240001000201048040209048240209049209201208241001200248040248201001048001009240001209200248049240008200048041000249048008248048041049048001009200208209048240001249248241000049049201000049048049041041001008240208040048208001200048200040209008008241009009041248241041041208000240208049049201208040,
0x240201001009208001240001040049208000209240209009241008040049201248040041241240200200201000009249201009040209009049009009248208241201008008009241240200209240201049009248201209201049040040001049249041048048200240249000000249241049200200048208008008001040000048009009048200001240001040040001200240008,
0x1201209248249001240000041248008200201000048200001248208208000040001001040041200201248001248249201000240049201049009040240040201040041001201049008008008208001240040208208241040001040201000208008000200208241200001200041041008048009240249008040040008241008208241009000208040048200049241208040209,
0x1041201001048248040208041049249009209040008049201009000041049249049208240209049040000248008200249009008240001201009041000048201201000001201240040208249200041009248048201201208008201009048048041040048201209041009200249209001241000201248049048248208048001001201049008200201040249240009240009248240,
0x241209240000209040241040040000040001008240201241000001000000001208040009040249040001241240041040001008001001041241208009000240201208041040000249240000048240041049000200048200200009208001200048248048041201008240248001248248201208040009009009049001249041009041049241008041009240240000008048008008249,
0x41200240209240248001008000040240000201041240248040009249048048000000249249241049200249001240201200040041201201000240000001041008200008208009200041200249009248200001008240000209008048000241249008249209241209200041208000200049209241200040049048040201001008208049209000041000008040200200000049,
0x201049200248200000001201008200049048209241200240200040248009001041040049201248200240000008048208240208200048008008208049000041248208041208200040040008209200048001040040248201201048209008049048048249041009200241048201209209201048201001241209049048049041008001000241041209200009249248201241008201049,
0x1249000009201008041008048001049000200000201001200049040200041049040008240048000200009200208008001200240009001000009008240201249200048241000000041040201208208001049208208001009249041048248049040040001041201200001201049249041041200209248200008200249040001000200048048201008041009008208000201041240,
0x1240200241240000000208001208200000008000240040000040200008001200049249241040200041009200240048040208001000009000008049240000049048001040000049240008248248249040208000249200008009048048040000048048048248009008240040240201201041009000201048008040209041048040201000008009009200008240040000000200000,
0x1009200009248008200209000008049008040241048048040009048000248048048209001209201040040000208049041008249241000041248048240049048249009049209001209208008200048249249248041001240008000049241048009248041201201049209040008241200048040009201241048208208041040008001208001241200241041208009240000001049,
0x200249240249248000000049049041000001201240241208200001248041001008000201241208040241240000008201208200200040049200240009240048201041041040000000040200200008201208001200200000240000048009049001248009041240201040009200248040240200041201000209000240240048201001208209001240208241201000201049201049008,
0x200209201041241201009040249001000240209049001008000209048041048008201041000240248008049240209008001008041248201048008208000249008049008001209008240208240040241040200200000249200040208041249241008249009040000040248208041008001200209240001000009048241000200200048041001240240240209248009248208,
0x201201241040001049200241048209208000041000249209200208208040001241048241240201200200209200048048009000241009049008240008208040048248048049000209248248241008048201009240201201001248201049009040200009040201201001048241201041200049241000240249001248040040241048008249009048001241240048001240201041209,
0x201240001009041240041001009001041040209201048200240248240208249000049009041040240000241248200040000200049200041000249008008249001209041209001209201048049048048009009200249000248248001001049049000240000249009248248241040009001240248200041241008249200001248040200248041208008240240208241240001240208,
0x201201241048008009200241048209208000041000249209200208208040001241048241240201200200209200048048009000241009049008240008208040048248048049000209248248241008048201009248001209000049041049009040200009040201201001048241201041200049241000240249001248040008048049000008001248001241240048001240201041209,
0x200241201049241008201009040240000049041041048009240008240240001248040048041048009041049040240241000008209240048200000049200040000041009200208241240008048040009240049040240008200008048008209041041049001249208209000201248009201249009200209209048041041049009041208200041049200240249008248208000200249,
0x240248040241041249041201008241241041209000008248001009000201201248041040241208001000208000009041041000248248000048000008248200249048000040200209200200200200000241041008008201041048241041240041249009048248000008049201009209040041200209008000041248009008009001200240009249201048001248001008200248209,
0x240240200009209241200008049041049009201241001249200008000240049001000041000048201040040240001000200208000009040049240009040209001248000040208248000000240240009048049208048000240048248000241048041001040248001248049200249040040201009208009048001008208001240009041240008001000248008008041201009008048,
0x41208001049240241241201009208208048000041049049000001248041000009041048240201201241041200201208040008208240041208208001040241001248049201008248041040001200208240049000249201040009249048009049209008048009008040040001209208000209201008240249041200000009209040249208001041201201208248249200201001008,
0x200201000049200048200000008208208008001000241001201008248241201049041200200000040040001200000001008208209249049201049040040249049201041000201240009208248208000240208248008000049040248040249009241248000008209209201201049001241240000001009201001000000040208040048201008049009048009208008208201049049,
0x40041000009041241240001009248241048040201009249001048000200049008040008200000001240009200249001040208240000000040241049240249049009001208200000041040248048048041009200208009209049240048241041201209008249209201209000000001201048001000208001041000040048241009249000041200001241048208201201209200041,
0x40241000000201009241001000040208041041240249048200049208209200240001000000000008200208000008008200200048208040241008040040049001009040209208208001048041240240200240200209000240009049008048048041008000249201048000041001208200200208201048049000049208000049009040048049041001201008048240201208248208,
0x248240040000208201201009241208001001041248000001248040241049200041041041208049000009048040041001008048241048040241008048208200008040249000249249208049248041008209248241000040049000040249009248249000008200049240041200208200000048008048248049248049049040009249048049040209000200240249248008208201,
0x201208041200249001241248000200008040008000008208041248208248248240040048041049040041209208048241008200208240048209249041200249249208049008200209200008240048249009041000209001049248049048240040249201009200209000041200201001201249008008200249048041040048208049008009049008200009049208240048001248049,
0x200000200000241001041049000249000041200201009200241009000241049008048248240048040200248208009008241008049241009048049008248200249200000001209008049200240008208001201008049009041048241041048040241000048001200241049240201248240001048201209040049240240001000000000049008201200041240200200201201201000,
0x200249040248048041200041001241000040040201049200201209248041049248001040000249240041048000040248000200201000001048049048240008049240000001200209249008240208041009040008209000049009209009001009048209009041209009008041040000200001049008201048000200041008201041249049049240208240009048049248000209240,
0x41001040048208241000209000008208048008201240049000048048040049001008240000249201240040208009248008200040041008200001040000248001240001248008001201240248048040209200208009201248241040009000009200209040040209208000200209200241009200008200201001001240000041009240200001209209200249000209209209009200,
0x1048240041001249001240008208008000241040201248201201040041000000008041040241240200240008040041240008000008041040001008200208049000009240009241240208208248001201008248200001249001041009249008008209009049209200248200201249200249208201001040048241049040040041241009001248208040249208201201009041009,
0x8240241048249240201040208008040200201049200001008200001049209001200240048041040248008249001001208001009008001041000240201248209049241209048009200048200240040049040008208249201040048040040049000009008000009001240008049241241249209000208000208200008241009241248048040200000040248200200201248200,
0x40200001008049200000048001248200040248201041041000040248001201248048240041041209041041000201049200008040008049249241040248208201049008240200209240008009200208241008208208201000040209048009008009248049009200249241041040248200208249008240248001200000008240001001008049208209041200248209241009208249,
0x201249000009209008201200041009041040208001248201200049040248201040041040201208201000249240001240201208249241008008001000240049200201049008209241209008208240249009008240009208008248041049241049209249049248009200201240009248201200049209201201040008209008200000001209000200208000008048049049008008208,
0x49241249248000241041001209008001040200201048001241000241201249000040200209249240200000240041241000009201009001008001200008248249000041009241241040240240001200048208001009209041041000049048201000001000009209049041248249241249008000001208001248049048249049000240041240008249049000240240200208041,
0x40201001008008208041040049209000048008240000241201200040040048048048009241009040201201008041040248008001009009009049041248049249208008240209241249000048008201049041008208208041040209000048041249041041009208201200201049000200208000009008041049240208048009040248049009208008009049248240001200040040,
0x200048200241041040041208048000249048208241208049201041040200048040009040241009000000000048040040240200240041008201208008040008248040041249208001249008009008001041248200009200209201048001201049001240049009209249009241200209040240008201048008049009000000241049008041049248201201000208249048200209208,
0x200048241040209008200048000049208000041041240240000041248009048041041208001208208201001008241248048000209248008049040000008200048248000249008001249200049208048040208240000200041241248049041008009000009008209201208200201249201241008001041008041048000048008000001048008000009249041240001001200208248,
0x200248041240241040201001008009000008249001001040200000200200048201049040201009240041241208201241241000248200001249041048208048249240008200008041240248008000241040208048049000208209249008048001249041040240009241240041041048200201240000209240000240200009049001201048000200208009200240001048000200201,
0x1040201008208001201240048208241001041241009048001040000200001200001041241248001201208000209009041008240048049201008041200240248240001000209008049248201248008209009248041009040001208048248001040241049201209008200201001040000000209008040000009040241001041000000209001200009001001208009048000009041,
0x200000201248009209040000001009249008200241208001241208200209200049040208001049200001049000000049000200041040048248201049200209201048049008200209200000040200240201041008200200000200009048209000009201009008200001000040049009001049008009201209000008201040249049200209000209000249049008240200001249000,
0x1201040041041009000041000248049001049041248001041001208009001249009208001009248040048208008200048000001000008001041040008040249041040208008208001240248000000241249240001201249048240040249048208200001200009209048241209041001241040001200009000008208000248001209200008008208208001040000209001240248,
0x241200000249000000001000209200001241240249048200041208209200240040240200000000200200000048048241208240000049049009008208048201049041000201049240200040048201209248208208008248041241001009049249000041240209200000040041040201008049000001240009240248000208041049040000048001040209200241240001241008,
0x40008041241249248240040048200008048049200241048001201000000201048048048201009248000208008201001201208048208048001001009208241000240008200008248048000000240008048209200041000000249048048240008241000000249000009048041241001001248001000009008001049209009248049001201049208009208208240241201209200041,
0x1209001000041009201009040040049009000040241208241240248008000009048041040201208040241008001241040008209208001209041048040241249241001209001049208240249200009208241200200000040248241041200008200240048209008048248240201249201249008009249009049048008040249040241248049248001001248008049208209049008,
0x241009201208001201001040048000249000201201041049040249040040049001008248201200009241200048201240240208040040048048200008240240201049040208008041248200048248001000241248241008248041009008001008041208048048201201000000201000201001240001208208040248000041201041241201000240201009209040009000208248040,
0x209201249200248240040009208000041248041001200041240000241248249009009240040201200000000208200200000001041041001040009040001001200001209008208008240000248000240208000000209200040049009000008000040048240009000249001049001241041200000008200040241049040248008048249000049008001201048001208009249009,
0x241009240048208200240001041040249009241201209208001201000241049048049008001209201000008040049201001208001000000248009001200008049041048240201000000000249048201000049048240209249241048001208000201048049040200049048240049001201240240208049040048040200001208008208009008208209209000000049001208240009,
0x201009000248208209041008049240208001009040001209041249008200048049001201040208041041001000000008200000009209048248249000240040249200049200201000008040209048208208048000241200041201240048200048241040048209201208208201041241001249048000240241008048048009001041201041048001209200008200240000008009040,
0x200000041000041208240008009008008041009041049040200000200041201209000009240241200001049000041201048208049240049241201049040201048208009240000000008040049008240040001008008000009001049041249041249000040009201240048041040201040249249000248040049201200008209041241208000209200000008000009200209041249,
0x241048200248000000200200001009049009009001041000040049000208001249040041241041209000208048248000209208000048049041049041040240200049040001201240008248009208249008241208201008208040041041040040200009009008209209209000008000200201048000241041048041041008048008240048048241200008200008201208001000009,
0x241009241240209008241241001040241009009001001001041240248049248041048200041248048041040248200208208000041041041001040001040001001041009200208208008248249208000240208200009000248049200009208000200248048209209241200241009041001241249000048208009040209000040001000249041200201248208008009208000049209,
0x41049241241048248001209001040008049041000240049240008240248001209048041200240041200000240240208201008001000008249241009008001048241008240209208001248201040201240241048240009041008248049208009000248000041208200041200041048001208001200249240001041040049249041201041041041200009241200209249209208208,
0x241008201041041200001248009000000000240000008201201208248200049049000201040000241001009208200241049200049241048048249041208201200249041249200209249200208248041009040248208001008000048000209000048249049001000208240041249000001200000009009248048200040008008001201048048241200049208048200009001001200,
0x200241201049241008201009040240000049041041048009240008240240001248040048041048009041049040240241000008209248040200000049200040000041009200208241240008048040009240049040240008200008049008209041041049001249208209000201248009201249009200209209048041041049009041208200041049200240249008248208000200249,
0x240249200041200200000049008041208048240201001000240241000208000049009200000241009000000048008200001000208209000000201000200048001249009009001240001248200008240200241008208208240248049048240041001249009008209001041000248040001201241208009049049048001040208008049209040240009208000000048049009008200,
0x1008001001248200241201040249041048201201000041040008248009048248040040201048240201200200209208000001041201048008048000240048041240008008008008001040000248008040200040200001240008209049001049001201008049208048208201009001200040041208001249009208241048001041001040009009008240049040048040200048041,
0x240249041248200008041200049049209041009241241208000009008049001008000240040001241201241040201041049008001048009201049009200001000040008201200009200208240040008040048208209001241009249001040000000208000249209008241200001241200248049201008240001009048048040041008249009249008041008000000201200000009,
0x41009241008009201001040048201200008201000048200240040240000200009048008240249009201208008049241000001008008001209248009008249009008008049001049240000240000041249200048001008240009200048209000041048009208200040249241248201241049249000001201040049001008001040241201041049209249049240040008200041000,
0x1009241209000000201001009048248001009040200248241001000200240048049040200041040200001048208049001209041248049000209000048209240249000040200041001048208048240201048240009208001209200049200040000241009241001040208041208208041241049208249000001200248040000009000009008008208209040208248049009009208,
0x241248241208240001001041000201008008009000201001240209040209201001040248201009209000001000048208008009000000040000200048040048001041001000209048008048041000240040000208000001208008241000041049041041001249209201048201240000200209208200240049040001008000200009048249009249000209249240208248000240000,
0x41000049000040000209049008201041040041040209001041048241248000009048041209041040048048248201048208048241009209049049040048049009040208000200001048241208241048009048208209209249001048208001241248001249009209201200009009240249208209040009000009009040208048048200041209008048001200209208201201009,
0x1241040209240200041241048040200049240201240049200201000049248208048009001248248000000200249209048001040048001001040048208000248208048049000000001048009248000000049200201200208009241048248009201040049040008000249240008249200240208008040040041048249000000048000009041248001201041208048240001040041,
0x200209201208041049201248008009249040049001249240200040200201000200001240040009049241201200209209001200000000049209200049008248001201048048209248040200241000200201041248200201048241241048040048201209000241201201040200249048001008049200048241048208201048248008200208000000201000009000201041001208041,
0x201240200200249001209048200200041200001240049041040000041240241001049201049241241208208248241041208009241041009240040008001200200001040009241208240049000009048008248200009048241248001041041001041049209001241241041240001040048241009049240000008040008048048008209000041001001201248049001000001041,
0x240048001240249240201008009240049008209040209241040040208200249001049208001200001000201208200041201208201208049249009008208040249001001208209209208248000240248001009000040201248000248001049040249041040009208040008000000240000009200000200041008200040009001001201009008201208049008008041009000248209,
0x201040000000049041000200041000000048248240201200240000200209048049041241201049000240048200048249240200040001001208009000200048000008000041009209241248048040200040049040048008249041200041209040240009049000209208200001241041000248208200009249049049249041240008048240049200000209000008049208200200001,
0x48200009249240000200041200208008049040209049201009200041249008000048241041001040200248001000040208200200048001049008248209000209001008201240041040041240208240208240008000240209241040008009200209048248200248248000208200000001041208248208001041048040240049200008040201201041048000200241009040209,
0x241249040200249048241009008001208009049041009041000049248000200041008048240201200241000040200200008208049201048208201048248049200009000249000209240008241208041008041200249000200201008049248009000200048041208248209041000040241049000000201009048009240008009001009200000201009048249248001209209008049,
0x240040200041201040041008009241041048049240241001001001208000249240049040040201241240048008048241040200200008001248001009000009048248041048001049208248001008000000241040001001041041048000200048200001049248000008208201009208241008049009049048008240200000209008240201000040008000001200200200008249008,
0x40001041049008249000049009009000001248240040208000209008248000008008009001240241241008048249248040009041049048249049009240241049000001040008049201240040040001008208048041008249001248008041001041248041040200209040200209208241008000201000009040249248049041009248209008040200240201040040200009200201,
0x201041040041200241200209048241049040209000241200201049248201248200048208240209009041001240041248009000009209001009208041008208048009041049201049248248049200208001201000009208000001249008008040040008048040008201241040209248040201041208248008041248049048000041248000041008008200249008008000008009208,
0x1000241008249200048049001249040240041248200040241240041000248040008241200041240208240000249048008200049000249008041240008000200049009009209201248040240248000048248249209008240009008009008249008009048000001240000241248001201249200001248040249209049048009249001009049009040048040048041001048200,
0x1240040200248201201040049048000049041040000241000049000000049040009200200209201201008008249240048208208201009249049040040009248008009248008001249208041248208000208200208009009008040041208048000249049008200201209040209000040208241000249240040009048048240049200009041209200209208008001248200200201,
0x201208040041048241041249008049008009009000009241241208248048001248049200241201240240209240249240208201001240008201049049248041048049008049200209209208049200009248008248201009201001000000209008041208048240209049009241049001241249041008248209000208200008200000201208008241200048008040208208009049249,
0x201009240209009008001201049209200000008000008208201208000048048041048000000008208201201048000240201000040008040201248008248041249208009241000209248048001248201249041008201208249200000009041001209209048209209008008001001041040041000000041041048048001000040009041040009009009249041008001040209248201,
0x240000041201209049240001009240200048240041040240201248040001201208040048201048249040248040240200040201200200040001208000240208200040048048209048049000200240201208048040000200208200009000208001041048041001000209009240208001001040249200009240001009208008000008001209048041001240041008200000201009041,
0x41049001040248040200001048209208040208201008241241241040041048001001040040249041200041240008241008008008209000040041001008241000241041041001240008040049048240201248040040001048049208001008008040041000041200049240000249209240240200201008001041048049001000009041009001000009001048208249048201008048,
0x240241240041200209001009000208008000009240008040041041208208049209001000041248049040240240241041240209201000001048249001248048200249008201200209208048041008009048001008000200208240201048008048041041008249001201240000048040001208200001041249041001001040009048248209049049000208000208240200209008001,
0x201041241201248241040001008209049049041241200208241009000241201209000049200000049041209200201000248000240000000009008041048201249040049008009048049008200240041049001000209000201201248049241008000001000249000001001241200040201008200001200200008001208048041009241041048009208201009048201200208209041,
0x240009241040008201001240041040041009241000209249041200248240248241000009000048200000001248200240241209248200001048248041048000001241041208200209240200009040041008001208008209048240200040001049001048048240008041248000000249040241049000048240001040040000040001008049001249208200249008200041201000209,
0x200208201049209208241240048200049048049241248009041000000248201048008048001208240240201008048240001000041009048001248041048040248248041248008001200008249000009008241240009200209001009040000001000001000041008049240001241000041200049000040001041201241040209001008040040208000008209200000249001041000,
0x240049040248209008200248041248049041048240240240040001248000201200040208041240240041248000208201000200008249040200001008048241000048049049208208048240248040048201208240201200240209200048248040001000049209009000000000249209201240249201200049048248201000248049008000008241008240009000000208201000040,
0x240001201049248049240040001249041049000200049009240201000241249209000240001000000041049008048000201200041009040008000049200248201040049240008040048048049248240249041000041200049041009040000048249201008008200041041241008048201008041200241049008000009049001041208200049000200009208048001208201000200,
0x241241001240049201041240041040249040240001249241241000040001001008049040241209200241201200209009240200209240049248201009040200000000000040200248049200248040009241249208241000201209208008209048240248009240001041048201048008040009008201001000008249241041001041009040048041009208249240249209000241048,
0x200048041240048009041200040001200000249001208209240241040209248000048200241009241240200048008009248008241001000241009048240009049009040009200000008240000048240040001048201001249200209040049048200208048209209000001240001249041241000201209040041201201008248008241049008200001048040040200200001041008,
0x241009240041249040200248009048200000201000209240041208208041249040001200001049208201209240249200248000241001008240249048048208200240008201208208009000241208240200209008200209008248201008248048208041049000001249000200008248040208200209049248001040241000049000201201000001001049201240208040209009209,
0x200008041208001208001001040008008008201001041208040000000249048009040208200000049040208048049208009200241040049241008049000209000049008040200000008040048000240041040000208000240208200049040041241200040248009001241241249000040201208009208240000000048040001008048040048048200241209040009000209241001,
0x41201001040000001241041008209241040200001201009240249208001049249040240240041048200201208048208049208040048009008201040240040200208040040208040009208041008208209041200041208000248208041240001200248040040008001009241049240240201000209241241009049240009248041208209041248209048248048000240201000248,
0x200000041208241208201201049201249001208241200041200008000249000049040209001001040241040000000209249008209200000000008040208209201249009248000000009208040208000000000200200009249200040048208008200000049209201041000001240000000208000200000040048201249048248008249240008000009040249248040208000000249,
0x41241001008049200201241009209249049208201048009000008248041249240048248240049209240201040009009008000040009040008200041000240249248008009208040009008009040208208000248241009009240201048249008241240009209208000200000201009241241208001049241048248009041001041001200001000001209009048209040009200241,
0x240040001049040048200049049049249001249240209009201249040200000000000001240241240241249200000048009208240009041009201040200048001241001240008001249008208208048040240208000009208048040001248041208240008240001048001240209000000008041209001009000240249048000041249208009001001248249048209248009208240,
0x40048040241040248048001200049008200000008240208000241200000048200200000041240048008208200208008200048041008241048208249048241041000000000040008001200041248209000008209241248201000008048040048040048208248041240208000000201200200041209001209001008249009241240009001009009048000008201201249248,
0x200209040041201008040240000048000041009241200200000248000248201209009000201248248241041248241248049000048208001241200000248041048009008049208001241248041048201209040200008209001248040009048041209201040001209201008201049248201009008001040209041249201000001000001200001200200001248248009049009049000,
0x241000201001240209041248009041208048249041009001200248000240001200008240241049008200048240240009041208041048049000209048240209001201049248001240040000240000208241200248008009040040008008040041001049000008001040041040249208041000008000201000001041049040041049001048048001209000008248248000201001248,
0x200201200209041008041041041240008049208240209040201248000001201200049209040209009240000000049208009000201001008201208008000001200208040249208208041248049000201048209000040200040208009048208041009248048240201000000200201248240209208209240048000048041049041008249209000000200008040208040000008009200,
0x200048001040008200240209041000008001240241009041000049040049000240000001200000008000001000208248049000209201049249248040248009048040041048001049209008049200000000208200200009001041240049241008241241001000201040008000041209001241000209040248048009049048048041040209048040208201008040241241008009040,
0x241048241240009049200241041040241041201041240249040049000201200001009249200241001201049248248000200208240008040208040049008240200240041249001240009008248248009048048208201200000049208041249041201209041048209249208200208001201048208209009201041200048048008009049241041009001041048200249248208040009,
0x200040040241200240040009048209249008249001248208240041040049048200008200001001001201041048241249209208241041000008248049040009249240048040201049208240041008240041248000208000241240040000049041200009000241009000249240240209041248208000248048000208248008009048009040009200201000048248208049201248208,
0x241001001240240000040041048208041040209200000040041000000008049008040248200209248041241200240248201208049201049240248041008001000249048201208001249208241208201208048240208001240201009048001008201201049048201008049240201248200208049209248248001201201040201008240000000000000000041208040208201009249,
0x40200001001001040001200001009208008208040040248201248040008001249040249240241249240209200009008001008049209000001200041040249048241041241201240001240200048249008209040009208009241049049009049001201041240008241049241248001000040200201201201049200049008000000001209049009009001240240049200201008200,
0x40049000241008041240048001009008041209240201249201249000240048049009200040201208041240000000201008200009208040209209049040000048241041041208008041048249000248049201248000000241049000000008009241249049248001008001041248248201000049008040040041048049008209009001208040009008008240240049008201008209,
0x200048200048049209201008041040049041049041201241240049048240001041040201240001208200000248041209200008209249049249049008040201001248000208001040049200249008008008208048209200200040200001241049241049000200208048200200200200040208008008041240009041041000209040009009049000000209248008000201000009249,
0x201048040048241008041008008001241000001241048008001241008041248209041001200001040000009248049208049200208201040240209040248249049041000049009048041240048248041248049200209208041008201040049000008041049009201249209241201241240248000201208209040249248040201008000200001241009008201240008200209249049,
0x240000040041048048200000008201049008049040041240240040248000048200041000040249001201200208200249249208000001009249249040208001000040041249208001201048240248240041249240209009008248240009249049040248040009209240049041248000241201000000209208040209049008209049008241041048008208048048049208201000209,
0x241200201201000241200009009048241000208041001201201208248240048048048008000201048241000040200048208008201008049248248001040041048008048248200209249200049248201049040008208200041200041040040041208248040240200040209241248000000201041009049201009241009040208009008248041201009008208248008209001200048,
0x41000000041040049241048000201041048009200208241041208240001000041009200200041000041000008200041001008241041000001200009040008048200000248201249248240248008241001248200001200049209000041008048240049000049001248001041208008240200049201008008000001201048041049040009040000008241200008008209009201009,
0x1249240209248249201008009049041001040240201248201001000000248208009008041208001240241008241040209000009208049209000001240249200008001201000209208240001240240200001200209008200041249008048048040000049240001008240000201248201208041000049049009249201000200040249201009200008208008200208041000001040,
0x200241000009201049041248008000041049241040200249001249008008200000048008201040000041248000249008241200209241009009040041248249249201009201009248041048208008241000000240200201241201201008241008209049049209009009009240241009040248008008200241009200001048248040008201008049008249000200201209209241208,
0x241049201049241040200201048200000009001200041009000001000241201240040201201041049241240248049001008000001009040000201048040241201041048208008208041040209248048201200040009209208048001000249040040049001249209041048001049248201001041000241049041009041040240008040248048048008009000240048000001201240,
0x240240041008040201001008040241041000248040249008001001000008001209008240201248240000200208040241241000008240008248240049240249200040001248000009200248248040040249201048000209249248009049009008000049008049200040001241248001000248208209208200009001201048001001241001009041208249049048000200009208241,
0x200200201249201001241201040241241009249241249001201000200048200241008249001048241241000248201009049008001001008201248049040249200049041001001040049048200248241041008248200209041200200048001008008040000208201248041240209201201248008200000000008248009048208009209208041000201249041208001000001048240,
0x201208241001000040241008001208000009200041040200041208240049201200048048240208008040040208248240049208248208001209241049008008048008009040001049240000209208041249200248000209049200048048009041040240040040200001248201240200041201200001248201008249249040008041008241008041209040201048208048009049049,
0x40241240200208249241049048208241009009041201241001001248001001241001040201248249001241200009240240208249241040048208008208200249000001001008001200200041000000000241240249001249209001009040001248200008241200040249240048041000240200001041000000248008049201001209209049240001240249240009248200049009,
0x241240040009040209200240041041049008248241009049040009248208249200040201200048248040241240200048048208001041008008200008048009248248040049009241200208249040249008049208200209001040049001000049200208049009200200209240208249240040008000048241040001249040240048049009048248008009001200009208201000241,
0x40201240241048048200048009208049001040041000248000200240200249248040040200248241200209008001248201000000008001208209008208009249241048200008201209248248240040008049000209009249200040040008049048008008008209249209040209048001000008208009001008048009000201009209041009208209240041208241249001209000,
0x241201200200049008040209000200200008248241208049240240040041048241000048240040241201241000201048041008040041008049048000200008200249009249209241248048240240208241008048200008009009009041240040000208048240209041248000048040000209208009201200041248001040040041040049008209000040241048241248009200249,
0x1040001001008000201000000208000041201200001040040001240001048040041049241000201241008200248008201208201041049041201008008001200001000001209248049048008200001241201208001009048209049001009008000048040248008241241041009241241049041000009001009009008048208040009240040040208040208208200041009049240,
0x1249240041009241241249008240241009209001048240241209000249000048000049240040209000000248009041241200001049008248201049008048000041001240008001248240041208208001200048201008048000240048209001009201009049200048000001001208000209208201248249041248008048049000201249040040201240049248248208009049041,
0x1041041208001049200049009001008040240240248240241240208048200000049209240248000201041240200248208208240049000201209009048209000041008008208049240000049008000209201200040009240000200008040041240209001200200241249241049008240009041001048048041001209001008000000040001001200041201200208041000001000,
0x41200201201000209041041009000000041209000249248001201008241001208048009001001200040049000041241008000008249040240049009200249248041000041201001241240240200249041201048041008009208041000200048009001049041001049240200000041001048008001201201040000041049200009241208008201000208240040040049009200200,
0x41001000241000008001049041201241040049041008041241240240200248209048040000009000040209248001240209008048200001048048008040241001048049209000209201240048048009049040248001201200000248041248008040209008241008209240000041008241200200200200209048000049048208001241240000001009208008248241248001208200,
0x9201049009048001048041049008041201041048000041240000209001201048208041208000000200200049208208000009240041201009001040249048001040248008208000008000248249008209008208200001008208041001009048009048241008209000200209000241209249209009201000000041008249000001000000049000201009048241000008008201,
0x41009000241041040000049001240000008000041200048240208208040001000049000040008009201241248249049008008201000009049209000240000201240048040208001241048008200041249248248209008208208049049200008041241048240208049000200008248000201041201209000041040248008008040001208008049208000000240209049008249240,
0x240208240241201209241209001000200040200241240209200049200208200200001201201248041241049240041209201208009201040249000009040008001040041208001208009200041040208048240000241000248201040049041041001040009049008009009040001209040249249208040048000248048041240001000209008200009009248000209201008248249,
0x201048000048009008201248008048041000241000241248000009040200249200000201200000049001040248241040249208041040040249041009248208248040008001208001201240048000240041249240200209209248041048000048248241040001201041208201240000241201249001001048009249241008041000209008001208200001240000040009200209000,
0x208041001241048240248008009241040249040249249200241200240201240048008040048201201009000049200208000240048041049209008248241248048000041001208041048240048000049201248241201249040249040200040009001041241001208000201249041200248241001209001040048041001040041048001049209201001048008248208209241041,
0x41000240241049249041248009041041000049001209201240000040248001001008208000209200201001008200208240208248200040000201000208209000209041241209048049008001200208000000208008008000041248000201000009001000040209209240201000040201000041209249000001200009048248008241200048200208201009000008201001208041,
0x1240241249208249041241008209041000240040241000240240248049200008040240200000048241040208201041040201049041008000240049008209201248000248000241200208249048241209209000240209009009009040201049049240009000008000049041209201241241049200049200049240240049008048008200001248208049041208240008009041240,
0x200208001201240249001249048241008000209001009208040249200000001249048240240008209041000000040209000208249201041208000008048209000001040248001208001040240000001248049000048208249248201000208000248200048241008001241040048000001001008001008240040209040049000049209209048240208041200000000001208208240,
0x40241041008208200000200048209008048201041049009240209048049001208009201000201209241000240200001008009249041049000001049200001201240041000200000009000249248000001041008200009040048000041040009048009040201008208249240041240000209241200048008000000209000040009249040009241008048049200009000201000009,
0x200240040209009009201209000208000041040001248249201001208041001048040209241049001241249200201201208200001040008248209049000241200248000000209241249008041208048200000240241201240249049040208008248041000001008009048200049208041208041200201001048049241041201000008209000008208041248040240000209248208,
0x240000240200240209201208000241200009008200241240001208208040049208040000040209049040200000200209249209041000008001248041200040048049008200008208008040040040000240208048008009009040201041209040208208000049000001240200049040201000208001209249048248209040000041248008008200209209240200041001000240049,
0x41040001049248248041048049049208049208240008049241040240200000208048040000000248240249048209240040200209240000201241048000040001241001209208049241040000040040240041048041008040040240009208040000009049209009201248000001041201048208201000009049201249041209041249001008240201209008048041049000241040,
0x241248201040241201200209041248249000041001001240240249000209000000041041001049201240201248240249041201040048000008240000040000249240001041200209200208241208000240048248201201200240008009040040208208040009200241240200040208040009241200048208040209208008200001201048008048201209248208201241200049008,
0x241000001001248249240009001209208000049241248240001241240049049240000240041009209201049040240001249200249208009209240000248009000049001208201208048040201048049208000048041208248041000040008000048209040000201009209240040000201009200009249000041048008009249001009001009049009040009248008249200041049,
0x241248200200248009000240041049000041001041001200240201040009249048008008241041240240009248041249000200248200048008249048008048000040008241000209200008201008240200040048009200000001209001200040241248049200009249200201240248200208241200049049000200249000241000209209000200200049240008041048000241200,
0x201241200041248240201248040241000009209201241208240248208249249248048249200001048240008008001240041000249049000241048041200201201001008241001201241240208008008048208248049208248241200001008000201248040209001041040000208249000041200208200208040200009001001009201000008009000200008208208048000001049,
0x40208241201240040041040049041200041048041048009241209248040200049041200001201209241040208008041008000008249048241008008208001048041000208000041248048249000241040048208249201209048000008000040208240041009200241041241009008240008049209041008008201208041200048249041048248209200040200249000209009000,
0x209008241041201040241008040248040241201201208208248249248040201240008240000049240008008000200041248009040241001008000001249009208208208048048041008048200209040009209040249049001049000248049048209208200208201208240201201000200049048001040248040001000209209000049000008200208249201200201249,
0x200240001208241249041001009009000001201241248048001209208008001248001200001240008200248040041049208000200041008009200001008049000248040040209241241248008200208240001248001208048001241000048001040000049009200201240201040248240208241000200201040209000000240041040208041208200041048248000241208200201,
0x40249040009040241040000048008249049041001001200240049208248049049049240001009248241009240209248040208201041000009041049008200248008049208201049201040049008249248241048001001001200040008048009000200041040208241040000208248000000200208041240009001240008209000209008049040001040201200040009001209241,
0x200040040209048000241209040248200008009040248009240000040001048248048049001008041241049208040041049209040048048000208041240001200201048048200041208040200208049041008248049001200049248001001048040200001200009209041041201240241200041000209248000200000041209041201200000200009040048048048201008008248,
0x201009240241041240241208049200249008008000209048201048040008248040008041241240248001248248048240049008248241040048000048248008001240049249208001241240049048048041200200008001200041041049049049008248048001000249201241209208241001000208041248041249249048241008241201001240209249001200041040201248248,
0x40049241201001000041209040241000009000201209009001248248201200001041201241048240041201200041041009208040009041000001041000249248008001001009009241248209048241040049248048209201000049009240008200240041040001001008200209200040001008208041241009249249049001040008001040201000049009248040249200041048,
0x200208240009001249041049048040008000209200249200000000208048000240009248040048040241249000248240249208001049000249049001040209201240040049000209249008048208208241008040000000240248040048248049201009009008200049241041248001240048249200008208040048001048209000008209041249008009049000000208008000040,
0x201240241200249240240009040041048209240048041201008240209000048000241000209208200049248201200209009009041049209209009200200048249048048008008049008009008000241048200009009201048000000240000008040048040008041009041208241001241208201048008008041009040008008200249040240008248248208241041208200208,
0x249001040208048200041001209208001208041048048200009240008201040009241201000049000041048009049240200201001040000048008248209200201049049000009208040209240041009201240000001048201000000008041041000000241009009240200001201041240049200240200001008241008008041201041048240009041000000041209201248000,
0x41208040000000009240049001040000048248241201208201040000048249008001249001000000040009000209249009201008048048009008040040249249248000040201049241240249200208001201208208000201001001009241008048241001008009040001041008208240201241201040241041048248040240008201009001008200249009248249009209000248,
0x40249201249241201001209000049008049048001040000001201248048001208040041001240048041001208240049049000040001040240000000000240201009041249009048041248249240041249008040009009040008040008048048001240040048201201248000240209201241208209249041009208209000200009049208041208000041048000040008208049201,
0x248240200008009240048009049241041240001049200041249040048249241009048001248201201000208209248049209240041048048048048048009249208001001000209249200001008041008001000000209049208041009200041209041048209209041240001049001240049008000240248048048248040248000249241009209209001208008201008200208049,
0x241049041049049208001008040041000040208201241008001001200041249240040248240208009241001200248008001000249208000009048008208000000209048241209248049008001040009208249240208201040041049049249041240040008200001201209240001200040200249001248200049049249000200048041201008209208041049040200241208041008,
0x241041241040049209040248041248249040048241248000040201000041048249049008200000009201008040241201000001001049009241208008000241000208040001208208001240240040240200240208200208240249000008209001000009000008000209048000208001240040249009009241008200240008000001000209000200209000040240000208208041248,
0x41241041049248249200048041241241001208200049201240201008200049000001248201048240201248040009048241008009241001200048008040209001000008200008201208040249040201209040048209008240008200040041009048208000249001009208200001049200040208008040040000001209000048000249040040209009249000208041201200049000,
0x201208041201248008001248001009200049009040041248240000040000000240000241000249208000201248209041041008209241001049009001248248248008040041000209209000001040249008040208201009009008200040001009200201041048008041240201200209240248208208048241000048249048248008048040049240201208041000208041001049040,
0x1240040248209000241249009200208040249241249248041048048001048041049048201249201040049248040040049208249249008040009041240200049048008009201201208248049048201209200040240000001240209041009048040049048040208248209041249200041001008209048048049200009001008040008009048000001209001248248040209248208,
0x41240000209008248041248049009008001249000240041041200000001248201049048040001040040009208209040008208200000041240248049000000200009041248000041208248008240208240001240048200000201208049008001009248040209208040240001041049201049208000001248048001209009040048241048041040008048209008040249201000209,
0x241000001240001201241200009008249001200200040049240248008041001201040008241049240200048208249240241208041048048008209041240201249241000241001049200208008048249248208240200201209249048000200000001240008200200208041240249209201240000208208040009000009000240001208209040000201209249040008201209008241,
0x1000000201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x240241240001200040040048000041041048240048241040209208241201008008000200249241241208008041249209008009248000008048041200009048008008249000209241248009048048201009208001008001049041000048009040000001041208041200201248001001041049201048048048049209000208009248248001040000200248200008240009040201,
0x240008200248001001240209041001241009008041000209001001248201200208009241041048209200201208201048241200249209009201248048008008049001001209000041248040040240240201041208049200049241000040009008040009041248208041209240241008201209249009000240040048008041000008209248048200209001040200201209200041000,
0x248241240209200240240041209200048041000209008200201208241249048000201001248248040040040008248049200041008049249048048008009249208009041200209240000001240208240049008009001241248241001200040001200008000000001041041241001041048241008240248000248008040249000201001040200009001208008041048200201049,
0x240240000048001008001208009008208049209000208008240200248249201041040241040041008000241048009009209208248201048008009008248248248208009049208040041040240208009049200040240201249009048049041000240201041009200040000001009008041201208000000009040000001001209009001200048249001041241248240200009201009,
0x8041040001209201041000009008001249201240040201008208209200241041000201240040041009040249209241000008240041201209001040249249201000009208208048248209000201049248040208009201201009009000001240208008208000040049040000001241049008208048201048001200040000041248249001009208240049248049249200200208,
0x1249000048201249000249008000208000041040208000241001008208248240041249200049240241008240240001249200009209040248241048248040249041009200000200040008200000248009248248008208241000248009249041201008041040001241208201009240000000049008000009000201208048240048040048008201209000040248000009000000200,
0x200209000048241249000201009249041001001000240040000240200008249209041209000248209241200208241001008200008201040049008001208008249009009241001040049000048008248249040208008200241008209040009001048049040209208240240200248241200041241201201200040040248048208000241041040049208209240040249041209249008,
0x240048040000040249200208040249049040008241001241241049040001000040009049200040008241009040209201048208048240001240249048048200249009009041201240008040048048000240209200008208049040049008201049200048041209000208200000009001040048000000009000009241009000000000001001009248000200208008240048209008048,
0x240001000048008041001009040209249040000040249040041008040009001040048008201041048041208040201209200200000001000240001040048001001200049048200000049208001200201208049008208001040009009000240000201048041248200008201041049248000008049009249048008009048000041008041200041241209001201240040009008240001,
0x200040201249040200041241009209000000041201009200001049040240048240009000000241048240048208241040200208009208049209001008048200248200008209200209249208201048208240001048009200001209208049048048009000048009000041001241200041040249000000049048040200041000201040241048048000000001201240049049000000200,
0x41201240248200048001208000201241008241200200008041208008000249008048201040009009241249048208209248200209208040009049048240241200000040040000200041040041248008048208208009209040040000041041009040248009000000008240201208241241049008201248209048248008000041049049209008240001001200200200240008248208,
0x201209200041049000000001040241200008041001240000000248248240200040048240040249009000000000201049249008200040048249200001240040249208049001000209200008041240249009009200001001049241009040240048241049001041009248041041049248201201200200049049009001209008240001001048041209009200209208000008201241248,
0x41049241240048208000008009041249008049240200209000241240241001001041249200001000041201008201201240208240041041249009041048249248001040209200200041048048000248008240048000201049200040008248001241049041001201049241241041048240008241209001049040248041040009040201048048049001041009008249048008241208,
0x41000200048208049240200048049041000000201009208040000040041000041000201041041241240040040008201208200008241001041201008008248248241048208001240009008041040240200240240200001249201049000248009209008049048009201008201241248041000041008241009008000040000249041041201001048008041048040000041008248009,
0x240209240041001041001040040001049049040240048041240240000048001009049208201240041000040240000040048200208248000041049009048048249241049240000009201248008008048201200048208001241248049009200008049041048040009009248200208248041209049009201241048209049000008040201041009208000201008240008049201008200,
0x1208001208208008040209000241000000241241201241241240008040200040049249240009008001001208048249200008008249008240041009000000249241041208208201201040048040201208048208008000241201049041249049248008048040009008200000001049040041208008000008041208248040048008009249049000008209201208200040208209040,
0x1208200248248008200000049009200008248241201200040248008249201249001009041040209041209008049049009200009241000008049000240201248041008248201049201040209240240040209000001209041209248049241001200249048201209248040000241241000041000200041208008008248048000041200049009041001201049240049241209249040,
0x201000040009008240041240041008008008001040049001240240000001201249001200240008049241048200200040001000249209041008001009248000000200048240208001240200008240041249249248008200000008008048241048209249009008209000240200009000040001249208001248000008200040009049208049040001008241209208240241208208241,
0x1201001249240041240000048000000040240240040200200000000209200000049041240040240240209200201049248200040040000208200000040209201209008209201049248248241000041249249248001000200000249001041008208009049209209201200001008209200048249201041000008001248008200040208041001001008001209248241209000009240,
0x201241201201048001001008009208008008200001209200200041048000001001008049000001048201008208209240200000201049000200249041048208201209000208000009200208240208208240240040208008248040009041208049241049040048209209241041009008041009200208201000048001200048249048240201049049008041008000040240209241241,
0x1048000009040001200008001209200048041001248209040209040008200040000049200008200240209248240201008008201040009241008000008041201009001049209048041048248008048040001000208008200049000000049009000001000208009008248201200041241040249201209049009200040008009009249049040240201208040008200249009049041,
0x241240000009048200040009040208041048240041201208241209240209000041040209001008248000241240249249040208048249048201001008200248248201048241001249241240001240000001009240208209001209041048049009201008041048000008249040241240241208041001040201009001209008201009208249040001000049241008049001201001249,
0x201008001049009049240201041001000009248241209041041248208208001008040200041248009200040240049048240000241049000209208008208249249001048249000209208048201240240200001208200209201209001041241049049041001200209040249240009001201049241000049049048009000000009008040200041008200001240040209008008008049,
0x1001240048249240041049008000208041240040200241240248048248048041040009001201000040049000200208240200000049049000009008040001248240049240009048049208009048009208049208209200009000041040200048248049049040008209049040241009241248041008041208001009049008000001000201001048209209209000048209008008249,
0x201249041249000000040201048009200009209001208241000241040200000000041009240241241201201248000000208000001040041040009009240249001040041041200000040008200008240040000240201008000248041001240049201009001241201040209241001209201041049208001201008208209000008048001040001040209209208048049208208200001,
0x200249200041240008040241041240208040209000200048041041200008249001008200241048041240009248249049048000000009009048200008200001201001048208009241249008000008208240000000008208008209041049009009041000048240201048048201048200001001041209008008040241049008209049249208000240201000008240209241001041041,
0x201240001049240249201041049041049049240241249040200009040209248041008240001200049241008208249041000000249209041049040041000241200040000208008001201248200248000001249200000009000201249040249049240009001208209000208200041041201041241000209241048241048000048000201000041040000209209040240040200200000,
0x241201000009201000240209008200208040009241240201201248040048200008008209241009049240200048049000248008248200040000200040240000000049048000009048040208240008208000000008009201200040200040240040201209000008209009000001008208040208000009000240001041048008049041200008048240201008240040248241008240008,
0x41001201040200201209040008041008248241208008001049208248248048040200040040241040041248249241200008048200009248248040248200049048009048000209240000041200000241009000200201009009249001049048049049049001008241209240048208041200241201048040000008240000249001001000008008200041008008041200200209000,
0x209241208240049041248048240241008208000249240240008248240200049040201040040200040200048249209240208248200000041240001200240048209009248000000048240208000041249041040008208241200040041208001249200049040008241249240041041240240049000209241009248000008049001000041048240201209209240001049200209209,
0x200049240041248240240049049049008040048201041041001009040000248048000048041208008201241208040248041200009200041249209000240049000008048049001049249208249208240041201208208008048209040001000040041200049001000241241041241001000240241008040041041009009008240001009200001008200201041008001000008009001,
0x41049040200040208241241009208008040040241201249041049040241201008008009001208249040209248000241241200240049000209000000040048201049008041000209240208008008208241040248008000008041049049008009040249000041201248201241040000241000049200009001040209009008001009241240041240208000000008249200009209008,
0x1008200248241009200049009200208040049241241009040201008041248240048208000001041240048040241048040208240009001208241001048241048249048049208049201048240000201208001000041008249240000008040041009008040040201200048200001049200249000209009249048008248041248009048240041249001000208000200240201240241,
0x41241001201001248201009041208249008241241001249041240200001249009049201201240201000000000208208049208008208000001000008240209048241049049008240049008249008000240001000249209241249000000049041200048048209000208040201200041041249041001249048040249200041001009241001008200001248001048200249201000240,
0x40240200009208241240001048241041249201008209200201208248048049001209040200048240009200049209049000009240009200249040040049200001008000009048048240041200041249040240008201208040041000240000041000001249001200241040241241040049049001249009008009001048040049049000040248201241241240040008209240241,
0x240009200041000048040208009040008048249240208048000008040040000040041241000000040241249248001048241000240040048249200001008209201241001209200209200000241040249009009208008201008009201008000049041240009041009001208201200041041049049209049240049001200048040048009049000000200000000248040249000249000,
0x241241200209041048041008009248049041249200209001240001000048248001001208040241201000241208241008208200049208040200249008040200249201048249008208008240049248249009201040000000049049209048040040240041009049009009041240009249041041200009049200001009009048201041201000041041008041041000208209008248040,
0x240241009009200048001000249009009041200201200249008209048209000249241240000040041008048201248208001049049000208040040000200048000248008240001040000200041008049000040001048009208048008049049009048248200201001241209209241040241209209040001041040009241000008208048249001249240040200049200209209,
0x240241200241208208040240009009049041048241248208001009248249000241009040040201200240209048240249001208001040048209240001200208248009000201200209248240200048201049041040201209001048241040240041200000009000200009049240048208241001000209201248049009049040049049000008009009208049200208200208200049209,
0x201049240000201049201248000249241041001240048241000000048040049048000000000241248201241000200008208200209241001200201000208049000001009241208240049008008240249009008008240000200009049000008049000009049040200209008000009249200249008009000249008008201001248001200249009240201209041248208201200209241,
0x41008000041200040201001001200200008249001048200001000040008001041000008040000200200001248208040249000248200049048000049048040048200000049001049240200201200208001200040000201201201241008008040049200001241200208001041008041201040208208041201049008208048248001009048040209001040249048000201000241008,
0x241248040048008208000049040241200000001241249248000200208240049000000001000200048241000200000001208001048040041208249041008048248040009201209200040008048048008049048208041008041040240048049040001048048040209200048200249209001049249001201201009048049041008008009201001048009240201200001048200040200,
0x41240040248240041001241001000200001000040200241000008208241001200009009000240208041041240008009209200208201049248008001040241249248009008001008049000240208248248208000048000209009201000041001240000041040009009049040049241041048008200209241048201248041241008209208048049001000248248241249209008209,
0x241240009041048041240048008200001048040209008241001040040249249000200041248208240209200249241049209040200049009241040008200249200041041201049249008049200201208241248201008009001200001048049048040041009000248048200049009241240249209249048008049041048009049200249041209201009001000209049001040040,
0x40001040200001201200209041249208000040000201049000048208209049000040248041009040241001008009209009200200040008208240009208209201208041040209241249008201008048200048208201000008201009008200000208208000041008208209240041041001240200201241240000049209008240000008008001008001008249240040049208048041,
0x201049240000048200240008049208000000201001049000201049040001049008040008040201241041208040041249041009008201001249200008240200049049001248000209200208248200249008048248001208001008009049009001049200040048200201000000240208001001041201201240000201000008001000201240049009008048001040049200200209041,
0x1048241040248048000049008040041041008200240009041048040000201008040049001000209201200200048001001000208200000048208001208249248000001209201008049200241000248249241008249200209041001000041000041201040001000040000001041048040000041000040009048249241041000048241001009241000209009208201008009048248,
0x201248000041008049241249041049041049208000241241241241208200248041048040040000200241008208209009000001249209000001000009248208248209001000201240040200041240201049248008200200249209208049048000208241041201208201041240048041201040249201241248048240040040249041248241040000008248200008001208000009041,
0x240048200241201048201248041208200040048040041000000240000208249040000240041008248241208000201240208008001008048201048041240208001209041040000041208048041248040248000040049008040201208001248008049040000241000000049040049009001249241201041000000249249041248049049208040009009249248048048049201009201,
0x41241200041209240041009000049049008048240008048201201208000201240048241041248009201200240040008001008048200049040000048040241000001048008000000008048048048249248041048209000248240040040008000049201008000209240201040000001040241249208208001049240008008241049201249008249200208000040248009008241000
]

def check (i : ℕ) : Prop :=
  verified shape (fastProduct shape (asWords X) (asWords Y) (asWords Z) inv[i]! 18) i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block00 : ∀ i : Fin 8, check (0+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block01 : ∀ i : Fin 8, check (8+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block02 : ∀ i : Fin 8, check (16+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block03 : ∀ i : Fin 8, check (24+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block04 : ∀ i : Fin 8, check (32+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block05 : ∀ i : Fin 8, check (40+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block06 : ∀ i : Fin 8, check (48+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block07 : ∀ i : Fin 8, check (56+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block08 : ∀ i : Fin 8, check (64+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block09 : ∀ i : Fin 8, check (72+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block10 : ∀ i : Fin 8, check (80+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block11 : ∀ i : Fin 8, check (88+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block12 : ∀ i : Fin 8, check (96+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block13 : ∀ i : Fin 8, check (104+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block14 : ∀ i : Fin 8, check (112+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block15 : ∀ i : Fin 8, check (120+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block16 : ∀ i : Fin 8, check (128+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block17 : ∀ i : Fin 8, check (136+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block18 : ∀ i : Fin 8, check (144+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block19 : ∀ i : Fin 8, check (152+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block20 : ∀ i : Fin 8, check (160+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block21 : ∀ i : Fin 8, check (168+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block22 : ∀ i : Fin 8, check (176+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block23 : ∀ i : Fin 8, check (184+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block24 : ∀ i : Fin 8, check (192+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block25 : ∀ i : Fin 8, check (200+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block26 : ∀ i : Fin 8, check (208+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block27 : ∀ i : Fin 8, check (216+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block28 : ∀ i : Fin 8, check (224+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block29 : ∀ i : Fin 8, check (232+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block30 : ∀ i : Fin 8, check (240+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block31 : ∀ i : Fin 8, check (248+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block32 : ∀ i : Fin 8, check (256+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block33 : ∀ i : Fin 8, check (264+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block34 : ∀ i : Fin 8, check (272+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block35 : ∀ i : Fin 8, check (280+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block36 : ∀ i : Fin 8, check (288+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block37 : ∀ i : Fin 8, check (296+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block38 : ∀ i : Fin 8, check (304+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block39 : ∀ i : Fin 8, check (312+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block40 : ∀ i : Fin 8, check (320+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block41 : ∀ i : Fin 8, check (328+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block42 : ∀ i : Fin 8, check (336+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block43 : ∀ i : Fin 8, check (344+i.val) := by
  unfold check verified
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem block44 : ∀ i : Fin 8, check (352+i.val) := by
  unfold check verified
  decide +kernel

theorem allCheck (i : Fin 360) : check i.val := by
  have hi := i.isLt
  let j := i.val/8
  let r : Fin 8 := ⟨i.val%8, Nat.mod_lt _ (by decide)⟩
  have hq : j < 45 := by dsimp [j]; omega
  have e : i.val = 8*j+r.val := by dsimp [j,r]; omega
  rw [e]
  interval_cases j
  · exact block00 r
  · exact block01 r
  · exact block02 r
  · exact block03 r
  · exact block04 r
  · exact block05 r
  · exact block06 r
  · exact block07 r
  · exact block08 r
  · exact block09 r
  · exact block10 r
  · exact block11 r
  · exact block12 r
  · exact block13 r
  · exact block14 r
  · exact block15 r
  · exact block16 r
  · exact block17 r
  · exact block18 r
  · exact block19 r
  · exact block20 r
  · exact block21 r
  · exact block22 r
  · exact block23 r
  · exact block24 r
  · exact block25 r
  · exact block26 r
  · exact block27 r
  · exact block28 r
  · exact block29 r
  · exact block30 r
  · exact block31 r
  · exact block32 r
  · exact block33 r
  · exact block34 r
  · exact block35 r
  · exact block36 r
  · exact block37 r
  · exact block38 r
  · exact block39 r
  · exact block40 r
  · exact block41 r
  · exact block42 r
  · exact block43 r
  · exact block44 r

end M8

end OMA.TangentSpan

open OMA.TangentSpan in
theorem FriedlandSeeds.seven : CriticalTensor.Spans 5 7 8 16 :=
  exactWitness M7.shape (asWords M7.X) (asWords M7.Y) (asWords M7.Z)
      (asWords M7.inv) M7.allCheck

open OMA.TangentSpan in
theorem FriedlandSeeds.eight : CriticalTensor.Spans 5 8 9 18 :=
  exactWitness M8.shape (asWords M8.X) (asWords M8.Y) (asWords M8.Z)
      (asWords M8.inv) M8.allCheck

/-! A finite-field certificate for surjectivity on a width-two tensor border. -/

open scoped BigOperators

namespace FriedlandBorderCert

abbrev Axis (n : ℕ) := Fin 2 ⊕ Fin n
abbrev Arm (d e : ℕ) := (Fin 2 × Fin e) ⊕ ((Fin d × Fin 2) ⊕ (Fin 2 × Fin 2))
abbrev Row (d e : ℕ) := Fin 5 × Arm d e
abbrev Col (d e r : ℕ) :=
  (Fin 5 × (Fin 5 ⊕ (Axis d ⊕ Axis e))) ⊕ (Fin r × (Fin 2 ⊕ Fin 2))

def rowIndex (d e : ℕ) : Row d e ≃ Fin (5 * (2 * e + (d * 2 + 2 * 2))) :=
  ((Equiv.refl _).prodCongr ((Equiv.sumCongr finProdFinEquiv
    ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)).trans
      finSumFinEquiv)).trans finProdFinEquiv

def colIndex (d e r : ℕ) :
    Col d e r ≃ Fin (5 * (5 + ((2 + d) + (2 + e))) + r * (2 + 2)) :=
  (Equiv.sumCongr
    (((Equiv.refl _).prodCongr ((Equiv.sumCongr (Equiv.refl _)
      ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv)).trans
        finSumFinEquiv)).trans finProdFinEquiv)
    (((Equiv.refl _).prodCongr finSumFinEquiv).trans finProdFinEquiv)).trans finSumFinEquiv

def coords {d e : ℕ} : Arm d e → Axis d × Axis e
  | .inl (j,k) => (.inl j, .inr k)
  | .inr (.inl (j,k)) => (.inr j, .inl k)
  | .inr (.inr (j,k)) => (.inl j, .inl k)

structure Params (d e r : ℕ) where
  X : Fin 5 → Fin 5 → ℕ
  Y : Fin 5 → Axis d → ℕ
  Z : Fin 5 → Axis e → ℕ
  x : Fin r → Fin 5 → ℕ
  y : Fin r → Fin d → ℕ
  z : Fin r → Fin e → ℕ

def entry {d e r : ℕ} (P : Params d e r) (row : Row d e) (col : Col d e r) : ℕ :=
  let i := row.1
  let (j,k) := coords row.2
  match col with
  | .inl (t, .inl ii) => if ii = i then P.Y t j * P.Z t k else 0
  | .inl (t, .inr (.inl jj)) => if jj = j then P.X t i * P.Z t k else 0
  | .inl (t, .inr (.inr kk)) => if kk = k then P.X t i * P.Y t j else 0
  | .inr (t, .inl jj) => if Sum.inl jj = j then
      P.x t i * k.elim (fun _ => 0) (P.z t) else 0
  | .inr (t, .inr kk) => if Sum.inl kk = k then
      P.x t i * j.elim (fun _ => 0) (P.y t) else 0

def matrix {d e r : ℕ} (P : Params d e r) : Matrix (Row d e) (Col d e r) ℤ :=
  fun i j => entry P i j

private theorem complexLift {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I]
    (A : Matrix I V ℤ) (b : I → V → ZMod 7)
    (hb : ∀ i j, (A.map (fun z : ℤ => (z : ZMod 7))).mulVec (b i) j =
      if j = i then 1 else 0) :
    Function.Surjective (A.map (fun z : ℤ => (z : ℂ))).mulVec := by
  let B : Matrix V I ℤ := Matrix.of fun v i => ((b i v).val : ℤ)
  have hmod : (A * B).map (fun z : ℤ => (z : ZMod 7)) = 1 := by
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Int.cast_sum, Int.cast_mul, B,
      Matrix.of_apply, Int.cast_natCast, ZMod.natCast_zmod_val, Matrix.one_apply]
    exact hb j i
  have hdet : ((A * B).det : ZMod 7) = 1 := by
    rw [Int.cast_det, hmod, Matrix.det_one]
  have hInt : (A * B).det ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at hdet
    exact (by decide : (0 : ZMod 7) ≠ 1) hdet
  let AC := A.map fun z : ℤ => (z : ℂ)
  let BC := B.map fun z : ℤ => (z : ℂ)
  have hcast : ((A * B).det : ℂ) = (AC * BC).det := by
    rw [Int.cast_det]
    change ((A * B).map (Int.castRingHom ℂ)).det =
      (A.map (Int.castRingHom ℂ) * B.map (Int.castRingHom ℂ)).det
    rw [Matrix.map_mul]
  have hComplex : (AC * BC).det ≠ 0 := by
    rw [← hcast]
    exact Int.cast_ne_zero.mpr hInt
  have hUnit : IsUnit (AC*BC) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hComplex)
  intro T
  obtain ⟨v,hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hUnit T
  exact ⟨BC.mulVec v, (Matrix.mulVec_mulVec v AC BC).trans hv⟩

def pack (base : ℕ) (digit : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => digit 0 + base * pack base (fun i => digit (i+1)) n

theorem pack_sum (base : ℕ) (digit : ℕ → ℕ) (n : ℕ) :
    pack base digit n = ∑ i : Fin n, digit i.val * base^i.val := by
  induction n generalizing digit with
  | zero => simp [pack]
  | succ n ih =>
      rw [pack, ih, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]
      ring

theorem digit_read {base n i : ℕ} (hb : 0 < base) (digit : ℕ → ℕ)
    (bounded : ∀ j < n, digit j < base) (hi : i < n) :
    pack base digit n / base^i % base = digit i := by
  induction n generalizing digit i with
  | zero => omega
  | succ n ih =>
      have h₀ := bounded 0 (by omega)
      have ht : ∀ j < n, digit (j+1) < base := fun j hj => bounded _ (by omega)
      cases i with
      | zero =>
          simp [pack, Nat.add_mod, Nat.mod_eq_of_lt h₀]
      | succ i =>
          rw [pack, pow_succ', ← Nat.div_div_eq_div_mul,
            Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt h₀, zero_add]
          exact ih _ ht (by omega)

def digit (w i : ℕ) : ℕ := w / 8 ^ i % 8
def bucket : ℕ := 16384

/-- A nonzero column entry uses eight bits for its position and three for its value. -/
def expandColumn : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, word =>
    let slot := word % 2048
    slot % 8 * bucket ^ (slot / 8) + expandColumn n (word / 2048)

def columnPack {d e r : ℕ} (P : Params d e r) (c : Fin (5 * (5 + ((2+d) + (2+e))) + r*(2+2))) : ℕ :=
  pack bucket (fun i => if hi : i < 5*(2*e+(d*2+2*2)) then
    entry P ((rowIndex d e).symm ⟨i, hi⟩) ((colIndex d e r).symm c) % 7 else 0)
    (5 * (2 * e + (d * 2 + 2 * 2)))

/-- Test all digits of one packed output, sharing the successive quotients. -/
def checkPacked : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | n + 1, w, i, j =>
      ((w % bucket) % 7 == (if j = i then 1 else 0)) &&
        checkPacked n (w / bucket) i (j + 1)

theorem checkPacked_sound {n w i k : ℕ} (h : checkPacked n w i k = true)
    {j : ℕ} (hj : j < n) :
    (w / bucket^j % bucket) % 7 = if k + j = i then 1 else 0 := by
  induction n generalizing w k j with
  | zero => omega
  | succ n ih =>
    rw [checkPacked, Bool.and_eq_true] at h
    cases j with
    | zero => simpa using (beq_iff_eq.mp h.1)
    | succ j =>
      have he := ih h.2 (by omega : j < n)
      rw [Nat.div_div_eq_div_mul, ← pow_succ'] at he
      simpa only [show k + 1 + j = k + (j + 1) by omega] using he

def packedCombination (n : ℕ) (A : ℕ → ℕ) (w : ℕ) : ℕ :=
  ∑ c : Fin n, A c.val * digit w c.val

theorem packedCombination_eq {d e r : ℕ} (P : Params d e r)
    (A : ℕ → ℕ) (w : ℕ)
    (hA : ∀ c, A c.val = columnPack P c) :
    packedCombination (5 * (5 + ((2+d) + (2+e))) + r*(2+2)) A w =
      pack bucket (fun i => if hi : i < 5*(2*e+(d*2+2*2)) then
        ∑ c : Fin (5 * (5 + ((2+d) + (2+e))) + r*(2+2)),
          (entry P ((rowIndex d e).symm ⟨i, hi⟩) ((colIndex d e r).symm c) % 7) *
            digit w c.val
        else 0) (5*(2*e+(d*2+2*2))) := by
  unfold packedCombination
  simp only [hA, columnPack, pack_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [dif_pos i.isLt, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  rw [dif_pos i.isLt]
  ring

theorem certified_surj {d e r : ℕ} (P : Params d e r) (A : ℕ → ℕ) (inv : Array ℕ)
    (hcols : 5 * (5 + ((2+d) + (2+e))) + r*(2+2) ≤ 300)
    (hA : ∀ c, A c.val = columnPack P c)
    (hInv : ∀ i j : Fin (5*(2*e+(d*2+2*2))),
      (packedCombination (5 * (5 + ((2+d) + (2+e))) + r*(2+2))
          A (inv[i.val]?.getD 0) / bucket^j.val % bucket) % 7 = if j = i then 1 else 0) :
    Function.Surjective ((matrix P).map (fun z : ℤ => (z : ℂ))).mulVec := by
  let v (i : Row d e) (c : Col d e r) : ZMod 7 :=
    digit (inv[(rowIndex d e i).val]?.getD 0) (colIndex d e r c).val
  apply complexLift (matrix P) v
  intro i j
  let w := inv[(rowIndex d e i).val]?.getD 0
  let D := 5 * (5 + ((2+d) + (2+e))) + r*(2+2)
  let f (s : ℕ) :=
    if hs : s < 5*(2*e+(d*2+2*2)) then
      ∑ c : Fin D, (entry P ((rowIndex d e).symm ⟨s, hs⟩) ((colIndex d e r).symm c) % 7) *
        digit w c.val
    else 0
  have hf (s : ℕ) (hs : s < 5*(2*e+(d*2+2*2))) : f s < bucket := by
    dsimp [f, bucket]
    rw [dif_pos hs]
    calc
      _ ≤ ∑ _ : Fin D, 42 := by
        apply Finset.sum_le_sum
        intro c _
        change _ ≤ 6 * 7
        apply Nat.mul_le_mul
        · exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
        · exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
      _ = D * 42 := by simp
      _ < _ := by dsimp [D] at *; omega
  have h := hInv (rowIndex d e i) (rowIndex d e j)
  change (packedCombination D A w / bucket^(rowIndex d e j).val % bucket) % 7 = _ at h
  rw [packedCombination_eq P A w hA] at h
  change (pack bucket f _ / bucket^(rowIndex d e j).val % bucket) % 7 = _ at h
  rw [digit_read (by decide) f hf (rowIndex d e j).isLt] at h
  dsimp only [f] at h
  rw [dif_pos (rowIndex d e j).isLt,
    show (⟨(rowIndex d e j).val, (rowIndex d e j).isLt⟩ : Fin _) = rowIndex d e j by rfl,
    Equiv.symm_apply_apply] at h
  have hcast := congrArg (fun n : ℕ => (n : ZMod 7)) h
  simp only [ZMod.natCast_mod, Nat.cast_sum, Nat.cast_mul, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    (rowIndex d e).injective.eq_iff] at hcast
  rw [← (colIndex d e r).sum_comp (fun c : Fin D =>
    (entry P j ((colIndex d e r).symm c) : ZMod 7) * (digit w c.val : ZMod 7))] at hcast
  simpa [w, v, matrix, Matrix.mulVec, dotProduct] using hcast

end FriedlandBorderCert

/-! Transfer a certified matrix to the tangent-space border statement. -/

open scoped BigOperators

namespace FriedlandBorderCert

private theorem eval_matrix {d e r : ℕ} (P : Params d e r)
    (v : Col d e r → ℂ) (i : Fin 5) (arm : Arm d e) :
    ((matrix P).map (fun z : ℤ => (z : ℂ))).mulVec v (i,arm) =
      let (j,k) := coords arm
      (∑ t : Fin 5,
          (v (.inl (t,.inl i)) * ((P.Y t j : ℂ) * (P.Z t k : ℂ)) +
           (P.X t i : ℂ) * (v (.inl (t,.inr (.inl j))) * (P.Z t k : ℂ)) +
           (P.X t i : ℂ) * ((P.Y t j : ℂ) * v (.inl (t,.inr (.inr k)))))) +
      ∑ t : Fin r,
        ((P.x t i : ℂ) * (j.elim (fun jj => v (.inr (t,.inl jj))) (fun _ => 0) *
            k.elim (fun _ => 0) (fun kk => (P.z t kk : ℂ))) +
         (P.x t i : ℂ) * (j.elim (fun _ => 0) (fun jj => (P.y t jj : ℂ)) *
            k.elim (fun kk => v (.inr (t,.inr kk))) (fun _ => 0))) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type]
  rcases arm with ⟨j,k⟩ | ⟨j,k⟩ | ⟨j,k⟩ <;>
    simp [matrix, entry, coords, Finset.sum_ite_eq', mul_comm, mul_left_comm, add_assoc]

theorem border_of_surj {d e r : ℕ} (P : Params d e r)
    (hs : Function.Surjective ((matrix P).map (fun z : ℤ => (z : ℂ))).mulVec) :
    CriticalTensor.RectBorder 5 d e 2 r 5 := by
  refine ⟨fun t i => P.X t i, fun t j => P.Y t j, fun t k => P.Z t k,
    fun t i => P.x t i, fun t j => P.y t j, fun t k => P.z t k, ?_⟩
  intro T
  obtain ⟨v,hv⟩ := hs (fun (i,arm) => T i (coords arm).1 (coords arm).2)
  refine ⟨fun t i => v (.inl (t,.inl i)),
    fun t j => v (.inl (t,.inr (.inl j))),
    fun t k => v (.inl (t,.inr (.inr k))),
    fun t j => v (.inr (t,.inl j)), fun t k => v (.inr (t,.inr k)), ?_⟩
  intro i j k h
  cases j with
  | inl j =>
    cases k with
    | inl k =>
      have h' := congrFun hv (i, .inr (.inr (j,k)))
      rw [eval_matrix] at h'
      exact h'.symm
    | inr k =>
      have h' := congrFun hv (i, .inl (j,k))
      rw [eval_matrix] at h'
      exact h'.symm
  | inr j =>
    cases k with
    | inl k =>
      have h' := congrFun hv (i, .inr (.inl (j,k)))
      rw [eval_matrix] at h'
      exact h'.symm
    | inr k => simp at h

end FriedlandBorderCert

/-! Computable certificate for the 7 by 8 base border. -/

namespace FriedlandBorderCert.Seed7

def xData : Array ℕ := #[0x1409,
  0x64ab,
  0x6d28,
  0x3a9e,
  0x18f1,
  0x2b0e,
  0x1420,
  0x1190,
  0x54a9,
  0x1da1,
  0x6c15,
  0x5a0b,
  0x5314,
  0x4b91,
  0x290b,
  0x378d]
def yData : Array ℕ := #[0x9d7ac,
  0xd920b,
  0xa4c1e,
  0xe5163,
  0x1a3a95,
  0x122a49,
  0x5dae6,
  0xc2ad8,
  0x32c9a,
  0x30ba4,
  0x162065,
  0xd998b,
  0xf448c,
  0xb380,
  0xe05b0,
  0x64a4a]
def zData : Array ℕ := #[0x841915,
  0x649746,
  0x92aace,
  0x13366,
  0x76acd6,
  0x6197ad,
  0xaf0252,
  0xd94c56,
  0x8dc598,
  0x68c25d,
  0x82d543,
  0x7847b2,
  0x2d9384,
  0x999d63,
  0x11a510,
  0xd3115b]
def XData : Array ℕ := #[0x5cd8,
  0x40e4,
  0x4d19,
  0x17ad,
  0x5595]
def YData : Array ℕ := #[0x4c91615,
  0x42c90a4,
  0x142479e,
  0x1d4882a,
  0x4d91c12]
def ZData : Array ℕ := #[0x1c4452a8,
  0x4c34408,
  0x1a19eb9b,
  0x5caea82,
  0x24920a92]

def fromData (a : Array ℕ) (t i : ℕ) : ℕ := digit (a[t]?.getD 0) i

def params : Params 7 8 16 where
  X t i := fromData XData t.val i.val
  Y t j := fromData YData t.val (j.elim Fin.val (fun k => 2+k.val))
  Z t k := fromData ZData t.val (k.elim Fin.val (fun j => 2+j.val))
  x t i := fromData xData t.val i.val
  y t j := fromData yData t.val j.val
  z t k := fromData zData t.val k.val

def compressedColumns : Array (ℕ × ℕ) := #[(22, 0x858fc1dc368658bb15a2643f0710d81882984a0880e41b02b04a05006803),
  (22, 0x10da0c3fc7a8ed9cb37a6a4c71812f85c8b195a2a8524a313b26a4908e913),
  (22, 0x195b1c61cbe975adb59aae54f291518a0939a6a4c89652b24b48a8d116a23),
  (22, 0x21dc2c83d029fdbeb7baf25d73a1738e49c1b7a6e8da5b335b6aad119eb33),
  (22, 0x2a5d3ca5d46a85cfb9db3665f4b195928a49c8a9091e63b46b8cb15226c43),
  (32, 0xa791e63b46b8cb15226c43854db1b1b5d6acd099f3356329692aa4e4868c515a26412528a293e2664848d916),
  (32, 0xa992e65b4ab94b25246c83874eb1d1b9d72ce09bf375652a694aa8e5069c535a66432628c297e2e6584ad956),
  (4, 0x998ee954999),
  (4, 0x9b8f295c9a9),
  (4, 0x9d8f69649b9),
  (4, 0x9f8fa96c9c9),
  (4, 0xa18fe9749d9),
  (4, 0xa390297c9e9),
  (4, 0xa59069849f9),
  (32, 0xa874d293512a073ce72cd186b08a09c017eaf95eb3c464cc4582af45ccb5961ab242c804fa9e43ac718d99a2),
  (32, 0xa974f29751aa173ee76cd987b0aa0dc097fafb5ef3cc65cc6586afc5dcb7965aba43c824fe9ec3bc738dd9aa),
  (8, 0x907111bab324cc884ab111),
  (8, 0x917131beb3a4dc8a4af119),
  (8, 0x927151c2b424ec8c4b3121),
  (8, 0x937171c6b4a4fc8e4b7129),
  (8, 0x947191cab5250c904bb131),
  (8, 0x9571b1ceb5a51c924bf139),
  (8, 0x9671d1d2b6252c944c3141),
  (8, 0x9771f1d6b6a53c964c7149),
  (18, 0x860fc1d8364658b91522283906b0b61482483205606c09009),
  (18, 0x10e20c3f87a4ed9c9372668c117b2d6588ac9422764ac91119),
  (18, 0x19631c618be575ad9592aa94928b4f69c934a524968ed19229),
  (18, 0x21e42c839025fdbe97b2ee9d139b716e09bcb626b6d2da1339),
  (18, 0x2a653ca5946685cf99d332a594ab93724a44c728d716e29449),
  (24, 0xa791ca35c5b8a51258da554988f11aa2e4185089d92b2444647e03205606c09009),
  (24, 0xa992ca55c9b92522595a955189f13aa6e438608bd96b2c4564860720d616c29049),
  (4, 0x998aacce08c),
  (4, 0x9b8aecd609c),
  (4, 0x9d8b2cde0ac),
  (4, 0x9f8b6ce60bc),
  (4, 0xa18bacee0cc),
  (4, 0xa38becf60dc),
  (4, 0xa58c2cfe0ec),
  (32, 0xa854ca91514a0b3d2724c164ac5582af35c4b4d61aa6424808f91e43aa710da1912043c8710d418a2d052081),
  (32, 0xa954ea9551ca1b3f2764c965ac7586afb5d4b6d65aae434828fd1ec3ba730de1992143e8750dc19a2f056089),
  (8, 0x90510932a252a444821002),
  (8, 0x91512936a2d2b44682500a),
  (8, 0x9251493aa352c448829012),
  (8, 0x9351693ea3d2d44a82d01a),
  (8, 0x94518942a452e44c831022),
  (8, 0x9551a946a4d2f44e83502a),
  (8, 0x9651c94aa5530450839032),
  (8, 0x9751e94ea5d3145283d03a),
  (30, 0x851021f83d0758e31bc3585e8b515a2944d0921182103d0760c81682a0490880f01a82103804405001),
  (30, 0x10d212418810fd9f33dc798e69c537a6d4d51a2338650c51862e85a8b21592a8530a29312584848d111),
  (30, 0x195322638c5185b035fcbd96ead559ab155d2b2558a914d2965089e93a2694c89712aa414788c515221),
  (30, 0x21d4328590920dc1381d019f6be57baf55e53c2778ed1d53a6728e29c23796e8db1b2b51698d059d331),
  (30, 0x2a5542a794d295d23a3d45a7ecf59db3966d4d29993125d4b694926a4a4899091f23ac618b914625441),
  (45, 0x53da6b1f638c638bb14e27443859091b63656a2d31a0b3a662c758aa5d4a290d1ea3345c88d052022945189a12a2484648a0fb1e60ec1902603605806806),
  (45, 0x54da8b2f658ca393b24e474838790d1d63a5722e31c0b7a6e2cb592a9d522a0d3ea734dc98d0d212314618ba16a2c8564aa10b2061ec390660b615826846),
  (10, 0x266cc5778ed156aa533464845883),
  (10, 0x26ecd5798f115eab53546884d893),
  (10, 0x276ce57b8f5166ac53746c8558a3),
  (10, 0x27ecf57d8f916ead53947085d8b3),
  (10, 0x286d057f8fd176ae53b4748658c3),
  (10, 0x28ed158190117eaf53d47886d8d3),
  (10, 0x296d2583905186b053f47c8758e3),
  (40, 0xa8b4ce925119e538a6acc38690860b4057c6f4de23b164ac4d822f15a4b095aaa3424810f99e638a6d4d11942063d8708d216829049886),
  (40, 0xa9b4ee965199f53aa6eccb8790a60f40d7d6f6de63b965ac6d862f95b4b295eaab434830fd9ee39a6f4d519c2163f8748da1782b04d88e),
  (10, 0x242c436e8cc532a232a445021806),
  (10, 0x246c4b6f8ce536a2b2b44702580e),
  (10, 0x24ac53708d053aa332c449029816),
  (10, 0x24ec5b718d253ea3b2d44b02d81e),
  (10, 0x252c63728d4542a432e44d031826),
  (10, 0x256c6b738d6546a4b2f44f03582e),
  (10, 0x25ac73748d854aa5330451039836),
  (10, 0x25ec7b758da54ea5b3145303d83e),
  (21, 0x1031e83886a8c31642443a06a0c61702904c0860cc1682403605405804),
  (21, 0x2134087c8f29d3384684c217a2e65b0b115c2a650c9e9342564948d914),
  (21, 0x323628c097aae35a4ac54a28a5069f13926c4c694d26a444768d515a24),
  (21, 0x43384904a02bf37c4f05d239a726e31c137c6e6d8daeb54696d159db34),
  (21, 0x543a6948a8ad039e53465a4aa9472724948c9071ce36c648b715625c44),
  (40, 0xa651d6374628bb15a26c4284cd85ae356692d119cb3662a94924a454748c5152254065109d1332584888e1131e60d01502303804806003),
  (40, 0xa852d6574a293b25a46c8286ce85ce396712e11bcb7664aa4944a854f49c535265426610bd1732d8588ae1532061d0350630b814826043),
  (5, 0x4c276ca94c9883),
  (5, 0x4d278cad4d1893),
  (5, 0x4e27acb14d98a3),
  (5, 0x4f27ccb54e18b3),
  (5, 0x5027ecb94e98c3),
  (5, 0x51280cbd4f18d3),
  (5, 0x52282cc14f98e3),
  (35, 0x151699521a2d41678cd486309a09c047e2f8de2b2262ac1978ae25acacd0a2033ea788ea1c534c410798e51a43105a896),
  (35, 0x15369d529a3d4367ccdc8730ba0dc0c7f2fade6b2a63ac397caea5bcaed0e20b3fa7a8ee1cd35c4307d8ed1b43305e89e),
  (10, 0x242c426e2cd9312252a844c22003),
  (10, 0x246c4a6f2cf93522d2b846c2600b),
  (10, 0x24ac52702d19392352c848c2a013),
  (10, 0x24ec5a712d393d23d2d84ac2e01b),
  (10, 0x252c62722d59412452e84cc32023),
  (10, 0x256c6a732d794524d2f84ec3602b),
  (10, 0x25ac72742d994925530850c3a033),
  (10, 0x25ec7a752db94d25d31852c3e03b),
  (30, 0x861041f83d0748e11ba354668c51782d0550a213a2543c8710d21842c84b0880e41882904206405804),
  (30, 0x10e214418810fc9f13da794ee9d5398710dd1b235a694c49812f25c4b495b2a8524a09392624a48d914),
  (30, 0x196324638c5184b015fabd576ae55b8b51652c257aad54ca91512a053ca6b4c896528a494828e515a24),
  (30, 0x21e4348590920cc1181b015febf57d8f91ed3d279af15d4ba1732e45c4b7b6e8da5b0b596a2d259db34),
  (30, 0x2a6544a794d294d21a3b45686d059f93d2754e29bb3565ccb19532864cc8b9091e638c698c316625c44),
  (45, 0x53ba671fa3b46e8cd17a26443859091b4b616b2d45a4b3b668c758aa5b4a692d21a3b454895062042925049c93125246c8a0fb1e60f81b02e04c07806003),
  (45, 0x54ba872fa5b4ae94d27a464838790d1d4ba1732e45c4b7b6e8cb592a9b526a2d41a7b4d49950e214312604bc9712d256caa10b2061f83b06e0cc17826043),
  (10, 0x265cc3778ed156aa533865045883),
  (10, 0x26dcd3798f115eab53586904d893),
  (10, 0x275ce37b8f5166ac53786d0558a3),
  (10, 0x27dcf37d8f916ead53987105d8b3),
  (10, 0x285d037f8fd176ae53b8750658c3),
  (10, 0x28dd138190117eaf53d87906d8d3),
  (10, 0x295d2383905186b053f87d0758e3),
  (40, 0xa874ce93512a053ce72cd286909208c057eaf91e93c564ac5581af15c2b55632b1428810f89e53aa710d91a52063cc730d21842cc52892),
  (40, 0xa974ee9751aa153ee76cda8790b20cc0d7fafb1ed3cd65ac7585af95d2b75672b9438830fc9ed3ba730dd1ad2163ec770da1942ec5689a),
  (10, 0x241c436e8cd132a252a845021803),
  (10, 0x245c4b6f8cf136a2d2b84702580b),
  (10, 0x249c53708d113aa352c849029813),
  (10, 0x24dc5b718d313ea3d2d84b02d81b),
  (10, 0x251c63728d5142a452e84d031823),
  (10, 0x255c6b738d7146a4d2f84f03582b),
  (10, 0x259c73748d914aa5530851039833),
  (10, 0x25dc7b758db14ea5d3185303d83b),
  (28, 0x8f91c630c5c8a912a22b696c4d49a4b41678ccca61412624b09211a22a0f01882103805005005),
  (28, 0x9792c650c9c92922a42ba9744e49c4b816f8dccc61812e25b0b215a2aa1f0388610b815025045),
  (28, 0xa4544e82cf39cd3566241480cfcdf33d5786ec4f91e33aa70cdb1a5328388698c51662984a884),
  (28, 0xa5546e86cfb9dd3766641c81cfedf73dd796ee4fd1eb3ba72cdf1ad3383a86d8cd1762b84e88c),
  (35, 0x11f23b46e8cd172294416dcd89ad35269cd0d9aa5e4a49292123e466894a494527a4d4949242240e81982b04606808804),
  (35, 0x12f25b4ae94d2724948175ce89cd39271ce0dbaa9e524a294127e4e6994c49852fa5d4b49642a41e83986b0c616828844),
  (30, 0x292514a0d3da6b4c482d019f93e2784ed9832f65c4b49592a63e2784ea9c534a644710d21862cc49882),
  (30, 0x29651ca1d3fa6f4cc83d039fd3ea794ef9872fe5d4b695d2ae3f27a4ee9cd35a664750da1962ec4d88a),
  (32, 0x8f71ce354658b5152274416d6d8dad355694d119f3314b49492724147c8d51622329c5189e1332584848e912),
  (32, 0x9772ce554a593525247481756e8dcd395714e11bf371534a49472814fc9d53626331c618be1732d8584ae952),
  (24, 0xa4b44e81cf19a93060ac037e6f85e23b1602bc9712d356aa8cf99e63ac708d0992),
  (24, 0xa5b46e85cf99b93260ec0b7f6fa5e63b9612be9752db57aaacfd9ee3bc728d499a),
  (30, 0x2374628b714626c446b6d45a6b4467ccc9262464748cd14a2527c4c89592123a4501682403c04805801),
  (30, 0x2574a293724646c84736e45c6b846fcdc9462864f49cd34a652fc5c8b59612ba550368640bc14825841),
  (30, 0x291515a033866acc2823019fa3d478cec5832f15c6b0d58aa63e4794e89b134a648720d318428849884),
  (30, 0x29551da133a66ecca833039fe3dc79cee5872f95d6b2d5caae3f47b4ec9b935a668760db1942a84d88c),
  (40, 0x8f71d636c628bd14e254466dad99af351696d159cb334b494524a464788c9172242985089d1352524908e9110760d41682203c04c05006),
  (40, 0x9772d656ca293d24e4548675ae99cf391716e15bcb73534a4544a864f89c937264318608bd1752d2590ae9510f61d4368620bc14c25046),
  (35, 0x149a8a5039eb38a694c5827009fabe67a2f05db3045eab8968ac656ca84f89e33a8708da9a53243986a0c316a28849085),
  (35, 0x14ba8e50b9fb3aa6d4cd837029febee7b2f25df30c5faba96cace57caa4fc9eb3b8728de9ad3343b86e0cb17a2a84d08d),
  (35, 0x11fa374628bd15625c436d2d65aab49684cf19a25d49a9111ea3345c898a593b2624ac9311d22a0f01602603804405002),
  (35, 0x12fa574a293d25645c83752e65cab89704df1ba29d51aa113ea734dc998c597b2e25acb315d2aa1f0360660b814425042),
  (35, 0x148688d049e738a694c282d019f9be47aaf15dab025e4b856b2c4568a90fa1e43a4714d89a132238c698c51642984b086),
  (35, 0x14a68cd0c9f73aa6d4ca83d039fdbec7baf35deb0a5f4ba56f2cc578ab0fe1ec3b4734dc9a93323ac6d8cd1742b84f08e),
  (21, 0x47d8e71ba2cc51895109b5b666bad29a133c668538a293b2584908c911),
  (21, 0x4bd9672ba4cc91915209d5ba673ae29c137c6e8638c297b2d8590ac951),
  (21, 0x521a274167ace39a931a094067e6f8deb3c176a7d0f29d638c6d4d1193),
  (21, 0x529a374367eceb9b933a0d40e7f6fadef3c977a7f0f69de39c6f4d519b),
  (24, 0x8fd1da354648bd146254464b294526a434728d916a2129a5149e13125a4888e115),
  (24, 0x97d2da554a493d24645486532a4546a834f29d936a6131a614be1712da588ae155),
  (15, 0x148e814f59c734d822e55a4b115a1f63a870cdb1a6),
  (15, 0x14ae854fd9d736d862ed5b4b315e1fe3b872cdf1ae),
  (35, 0x11fa38c698cd16e294496d2d99af351698d159f2594ac93920a3c46a8b8a71412724d8959222320f01982b0480680b00b),
  (35, 0x12fa58ca994d26e49489752e99cf391718e15bf29952ca3940a7c4ea9b8c71812f25d8b59622b21f03986b0c81682b04b),
  (30, 0x2895039e538e68cc380afd1f2bd478ced17aae45aab115b2a43c474ce11b334264c6b0c216c28849882),
  (30, 0x28d50b9f53ae6cccb81aff1f6bdc79cef17eaec5bab315f2ac3d476ce51bb35266c6f0ca17c2a84d88a),
  (40, 0x8f71ca34c648b314625c456d8d95af35369cd199e3324b89552724347c8d91622229a5049e1322584908e9160760c81482403204405805),
  (40, 0x9772ca54ca493324645c85758e95cf39371ce19be372538a55472834fc9d93626231a604be1722d8590ae9560f61c8348640b214425845),
  (25, 0x5169eb39a6a4c4802f89e8bc3766bc5692c1566a8cf19c6366688c90d616a2984a084),
  (25, 0x51e9fb3ba6e4cc812fa9ecbcb776be56d2c9576aacf59ce3766a8cd0de17a2b84e08c),
  (24, 0x8f71aa3145d8a5111b5b5a6a4d35a13342924ec9992c2464581f02c04806c0a001),
  (24, 0x9772aa5149d925211d5b9a724e35c13743125ecb996c2c65583f06c0c816c2a041),
  (24, 0xa4544e82ce69a730a094037eaf59e1bb23e6784ea1b234264c720d61862944b084),
  (24, 0xa5546e86cee9b732a0d40b7faf79e5bba3f67a4ee1ba35266c760de1962b44f08c),
  (28, 0x8f31ca334598a512a21b696c4d59a4b42674ccca59462684ac9311e2240e81a02503405006006),
  (28, 0x9732ca5349992522a41ba9744e59c4b826f4dccc59862e85acb315e2a41e83a0650b415026046),
  (28, 0xa4344682cf69c535660c11802fd5f33d278aec4f99e33a2710db1a1326388690c316a29049882),
  (28, 0xa5346686cfe9d537664c19812ff5f73da79aee4fd9eb3b2730df1a93363a86d0cb17a2b04d88a),
  (35, 0x11f638c698cb176294466d2d8dadb51692d199a25c4aa9352223c466888a514627c4c8951252220f01a82d04807009802),
  (35, 0x12f658ca994b27649486752e8dcdb91712e19ba29c52aa354227c4e6988c51862fc5c8b51652a21f03a86d0c817029842),
  (35, 0x1486895069e738e6acc6827019fa3e27a4f05da3055e6b8968ac1568a88fb1e53a2710da1a2322394698c21622844a082),
  (35, 0x14a68d50e9f73ae6ecce837039fe3ea7b4f25de30d5f6ba96cac9578aa8ff1ed3b2730de1aa3323b46d8ca1722a44e08a),
  (40, 0x8f51ce36c648b715a254456dcd89acb55694d119f3314b6945262464728c915a242925149f13225a48c8c9160780d81582103c05406003),
  (40, 0x9752ce56ca493725a4548575ce89ccb95714e11bf371536a45462864f29c935a64312614bf1722da58cac9560f81d8358610bc15426043),
  (20, 0xa294167a4e380afc5f2bd25ecb916b2c13c4758e11b51a230c588a6),
  (20, 0xa394367e4eb81afe5f6bda5fcbb16f2c93d4778e51bd1b232c5c8ae),
  (30, 0x238c6e8c917228c4c6c4d75a8b49684ce52924d4828e5192292884ec9912a2484681a82a04c0780a80e),
  (30, 0x258cae94927248c8c744e75c8b89704de54928d5029e5392693085ecb916a2c85683a86a0cc1782a84e),
  (25, 0x526a233d272cd582b009f0bd3786c15792d1586accf99e43846d8d30e21aa2d852094),
  (25, 0x52ea333f276cdd83b029f4bdb796c357d2d9596aecfd9ec3946f8d70ea1ba2f85609c),
  (35, 0x11f23ac6c8c7146254426d8d95ae353682ce9992594a692523232458890a714427c4c49291b2260e81b02a04a05004801),
  (35, 0x12f25acac94724645482758e95ce393702de9b9299526a25432724d8990c71842fc5c4b295b2a61e83b06a0ca15024841),
  (35, 0x148e8ad059e338e69cc6827015fabe17a6f0ddb3065e6b8d692c656ca94f89e43a8714d89a13243946b0c61682944a883),
  (35, 0x14ae8ed0d9f33ae6dcce837035febe97b6f2ddf30e5f6bad6d2ce57cab4fc9ec3b8734dc9a93343b46f0ce1782b44e88b)]

def columns (i : ℕ) : ℕ :=
  let c := compressedColumns[i]?.getD (0,0)
  expandColumn c.1 c.2

def inverse : Array ℕ := #[0x50024f2a00c1463685e9b428bc416de36ab0c49d69e06d1741554c5d7252c66542dd52244162863cf2056440243c6d76db46c267140018d41094b10aca23b03631824a02,
  0x1171b4bc954aa46b3a5386070d6e3a24f00ae2893027ae05826aa047a1c64c0e00a75858404601c0a1002125b8376bb60b882168880800636b4a66031c09282d93255498,
  0x2006b9cd01458b2a4e121aca34b64ac11584a252b554620c8ba16462568a45a1815324680275876cb40a25622c268d8a062a62a094705d6351e09b1508184421a87a944a,
  0x20d82f43ac84dd61d62152921d69af46ee77163375573111824e8c4ce8921b286367050c4c5075359d048ccca4560e5580f56094a42065a046b7480289a94c1706398040,
  0x6120152d1d55b896b0cd4b78217468a80a9626cb314a3314c0910859916e9ce8a32405cc00191b2102143885a4158a8ec4f08064d62022c906021201224b3808a339b41a,
  0x216a44a14946a65d333185ceeb6aba9a266d510ad5a19a16dd48d822958a985bc02ab050080e6682940e6393746d68749982a19da2685894350cb40ed54d8868660354a4,
  0x2055ac9a564da7108628d537158d51520b0ec5b3c40a1809d03624474ed2d98822a471cc3342c4565c030999d01183c15af14202dba04caac41a1b0459039414239838a2,
  0x20140f5974ae8adcb5660ab09560749473aac76e74679611a2640c20768766a003380d9028e2a841030da046c0434d71d8a1a0c9836c02e16a286202237358290812125e,
  0x305abb115312c32bb46c5582b26d8d018d0e20741092b314345acc6b5c8d4ced4018a63018868b62820a6b84603a765602c5029589405b63ae2ce605bcf598590629dc95,
  0x41ad193444854044461bb38a34568e0356b6a371484c4a0c8b585839a3b9b78c01dba2543c5a29e37614dca9d43390ab1c2ba03c415426c9d21523091caa501386b6bb0b,
  0x31686dea9948265a2d3a950b6ae0118c8231d6d6b6ace31ad745004163263024415249980b0094daae14808b784828a15630a329730865b20613b5065076704b34b75a83,
  0x405dad6c760cd61e4db002632592934213d8008cc4d6a300cd314466a58db20e60cd9d304a8344d0f010c784901691d749b5a0e4f0cc450b9152f61b57a9480a46b0a005,
  0x102c2e30182099a6976c1cd931abace366ce1666ab196916840e103590820b0d409165584b4cd831220a06e590670c55691840825a7850f06f2134155d24344518d82b6b,
  0x4174673c19d765992ebb24d1c785d339053b02a32925031366d5ac057449c072a1ea35c4562cd4b904049a1290218b15458d825924c03a7645ac6119a88a58374c070653,
  0x503420c7462c1c505494e84f20ca0a42d52d4c592f1d8c034c32846355746622a0a79cc012d4820165055216d833125858ee2204e2244474b9c8180ddb323065b2c286c0,
  0xb34ccc2c6b64f06a80a5c1ba0d80c549b99b4a6d2c4a1aa228881ca594444421328ed8142cc6ab491691418c30a34d297180ac55881ccb89ac5416a648c809112b2356,
  0x50756c348609b070ab22d42eebb3580cf029e64ec69d681926b26042202ed4166003a3c018e45914c1173d6500624136b746235caed44b216361561022e9c816424d18ee,
  0x515e0a84a568d62988ea53aee15e2dd54b1211ad8a849d1b608928472b542d50c2a2ee081534c53928106559884a5251e002224cf184355e28c999074922d829606d8a76,
  0x30c06f151132868cd36a64d1da44aaeb3575e0a14dd2160ae048c4074d2c0744233d0d900c8d852bb61946e144258e6769a8c13719ac12ca27222418a653ac55084e1818,
  0x604a38bc680f454375684e2f3148a11752c4a890cf1b01186905b86711b868b100e868d8550d2187730f0bb1b82493d62c2a8237128422910f6c8c15a80a645194613cf3,
  0x50d40d6cd8c29cc60258154ee4107a2ae4ad4ae0c6a38204d52b544d844ee61ba14c2b80471b8d9c2d1a876a740929acca1c601b95ac0884119cc4008ab0d40b0089598d,
  0x401e8da048aa5c827b409ca62cd8ab323655e7305230830d4119d016287936f281e421c06724b2c1190a0323301b8917372063060d283258144cc5056a1e4c0acb6a341c,
  0x118ad2e06324401997307430c44d4dd4b381e70390a7350eb355a864853654e582d4032c36c210a36d02d064886653435cc00044e978128e426c8b106312840cd6284b68,
  0x50f540314679bcb0cf2114a2e4336406f099e08e4699a809a962404053d44125a016501432f0122d51173d65006244b6b746c03105504936bac294161430c429b20d4c30,
  0x601eb451437ad0984d918a933cdd700658d6b6e3874ab00695912048dbd2942d606461486cc285d19919d7960062d42a9ca2c115a4006b65b4b81316d0d1745746c6ca22,
  0x404000eaae550973c89c5b1a2603411d0aba195ea62b291511b038295079055ba08080d0368265daf006b91eb866d5b70a1d40d09b84301dc15c1b122109442b9e6ae25b,
  0x10616c2ac48527606a6b75acc3a2b8036081449c88bb480ce946003d1d0d4a8040072a805c55c1912006286900106dcecae9408210504aa54b64ee14668b9851964ec51c,
  0x31618a5bb00dacc520b12355d9a058c1890e1c88adcd4415bb0e6c010ad0c355a2208b54600289c025158cdccc0543273ca5415a8950356622dd6c0c4c8ca04a61d2669c,
  0x50ca4350120d4514d84950b2ed492ae985a00cda6ec4660acd6d244586944620034016c808514f1a8205994344344321014a623b015010a4a3069a1159b0d81370d9aba2,
  0x41ab45491b01ed1e4c62582e2d2daa2d442c040b226172146bac5418f62ab60441048e641a29769c0c14dd017436e1869b65a2549884270daa68f219cc904857a905552c,
  0x1103b8d9ae8180d3235c2650464d4e1c1545555b20964015c3a0305b9caea8cc60c8b2742d5002417518174b0c60a166eb0a606394543ca92258db16ed80781c4e863690,
  0x10ccd3690a30bcad8cc016973c8999a2ce8c2018122ad404616ca0555054c28bc2d38a880809b2866c16871c40552a24b650a30a6d900b595690db0e26916c36f29296ec,
  0x602ccd6975844823469d6e441c4825eaa10ad05aaa4180192493103a1b2e4401a16c1e9447a9c7024a1a8b86980428af552b425173581469760868169d2b2c40e97b2736,
  0x633b3b252a8aae42c151644266b2310d494d816b4a6a0044a64c00036d5cf5a31081cc02e2b2c386098c63a008952aedb1803682545973d6ecc302ca714039a16d6283,
  0x2121142b2c97299009d6713241432a0809a9ca0d3241640a914954429d6a6b1520b2a99066d89a90f116b062286aed286ca88129a23008ab0da2a6042271685789942989,
  0x6069a9bc1e664c436a458ca29318d0d05b6ac0318c154e09959aa0201b99eb23a35144386571a6588602a36528101bacccc0003744d06519da34da15d2eaa40c594e1ba8,
  0x415121a1aead30c930641bb95804d1d7757564e070c2b61346ee303603c6864a6198a1544b6b84242309198c085a6065061ea15521503801cc077003318c286d1d6b5229,
  0x1081b667678d332d323046696ae19114c6b125645874e110072d026e661dd3220d8aa2c1a12aa3b20083b64583d05c1a535215a0ec8438902990601acae202d1d7accd3,
  0x20920eec5eb2d833b842d5d507889b4a238b669355da74032cac506699b6d42081cb48a866d8d70af50b40ac801416d9b3658123b1785adc432a94154053d82a65a922cb,
  0x31ae633160cb63b06e62897905084048e635b7859a5c69100346883635a332f22248762046641324281556ec6c048c548170a0016b4c0a99a0324112eb0448394b904710,
  0x21990dd259c5a5a466d0aa440311c2900a99044241d6730e22de782acd3a068ac11a1e38002c749b24103740b844acad2426c22d824c330d26586909450e08525a26e6ae,
  0x602b5689450c981c1a2619644612431ab3b22650d2b42a114028445556385d2a221bb21454e0b0a4ec00da1358421e2ab164a0a0838021b34439b41816c3a02c4d6d40ce,
  0x50a87a059420ac200a9dadc1e4e391906a26611dcd517610c1b3384bacb0ec5920836a506b51d9070312390b6c512b2c9dae62b5a6780a991ad78104ea9c442488776908,
  0x416c32c0e51215828613309ad268b1306321a5188e0b0c106c94145264ceb755408623503614c52100162506404c9b525cc9c1130b0011308592cd15b4a0184368d11399,
  0x116d09386480058d41dd2161408e319ace329d4642e72012448d14499c233c5da000a6042624db263415eab5102831584833c2c0c4c0463554e815096c09186d8100a92b,
  0x204285c99558d6c8b063158c9209513cacb865a695cd300d0304880d3499099a811235204594bb6635004d0a043cd2b0d48b014c19983d216243541a5736580429d2d500,
  0x3604644e0b29425638845142914023a42c664555486d116008c420e32012dca36b3494094c63111d1199b4a4304b5a6d2b81690eb419a38231361622646838d8682959,
  0x2133273b21b7536381a4640f5133d4ab48968263d938d60cd220b44a43c5a64322201cd0326476852416eaa1284816aa97a840d84bcc62658288280d22db80606206e123,
  0x50619adce300242e4854a4088615d4029486072ba1861b00862870046a9b272802e65b0c185e54c0891144f5083662cc5385c1c64a2c2c4b6e999c1b485004682145bc9d,
  0x31729a417187412b8e45949ad11c10b5ada4926659997108639e643b494d94ca42e124805931a016991986a67028640ed51182926a34210862e7800ea50bc414e98e3132,
  0x6000aea5a2718011c6da893b3041b5da6b5b598ab33565025340880ad432a3738280c05863add4eb70161d8a88121ddb20b162c0c9d468cd4f07b40414036c4ca631b419,
  0x314a71225e40c8f6858322d1d48b9a231c9aba6e79b76a14051d345c4c50c1124112091810ce389b011234d0746da1995aee61d2885048a195966410ad61a04535c16641,
  0x616b0f0196d26634063a4d17306ba6e2252d4bb64b092e10ba8cc41751980606c3605ab4535cad1d4d0833ac443b62009954206276785adc3050e01a08e66449051694c9,
  0x21b588a82d3ab8ab5835a8c110f6211842100c654938d905b542b8634d8ce6a3c0edb698228bcd00f01a6684b860b054d809603d0a7840e6a9bb11170a9d3864953b5091,
  0x60407aa8a2518411bad809d334414dd2ab8f524a3335250ed4686820a1380cc142ea5324077174ec5a161d8a8822b02ad358a26c72783b2ed4e8830a070a684c8ba03a88,
  0x419e0da6085a54c263441c3a22d8c73d76b1e570b6370319c209b0339634b94a61a3ae444c6ca854240a0323304098722aedc0bb2b004a4d9460e00288d0501034710498,
  0x10544c8ae9d5934bb1cd7280ccd4851a5a2ab6890480d105cceb982b7351921240d218c43d4e2f2c6a144c53b8405110358c01a545d45bb5cb081510ccb58c500425b50b,
  0x216119081a97279643162c351ca16a2cf4a5e2d22d0662111266b45743d5cb2e41214b9002c83746d00c1aa674612c54b6aa2150b000347405196418b6dd2440de842ab5,
  0x20eb0a9b2085680101aa2a911c28c9d91bc6b998995585082d8488145d5a14c422e19ac4111900cc0805089588482394c05da18a268438b6a0a4ee10bc2b3416046c22ad,
  0x1161a027045920e0da633518c662980660014adc20b7481365a6402c5b2d4a80801b9eb4422828a42b062869001c10c3180a408210502a34d55005118544801d8800ccad,
  0x508a3356d2414194c841502eed09bae785800a1a8ac02610c435a40619aa2c4d2312496428c64f60090599434432ca71cca3c36066281c6088dcc0174ac6d428d6283806,
  0x315eb8cc6a4059538e29a569d8d9a51762994082b5e22118254958045a668ce0c0d074046a75cb509b0090edb84808390c4d82a965780b70ace69c144776ac381e6a60a4,
  0x18a6d9a4d91c52a5a1d4588084e8330a6d5444d4c501b0a18ad1034dc12421d019289cc428ddacc62156c2e3002e3c019ab410c050024a13b09290f22c0182aa4813774,
  0x10de6a11b6a758f5a4597008c49b48c98130029688d22c095b314c2989645428a24b4864151211109e0d3a42cc4b360eb30542a343d43d0c6c37420eb6d2985b2143699d,
  0x20cad321360988b4d5581d25b336d261427733317145620cd0d42c008622cd2340a85d38095c6eb1200dc904946671174c8122b9815856aacf58dc1b4762804974646d0e,
  0x2035ccbab473284428a452d6d622c666b2cdb0dd580c6d02ed017840364c077261a84c88064d36a2dc0daa5b1820e178dd9ac09695640cd1525ca61524a0540a5d42862b,
  0x306685c602561229d6e4364a030b912a992dd749da13300216464848dc25065882e4f6083342ad31290258a5703c5174360a22a22634524c69580b06c498a460b5d09b6e,
  0x512adac34980125234d5b579223488e993884d5589ab081aa695c434e44f4d49206372b414c6275b190a53b6146688c608e681921a9849044db0c6092a53c012ce5a009b,
  0x30597124827644556cbd905a0b1b9035abb61984b8e153090b680c109a5adb12a1cc1838109111cb40184b24843419cf64286147633018e6295d61175a68844711bb404c,
  0x6094a0bb521722348646f3af54c39b24ed46b218121c4e0d882d0455818cd161818744980b88850da109c194803bb151661861d1a3d84d1449286501ea23b812763908dc,
  0x409a1214b5795245b9c28a72885a3a2d8885e9a98e211117518d7858a20258b6a10154940965b767130a3b10c0071a510998621074a0309a21b2680a6d4bd44b59498b6b,
  0x6076555bb0ba403165827639e58a874b153824642f526e12202d6444b168d570209409a06b29b4a8f21a489d8c35816a0d160044f22c2db3a0878909caf014579c381912,
  0x50a8a04c98184350d5c130d2506d289119292169368cf007446d341cc034466bc02cd6b0249e97511001496158032c6669b5010a19103b8b162c331a96321430e858baae,
  0x316428d26480931286c3b5644d0e915ae62950da00d3640aa2b5300c52585b590212039812c1250d95000689741a53d0030361ddb2342b35746556056d11440301b06c8c,
  0x114491805940dd4a82e4adaf4c587a4313c618c338830c098150a040413913ac82042d385a1d54870d0217129058dba15cd083410b381340a9c0ca0a354594517309dd15,
  0x4052754a430e4c632a24ed68203218a854b5a29b61825e09d0f5083c932c16842212159052508aa4f41a5cd98c54ce4ae8f5a09b08706d3474e3b40217823869590d066d,
  0x40c3758c8e201a49235008d5e49aab42d3af6cacaca8681152320033959aaa3480e0340046450ea79602d96ec8006b2d635960daf5ac3664c85210029245c44ae9d32719,
  0x2069a7364dcc9475ae9c9d90cc4e682ba26b3712ca42a8068900a40222a8a546015009b423b22d53ae134d60b01334a1e0a641d41c1010cb8eb74911a5886c21528f6c5e,
  0x40b2acbcc4844c7123697485387631990c6506f36b32450b0548d858b1d8b74e82ea064c692e0f60ad0216314034b0c6b62321494dc028a540e892161399001869113a83,
  0x50210f101a019b8237041c1a03356d93724d42750a2b690b2d36c407a29a8d6821c615cc252c50e56404a8d37822402aac36a2a992785460d92196096b56b46acda6b312,
  0x211384c904772a9436592246b8e9743b4469b54a1916740a10e4245d11cf3adb415852c41c33b08b251a28366043a588069980a774606d4488e46e08a2686c0a032c3a0b,
  0x10756ad25a2c13362d44464abcf36d96c112a2d876b8ae048695841c5a0f4d4481b48a8c68a694061916c864981531b60cc823151a4030640e49980414205838a38a2593,
  0x12301280b90ab633a1a15005b6ec4a40baf45700923210b30c3b004a2d94cab40e79d103b5662291313692d98245d29d8b46067536c28e4d034911b60b5d0412a3404dd,
  0x318d01548b2d181228a6254846e54cb5232922138111501888ca28664a175c808339214c1564a869a818d41c8864701528d9206cf2b011b5aecb90124142744a638a3190,
  0x54af27137b175c34ac036806d532ec0dd21153343136172d43445c95406731032512b818c66ed3b60e5a1d443a4d90e0b02146dd280cadd20d3212616a00422a0ca8a1,
  0x102b09bb4a4ee9122c8733d0c569933d0e3216e20899230a01043002b0831c9d81ac60842ce811c4f21b1658306b7124bc28818015504782a21ada012644981a0588a70a,
  0x5054a964d88a9d86d65a550aeb502a2964cd40e012a0021adca3b41d036ec689613946681614d4855d1a876a740aca71d65681a34a006b86c887431a1969d824489ae8cc,
  0x40680b805808c0480180980640b407801400806404800c82e8c034658040e4204272982091206c1e0000000062e64a26aca0d296781156db530508d455142da62052a4,
  0x2b14d66c50e523335044c0052ab5123239e2ec50488912590c582ba3400905c098b3a85733cdc25311a422b8169b9ac26e61840400611c72088518d62a10020dd304f2,
  0x5194816918629ac68a5a1572e6908624642d46e012a70201d8cb1430706ec689c110653855842de3741a876a743403ab31a281a34a002a5291825b06ed86d0312e2cc4c2,
  0x21b580a76d76b32b883468d11c36851842c406e50d3d1905b542b82783da60eb208263b036ee8987661a6684b840558e335c209199d43733052b480642322c009150e2b2,
  0x35a267b2563c5551e4424c0c3164c3598ab272d42c64066842cc541b84c2d3420223481d31a505030a9211cc2d8b90b56d02216b844b8a09096603249c1454f649a0f4,
  0x41754ed421a334c9da059d4621b485db23d949514a4495050082881464106d71c2b06980139b6ac0f40dcb2888696c46a511609783781c5d45cd69009b024c6ad0d0b0ab,
  0x10547889a999980b39c2f2c8c61429185a16b5093887910f45733824f42887692091a5480c85765091144c53b86d28c99d1862d8a3ac4421a221180e5b6e9036e3101c5e,
  0x5161409cabb6215b9a8151b2e4a5491b6a1756334edd310f0186b867aa731b98409a5e8860480e452b095348b863518ced73634af6843229b1d84b155d29d00b48c09da1,
  0x1000195cdd9a0aeec52af6b8c386ae209464a6358cc6da01ac8074480451aad9413ccd284110a0ed9b09e27574098e7a38dac0dca0ac271b0b49280ab35984080bb51aa2,
  0x21004636739484ddc2412d851a0528c161394d6b0d16f40943886c304002992ea23c0dcc1574998c9e1354abcc2c66c930d5c2c2c4ac341858492b1a4908206829b8b561,
  0x10c039539d86002ed520b6d4c4861a2854b0a73580cd1a01ac8074068951eb85012859105a602093a509e27574286e30126d813136283ad30249281588f5946996871311,
  0x60cc919cc389272a7a271c16a35d580c334102230d956e1880526862f100e796023121b04828d513400859a5b82476689451219d2808694a54cc2117245ea408606356dc,
  0x1044d20cb0766194b2ba4ca3336e72d9824c392899858a1abb53903145d854750221947406b0496852186cb66c52ca61c8cdc01d10486b580d536e0d0d1c6c3c0495d9b4,
  0x311e544a8a58e2f120a4689a9d04c31d2ed2d4e071da8a06c633802a72dad349c26b040c0c74b2e17002a9a94810e35a9c08a3161c604c6d2de8f21403857052eab9d720,
  0x2122b66c483a59550a9a6864e118b5ba551239b27726d8023b92b8576b6ac962222960986b1e71d1951819153415836f434363624e4c36700d323510b662403cf353429a,
  0x213312228086415e2e2b1b96461aac01a3d2b8d290261a0a69aec46b665a1a9ca014eba42bad36d2ab0e40b1544182141902032a294c375e58c1ab0a1a33c82700606b71,
  0x30a6ccb5316f4a24cd0b3116dda6ceb1ae99928d71aa0a02b7214832266440cda19341506a6d182ced01d385681d014dbcd80084649806c41a330506ab556850880ee70c,
  0x315e24d2a82809b404302e32486808a644b2e89a5ad254072d4b0441ad9b581c2302e8000a85cdcd4e1013ad441225c8099a02e0d3a00732a10d411b5b8284504a51330a,
  0x20ab604b1c2c56d19090a15452ce601c6236e4c648b8691887918003880f6242c018de101dac4eca6c00c3b05812dca2c514a16813884674d9481304462da814db249c26,
  0x204226a156734c4a783665309352b6062a9595312dccd019d170a03a9bb896e380665c0c6adc3b0a43145593cc019439d10cc1c72270268a65cb92083d75804151c332e4,
  0x20b4d064dec6356c6dcce14a529375145d10e8cd35db0c0e922d504c84b438d6c108dad402a953474e052a35a05b4432ca3601c5a6b04c84189b18195583c86884483cec,
  0x30ce941746d81919d9e36c0047aad916b1ad3d6d49108602dc6c28006a576995a24adca8234ca6d9a50ac4b4a066356734f160d55b18254e0b0d7605d28e8432d5a197ab,
  0x61086ce651d9116519a919086d146d3c03daac2b78e40c0d559c2c053014114021ad218c5bb5305c0d0da4b2204754b1021dc1c9a3cc081b025109014bad881288ae1b13,
  0x512977496bc16203b0d16621e02c4550a889d24c9ae6e80a2b0d58556ca0b470211734586212182b0509954ca031b265b37541548ed43001ac4cda146d0dc83c596b1219,
  0x3062926b951b1343931c63d1853402902bd4b2f380852104c035d41a1238e2402082e34c02026ca0ec19e4c8202a35aecc90c2012b0444a175801c1b166ec42a934161b2,
  0x60822856845b4c3062459289015e7097592b3396528750130220384aa3a61cd8010419a04b71c9ed06195143640c036986c2a214e4d84698355a2e1258916430ab4558a6,
  0x8d4ed6d0d81832e4853750c49012a9bac3019b133190f6d30142d8a102a54205823541252d744e20dd65030590116631d80e2d37834302d321502423104138a821769,
  0x112c4e0c2c5152c18700414cb98571974ad5877570c18a05eb327840818e970d832c58444175a6a72a1a94ea305c1299812ba21c72643c25b95852120ad50c1094095965,
  0x104ac34ad182e98a3267526aece9583d845a21832cd0941662f5a017b08ec30a61976bd0057465ecf211314b2c48b3b997aac1250a2820c9991228108a1a445c9e11b02c,
  0x202c3137b6b653a452252e0864b237661bcc91086cea4009615e54279e4c9a4dc05920a81d0b71204c0b3458981632b0d0ec21564dd8350dbae4a309b8948c67602dea24,
  0x403400b66ba8019e4f69a49266dd78868a95d78948db960ad15c14135ccda51c80c4f3845ae665101d0c32ad3441ae633151624084786a894d65340810032811892c06ee,
  0x20c03a3373b4831d4e466d611d0584cd212d436ba913b40647602c25741a3b11c2004068534979c9551354abcc22c353574222606d50044a8e0d6e1a4908205300b1e4e5,
  0x50143560188295463659558aeb10b623a40141a046a54211561b3454458a4919a14c2b80274b6690d01a876a74269391d65602d6a8d42d6d44018b06ed86d0449a45c135,
  0x2b84dd6c90e7a34b5984380d2a11113211e3ac4846490f5ce41858b404e6e400daed4428541861ae11a422b82475a05ca1831bb1506d33803cc118d62a1058eed3575e,
  0x11618c24440120a08268f534c762d40220b9471c8cb908196a6ec03db4dac4c8604964381595a56b1d062869005add69b0b60154a6ac44ee66c62c09212e880421ab1d29,
  0x315e34c32a345d13aa24a595d319051aa2d14a8221e9211529211858d88b0a5000a2ae80646b2ee6490090edb866e80724f221e440840041882ad8144776ac49a9d48cc1,
  0x5054a16b985a9c4682531586ec904e2d64554a602aa80204d52b5468ea1443612124d250276c2349a51a876a744a5dd1d656a3390650085671bc560f4214c816f43ab583,
  0x109e0a13b6775275645d3010cb5b58c4c1980c9624db6c095b314c0b4128b20dc21d82001cb1a31ad20d3a42cc6d91249a910304125060f599d6d40652848402834a6d62,
  0x60de48548302da186d968a633add78055856bda3274330131681003783854ac12051b4300d117ab24519d79600222b71351660508628644e74eb8616d0d17417ad3865b1,
  0x213580a06d4eb46b1831285918761511028c0665b535990f3a0a5827b235d3b2a0ab44001cce7b0c151a6684b82d21c280b5209199d42093d7230011195620312adb0c2c,
  0xa19928d91cb2a361905c8074e9336266d404d44511b169b5dd02b25a4e92061e9688057a20ccc62156c2e3020eb95e3066295b250642bb22b130f22c0185ac9c4d7b2,
  0x614a6cbaa8a74d8341600e473508351c1210a7102b1d0105e18d582d46853475408cdc10555e21ea010f0bb1b823a38aeb0b60a15d502b756ab5210d45b46c3125d2b64c,
  0x1014b489a915958b09c9b274c354d9131a4ab209988d91154a03b8419c2d343400cd6bac48a1214ca8144c53b860b56ea9524142ee784931cc26d016b184886c98891892,
  0x14732893631b1c18a8436c05158ae84d9a1913343db60aaa93641959326ce9032512b86b168b5b080e5a1d4407121a972460e44eac420aadcb4e0728150c578d1ad459,
  0xa1d2c4a63aa8b10942462007a3d9d393a8aa26ac682d1b4dae6856e4bb21a6229a9e10581d081c8118b63388018b4044f560256884251dc96d33132671100a5b0446d6,
  0x50d21b1352935a2c67670a86cb25b6ba5ba1a449d4912c182d4bc064b5b9ac6362bb31d8658d2abc241225b34c47b58255292314acd00aab9aed0d01da75844446530866,
  0x10a3846aac6d0cd601ac1969b9096d802436a024e110d166ad4c45d04cd8b606250441816aa418a2c0a050eb02ca57347552262a1045850d4401311548e882b6199326b,
  0x102ae90ae969a31261a90a8c41c6f0c1985e52aa0e65c111124880b05c4d311210cde883093381389174140b4372a3420c6a2486140460a146246081b217825adb9a445,
  0x506a2252ce6064ad59009ed348aeda97b34812868e570e053c680c341c340b8b231d8a5440502d38c915a8890c125201c232434753943904c268ae041080140d6b2656f2,
  0x6090082ba5c190561b6b36340c5b0353a05ab60ab614951b0009643ae1c2598e623168b05729b132940a1d6684116339669562b6a5001d5bb5b6c304201ad06b2d64435d,
  0x105b5204d8c2877021081b310541cdda662558e0454b551904482c04b410cb6220d74d70199c8db3610ec905d03a4a39c2816108d9045348715b0e0ed82bd442b07242aa,
  0x2196469b88d1eda4604688a84930230a8e4c8a84309a551596eb7418400ce96a036c713454d429651a1a5ca2140ca021c553a02a590c52c16a38a911d330a8442126e32d,
  0x208d9159348dc850308d4dd02c6c109ac1990ba802104d1b5a101018f4b91c2ec0581648079e2564e11b2c680c02a18911b4036b1240228a521c8602cb99403d89a9b70e,
  0x61b3a5a98c92d6d514cb600322d2a2caae209da451c9b1033d55984d1c66ab330197ab2430a366b6120d0cd97028456f536d8030e38066da95c9a5023440543c0504e294,
  0x218d336629da0ae6d5c89109249e4ab4934db664a71a9e1b6434d061b10e34a4834071b850ca34b7830c8114644b7416e71920d8528024547895a80ad7888c015b9ad414,
  0x41a0a330ad6ddc53d75792151bab2e551a4e127622dc58116c8eb0182a2a582aa10041c424aab42a2c175409d85cc3ac0d6aa2eb6e74461a990896095760305ccc562c23,
  0x40943440ab38291c7ae459aab28d0028e0cd33455aa10d0f3a157826ce09c262033ac8a03522d8d6d1145c032c57b4b0cd02c2b391ac1c6aa55baa0569196434e25acc98,
  0x9e65ab162ce16d4656b040cc8c85296b9820695553691408ac18306d18b0c50052904c4553a98911184d82ac6063d9965881935110486b904cf51936e4981b4b7368a6,
  0x61a5870d29a0e84ca69706470683cb3d634297360110dc0b0cecc8516258133160275dc06b8671e250008183644ae974d081804b75b45112a95d750c85b23460355ae75c,
  0x311029a40450daf68c558a402176cc8a71786898a59a5c18518e5067493b6c6540b0a46c2cf2025d630cca7684485b0dcc732140b304352a9b00b20aa60850482599d8de,
  0x111255a2adc42421a1152642ecd8736ad3755c74026b360da05d0858352f20edc0d28cd4200ca4e38a060609640ae848c924605835d427b312240e19976d7850541942cc,
  0x606a68bc74ac4363b92600b64ccbcd06f5563b1376c36c0e44a88c0816b8d719c20555084664b6b82b12daf2ac5b6386b04002b081244a2cb5cbaa031202945a2c595873,
  0x504b3104a23548508c4b9398c03011058195318659a55e091b521802b0c732ad220753444219c2e90d0b00a50c08412624422248047035434c42701591414462e825ab18,
  0x40b379d6e4242d6658361c06d064225a8c083c8210501a080ad42852e4cf18c9622d02701460cf42c410c451c05291648c9520d255b00212cd85a8060ac6800d80045159,
  0x615d3160035564442f045c744db5001aaa360781b211240d279674305a94840120a8c33847a2769181004280cc051db6bc04012d6aa81010ab6bae0f6859642b4a2735b6,
  0x20409233732c809d6a442db9154568c6e151492b291db4034b00cc0a19ccc292622959b409880106281354abcc4c41a29861c2c2c4ac69ac8553040f03ab2c6474b56788,
  0x10a8d948d85c86a02198550014ecb36a6854acd045d1b169b5dd05d0016a03361e9688008ec100089156c2e30334555e30601d094784982403adc0931b1002d6059b492,
  0x20e1d1045adb2596ab1c6c4919210e247401e0524503620b1b9e342d13d10cda6163852c5b206926920c1aa6744c4339c2e4c1b30e780da2b752911645962854568ea042,
  0x6040a6a562318ad196d3898f3601d5d62b23598a4f30a50ed468685b8e57618842ea532428c03167ab161d8a885d9b3b20b1a26c72782c192639601b31ad745944874518,
  0x600066ada23181516ed6897b304139db2b3b5b4ac33ae511d090a86b9e775006c2956c7025726d8408161d8a88195d5b20b14139148459b06a94ed0a070a683851c024da,
  0x401e05a2c87a5942af475c9226d81734f625ea700a314316c7a17066b1d9564cc1889514206bb2cc760a032330599a41dd9441e051d42d8405c4b50288d050246e511a4d,
  0x301ec4c6aa285113ce266541d019751b62854882ade8e10f229978456a50a68240b71bb456ddab54600090edb86463a724f221e44084431387640c00ab8ca434b5112972,
  0x19e653c5945580e26bd01740b5c962dac4b50d9641c520b3cb1d43c4cd6b686414a48a059719b10da07480c744a5a8547440111b5504cde492d6d0cd98e0c6a65b4b64e,
  0x1a10eca66d6a931654b86b80aa335da9388a5a664662d14c34e285b68c9282ec2862ad85d3541124d18b6338867a925512820860600669c8d93ad180a8e082648c4138d,
  0x30abb866050b61a876c361d1d9ae4c04e85b50d555a51806c01ca05d09823755c0054ea00413c851ad0eeacb00684a528930c18630d46c160863060a36e1ac0d4488dd55,
  0x60e135e04950a48a4027089b36e4b335864003a9372a9300ab5650679b32c08a41b4b098205ccb034a12c585301096714cc261b11384035b39407508e4d86c5d2235e502,
  0x2100b634f34c849d36422d191105acc961d948eb2917740c4c28ac44981a5aa3a23c0dcc64d84f4d1a1354abcc3a43398c2e00d8b100164438052606ad5d34058b78b561,
  0x506b6a233174640d391216d2ea2cc0c71194a64102b654129c0c6c0723b8e2a6a2058e282ab3376986024176cc1735d6ad93006665284654c8e6650d5446c440c981dacb,
  0x30756d88cbc1381ac554e6a1d2f50b331670a09bd58bb300d79ad04409a6d19101d84a283b24b4e5020458f230265682458a80391bac1b59a2c84d0d0553b036c442c44e,
  0x5072cddc261ae8d1a75d8dd717504d3c119546a01a4b2a01c026a4265c15bcf3033322b84cb249e2db04ad738c520435d94d202a9e444ca38d437010e108480babda4b16,
  0x10ed44436639ecf252c1645a88714838357b57aa922a210ad448c420d431917042da4d145356c31574152c10845ba3b36b8ec1aa5b74425b2ae9640621a0d80214183103,
  0x105027014445c99393054a5b24b0db196072991ec80b2112e328b46d3642b486c26610d454e368c4f412859ab03511b534e0a1b47630042ed6302409692e20077065051b,
  0x10618e072b2866845a6da099a14e25a98094212b23600c10c933381dadd02823a1e0e44408483b6c8a0a56620c27b18f2430a009a3d434922ee1690c52190c6b23506b1c]

def columnCheck (i : ℕ) : Prop :=
  if h : i < 184 then columns i = columnPack params ⟨i,h⟩ else True

def inverseCheck (i : ℕ) : Prop :=
  if i < 170 then
    checkPacked 170 (packedCombination 184 columns (inverse[i]?.getD 0)) i 0 = true
  else True

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch00 : ∀ i : Fin 8, columnCheck (0+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch01 : ∀ i : Fin 8, columnCheck (8+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch02 : ∀ i : Fin 8, columnCheck (16+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch03 : ∀ i : Fin 8, columnCheck (24+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch04 : ∀ i : Fin 8, columnCheck (32+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch05 : ∀ i : Fin 8, columnCheck (40+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch06 : ∀ i : Fin 8, columnCheck (48+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch07 : ∀ i : Fin 8, columnCheck (56+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch08 : ∀ i : Fin 8, columnCheck (64+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch09 : ∀ i : Fin 8, columnCheck (72+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch10 : ∀ i : Fin 8, columnCheck (80+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch11 : ∀ i : Fin 8, columnCheck (88+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch12 : ∀ i : Fin 8, columnCheck (96+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch13 : ∀ i : Fin 8, columnCheck (104+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch14 : ∀ i : Fin 8, columnCheck (112+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch15 : ∀ i : Fin 8, columnCheck (120+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch16 : ∀ i : Fin 8, columnCheck (128+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch17 : ∀ i : Fin 8, columnCheck (136+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch18 : ∀ i : Fin 8, columnCheck (144+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch19 : ∀ i : Fin 8, columnCheck (152+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch20 : ∀ i : Fin 8, columnCheck (160+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch21 : ∀ i : Fin 8, columnCheck (168+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch22 : ∀ i : Fin 8, columnCheck (176+i.val) := by unfold columnCheck; decide +kernel

private theorem columnAll (i : Fin 184) : columnCheck i.val := by
  have hi := i.isLt
  let q := i.val / 8
  let r : Fin 8 := ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩
  have hq : q < 23 := by dsimp [q]; omega
  have e : i.val = 8*q+r.val := by dsimp [q,r]; omega
  rw [e]
  interval_cases q
  · exact columnBatch00 r
  · exact columnBatch01 r
  · exact columnBatch02 r
  · exact columnBatch03 r
  · exact columnBatch04 r
  · exact columnBatch05 r
  · exact columnBatch06 r
  · exact columnBatch07 r
  · exact columnBatch08 r
  · exact columnBatch09 r
  · exact columnBatch10 r
  · exact columnBatch11 r
  · exact columnBatch12 r
  · exact columnBatch13 r
  · exact columnBatch14 r
  · exact columnBatch15 r
  · exact columnBatch16 r
  · exact columnBatch17 r
  · exact columnBatch18 r
  · exact columnBatch19 r
  · exact columnBatch20 r
  · exact columnBatch21 r
  · exact columnBatch22 r

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch00 : ∀ i : Fin 4, inverseCheck (0+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch01 : ∀ i : Fin 4, inverseCheck (4+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch02 : ∀ i : Fin 4, inverseCheck (8+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch03 : ∀ i : Fin 4, inverseCheck (12+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch04 : ∀ i : Fin 4, inverseCheck (16+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch05 : ∀ i : Fin 4, inverseCheck (20+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch06 : ∀ i : Fin 4, inverseCheck (24+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch07 : ∀ i : Fin 4, inverseCheck (28+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch08 : ∀ i : Fin 4, inverseCheck (32+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch09 : ∀ i : Fin 4, inverseCheck (36+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch10 : ∀ i : Fin 4, inverseCheck (40+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch11 : ∀ i : Fin 4, inverseCheck (44+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch12 : ∀ i : Fin 4, inverseCheck (48+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch13 : ∀ i : Fin 4, inverseCheck (52+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch14 : ∀ i : Fin 4, inverseCheck (56+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch15 : ∀ i : Fin 4, inverseCheck (60+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch16 : ∀ i : Fin 4, inverseCheck (64+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch17 : ∀ i : Fin 4, inverseCheck (68+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch18 : ∀ i : Fin 4, inverseCheck (72+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch19 : ∀ i : Fin 4, inverseCheck (76+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch20 : ∀ i : Fin 4, inverseCheck (80+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch21 : ∀ i : Fin 4, inverseCheck (84+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch22 : ∀ i : Fin 4, inverseCheck (88+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch23 : ∀ i : Fin 4, inverseCheck (92+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch24 : ∀ i : Fin 4, inverseCheck (96+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch25 : ∀ i : Fin 4, inverseCheck (100+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch26 : ∀ i : Fin 4, inverseCheck (104+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch27 : ∀ i : Fin 4, inverseCheck (108+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch28 : ∀ i : Fin 4, inverseCheck (112+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch29 : ∀ i : Fin 4, inverseCheck (116+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch30 : ∀ i : Fin 4, inverseCheck (120+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch31 : ∀ i : Fin 4, inverseCheck (124+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch32 : ∀ i : Fin 4, inverseCheck (128+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch33 : ∀ i : Fin 4, inverseCheck (132+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch34 : ∀ i : Fin 4, inverseCheck (136+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch35 : ∀ i : Fin 4, inverseCheck (140+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch36 : ∀ i : Fin 4, inverseCheck (144+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch37 : ∀ i : Fin 4, inverseCheck (148+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch38 : ∀ i : Fin 4, inverseCheck (152+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch39 : ∀ i : Fin 4, inverseCheck (156+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch40 : ∀ i : Fin 4, inverseCheck (160+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch41 : ∀ i : Fin 4, inverseCheck (164+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch42 : ∀ i : Fin 4, inverseCheck (168+i.val) := by unfold inverseCheck; decide +kernel

private theorem inverseAll (i : Fin 170) : inverseCheck i.val := by
  have hi := i.isLt
  let q := i.val / 4
  let r : Fin 4 := ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩
  have hq : q < 43 := by dsimp [q]; omega
  have e : i.val = 4*q+r.val := by dsimp [q,r]; omega
  rw [e]
  interval_cases q
  · exact inverseBatch00 r
  · exact inverseBatch01 r
  · exact inverseBatch02 r
  · exact inverseBatch03 r
  · exact inverseBatch04 r
  · exact inverseBatch05 r
  · exact inverseBatch06 r
  · exact inverseBatch07 r
  · exact inverseBatch08 r
  · exact inverseBatch09 r
  · exact inverseBatch10 r
  · exact inverseBatch11 r
  · exact inverseBatch12 r
  · exact inverseBatch13 r
  · exact inverseBatch14 r
  · exact inverseBatch15 r
  · exact inverseBatch16 r
  · exact inverseBatch17 r
  · exact inverseBatch18 r
  · exact inverseBatch19 r
  · exact inverseBatch20 r
  · exact inverseBatch21 r
  · exact inverseBatch22 r
  · exact inverseBatch23 r
  · exact inverseBatch24 r
  · exact inverseBatch25 r
  · exact inverseBatch26 r
  · exact inverseBatch27 r
  · exact inverseBatch28 r
  · exact inverseBatch29 r
  · exact inverseBatch30 r
  · exact inverseBatch31 r
  · exact inverseBatch32 r
  · exact inverseBatch33 r
  · exact inverseBatch34 r
  · exact inverseBatch35 r
  · exact inverseBatch36 r
  · exact inverseBatch37 r
  · exact inverseBatch38 r
  · exact inverseBatch39 r
  · exact inverseBatch40 r
  · exact inverseBatch41 r
  · exact inverseBatch42 r

theorem border : CriticalTensor.RectBorder 5 7 8 2 16 5 := by
  apply border_of_surj params
  refine certified_surj params columns inverse (by decide) ?_ ?_
  · intro c
    simpa only [columnCheck, dif_pos c.isLt] using columnAll c
  · intro i j
    have h := inverseAll i
    rw [inverseCheck, if_pos i.isLt] at h
    simpa only [zero_add, Fin.ext_iff] using checkPacked_sound h j.isLt

end FriedlandBorderCert.Seed7

/-! Computable certificate for the 8 by 9 base border. -/

namespace FriedlandBorderCert.Seed8

def xData : Array ℕ := #[0x30c2,
  0x4269,
  0x5761,
  0x2d6,
  0xc2d,
  0x3c42,
  0x3b22,
  0x4145,
  0x16ec,
  0x696a,
  0x7a2,
  0x6b34,
  0x242d,
  0x66dd,
  0x2316,
  0x1314,
  0x26e2,
  0x2ade]
def yData : Array ℕ := #[0xa86228,
  0x9a5d11,
  0x60d466,
  0x66d83,
  0x77276c,
  0x91852e,
  0xd8a749,
  0x784796,
  0x64b5d,
  0xcc543,
  0xa958ac,
  0x95ea09,
  0x36d756,
  0x716741,
  0x60ba1c,
  0x78238b,
  0x85e0b3,
  0xa4353]
def zData : Array ℕ := #[0x66db63,
  0x67b3103,
  0x3b1646e,
  0x4785d44,
  0x52187a5,
  0x26ae026,
  0x1d1e772,
  0x6774286,
  0x4858904,
  0x64e3281,
  0x5459cd4,
  0x6ced368,
  0x680c714,
  0x3c98d4e,
  0x661c32b,
  0x6d82c2e,
  0x52a664b,
  0x5cc44b2]
def XData : Array ℕ := #[0x2713,
  0x3853,
  0x1c6a,
  0x4b16,
  0x1649]
def YData : Array ℕ := #[0xb962d8c,
  0x32aa5182,
  0x4b2068e,
  0x15b63236,
  0xcd95345]
def ZData : Array ℕ := #[0xa9b9ab6d,
  0x206c5365,
  0x441b164d,
  0x3575a329,
  0x1ad85638a]

def fromData (a : Array ℕ) (t i : ℕ) : ℕ := digit (a[t]?.getD 0) i

def params : Params 8 9 18 where
  X t i := fromData XData t.val i.val
  Y t j := fromData YData t.val (j.elim Fin.val (fun k => 2+k.val))
  Z t k := fromData ZData t.val (k.elim Fin.val (fun j => 2+j.val))
  x t i := fromData xData t.val i.val
  y t j := fromData yData t.val j.val
  z t k := fromData zData t.val k.val

def compressedColumns : Array (ℕ × ℕ) := #[(38, 0x9692523c458869051f23c4770e61b8350670c61762cc550a2134248450850f21d4370630b41542684107c0d01702303a04407006),
  (38, 0x12ea5549c9191ea354528850f216418810ff1f63d678ced1d2394708dd1b5352694cf193314614be9712dc590af15329a5049f136),
  (38, 0x1c6b856fcdd9b6b656b2d45a7346678cd197326636c4d853025f4bc9752e55b2b55672c3574ad556aa153ca51472834fa9c537266),
  (38, 0x25ecb595d29a4ec959132063f4768d91922f45689710e1d43285508a0d415813015ff3f37d4f95eebd179cf11df3b375ae85cf396),
  (38, 0x2f6de5bbd75ae6dc5b736c6d75a6b39652c7586af75ceb5562ab554aa5545a734d697523a3545686d019fd3d2774e39bb346674c6),
  (55, 0x176ee9d049f73ca75ce59bd35265cc3953285eb3c9786ee5da3aa74ce65c8b7e6eca854f29451ca0d3ea714dc99925a432e85acb115b2aa538a213b266464888460720cc1482403405804801),
  (55, 0x17aef1d4ca874ea99d2da4d47289d0b9732c60f411817005fe3f27dcf85ecb8e70cba5732dc5acb2d62ab956cab92da533786ccd51a333a658c61832f64a49088e1021ec3886c0c417828849),
  (10, 0x2add538530857f2f639670c4c891),
  (10, 0x2b5d638730c5873063b674c548a1),
  (10, 0x2bdd738931058f3163d678c5c8b1),
  (10, 0x2c5d838b3145973263f67cc648c1),
  (10, 0x2cdd938d31859f33641680c6c8d1),
  (10, 0x2d5da38f31c5a734643684c748e1),
  (10, 0x2dddb3913205af35645688c7c8f1),
  (10, 0x2e5dc3933245b73664768cc84901),
  (50, 0x2f15d1b856dad0d93b035d2b2d5596729649c828eb1862ac46869091c23726c8d55a1336644c4581af34a49051922642280cf89e43aa714919152063c8728d118a2d852094),
  (50, 0x2f55d9b956fad4d9bb135f2b6d5d9772b64dc8a8fb1a62ec4e8790b1c637a6d8d75a533e654c6585afb4b49251d22e43282cfc9ec3ba7349591d2163e8768d919a2f85609c),
  (10, 0x2854c17b6e55562622f44c425805),
  (10, 0x2894c97c6e755a26a3044e42980d),
  (10, 0x28d4d17d6e955e2723145042d815),
  (10, 0x2914d97e6eb56227a3245243181d),
  (10, 0x2954e17f6ed56628233454435825),
  (10, 0x2994e9806ef56a28a3445643982d),
  (10, 0x29d4f1816f156e2923545843d835),
  (10, 0x2a14f9826f357229a3645a44183d),
  (10, 0x2a5501836f55762a23745c445845),
  (22, 0x8c9132164087c8f31dc3906c8d31943185f0b41362481c82e04c04c05003),
  (22, 0x124a434768c914a2343c85104a033f47d8f71e4396708b495e2ac50c9d133),
  (22, 0x1bcb736d6d89acb5369cd119cb33654c998f3145f6bc94ca8e50c9cd35263),
  (22, 0x254ca393724a44c838fd1d234c638b515a27444857089e4bbe76ce8dcd393),
  (22, 0x2ecdd3b9770adcdb3b5d692ccd93b1561abf574ab754a7ccee9cd34e654c3),
  (40, 0xbbb7467ecea9c534665cc1955299e53bd76ae99ce3966f8dd54e28b5069d534a6549290cb495e2ac50c9d13323a4441e82a04404405801),
  (40, 0xbdb786a2d32a5546689d099752da094057fafb9f23de718e15722d3596af558aad4b294cd89a633c62cc117b25a484428720d416429849),
  (10, 0x2aed518550997e2f539270c4e891),
  (10, 0x2b6d618750d9863053b274c568a1),
  (10, 0x2bed718951198e3153d278c5e8b1),
  (10, 0x2c6d818b5159963253f27cc668c1),
  (10, 0x2ced918d51999e33541280c6e8d1),
  (10, 0x2d6da18f51d9a634543284c768e1),
  (10, 0x2dedb1915219ae35545288c7e8f1),
  (10, 0x2e6dc1935259b63654728cc86901),
  (40, 0xbad712db5a1b2d616b8d5494324e40c768c314a234236e4d99a9345664c918aaf64888d5122134087c4f19c522c4107b0e11ac31458894),
  (40, 0xbbd732df5a9b3d636bcd5c95326e44c7e8d316a2742b6f4db9ad34d674cb18eafe4988f51621b4187e4f59cd23c4307f0e91bc3345c89c),
  (5, 0x4c67229889a006),
  (5, 0x4ce7329a89e00e),
  (5, 0x4d67429c8a2016),
  (5, 0x4de7529e8a601e),
  (5, 0x4e6762a08aa026),
  (5, 0x4ee772a28ae02e),
  (5, 0x4f6782a48b2036),
  (5, 0x4fe792a68b603e),
  (5, 0x5067a2a88ba046),
  (30, 0x9492523c4487e0f61da3906e0d6198318558a113424c4487c0dc1982c8530921181982103205806006),
  (30, 0x12ca5549c9091622643a851062063f87d8ed9d139470cdc9ac33c658c49832f25d8b19512925189e136),
  (30, 0x1c4b856fcdc9ae35669ad119e336658c9985b015f4bcd74adc59cb195cab3552a9949a814f29d936266),
  (30, 0x25ccb595d28a464868fb1d2364668b915a1dc3185508e0cc0c7fcfd9f4be37b2f59e1bb1752e99ce396),
  (30, 0x2f4de5bbd74ade5b6b5b692ce596b1961ab5d61ab554ea4d3ca5d49a8cd13a1341a79ce19b335a664c6),
  (45, 0x5d9bab4067a4e69bd34665cc195d289eb3c3762ea5d339c72cde5baaa1528a193f2714d698526a442ea598a914a28a4e49a91a2261081882503a04807002),
  (45, 0x5e9bcb5269e52ea4d46689d0997d2ca0f40b7f2fc5f73e47bce25c2ae95b8b39632b9566aa52ea5437a6b8cd19231a604be92a2462283c86d0ca1682b04a),
  (10, 0x2acd5585d0897caf539a7104d093),
  (10, 0x2b4d6587d0c984b053ba750550a3),
  (10, 0x2bcd7589d1098cb153da7905d0b3),
  (10, 0x2c4d858bd14994b253fa7d0650c3),
  (10, 0x2ccd958dd1899cb3541a8106d0d3),
  (10, 0x2d4da58fd1c9a4b4543a850750e3),
  (10, 0x2dcdb591d209acb5545a8907d0f3),
  (10, 0x2e4dc593d249b4b6547a8d085103),
  (40, 0xbc375ada5a5b29612b1d5296d28641c728c714e1a425702dd9aa345668c9181af24aa9091321440c7d8e89c3244454788e31a230453094),
  (40, 0xbd377ade5adb39632b5d5a97d2a645c7a8d716e1e42d712df9ae34d678cb185afa4ba9291721c41c7f8ec9cb2544747c8eb1b23245709c),
  (10, 0x284cc67bce4554a662fa4c825005),
  (10, 0x288cce7cce6558a6e30a4e82900d),
  (10, 0x28ccd67dce855ca7631a5082d015),
  (10, 0x290cde7ecea560a7e32a5283101d),
  (10, 0x294ce67fcec564a8633a54835025),
  (10, 0x298cee80cee568a8e34a5683902d),
  (10, 0x29ccf681cf056ca9635a5883d035),
  (10, 0x2a0cfe82cf2570a9e36a5a84103d),
  (10, 0x2a4d0683cf4574aa637a5c845045),
  (34, 0x95126234458859021f83d4760e51b8354670c41722cc568a11021e83a06a0c81742b04b0720c81602203805407003),
  (34, 0x12d2564949191da324588950e215418814ff1f43d278cee9d13626a8d219a328634c317b2d2588ae1522985149f133),
  (34, 0x1c53866f4dd9b5b626b8d55a6345678cd597324632c4d86b015c2b696a2ca588af55b2ab532a49462824f89d537263),
  (34, 0x25d4b695529a4dc929192163e4758d91962f45489310e1ec3182302a023fa7e8fb5f33db792f09de3b2758e95cf393),
  (34, 0x2f55e6bb575ae5dc2b796d6d65a5b39656c7584af35ceb6d61a834ea9a52aa494768b50b9f33ca764e29b9356674c3),
  (50, 0x2ef5d49f73da76ce69bb346664c2959295e53c4772ed1d4ba373ae59bf374536a5946a864fa9c536262496908b69632bc54ca71442744c48d1160720c81602203805407003),
  (50, 0x2f75e4a874fa9ad2ea4b4668a50a9792d60940c802ff1f8beb7caf79c73845c6b796aace58aae55a2aa4b6948da9ab34c66ccb18c3045e4951261021e83a06a0c81742b04b),
  (10, 0x2af5548590957f2f43967084d096),
  (10, 0x2b75648790d5873043b6748550a6),
  (10, 0x2bf5748991158f3143d67885d0b6),
  (10, 0x2c75848b9155973243f67c8650c6),
  (10, 0x2cf5948d91959f3344168086d0d6),
  (10, 0x2d75a48f91d5a7344436848750e6),
  (10, 0x2df5b4919215af3544568887d0f6),
  (10, 0x2e75c4939255b73644768c885106),
  (45, 0x5e3ba7706db5a6b2d60abad6496528a49c848e91922b44186ae0db9b616acd199b32262ac112aa4546888d09a033e2798e9121222414790e21a430c5a0a6),
  (45, 0x5ebbb7726df5aeb3d62abed6c9752aa4dc8c8f91b22f44987ae2dbdb696bcd399f32a63ac312ea4d4788ad0da0b3f27b8ed1292324347d0ea1b432c5e0ae),
  (10, 0x285cc37b4e4955a632fa4d424801),
  (10, 0x289ccb7c4e6959a6b30a4f428809),
  (10, 0x28dcd37d4e895da7331a5142c811),
  (10, 0x291cdb7e4ea961a7b32a53430819),
  (10, 0x295ce37f4ec965a8333a55434821),
  (10, 0x299ceb804ee969a8b34a57438829),
  (10, 0x29dcf3814f096da9335a5943c831),
  (10, 0x2a1cfb824f2971a9b36a5b440839),
  (10, 0x2a5d03834f4975aa337a5d444841),
  (27, 0x474899092043f0788ee1ca3786a8ca1882f4598a9144274498420780d01702503604806802),
  (27, 0x93521a394648b110a1e42a839029fa3e87b4f19d93a4734e19722d8590af1552965089e932),
  (27, 0xdf5b9b696c4d71a8b4e68acf99ab2a648c7589b09604bf579aa2538a51472854f69c936a62),
  (27, 0x12b651c9992523240c7e8eb1ba32c5a8a913621c398650b611bd2798f11df3b5756e89ceb92),
  (27, 0x1776e9dc9b856f2d8daeb4b67acad8ab095f6b9d69ac5576a9d029f93d2774e59b734a66cc2),
  (55, 0x1766e95069fb3d6764e19b535a64cc6957299ea3c9782ef5d9bae748e6dca3796e4a994ea95518a053d2764d299924a422ec5b4b295c2a2528a313926c4648904607a0d41602103405804806),
  (55, 0x17a6f154ea8b4f69a529a4547a88d0e9772da0e411813015fdbf67d8f8dee389704bb972add5a8b25612be562ab92ca5237c6d4d69a4332648c71812fc4a49108e10a1f43a0690c41782884e),
  (10, 0x2acd528570997caf23927084c892),
  (10, 0x2b4d628770d984b023b2748548a2),
  (10, 0x2bcd728971198cb123d27885c8b2),
  (10, 0x2c4d828b715994b223f27c8648c2),
  (10, 0x2ccd928d71999cb324128086c8d2),
  (10, 0x2d4da28f71d9a4b42432848748e2),
  (10, 0x2dcdb2917219acb524528887c8f2),
  (10, 0x2e4dc2937259b4b624728c884902),
  (45, 0x5d5b836d2d3596b055d6b0d5594324e42c748c915a20c33842dd5b0b5468ccd991315602bd522a31448859031f23ca744e29152023d0730d61842d450895),
  (45, 0x5ddb936f2d759eb155f6b4d5d95326e46c7c8d917a24c3b852df5b4b5c69ccf99531d612bf526a39458879071fa3da764e691d2123f0770de1942f45489d),
  (5, 0x4c57229949a805),
  (5, 0x4cd7329b49e80d),
  (5, 0x4d57429d4a2815),
  (5, 0x4dd7529f4a681d),
  (5, 0x4e5762a14aa825),
  (5, 0x4ed772a34ae82d),
  (5, 0x4f5782a54b2835),
  (5, 0x4fd792a74b683d),
  (5, 0x5057a2a94ba845),
  (24, 0x9f53ce74ce19b334666cc2534a4d44a814f29c536a6207c0c81582303604c04806),
  (24, 0xa854ee98d29a434668ad0a5c4b6d68ac9582ae55aaaa10c1e83986b0c616c2884e),
  (15, 0x1706db594b07585b0b56668c8d809031e8354610a3),
  (15, 0x1726df59cb175a5b4b5e678cad8490b1f8374650ab),
  (35, 0x140e7ecf39d7396694c57acf2de33be766e91c9aa6536a59472834e898cb91692c4568a89462621181d83605c08c0a003),
  (35, 0x152ea2d3ba674b68d50d83d04e074067f6fb1edaee5c6b796b2cb578aacdd1b1354688cc98e2f22384187e0ec1ac2e04b),
  (40, 0xb856ced1596b075cab0d5492921a3a4658ad112194216c8d59a233564cc51812f146c8890b2043e4798e99c52083d8720d518c2d051091),
  (40, 0xb956eed559eb175eab4d5c93923a3e46d8bd1321d4296d8d79a633d65cc71852f947c8a90f20c3f47b8ed9cd2183f8760dd19c2f055099),
  (45, 0x5019f93da75ce29b7356664c27a4f25e2bbe768eb9d1b99728a854e296516a093da754d8988ba96e2c4564a99492884f89984307a0d01502603404406806),
  (45, 0x549a894fa99d2aa474768a50a83504606c067f8fd9f5be17b8ba5722de5a6b2961abd568aa8de9b6354684cd991318618bd88b10a1f03906e0c41642a84e),
  (35, 0x1706d2d94b075d6b35529251ce30c568870d61236168acd191b1560cbc91aa1440c7c4f21d238640c708d51842c452096),
  (35, 0x1726d6d9cb175f6b755a9351ee34c5e8970f61636969acf195b1d61cbe91ea1c41c7e4f61da39642c748dd1942e45609e),
  (28, 0x7a8f2de33b575ce95ca2a5534a5140a7c4e2994b896e2ca54ca694326210c1e03104406409003),
  (28, 0x83904e073fd7ecfb5ee2ed5c4b7164ac4572ab4dc9b635a66cca98b2f222c420790d41842d04b),
  (24, 0x9031d23345688d08da9b45668c918a2f2444845029f53ca7187b0e31a230458894),
  (24, 0x9131f23745e89d0adadb4d678cb18e2fa454865069fd3da7387f0eb1b23245c89c),
  (21, 0x3d279cef1d63a1736e48ba16d2b2524a113e2681101e82903204807004),
  (21, 0x41a82d011fa3e97c6f68de1b5342644c51862f8230428710c21682b04c),
  (24, 0x92920a38c658a910a19423462891092033e2790ea1c62023d0710d31822d052096),
  (24, 0x93922a3cc6d8b912a1d42b4728b10d20b3f27b0ee1ce2123f0750db1922f05609e),
  (28, 0xa0d3ea7b4e99c9336623d5798f15dd3b1736e455129b524a354326c4cc1101f03405609404805),
  (28, 0xa9d50a9f531a594568641d829036013f97c6f65752e35b4b55672b455c2304307c0e61b42884d),
  (28, 0xb8b6d6d1586aeb586aa4939071d22ac43865085b2354686c898a3055ec404788e61882c451895),
  (28, 0xb9b6f6d558eafb5a6ae49b9171f22ec4b8750a5b635c696ca98e30d5fc4247c8ee1982e45589d),
  (45, 0x5039f93d6754e49b5346664c67aaf29e33b9764ea5d239a726a914da9251aa0d3ea764d6984ba16b2c4574a994d28c4ec9884207a0c41702503c04c06804),
  (45, 0x54ba894f69952ca454668a50e83b04a074017f4fc5f63e27b6bb171ada5aab2d62abe566aa4de1b3354694cd99531c60cbc88a10a1e43b06d0cc16c2a84c),
  (40, 0xb896d2d1d96b055c6b1d5392520a3ac638a31121ac256c6d4da233164ac59822f446688d0a2013ea798ea1c420a3d4710d418c2cc51092),
  (40, 0xb996f2d5d9eb155e6b5d5b93522a3ec6b8b31321ec2d6d6d6da633965ac79862fc4768ad0e2093fa7b8ee1cc21a3f4750dc19c2ec5509a),
  (24, 0xa073f67b4eb9c537268cc3544a654a28a50c9f539a620840e41a02a04c07409802),
  (24, 0xa975169f533a554928cd0b5d4b856e2d259cb155daaa1142043e0720dc1942d84a),
  (21, 0x5c5b6764ac2d73ac354db0b5266cc85893035e4404790d61822c851892),
  (21, 0x5cdb7766ac6d7bad356db4b5a67cca58d30b5f44247d0de1922e85589a),
  (35, 0x14127e4f19d73726a4c47aaf35e1bba75ae95caaa553aa4d4527d4ea994bb16e2ca564a714626c1081d03405a06809002),
  (35, 0x1532a2539a674928e50c83b05605c027eafb5eeaed5cab6d692c557aab4df1b635a684cb18e2fc2284107c0ea1882d04a),
  (35, 0x16c6d2594b0b5d6b1d559071d632c518830ca10b5368acd590b11604bc512a1640c7d0f21d13883d0710d218c2d852896),
  (35, 0x16e6d659cb1b5f6b5d5d9171f636c598930ea14b5b69acf594b19614be516a1e41c7f0f61d93983f0750da19c2f85689e),
  (40, 0xa033f67a4eb9c937a6acc67a6f25e2bba76aeb1d0b94544a6d48a8e5029f539a652e45acb095e2a2534a193508a0f01b02904c0680a002),
  (40, 0xa935169e533a5949a8ed0e83704606c027fafd1f4bdc5d4b8d6cad6592b155daad3746ccd49a6332654c597d11a2103f0710dc1882e04a),
  (30, 0x2da5a6b27616b955490b1d23145188d095a8b4566cc8d8a2f1442855031f33c87047b0e21a231059896),
  (30, 0x2de5aeb37636bd55c91b1f23545989d0b5acb4d67ccad8e2f9452875071fb3d87247f0ea1b23305d89e),
  (36, 0x7a2f39e1bba766eb1d139e72aa894ea96518a193ca744da98cbb1692c8574aa14b28a4e4990430780c81702203a05806001),
  (36, 0x83305a05c027f6fd1f53e67baba972ade5a8b3960abc56aaacdf1b1358694ce19331a604bd08b1081e83b06a0ca1782a049),
  (32, 0x92321a3b4618ab11a18c256c4d55a2b32646c55812f346c88508a063e4784eb1c22063d0720d31822d051891),
  (32, 0x93323a3f4698bb13a1cc2d6d4d75a6b3a656c75852fb47c8a50ca0e3f47a4ef1ca2163f0760db1922f055899),
  (40, 0xa033e67a4ea9c537a694ca7a4f29e0bbc768eb5d239c546a6d4aa8e50c9f13b26e2e25a4b215a2a4538a113a0860ec1a82e04c0700b00e),
  (40, 0xa935069e532a5549a8d51283504a04c047f8fd5f63e45d6b8d6ead659cb115f2b63726c4d61a2334658c518211620c3e8760dc1902f056),
  (35, 0x170ed95a4b2360ab355692d21238c628a90d612b626acd1599b26608bd119a22428804f91d638c4087b0e51a631852094),
  (35, 0x172edd5acb3362ab755e93d2323cc6a8b90f616b6a6bcd359db2e618bf11da2a438824fd1de39c4287f0ed1b63385609c),
  (32, 0xa0b3e6754e19bd346664c17aaf25dd3b175ce85ce3912e45b8ae9562925189d9360840f81682603205805806),
  (32, 0xa9b50699529a4d4668a50983b046013f97ecfa5f23d93746d8d299e322638c197e1142183a86e0c21782984e),
  (32, 0xb856ced1d93b0d5ceb255592520e39c638ad10e1a42546a8910a2043e2790e99c220a3d0720d41822d051892),
  (32, 0xb956eed5d9bb1d5eeb655d93522e3dc6b8bd12e1e42d47a8b10e20c3f27b0ed9ca21a3f0760dc1922f05589a),
  (40, 0xa093e67acec9b334a674c17a4f31e33ba758e85cdb94544a714b28a4f89c535a642e45b0b315a2985049d9340820e81982903405006802),
  (40, 0xa995069ed34a4346a8b509835052074027e8fa5f1bdc5d4b916f2d2588ae559aac3746d0d71a2328624c197c1122083d8710c41702a84a),
  (35, 0x1712d9da5b23612b95569252163b4648a510611b626aad199a322622bcd1922542c810f91e13864047b0e31a43045a095),
  (35, 0x1732dddadb33632bd55e9352363f46c8b512615b6a6bad399e32a632bed1d22d43c830fd1e93964247f0eb1b43245e09d),
  (40, 0xa0b3fa774e19b534665cc67acf2dddbb4752e91ceb93546a7546a824f89c9372652ea5b8af1512945049d9360820f01602303c04c05004),
  (40, 0xa9b51a9b529a4546689d0e83d04e01bfc7e2fb1f2bdb5d6b956aaca588ae95b2ad37a6d8d3199324624c197e1122103a06b0cc16c2904c),
  (30, 0x2e35a2b2d60eb35519271c631c55867091b2b4466ac9982af246c849031f33ac704820e61a830852093),
  (30, 0x2e75aab3d62eb75599371e635c5d8770b1b6b4c67acb986afa47c869071fb3bc724860ee1b83285609b),
  (35, 0x141a7f4f69c537a66cc67acf39e33b275ce75cb2a3536a4d40a7b4dc98cba96d2ca550a693b26a10c1d83304206c07003),
  (35, 0x153aa353ea5549a8ad0e83d05a073fa7ecf95ef2eb5c6b6d64ac356caacde9b535a670ca9832fa22c4187b0d218c2b04b),
  (35, 0x170edb592b035dab0d5392721a3145188d0c611b656a6cc592313608bd51b2254087c8f29d238c414798d11882cc52095),
  (35, 0x172edf59ab135fab4d5b93723a3545989d0e615b6d6b6ce59631b618bf51f22d4187e8f69da39c4347d8d91982ec5609d),
  (45, 0x5039f53d274ce59bd34a654c67a2f2de33bd768ea9d1b9b724a854da9651aa113d2734d6988bb16c2c2568a994d2884f09a8430740d01482503c04805006),
  (45, 0x54ba854f298d2da4d46a8950e83304e074057f8fc9f5be37b4ba571ade5aab31612bb566aa8df1b4352688cd995318610be88b1041f03886d0cc1682904e),
  (35, 0x1706d95a6b2b5d2b2d5692b20e3946488d0d2113656a6d099a316608bc91922442a80cf09d338a404790e61aa2d052896),
  (35, 0x1726dd5aeb3b5f2b6d5e93b22e3d46c89d0f21536d6b6d299e31e618be91d22c43a82cf49db39a4247d0ee1ba2f05689e),
  (40, 0xa073f67b4e19b935266cc47a8f29e0bb6756e8dcd393542a71492854fc9d9362662e25b0b115529c5189e1360840e41a02303a05404805),
  (40, 0xa975169f529a494728ad0c83904a04bfe7e6fadf13db5d2b916d2cd58caf95a2ae3726d0d519d32c638c217e1142043e06b0ca1742884d),
  (35, 0x16d2d0d91b055ceb25569071da334558890ce10b5668acd591b1160cbc91321540a7ccf09d63843d4718d318c2c852894),
  (35, 0x16f2d4d99b155eeb655e9171fa3745d8990ee14b5e69acf595b1961cbe91721d41a7ecf49de3943f4758db19c2e85689c)]

def columns (i : ℕ) : ℕ :=
  let c := compressedColumns[i]?.getD (0,0)
  expandColumn c.1 c.2

def inverse : Array ℕ := #[0x229436ca218c603b5b773b41a9694380e0114450e3a9c5304cc6c52c9b0881d71ca6caa361d564b80b02628c5a6835b642e58295452145ec0473441005c79b6e2281b03b8e0144d9362066,
  0xd83ca10ead9452ed7190a960809966a6d4158e0c84443672330b81a347ae43252c82090ec265764d809d325a1240666d2b0ac14d226842a82d0a44988f2766a40086c830de236829943b40,
  0xa1bc4db414da189c0b3626713aa500b32b445b6c6c759aae9b440009e4a363334588c330a1229d69099b029918c0229d4a10c4a9e50b39da2a22d6c02cc6d62c1944b850582213750f3a86,
  0xc7210d301475964584d95d33771b65034ca4db0224916c95d62600d4ec5101cd337b0d15a11d1c680aa9342ad9a045514a60817ac150d8a41c0c3af094d56b8f4902bb3bacc14c1dc52814,
  0x8de440d1801896d38d19224240c71582cc40da5ac672853336c103a2ecb062e31a46a02080c39bce8aa28866dad00318c18285d1ccde0b641ba044708229040944c5384bb6c050a815d4c1,
  0x29096247431b48d15b6805b4b26d1e2064f58d54ec710144d4c30451eb5360d5a476b35bc118a5440832da01a5cc4a5d6b1781ccd76dce1a35195218c82b1505d483b6db5c219025149a42,
  0x7aaa51834cc94ac38c388d5c91381e74c8964a17a309154e5a9c4221d699a217952e2b648280ecd9024b962168001d1e533c838f460b80a6066a9c905653b699e9842d2ba4a0a01a934c52,
  0xb9ad4e24028ece124a4e376e190514b2d20878c0d9d445020512c129d51b016376b8c251a190216e082b91509918669b3b3900418852a1841aac64d8b74b5ab510c4ae6ace00d294b36064,
  0x22186a96aa0ad74d3618245956acb631d8a005ab64aadbb225eac1b5d92a62e892adbd366362a2b10595386330b808e081d2c28d07960964108826d068a1203646c460010e2015b18024a0,
  0xa8d45c0185a84560330d1da980db843a52a896853579d2a5424340872543611da66e0ca0621cceb08226b83c249817951a6c06da152a65560c570cd8c182a0b75443d0e152635012c4d364,
  0x42293ac2ca1d45a603aa368025d94d26a1a769093b4e02bc6b0456c900441cb8424612aa064ddd90d2689ca8bd814aa38b94406888b413c05531840c84b6298a4052cd22221d08d13234a,
  0xc9599e4218821a2169d0581029ca41941673842d966ce94421a086374452605b1115b5882160120482843a3215984af134564601a4f14308284a9828291b8aa6ba401422eca28121d5e602,
  0x2a9449035514629b303132f42c323359c44c0cdb300e66b394e50589a6f5810c48c9408480e4985889220ead36d4672b0ec20160eb8011cc0c8f338854cc8d016785c944e9235bb1b5c419,
  0x8ac6f38b01625668589ab29684a828060450090c589a989c0a1702119220c2118bc75c51a1cad8830c448ec5356c0a3536d28125a82a0e8423b42b907685318f01465ab248820099bb06f4,
  0xd4d922332443ad02cdc8eaf680a059099c264de4e4936a4e8c8443b23d66c2a068030114a2e38e0503684cad7048355a18a38482a0c28946299514d0b18ba9342701c0e98ac2b36c39500e,
  0x22031b44e79c0c385c61b112b95b81932a5910a0a870a20d15b0c49b02f54338a9baa922c21ae69609245090b2483b69a2048070cac5a04211db3ca811a750231984c9812061c32458ca26,
  0x721b2a0a4365915c459732b50b4ba4ca58e8c6e0e196cbad783182c834c8c136054083b182202c7a02f636286d8822cb90a4c221b1ad2e8c1cb82028173da1c93a423952588297204c5165,
  0xcf365670c71bb41d661b359c966103d8545a20056b098ccd493101295a42a293b164d043a31d4b8085b361c9a94c570a22e18307661e102400160af088a74d870080499ba1c09d3395861b,
  0xd8c8a619b93dae45526eb32572ccda5e02497695d490061ce2682741785c35b65712570c08410cc04ded41d6e44304020b40016ad990eb41bb838408665981034852c41438217aea73da0,
  0xbaeb66035a32815ad85a934a2b02026d29313a4a33983daa42d740c8aa6ea15ac022d6662156a1360a5a18c1145426b251b8c62dac222d4a16d338d034545dd4a501542598609748b360f3,
  0x723a0c61d995062a4669dd4358591e74979a80ca14c447aa21b986b800f4a0b405b29adaa06daaaa083395219630050a2d344116a25c3662248482207349554438c15a61abc00498b4200c,
  0xae408ab8a71101ed63904ae0ac36f214a318c4d6c9801491321a831b643620681e08b22040bb4dd5894d51d2f4682426d2c946a64701a0ba00514420ba274258960425aa89611d7342ab8a,
  0xad88905953732d19563b6d1e2a50652816b3035801b8305e1598402d0c0c81851814051001620d97093605474c646b443b2385d6eda065c8246ca97045b64c77280094320542e6ed690098,
  0xb43b0b2ab02ccc23855442c67893a26d5a8ac65773ad3b8a623ac1aaa68080082ab85d6382d558750c6b19905c0c6336786341db353022901292d56084631e0268c50ebd7243588442dc23,
  0x9ab52d2a580230d06059e259c8e6da8292e35a03aeaf30ae6b598374cc202293a41984ce602c3449062e574a168408464b1c46c9952d12e61d7601b081a85eb69606683b82a1c36305b08c,
  0x9a8d9db1a5a4432aa251548e5ad09ca346126734f6d88ae94046c11668638336f628dd6b028d0bae8cca29915c64002a56c2464a58014ea02db298f086d3213203058c0070c312ec894ace,
  0x840d6d72ea8ba4dd59372585a44184b9b2a80cec1c98e023075cc3289556a1b26a525a11c04483950c4c6666459059546c17812de91bc8e01bab5060d490f641080385c905a29841182bae,
  0x16bc8025b26642b649a09a62ba2d1ab71b6934e2b110458599dc4355091ac302a2da246b22d1938a0181ba08087868e929678382922dc41830b4c008c0c575620c010ce0cd80a198a9432e,
  0x62584adaa5b2c2514ed5d8b09716d12516c221455324879b05d0806e4316c1991226e828235d76a6002b04e2009854437a0b8291e5a05926348ab470aa2705a20b418358aa40c731a64059,
  0x159770b09dab6c13946cacb52a6600cc31555695822ae07079ab04936633c22c99a9123622c52dc0053582bcecac41a3081905cc914d25280c2e4c98cb1c9842cc051b1a00c1b289b6d076,
  0x65151b7b02251adad206801b8f439989a364d6416d771b7665058262915102875a12ccdea1acd64884dc823c71602c65d0b8c42dc274d0d40445b69055950b614442d13276432295cea716,
  0x70242300943532966b115184b7429b894b0eb8bd06019342050741d69b90424120632ca660a46a680723512753684aa0759cc08f641e686c338ab2404f6680254504ac8720a200c104dd8e,
  0x1abc0a0cdd0011201a815ad1764c21b0c95e691735c526c3604983572acb802cd080ea4a61a402b309a24668ab6c1cd068e54292157100120cba8a702c88f4271943b9436d40ec56d62b8c,
  0xb204d2d1a04a4b548ad984b32adaec822364aad42d182543675c02ad30b221801e84c28aa118d6758b0924a19b280511ce844445d0ecd5ea010a662027514a086ac5345c8900e8826c6c48,
  0x765803a610458c49b66f287355b6a328c50a6159a91aa84cc63a80d72cf2805595c848cda1386598852ed254448c3a546d2a4599262b70821ba6cb68a21664aa40c308d593c089466ecba2,
  0x58b4d20e95ab606554630c61c02d64935774d0b559769293ae2802cd5c2881c588a1b2918110aa870acd81479d7426ddaa16c3246d7572602d275c1002a91285d600cf2ce341b282c89861,
  0x20b2f64a1c769416a8cd91293b508e15c63037508d38d4ecc31d835a0c3121090cbb0c3243086e088121846510381da149d8c42a66a036ac307984a842dc8d9a1d06266913c14c9b780642,
  0x251125cf322364e295b66c1158a681750768531669a8cc552d060105ec5162e96baab8f5418d5303054ed4589ca4192c4d498266115a2a0a0b4904d831c6e5982b81251c14a10654d80a8a,
  0x4761995aa8910f53482694cc585931060c143489516ceaedd554c1b0819800dc11965ca08090ca8a895b36c00ec4191034590484138071bc2e596c08c73435748d42c0a96d82edb5b46ae5,
  0x28b619156681b4e2f1a191ad89cb00db09a18c64a30c1ab51892c3c10c0d40bb9b631ac063524e990933a03260cc405092c344632695029016a5ada091564804e305599b2683110269a519,
  0x15c66a00863601c1026a5c93b166c2c8e511ae9b4c6daa80b73502425c3640896560862e2124182486ddc9d715b8366a563105935355d5020ece32684b176211bd8653511480e0f626e663,
  0x6882aa8cc58645b231860b364f215e58bce518d2dd6c410305b380993bac03484a8cd46e0048e2ab08b451531c581182c9840340b5043710365610409752f1855cc6d2c518c162ebce3731,
  0x2e501e1a6155a1e2a5263244ccd41b0a6454cd694998a08b440d83a12c16021d19c1885a6188ae4d0460ad696ba849b5aed0c4a8180d1ad41cb16760a6bb9d788205089d648306ad70ed46,
  0xa1c4f5d050815b55a8b454e6342ba38f33a4a1e4a211c4836eecc4b2c4d1435d9c64b7332150a594019670b703601a80c98643441d84d5ec0c328a98044b6ad8cb46d225b0411c96b50785,
  0x2c2b5a083a93ab628d0da8c8b4513262371ea996414ded852910c68c3cc422e8c9a346ea21b74a9084116ce3857010ddb33c81b405514c5c0b47124028909675a6808d95208165b6751885,
  0x11d0a02f041851b6050d91315480d1100308a93b01226c343214810db590209acc192d88612745a2895e32358540050692a20479c0e986d4298b3ad0213d290897824a508d209135596a62,
  0xa1d4b072a3a17130495764c1592a92993b80842351981a4c0a81006db45821a790508286034395b30914154b40b4348c16e9456d0913af12251a2690b0c916373383109b03a0b74d1a62dc,
  0xce1a8cb76a558ec6b6b4244ba53231d06236331cac17490ec58643d842ac00538e368789a282226c0da6d362e03057669698464139322d1a10b365987536859834044d5a2cc328f2af0431,
  0x176b95c24332015cd9d2d504518b7681ad866c8129012916848a05cc599c620a2836cae522e736c50a2414878278269bb8438352b26985c42290815848ed82d01ac16f5add22888a1b4790,
  0x183771d0b4e8032ad9c0b645daa3298998a578cd52b1a8ec46c5004b19ad0318428e58564266acb406b094db35405325cb5a421606a348220a2eb950cb6b0818e18609892920168d616101,
  0xd3238e28cc90443a2cc1bb9960132e1b376b075069905a65a32d82045d9da1d719012c2e40b210640110810034243b62d8ca826d6d58370215cced7062304d1028422e0d41413270931342,
  0x882a1b76a0e94cad30a0e79a65da236d072c3114aa621c8dd95c43ad0b0a414683c5e083c1b913bb0c66a057889442d2b2d045671160d804198aa6208d939938b0430dd37142dd75462470,
  0x446ab25562cb3508d648dcdec00adb4d64ca5285b38dca74b634424694986314aa79646820e4922a839270395e2c21503551412c96b6b5ec1a3612a02854d86a0643ca8a2240caca05ab8e,
  0xa48926633cdd109c76089ae0625a183719682258e1d59d2a159d0121d9b220c4766ed50aa09d5c27042645cd806061a0bb54c0d36284543c3212d0002eece6a1318664311d00b88d4daac8,
  0xa2326bb92b460f372e35978b55156132e15c44d5064540ae64b000288c904122c1472a3420c26d19800339d87068550c56150110c2d14aca24a1c250c300cdcae301ae0230a023ae41a7b1,
  0xae555abb6665c3329aa29c60468a1e6a84b424c5aa0cad8e82b38076bc032294a8793d1e20a75d268b331ae2a5b434ac5a12c46ec77405a423935b70774cc441d282ca536301230e1ae60c,
  0x51127372b0aa5ad830a5c9b23a8b4d52864c760d58b0b39292d001751a5ec25415b2dac960609421825e14b55388086954b34064656b98240e753330bac60aace8c35b1625a23404154653,
  0x8f05419626e01b6572292296ae06959b689672042528e983cf66c2ceea1020ab214f696a61e986918396b56c4eac4aa02c6101d1cd0035901a25253095168a4e3703105313c32105710373,
  0xbaacb432d348dab3434a96180e8568acc34d6e406cd554420de38407694e005118b9caab4296ce0183029158201424114ca2025b3400c21605056da8792d022c6346803ccba12626c6c911,
  0xc59c614656d4d90b8102989b343830b0a8e01864c19722216515410cb4a543416656ed2320b92086828d20b900601205c50d82181829566a1311e0d0189369b446c40d20a602b3097246f5,
  0xa268d3a8206b172ca5098d460dc02626ac50340a6a3619527857419a292e60696c6b206e02bd90c005b2623276b83da50004802e3460c2a81a82ba582587b088c0c420595662930e210520,
  0x76a8d420bcac79dd88aa194c2826d2214b108d0a516c02d54ac8430f67b32116283a6a00a32a4aac02b03120d6745a2034a442a108a46e040432c1802deb40b91d8170e66181e856771952,
  0x46064b3aeae4ba5a12233314b351a8c290d227485db34941631446b9bbb000a0835a380bc2825375034b4650022017326c1a422d142901c412184250ac13aea74080a5a294204744b920d6,
  0x26554b983691c49d29148b1d2838248f6a91c4288c6218920a0c00721b76c338ac8deb4e218b50a68135191835005458c50840ade4adcad23172b4b056a8d1616300cd4710832c9d914395,
  0x6eaa1e8e5d5a5242683a9cdc8918216d580c40977301e426490cc452444482e361cf146c8280ecd90cf02e0496d020d52adb824a90362d1a16486cd052cc1636a183d8500ac06ba27068ee,
  0xd7539306d3895b4d700d320db41c365253a3ba11aa860929406840d840cb42d114c2698ca12250360d5972a912a860b1558b409234e87b202b774a40a86cddb28985a58c14211774c342f1,
  0x7b422886b4235a62717b3a6047600155ed9e04120471c16c09d3826c53a2c106d08ee7304192eda680cc4e8346b4665dcd1d84a53d932d581c65b458453c81c1b6c1a889810169b64aace4,
  0xb3c58893185288b1c236aad8b4c82a623604264c5786c4c0c2a054d110981eb4b4f160b4202ce2e8524932729280ac44aed822d672539d010c2c2706454d1302982c6d91d60c10681b75d,
  0x2c08508f5b4dc19cae18e56e4ddd632de85c163a61b35b8a26ab8219a4d802e4000de60981e06dd4094c18c1a58848148a6840944a0e2c8609bac4a85a837036d202134632625d622e1d63,
  0x15c832db358ba868330f631d16b9302298069a981b73564134860159a946809caea425a2625ac40701834c8836c41cec40268096348909180822cd8880144468144091e62ac0d18175b4c1,
  0x32e9336e16e493661a6d842a101c1c38b6815a00c4916c691627818c345ba168e891e708021a0d590c8bc55153b43da5269b4265e04142421c6aa630d75cae8642c10e6b59c2da76cae26d,
  0x2aab66cea68b688b04b8a9416201806594f109ca1c29c0831b4b06a5b4b2000262666a29823395d20a4b71d3928063368288000cb06c2eaa22906470508b9d292382d94144a2235b666244,
  0xc3225023161e83155a43029514ad8844a591792a44a4570d651cc161e8b2a1b4ae9b0a28630b099b096055d774104d2b61a944c9e04d2f1430a9a59065587654d006b2bdb6818d8d28c875,
  0x7412abb428c4993818d85b0e82e14c5190adb06c21989cc635e646d936004230586ab32ac0a16653081994a61d245920540483ceb0cc0d6a12092b980908024433824cbc1601306d98d589,
  0x3580ec4c10320a8418ae43594bd9b058b743584f283220263640266833102ec5d28b37502a6538e864589a7401056e13132461025b5a03a16cc588019a164030a8266571bc13a6a56aac9,
  0x1a23b64c2b0a9322b087374abae936491012a7678491b3629301866aeacc61da83a85ba8422348510c20d746d49427ac8c1285631dac1a9a3070a448c0145070624489818b8184f5d53752,
  0x401541d6012026cd40651ce4801ca392c5053929a55724c69244c3d63231c0a54604921420c0a56484626a0510885408115cc28cc3a40538284c319819920971d1012d64e4a1448ea44618,
  0x6eb064d9ba06da6160dad6034ead8e061b10d0602388a26ea8d500880086822ccd871c580222f39605267a671d10540e62d08502b0e51884291aa4a0835a10b4a985d75108632aab9a8633,
  0xae36d892a8c3a4974054283436dd4ac134b4d8866dd92219a31a04a2585c8049a4af6a5240bca9c181b391d8156c2685a935046d4d630c562552455062506366c886cc6b1a41e454465b53,
  0x9a52d9609188a52c8a6e9c74d6c54d54b01935e1a2d1c3ad250b84d614d102e08b519b36a040113303914e3c40202389018206080a6c254a33bb0598a34d0d9469858a16b6a1e6ae8c5035,
  0xc32a866138ae25127224d431c9a7026034b329d71a8da749010204bb342ea0b2567313ad636b8b5a89ab2e1b0eb00d8e80560446a7b612400b2eeb60025796cc15042196d460032092ec1c,
  0xc0a2dd1b32ce4a5d5331629bac9cec4b42a9a3518281897341290179956a42c9a802e816823d49c18b080b278310389054bd452a16e3a16216255a4072240d731381c4a90e42626238a6e9,
  0x688d9a6e8a72099a0d810321c74a95b52d5922e54a0231a2a090c18c3062622340b34955a09ae50a8b58611c496c6aee468985d8dd9a69560cd566908f6759564c4675347141845d6c8750,
  0xcecb846ee82636939896d4e2c2d77568b43330b7939216081a3344c63ce8816ce0d0d891a223982f042b2014350432d00f3280308293b12618dae2f01191162e2582a516126258618aad8e,
  0x2e3b8849b57554d0f618b8d94f316962dacb213cc291390179e8c0d8c0f4a102ad14a69c402863b802a525a69d301c1681834636830ba55a0cc512989ad3a1594903521349034361a40725,
  0x54e14699e8f44c50257b420a4ecd9e6f4cd9b5c72101e10a380200a4804ca22c25869c8aa1161835069ec9915b741c8c65cd04774c526ab8059a8aa826222296390100bc02211096519199,
  0x8b11b2a6325534846508d0283aca4ea9dcd0340525d99619cc6b41544305a0aa4c40b64c60e0329806048a58b170161504b34331a18c3948226b67306ce448b1c7468808ee821016a656a1,
  0x436c245b0c0051213a102ec8a1d90489a0d593ca30f49818a4745d2906302e0152d8373c2122c62806e621b9b104b292617818d601284b232a616f060176da64780235b2c632af09510f2,
  0xcd5190cf0406c90d758cb74320c552d712dcc5b79028a4c2023a828aab6e22d8f58e974843610818062316aa45541a50a096058f127672e6087839687a5460729786355a5982809c29906d,
  0x970a805301465a0cd2da52c114e11b34e40a18e8caa58465a149048e034060d0d516824d6007b27609325024080c26d6673d44b2c94e383c02668820b92785d8918185d8e44184e477561a,
  0xb4c2f0075696222959021762655a42a4e09c432c63b945732b388234d24ba0c52131d09b00c172068222081d184c1a1189e4401655b156b42972a09850b8069609007a34b581351c4e3322,
  0x39d60686cb53cb6d895530804ce650598a76b34120b2d6cd0761824d1d72a10caacae671c05cf5640231d25d002810e1b0e5416ac4e14ca81b362cf0d286caae49447a4236a2099dc26841,
  0x3315b63b484c35329c0e1a4d245880cb3a8318259524930e644846518553a0bae1c1d75a82d352c0034cc64ac40c15429a164136364b13042385c4a88ae4e827334635050bc1e26a43331b,
  0x559d0230d223a58104b744c54d0b34d8b436751831929b8e02c8851b1316a2e310c60136411ad20a0cca5356701828f261c1835950021464211306887a832a628180b2670680d968612912,
  0xc4248ea85a59af10c42f6648b6b1b4966461d6b38067669489374485695a22e4d10b5a14c116ebb5019e0c58606c2bae6c12c0a30798795c328c1368254b96d5970665e1ae4323a22c1a01,
  0xdb67322deba4868524335b9b204292d6535c9aece607491a94aa847835b580d726da12aec242c622069ab35d2a04304ebb6c015505a214dc04d24500c68435798c853b2a5642e1b2319cdd,
  0x8838b416888ec248111a3b04b44b89368c0db8381dd5042d6e8380da2d9501d74aa35a68c328660f0c4a570db4500285b5b244b85874650420834610d58b8c015942a2094ec1b406915c5e,
  0xd8e64321ca888765a30cdbae2cb301d2e2f4951ccb08a8429a8b4345d4854345523b5c2a8294248a0cd186200a0820ea2524433424b243041b30bc986962a5796ac4829691c3295185a2ca,
  0x893670d1326286d2e132c6a1c5699bd9446e6ee5a9949c4cba4681c73a1aa1261c6631110126dbb80c663090dc501483511244d8e2d932da21a83a7080c3604c31051284190316c0388a9a,
  0x6b20d60b616c36e79456676d94cc1c101c9e933b42a44011c2c80080ba05418b62425b82832b0966826c376d183007a4c131804704dd908818892a58b71ae9c8bb44a32181a2a39bd4dd52,
  0xd732720da30b5b2da57a5236ad6c49421349ab01a39429a95219804cda98c35cd2610b89834ae6da02e52666db5020ce18d685881ae5d56c2cada52086d61584d601773b156284732b14eb,
  0x51cba5095b446a15abc0ba0682b4a5761a318510b1d8ccca65ac43231b65c29474c0e82a420c853b0c2e1aa4d4281171da30c3aac21cc766007352d8423054aa3b8318605942638097592e,
  0x726719336b4a6f6cdc00e4619b6409cae56c0e33495ae80eb1238008d6226066d839b86d825490530022ca435364480670860239cd4ec684066e2ce869934c88044214905302031b943624,
  0x85c75b10d6cad0496aa03614208935cd362c285136b75ba2cb1a834ca33060316641d754808b03568d83465ad58c20eab4e181a51add3a6a2aad90806d34d98864c61450b28011ac911b0a,
  0xb5129082844ca317664080ad0ab81b4eb74abad4418241488b3d803686a9c1d1924f2351000449130870b326b5946b4b6cbd41c24509566602564a604304ec2c6646cae8c421bb4b6a5c6e,
  0xc2835aa6588ba19046d1230922ed204c3c764708d2453c4b06104309e290c024720aa795826988008b240d932030481b6ec14062572585d22e8536e0ae68a3305383bb46da009ad6413c66,
  0x1ab36645eae58a1d9274b4232d63754c8b6209b1a9602529c2a1016058d100e795d5638c61d7abce05920a605e2c0869c80c04b6195859b00140dd489acca56d5c05b0d00e60219684b093,
  0x30c84b6267b69336b54b340601dc9e3716015700d694bd5c185684675150213076b1d495a2dd2ba5009998c68c502c498cc283b02d86c32625906a58450a1e4094c071d79b601b71ac6b94,
  0xd1bce5c5690011d60d54d8564549a6bb53abca029a3539a21b3746a2eb41c35536658311622a70d20a296a442850513196e40086470ec8a614b6198814d77589ba01019cd343072ed548ce,
  0xa6bc60d3586a4114632f07337764a9aa3c2e16494596a975b119853a1c19a35b04672c5e205c46c80383156656140d7365e70671a951953c24612280db4a18b34584958791809cdd2d6658,
  0x659304c80c81d35180283b28cda0545b3262673803ad2b95565a05ba38cec1612d06831e634da2718286d737889063b2ae9a83d20d2e874c2a5ad1506cea43b34d400103b2c114628ce5a4,
  0xc84268c3772269ac681491944e5418dd76515410bcec930b260c6948404a15171ad3070004653468d3609e274d40d60c135860e46043750341abb3094074b5262826b040cc343828f3aca,
  0x562c93083ce575575c51db0b52e0d476128e0ab09b9b0ad64127062a65992006ed72dbb5c2b49b0287a479d4d8a85306b747827744c2944425cc5d60b0e24b6306438a945ec242028694b0,
  0xada71baae0481a6b2c8aa121646253088873862880485a2226058446680da1e012cd9c90001bb17282a0baa2a574586d59da40b842b176da20199d08642228918d825a94b181230110a8f6,
  0x71c46d05956c38b72014d04eac0300844b08b72d6a0dd2750eb640a0b2d9c29b4b41886462900ea8081005a5331828908d4344c09aa4ac102378eb806f64202c56c28f089b008b6580056e,
  0x111a51d66643b4a8c4b9a6f291ca4e70102428227180e08db6ac85088665a08bb3455b98a01a1ec689845a406d680516aa0840a0cb2c184434cddb70c84730aad244062d9ba16b2c4198a0,
  0xa952119124dea736011910420318cb476701b04410903059996c85c34c70a24d736de64dc14099700b2214c49c5803b6c61583b6b72a68d009a8ac88842a346da14215dba48025a8d596a1,
  0x40db12b6b28bd406a6a01ad00cd53166976824591189e26b34548426d38b0095ac880c6aa0656215062b76a6ea4c628a6484042a5ceea29a16c0c4d81936a2c8d10111b926222024053a92,
  0x749aaa6e6875044a89b5bd33401928656785821ac6d837ae3108c29b4a32a188c3d216de226006730ac306c0c49422a57747462aeb9d01b235572730d1b4859a1d03245ca6a18d5e592598,
  0xa3447467230b74404b0d542e48ab82812b4382121388abb114d0834136f660b09ab144ac22ad98398a13b18241b006d0bb38835a5da5382833acd8a8664386c1b1444dba2662b8ad1523a8,
  0x9b4b72d880cf446c941689a33b2e76080c05b08e3566a1455044a417a401d6e49164ce43668e510d64374708343a5d2cd002b4d166814c020ab19031b7a4115886ac06c9823731294b96,
  0xd5ba1404ea1641ed9e8da5461956c270bc9b151450334c22870580d911b0233a4ac1617162bd5e0e899ea966f424355356ca82c3220804981661038892678b29b203ca067100a8c0b75ad8,
  0xd2c20114c4a01301b366a5d784db2af398b71468ec10663616942c285ab001d7522b72141c32a85872822445d0c6071993705cf07919aa81bd22ce065066cd6a20158d00ec1ad08b13090,
  0x7613b6d700a25b12362f144b9b06aca4b3aaa53d165969892ea38592382d82c92acd22ac0194ac848405243c1180400ed714c295b490824412c0e4182e00b1b0bd43c60cea23409178e011,
  0x706a9c5a301bb666b3c4967375e49c55394bb139616b0c304cd38312e51600d00a1457312290c1810d1b7a064658122ed4c48061c34a8420354b16d89a89aadb2c407196e4a202c3842712,
  0x69018170e8a2aee50a2b622a6e3a26d4bc425ab58522b9aa9249448cea73c2a4c8c6071363261389018443034dd41b22926201881b90ca9a06cc94d816395aa180c2cd601b201b83873b21,
  0x80455093641e382ab2012b9cb60919b560e5896cf504c7b188a106329b010066cc211153a21554c18daa2053464c624c4d9d4630c52e6de0292130e86cd771273c0405578c409674523972,
  0x6a5a9c4e396232e830a25640ce15ad85116e5aa1b602ec346d6b01c81a8ec1d07690d446c1cc2bc1021e558cf3983ad872d2c2825a03aa6201013228a563ab6720800a62b441a91b985681,
  0xa4885c56c58b95b4a42e8d75720845a54495aa6399002c6b6c6605ac4b1bc0eaf146060e836cda8486c1531345ac2981a856068c974c899830828ab0cc15aed94742bb196061c38534164d,
  0x572c31d4537404421995651585a2d312eb49785d965986ae75828461b6736364caa2d410c02d998289b44c82f24019826f648025ab4b2f16038f64889a239dc19683160536c30b5a4a8496,
  0x974341150c9d46835b89d106834c33685064335ce3accb6ed96cc19932558361a596d26021d4aedb008a6332b1b82add05ec46256aa184202570e9882642e9811202551a2401ed886cb8c2,
  0xd65264340012d1d912835daeb74b0e040b66cd6321ab3d587acb43358b10400c9050bba360578254841925abaa94361accda03050762d1082a536a1082c80b96830016a11a40c36d80a6d4,
  0xd74ceeb43545a450198718ea1418cda591732a97211aab73d30245362265a2a5462a9540831935a30acb0a5c0354356d994d46356ba30eda14d989a0d70694150106602cb441414876a730,
  0x5720852b342cb30b099715901148e50daa25744d83494c63a80106536c2222563039ab8a81049d63091ea931447020f199468382098576601e30955075d8cc42ea40a0515a21a1b58a14f2,
  0x48409591b3269b4110aea42eda197312b2f6975000b98721266c8111c2db2164c94c935021ba1cd4045695625d2812138e3b03ac3cd47ad21ea645403280a869920661206e21e8f126a302,
  0xaac3b2199254884a0052a0e6c0a92b4c6d80d6d68815497008ca02ba02cb00c54862b468410cedd00372140615b84d09cb5802b8eaf168a820a68648096ae0b6e2440f2413a1a37368641d,
  0x4f1774d08251202cae97626325b0b3ce3b89a2335d602c2a310ac06044b52248dd64bc95c1a1349b0888281d7358304ec20583dad669ae3c3021ac40a5034cd1ec4209bc59a2e4c672c84a,
  0x4c0180758c634c2996d7448999493314400bd2648d86c830010844582b55c2d8f1b240d0036a002d0673046362a856eb1a4ac490eb5c74a604a4b150a2878609528346aa52a02b32a988d2,
  0x17432d6c00f2d7049871d56b62132d4c0ceeb10b3691a30901848550d8f52128db133965c354a22d036eaa2c728844ed1236028ca389d8622ecad4e03483162324426b69a142228ccb6a22,
  0x803d5180905612056aca45181210abb104f3ad5948b74c592c1205acd50b43039e2ec60aa2d785a80c9a8ecb0550051869bd048b32f5c314222082e06750e084160527395ca09a36746491,
  0x88b6aed5e22c852222c826aac058ccd2950e664599811c83a68646968baa20c462c636de623b268c06832b6d0e68658a248001318c4a8b4c0296d758da15980b3543d9da9d21dd53b1982d,
  0x3826d10c0722b992f423309e85aa56d138628dd596184a191332456d333642b0de81d845626445a40346a65d14cc0854aaad80db3532c5021dda6a5090aa60b96980231775026122342430,
  0x385ce36e2acb8d56d1949c582982cba064f271429ec2504c2e548256a182436742701575a1bd850603401444635832f66244c2b9e5aeacdc005b295845c805298a44ad000123525eb602c3,
  0xa655894b3c9c32880e3414e9064ae18a48e9cd864d6a0d1ed88a86816b04c1371b774aca810d28660288bb5856080788763300b1684e20283072d3a83a1c2d5ac8c571b31b6069a1bac150,
  0xa6c0f519d06e998a99ad2b9844378c1886a359dda8c131706e4486d24b912302c902300a6364150f0849a20a13584a84b984006e98cb960c2071a3a8856a945ac6062c538383605ebad768,
  0x75a4c4c0016bc701b665a0457b432e9529600093b4c1d421d693437b20e643024064231dc1400acd0309c412e000307112304301356c2a263121e09070c6ee95d043ab2a8e22630e1ad9a4,
  0xbabc5e2d4396d9024e90d634102469b5c28075d074cdc43207020554a31d213424b8bc9cc182832d868aa944680c44ca793440d91304a0542436428838016a900701b5564e811a8badbb85,
  0x45b341ccdc81264ca0b6a80b10ba96508c969091a32b3baa111c400a12e5a1c648058789a16931020b198a94ebac5a2eb35d0519380021ec25495a806b2735c4358160433443349196dc02,
  0x77131909b2f2398684652b322a314c48b4852dc42bd258b264310492266bc348e1a2c31842e774d986c297222e6017aa6e4102a6d4cb48dc09389d104366b42829006dbb3260412b396ade,
  0x750c693ae282702c23325291580b8da23911b41c18ab64a06f170299b49221329699d056c0e8dd8204350f24838457892924c065c07355a619ac6b7076c60e412a4411c958005a80193918,
  0xa716635198284c50225b56d4c5d028598aa5ca2d35092c8ba1bc8084081b41dcf105e694819556ca00a0109db44c14b1b348c3a3309a34c220ae34f025e91b9738c0841bb2603acec53a68,
  0x5b0ce518355264c543c740360c169e2da109b721849a3cc6609381706d62609d81a92182635b18c98132c0ad8b0c3d5d225504d3341a6f102b8126e8b0309da500402336acc030f4cea0a1,
  0x4982517087418006c1a923152a9603a6b4444159e891472436a852a9aab00e531c14832809b16388b0812c124346371cc8c01b4a58c3b6a32b1cb08d2a475436a44943a54a106b1ada096,
  0x9528659b6ae914c5a8a18a48d1aaf527570b95b61165cb0806a482d9b79ba001088f4a8980557212060ac0aba6846606a8564432a4d6b1e42cac56f0a442d9665d80146ba0a218db866d83,
  0x62bcb4015d9e32e7763422401ada19b4e7720522218b06245a23007702618123150207ad41ab0d588c6480582e2409552b4d863146b4a73a0d86b9a079d14532000623424b432a76064c1e,
  0x546830ba60a1dad61311d6e178e2522290548620207039b69a9cc54b6a16024ae90a1885629b81b5850604510318334c809b46c1e6b2aa4c0460d2982156e6b9d0c5d24d1021689ab12d0d,
  0x22dd5b681b0296478696ac2529024cab45b66c2219d291ab2cb485305d63a142f3d1114323082d5284c88c342d0c41b28d6244a6b0530a401b99e5582727951b6a854d8663032d6d335293,
  0x36322482b402cd9c8ea726c48f671249a4b252a0f441c161759703ae178ca355000e419402e05bd1093490aa98886a1a4418c3d26ac12aa80c853b40729c752d2c06a935b002455832500e,
  0xe8858b160a979d2da90a2deb108d42d56dbc04cf44709650c3300160712a34973ab0786a0e90eb0041d358b29b8444b4c8b06ba469c0aca2a60496098832ba29780a41666a1c2ad2f40a3,
  0xc0945e504d45c85acb646671d810259acd22a6115a015cd2202804728904c2e205d6672ac20cacba8d7501130d50351b61908491cc5118c4208e664062a30bb69d84ab29b562c95446651a,
  0xa6d65b524006303b64d6b33ccac66a865b201a0ab88da153650c1951d5a8234ce88c166604a1d320b284a4c19706599361cc04488ded1b22b01b75018b11ad0c6416b42508288008a43a5,
  0x12b284ac57106a3983320d3596cade065d1a295792d86119cf66869336a622b49098c415c23bad01818e90a21c2436db2dccc0728024a0080d0f1460d4bc6c74628597633420c1ab8e815b,
  0x4538a86ae5832688d3cc88aa7a0c9d72d8d4cabb2c38ac90263a82b706c820a959c8b03240342820031392a8261834e584d50514a50d464a33c4eba86340098b04836d0661a2b0e50d92d9,
  0x82e5ada10d88d9ba9e52691e4c670a97485d15d0a082288b7abb43aaa06da3308b75d0f2a0a774c08035211b6ecc634d0502c42053732b102a8466801557750a8286982540a34dad45482c,
  0x8f4b718521aa4a1073380469b0acaabb1a920ab65e09d06929644312618023611b4c2c30a030116988b0d2e4d6484a944769009662ced918200e47602b4908305b4092665ca1ba5e29da76,
  0x59a05ec305414ac295c292b42e8d0c31e5a18426b1552a563002c6044235c0235ad6d0736038f3188925b5092558316a22e70381457640b219aea418409ae22f06c6748520a03523c9c532,
  0x11542b94a30605ba4b584128b4426ba0c38a803253712db129b782a55886216ab248eb61409503da005b4c0d52cc0329741b8185469d49502318c35092bc11d8a1035a998b42b3567368ec,
  0x56b06566db32d8e7054932914e873559ea9022039d149623213a0642c98ba36d53036919a0e441500a05334d949064e5545485298c2466ba155913405300e182aac440940302d6e03631a5,
  0x49bb990abcf6d8b836aa63642190142647045b6c1ed0172da6874698b75da0ec730b66e1621b93708242d9dd8e14236e3a5b4443684bcb581d2b33205a597391c001b0b66202b05e36c453,
  0x4a842bce8a310260aacf64ae9a8ba8cde8a60e02b3b4911a703d84d8c18b42cce9b01c6d43518ca283b68004ec0c6a23c580846ad7ac56dc09864050605c40c54d02a1a50180eadcae5b66,
  0x361c859490e1d80d8e913da67b32a4a2e66a395c1311dc404ca80239a572a29b6b4ec32d233ab445076bb5156b100d73888d84742733db08346233506aa96ea82b4164199b003a8d2e238c,
  0x556306503a310c536437184ec1ca194224a4b8021491d46966da0510aca0a2c2e6b48522c09a6c86806b463214786c02d155821911a5ade2285a39b0443b51172542563b4c21662874040a,
  0x7750e48002404ea3a221a700acdd620f17b671690950071a662a84c6d0abc16a6e2d852d02e58a0e0a35563a4678148acc4b817b2ae2388234a922001292b54f32850250eca0a2d0b31d69,
  0x65c04b2d45b2648d5c99e6d8cd0c911851314506cacd8d9b155d82b0602541da3419898b8015b4d18a582cccc974631a340b05d0b19dba4a0279ab888918ca7614c38f52de62159dd1161b,
  0x1a8864b131937ab3191203ada4b96b236698d15ca640287216028469295a620c5baa83ab00dc0da48533932782d0426835ec0371eacda11a05c690986f6cb3a452c3dadc50032add32896a,
  0xc94d4d29c2208eb46a285935d5c999b5461155997660c4c14141004912eb408d04180a7102690bd8020686b84c0056dd511c86a2520b1988008ced404cb8c84e2cc1d2aa8a81a74c1b0772,
  0x34134ec53d1c70db1e19e6ed3aa7a04c589aaf569c9a9a33bae001cd4c4c02531c6408e0414596b8019e915082643886453ac0c2235bd4bc13180428553080b92340a9e933c0400930e499,
  0x8b0b862b403538c0a40a119399dd157716750c3c51308a8e398c0106e71a02c989b9bda301588cd6878359a9b44c001cb0ab04513da4c01c019857b07aa321a190400a12b2221314d804db,
  0x8d93017030b5a16c4140ac15d8449c4220e224b1b2ca52233b0b83d4085cc11aa91362358366734206e0916c42705ca5ab4146a80a5239aa06985388690a3560e50644dda501e6ae906c1d,
  0xa2a6c68b2980baa68bd568f6369d32c08548c20623c0c22db10a0056870b8246468d114e81c0906081538d109c9420ea6ec24330e95191da0332dc4036552b59d9455b3aa5a36b880419a3,
  0xde290a2a8ea72a26968a4620582994e038d24c205d6cd32430d4615d8c66006022846d8a2d050ae80916eab5db85a2e46a8c69125086c660a1b539818c9a900da83d51b1d008013a06d55,
  0xc39a1315d5844b6e4bab2089719a0369da00640cda0929b602085bb6a2562c663d85064a2eaf57504e6c2554c2c0534640784b5a5a82eda19d02d7046616e555c06ca6023a0a206a16ad3,
  0x249866c984e17a8a88625448cadd0d390cda75c33308d64a7494052a3da8a062d444639d4314aa398a4171550c70116381b6c06e4a9eaab402d7521845154ace2ac632a6a86319037714a2,
  0x6269a4d29440c1c1216b389283269537072931556a3327031101060230e1c1540285810d4134e00200c40b489088242db72100c541aac35a0969808855bc15050885cdab69034b3291ca8d,
  0x5a273065d55a561942a9023442e0eed024328a312b0654eeaf5d82052d268146f2718955c0556a528cb319c6e2986c2519a30112b7a9515609882c30b626b1b75cc56196c880061554ead5,
  0xb6330b882595a037abad509c01187058d703a92442934033999d03999611a121838eb8cdc22cd8b70a42466446202b993319400b3975cd122d77001028ba242dad4298a60561b6884c4774,
  0xb0bd4500ecd6996ba43766aba4c4d3aaa035b935a9ac26a8d94c4645caf643271920ad33013b8937049d15b29170178eb23600a2a45c4aca16a749b0ba5149255801984a3360802515cd6c,
  0x96b70dc9d3b08d93333557acd1a91ad03553764419819cd8ada70210486ec20c840681042138ca828d64631a5834016e9764c168ac61106c180f6570c2037061ad464441b3c1d218c19870,
  0x72ca118f485db2184c1722c99668d0791b5563162ac59d0862b282b4964c20ad068864c203598241885e6b5b4b404cc2a4c18000cc1ca5a01b3966609a2ac15aa4849300c5a040de5652c6,
  0x250a844305386aada84172d2e944674416a36d2914dda5cc9e781644bac410699d4357063610a0582f0685708cc29068a680131656c58b418818d205abaf646b042206d35a0468c79b060]

def columnCheck (i : ℕ) : Prop :=
  if h : i < 202 then columns i = columnPack params ⟨i,h⟩ else True

def inverseCheck (i : ℕ) : Prop :=
  if i < 190 then
    checkPacked 190 (packedCombination 202 columns (inverse[i]?.getD 0)) i 0 = true
  else True

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch00 : ∀ i : Fin 8, columnCheck (0+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch01 : ∀ i : Fin 8, columnCheck (8+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch02 : ∀ i : Fin 8, columnCheck (16+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch03 : ∀ i : Fin 8, columnCheck (24+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch04 : ∀ i : Fin 8, columnCheck (32+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch05 : ∀ i : Fin 8, columnCheck (40+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch06 : ∀ i : Fin 8, columnCheck (48+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch07 : ∀ i : Fin 8, columnCheck (56+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch08 : ∀ i : Fin 8, columnCheck (64+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch09 : ∀ i : Fin 8, columnCheck (72+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch10 : ∀ i : Fin 8, columnCheck (80+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch11 : ∀ i : Fin 8, columnCheck (88+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch12 : ∀ i : Fin 8, columnCheck (96+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch13 : ∀ i : Fin 8, columnCheck (104+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch14 : ∀ i : Fin 8, columnCheck (112+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch15 : ∀ i : Fin 8, columnCheck (120+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch16 : ∀ i : Fin 8, columnCheck (128+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch17 : ∀ i : Fin 8, columnCheck (136+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch18 : ∀ i : Fin 8, columnCheck (144+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch19 : ∀ i : Fin 8, columnCheck (152+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch20 : ∀ i : Fin 8, columnCheck (160+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch21 : ∀ i : Fin 8, columnCheck (168+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch22 : ∀ i : Fin 8, columnCheck (176+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch23 : ∀ i : Fin 8, columnCheck (184+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch24 : ∀ i : Fin 8, columnCheck (192+i.val) := by unfold columnCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem columnBatch25 : ∀ i : Fin 8, columnCheck (200+i.val) := by unfold columnCheck; decide +kernel

private theorem columnAll (i : Fin 202) : columnCheck i.val := by
  have hi := i.isLt
  let q := i.val / 8
  let r : Fin 8 := ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩
  have hq : q < 26 := by dsimp [q]; omega
  have e : i.val = 8*q+r.val := by dsimp [q,r]; omega
  rw [e]
  interval_cases q
  · exact columnBatch00 r
  · exact columnBatch01 r
  · exact columnBatch02 r
  · exact columnBatch03 r
  · exact columnBatch04 r
  · exact columnBatch05 r
  · exact columnBatch06 r
  · exact columnBatch07 r
  · exact columnBatch08 r
  · exact columnBatch09 r
  · exact columnBatch10 r
  · exact columnBatch11 r
  · exact columnBatch12 r
  · exact columnBatch13 r
  · exact columnBatch14 r
  · exact columnBatch15 r
  · exact columnBatch16 r
  · exact columnBatch17 r
  · exact columnBatch18 r
  · exact columnBatch19 r
  · exact columnBatch20 r
  · exact columnBatch21 r
  · exact columnBatch22 r
  · exact columnBatch23 r
  · exact columnBatch24 r
  · exact columnBatch25 r

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch00 : ∀ i : Fin 4, inverseCheck (0+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch01 : ∀ i : Fin 4, inverseCheck (4+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch02 : ∀ i : Fin 4, inverseCheck (8+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch03 : ∀ i : Fin 4, inverseCheck (12+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch04 : ∀ i : Fin 4, inverseCheck (16+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch05 : ∀ i : Fin 4, inverseCheck (20+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch06 : ∀ i : Fin 4, inverseCheck (24+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch07 : ∀ i : Fin 4, inverseCheck (28+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch08 : ∀ i : Fin 4, inverseCheck (32+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch09 : ∀ i : Fin 4, inverseCheck (36+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch10 : ∀ i : Fin 4, inverseCheck (40+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch11 : ∀ i : Fin 4, inverseCheck (44+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch12 : ∀ i : Fin 4, inverseCheck (48+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch13 : ∀ i : Fin 4, inverseCheck (52+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch14 : ∀ i : Fin 4, inverseCheck (56+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch15 : ∀ i : Fin 4, inverseCheck (60+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch16 : ∀ i : Fin 4, inverseCheck (64+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch17 : ∀ i : Fin 4, inverseCheck (68+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch18 : ∀ i : Fin 4, inverseCheck (72+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch19 : ∀ i : Fin 4, inverseCheck (76+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch20 : ∀ i : Fin 4, inverseCheck (80+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch21 : ∀ i : Fin 4, inverseCheck (84+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch22 : ∀ i : Fin 4, inverseCheck (88+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch23 : ∀ i : Fin 4, inverseCheck (92+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch24 : ∀ i : Fin 4, inverseCheck (96+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch25 : ∀ i : Fin 4, inverseCheck (100+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch26 : ∀ i : Fin 4, inverseCheck (104+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch27 : ∀ i : Fin 4, inverseCheck (108+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch28 : ∀ i : Fin 4, inverseCheck (112+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch29 : ∀ i : Fin 4, inverseCheck (116+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch30 : ∀ i : Fin 4, inverseCheck (120+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch31 : ∀ i : Fin 4, inverseCheck (124+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch32 : ∀ i : Fin 4, inverseCheck (128+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch33 : ∀ i : Fin 4, inverseCheck (132+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch34 : ∀ i : Fin 4, inverseCheck (136+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch35 : ∀ i : Fin 4, inverseCheck (140+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch36 : ∀ i : Fin 4, inverseCheck (144+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch37 : ∀ i : Fin 4, inverseCheck (148+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch38 : ∀ i : Fin 4, inverseCheck (152+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch39 : ∀ i : Fin 4, inverseCheck (156+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch40 : ∀ i : Fin 4, inverseCheck (160+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch41 : ∀ i : Fin 4, inverseCheck (164+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch42 : ∀ i : Fin 4, inverseCheck (168+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch43 : ∀ i : Fin 4, inverseCheck (172+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch44 : ∀ i : Fin 4, inverseCheck (176+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch45 : ∀ i : Fin 4, inverseCheck (180+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch46 : ∀ i : Fin 4, inverseCheck (184+i.val) := by unfold inverseCheck; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseBatch47 : ∀ i : Fin 4, inverseCheck (188+i.val) := by unfold inverseCheck; decide +kernel

private theorem inverseAll (i : Fin 190) : inverseCheck i.val := by
  have hi := i.isLt
  let q := i.val / 4
  let r : Fin 4 := ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩
  have hq : q < 48 := by dsimp [q]; omega
  have e : i.val = 4*q+r.val := by dsimp [q,r]; omega
  rw [e]
  interval_cases q
  · exact inverseBatch00 r
  · exact inverseBatch01 r
  · exact inverseBatch02 r
  · exact inverseBatch03 r
  · exact inverseBatch04 r
  · exact inverseBatch05 r
  · exact inverseBatch06 r
  · exact inverseBatch07 r
  · exact inverseBatch08 r
  · exact inverseBatch09 r
  · exact inverseBatch10 r
  · exact inverseBatch11 r
  · exact inverseBatch12 r
  · exact inverseBatch13 r
  · exact inverseBatch14 r
  · exact inverseBatch15 r
  · exact inverseBatch16 r
  · exact inverseBatch17 r
  · exact inverseBatch18 r
  · exact inverseBatch19 r
  · exact inverseBatch20 r
  · exact inverseBatch21 r
  · exact inverseBatch22 r
  · exact inverseBatch23 r
  · exact inverseBatch24 r
  · exact inverseBatch25 r
  · exact inverseBatch26 r
  · exact inverseBatch27 r
  · exact inverseBatch28 r
  · exact inverseBatch29 r
  · exact inverseBatch30 r
  · exact inverseBatch31 r
  · exact inverseBatch32 r
  · exact inverseBatch33 r
  · exact inverseBatch34 r
  · exact inverseBatch35 r
  · exact inverseBatch36 r
  · exact inverseBatch37 r
  · exact inverseBatch38 r
  · exact inverseBatch39 r
  · exact inverseBatch40 r
  · exact inverseBatch41 r
  · exact inverseBatch42 r
  · exact inverseBatch43 r
  · exact inverseBatch44 r
  · exact inverseBatch45 r
  · exact inverseBatch46 r
  · exact inverseBatch47 r

theorem border : CriticalTensor.RectBorder 5 8 9 2 18 5 := by
  apply border_of_surj params
  refine certified_surj params columns inverse (by decide) ?_ ?_
  · intro c
    simpa only [columnCheck, dif_pos c.isLt] using columnAll c
  · intro i j
    have h := inverseAll i
    rw [inverseCheck, if_pos i.isLt] at h
    simpa only [zero_add, Fin.ext_iff] using checkPacked_sound h j.isLt

end FriedlandBorderCert.Seed8

/-! The two parity seeds for the (5\) by (m\) by (m+1\) tensor family. -/

namespace FriedlandExtension

open OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R2_H1_R1

private theorem even_rank (t : ℕ) :
    5 * (8 + 2 * t) * (8 + 2 * t + 1) ⌈/⌉ (5 + (8 + 2 * t) + (8 + 2 * t + 1) - 2) =
      18 + 5 * t := by
  have h := expectedRank_even t
  change 5 * (2 * (t + 4)) * (2 * (t + 4) + 1) ⌈/⌉
    (5 + 2 * (t + 4) + (2 * (t + 4) + 1) - 2) = 5 * t + 18 at h
  rw [show 8 + 2 * t = 2 * (t + 4) by omega, add_comm 18]
  exact h

private theorem odd_rank (t : ℕ) :
    5 * (7 + 2 * t) * (7 + 2 * t + 1) ⌈/⌉ (5 + (7 + 2 * t) + (7 + 2 * t + 1) - 2) =
      16 + 5 * t := by
  have h := expectedRank_odd (t + 1)
  change 5 * (2 * (t + 1 + 2) + 1) * (2 * (t + 1 + 2) + 1 + 1) ⌈/⌉
    (5 + (2 * (t + 1 + 2) + 1) + (2 * (t + 1 + 2) + 1 + 1) - 2) = 5 * (t + 1) + 11 at h
  rwa [show 7 + 2 * t = 2 * (t + 1 + 2) + 1 by omega,
    show 16 + 5 * t = 5 * (t + 1) + 11 by omega]

theorem fiveByConsecutiveOfBorders
    (seven : CriticalTensor.RectBorder 5 7 8 2 16 5)
    (eight : CriticalTensor.RectBorder 5 8 9 2 18 5) :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R2_H1_R1.H2 := by
  intro m hm _
  have hcross := CriticalTensor.cross_width_two 5 (by decide)
  by_cases hparity : m % 2 = 0
  · let t := (m - 8) / 2 + 1
    have ht : m + 2 = 8 + 2*t := by dsimp [t]; omega
    have hg := CriticalTensor.grow_rect 5 8 9 2 18 5 t FriedlandSeeds.eight eight hcross
    have hr := even_rank t
    have hex := expectedRank_add_two hm
    change 5 * (m + 2) * (m + 2 + 1) ⌈/⌉ (5 + (m + 2) + (m + 2 + 1) - 2) = _ at hex
    rw [ht, hr] at hex
    change CriticalTensor.Spans 5 (m + 2) (m + 2 + 1) _
    rwa [ht, ← hex, show 8 + 2 * t + 1 = 9 + 2 * t by omega]
  · let t := (m - 7) / 2 + 1
    have ht : m + 2 = 7 + 2*t := by dsimp [t]; omega
    have hg := CriticalTensor.grow_rect 5 7 8 2 16 5 t FriedlandSeeds.seven seven hcross
    have hr := odd_rank t
    have hex := expectedRank_add_two hm
    change 5 * (m + 2) * (m + 2 + 1) ⌈/⌉ (5 + (m + 2) + (m + 2 + 1) - 2) = _ at hex
    rw [ht, hr] at hex
    change CriticalTensor.Spans 5 (m + 2) (m + 2 + 1) _
    rwa [ht, ← hex, show 7 + 2 * t + 1 = 8 + 2 * t by omega]

end FriedlandExtension

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R2_H1_R1.H2 := by
  exact FriedlandExtension.fiveByConsecutiveOfBorders
    FriedlandBorderCert.Seed7.border FriedlandBorderCert.Seed8.border
