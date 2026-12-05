import OMAReductions.R_Erdos101_erdos_101_R9_H2_R1_H2_R2_H2_R1
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
-- Credit: @sabinad2016
/-! Signed logarithmic coordinates turn the three canonical pencils into horizontal, vertical
and diagonal fibers. The pencil caps exclude the zero slope and zero intercept. Every
four-point carrier is therefore a pair of common translates of log |1+exp U| and log |1-exp U|
on the four signed charts. One chart is necessarily empty. We separate the single-quadrant
case from lines that span several sign branches, at least one of which has two witnesses. -/

namespace LogPencil101
open Finset Real
open scoped Classical

/-- A sign and a logarithmic magnitude recover a nonzero real number. -/
theorem recover (x : ℝ) (hx : x ≠ 0) :
    (if decide (0 < x) then (1:ℝ) else -1) * exp (log |x|) = x := by
  rw [exp_log (abs_pos.mpr hx)]
  rcases lt_or_gt_of_ne hx with hn|hp
  · simp [not_lt_of_gt hn,abs_of_neg hn]
  · simp [hp,abs_of_pos hp]

theorem tag_inj {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : (decide (0 < x),log |x|) = (decide (0 < y),log |y|)) : x=y := by
  have z := congrArg (fun p : Bool × ℝ => (if p.1 then (1:ℝ) else -1)*exp p.2) h
  exact (recover x hx).symm.trans (z.trans (recover y hy))

/-- On logarithmic magnitudes the third (origin) pencil is the diagonal pencil. Its
sign label is the parity of the two coordinate signs. -/
theorem ratio_tag (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    (decide (0 < y/x),log |y/x|) = ((decide (0<y) == decide (0<x)),log |y|-log |x|) := by
  apply Prod.ext
  · rcases lt_or_gt_of_ne hx with xn|xp <;> rcases lt_or_gt_of_ne hy with yn|yp
    · simp [not_lt_of_gt xn,not_lt_of_gt yn,div_pos_of_neg_of_neg yn xn]
    · simp [not_lt_of_gt xn,yp,not_lt_of_gt (div_neg_of_pos_of_neg yp xn)]
    · simp [xp,not_lt_of_gt yn,not_lt_of_gt (div_neg_of_neg_of_pos yn xp)]
    · simp [xp,yp,div_pos yp xp]
  · rw [abs_div,log_div (abs_ne_zero.mpr hy) (abs_ne_zero.mpr hx)]

/-- Signed-log image of one affine carrier. All its branches use the very same two
translations u,v. The only profiles are log |1+exp U| and log |1-exp U|. -/
theorem carrier (x y u v : ℝ) (s t : Bool) (hx : x≠0) (hy : y≠0) :
    let sign := fun b : Bool => if b then (1:ℝ) else -1
    let z := 1+sign s*sign (decide (0<x))*exp (log |x|+u)
    (z≠0 ∧ (decide (0<y),log |y|) = (decide (0<sign t*z),v+log |z|)) ↔
      y = (sign t*exp v)*(sign s*exp u)*x+sign t*exp v := by
  intro sign z
  have signabs (b) : |sign b|=1 := by cases b <;> norm_num [sign]
  have signnz (b) : sign b≠0 := by cases b <;> norm_num [sign]
  have zz : z = 1+sign s*exp u*x := by
    dsimp only [z]
    rw [exp_add]
    have h := recover x hx
    change sign (decide (0<x))*exp (log |x|)=x at h
    calc
      _ = 1+sign s*exp u*(sign (decide (0<x))*exp (log |x|)) := by ring
      _ = _ := by rw [h]
  let w := sign t*exp v*z
  have ww : w=(sign t*exp v)*(sign s*exp u)*x+sign t*exp v := by
    dsimp only [w]; rw [zz]; ring
  have pack (nz : z ≠ 0) : (decide (0<w),log |w|) = (decide (0<sign t*z),v+log |z|) := by
    apply Prod.ext
    · have shift : w=sign t*z*exp v := by dsimp [w]; ring
      simp only [shift,mul_pos_iff_of_pos_right (exp_pos v)]
    · dsimp only [w]
      rw [abs_mul,abs_mul,signabs,one_mul,abs_of_pos (exp_pos v),
        log_mul (exp_ne_zero v) (abs_ne_zero.mpr nz),log_exp]
  rw [← ww]
  constructor
  · rintro ⟨nz,eq⟩
    exact tag_inj hy (mul_ne_zero (mul_ne_zero (signnz _) (exp_ne_zero _)) nz)
      (eq.trans (pack nz).symm)
  · intro eq
    have nz : z≠0 := fun ez => hy (eq.trans (by simp [w,ez]))
    exact ⟨nz,by rw [eq]; exact pack nz⟩

/-- Pull a restricted incidence fiber through an injective chart. -/
theorem fiber {α β : Type*} [DecidableEq α] [DecidableEq β] (W : Finset α) (f : α → β)
    (s : Set.InjOn f (W : Set α)) (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ p ∈ W, Q (f p) ↔ P p) : ((W.image f).filter Q).card = (W.filter P).card := by
  classical
  have eq : (W.image f).filter Q=(W.filter P).image f := by
    ext y
    constructor
    · intro hh
      obtain ⟨hi,hy⟩ := mem_filter.mp hh
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      exact mem_image_of_mem f (mem_filter.mpr ⟨hp,(h p hp).mp hy⟩)
    · intro hh
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hh
      obtain ⟨hi,hy⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_image_of_mem f hi,(h p hi).mpr hy⟩
  rw [eq,card_image_of_injOn (s.mono (filter_subset _ _))]

end LogPencil101
namespace LogPencil101
open Real Finset
open scoped Classical

/-- The two ideal coordinate centers and the origin become the horizontal, vertical and
diagonal signed-log fibers. The other centers retain their determinant incidence equation. -/
theorem anchored (a : Fin 3 → ℝ) (px py qx qy : ℝ)
    (xp : px≠0) (yp : py≠0) (xq : qx≠0) (yq : qy≠0) :
    let e := fun t : ℝ => (decide (0<t),log |t|)
    let sign := fun b : Bool => if b then (1:ℝ) else -1
    let g := fun (p : Bool × ℝ) => sign p.1*exp p.2
    let d := fun (x y : Bool × ℝ) => ((y.1 == x.1),y.2-x.2)
    (if a=Pi.single 0 1 then e py=e qy else if a=Pi.single 1 1 then e px=e qx else
     if a=Pi.single 2 1 then d (e px) (e py)=d (e qx) (e qy) else
       a 0*(g (e py)-g (e qy))+a 1*(g (e qx)-g (e px))+a 2*(g (e px)*g (e qy)-g (e py)*g (e qx))=0) ↔
      a 0*(py-qy)+a 1*(qx-px)+a 2*(px*qy-py*qx)=0 := by
  intro e sign g d
  have inv (z : ℝ) (nz : z≠0) : g (e z)=z := recover z nz
  by_cases h0 : a=Pi.single 0 1
  · rw [if_pos h0,h0]
    norm_num [Pi.single_apply, sub_eq_zero, show (0:Fin 3) ≠ 1 by decide, show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 0 by decide, show (1:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide]
    exact ⟨fun h => tag_inj yp yq h,congrArg e⟩
  rw [if_neg h0]
  by_cases h1 : a=Pi.single 1 1
  · rw [if_pos h1,h1]
    norm_num [Pi.single_apply, sub_eq_zero, show (0:Fin 3) ≠ 1 by decide, show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 0 by decide, show (1:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide]
    exact ⟨fun h => (tag_inj xp xq h).symm,fun h => congrArg e h.symm⟩
  rw [if_neg h1]
  by_cases h2 : a=Pi.single 2 1
  · rw [if_pos h2,h2]
    norm_num [Pi.single_apply, sub_eq_zero, show (0:Fin 3) ≠ 1 by decide, show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 0 by decide, show (1:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide]
    have tp : e (py/px)=d (e px) (e py) := ratio_tag px py xp yp
    have tq : e (qy/qx)=d (e qx) (e qy) := ratio_tag qx qy xq yq
    rw [←tp,←tq]
    constructor
    · intro h
      have eq := (div_eq_div_iff xp xq).mp (tag_inj (div_ne_zero yp xp) (div_ne_zero yq xq) h)
      nlinarith only [eq]
    · intro h
      exact congrArg e ((div_eq_div_iff xp xq).mpr (by nlinarith only [h]))
  rw [if_neg h2,inv _ xp,inv _ yp,inv _ xq,inv _ yq]

/-- A four-point graph is neither horizontal nor an origin line: each of these
is already a fiber of one of the capped canonical pencils at every one of its points. -/
theorem genuine (P : Finset (ℝ × ℝ)) (p : ℝ × ℝ) (m k : ℝ)
    (linep : p.2=m*p.1+k) (four : (P.filter (fun q => q.2=m*q.1+k)).card=4)
    (cap : ∀ i : Fin 3, (P.filter (fun q =>
      ((Pi.single i (1:ℝ)) : Fin 3 → ℝ) 0*(p.2-q.2)+((Pi.single i (1:ℝ)) : Fin 3 → ℝ) 1*(q.1-p.1)+
      ((Pi.single i (1:ℝ)) : Fin 3 → ℝ) 2*(p.1*q.2-p.2*q.1)=0)).card ≤ 3) : m≠0 ∧ k≠0 := by
  classical
  constructor
  · rintro rfl
    have small := cap 0
    have inc : P.filter (fun q => q.2=0*q.1+k) ⊆ P.filter (fun q =>
      ((Pi.single (0:Fin 3) (1:ℝ)) : Fin 3 → ℝ) 0*(p.2-q.2)+((Pi.single (0:Fin 3) (1:ℝ)) : Fin 3 → ℝ) 1*(q.1-p.1)+
      ((Pi.single (0:Fin 3) (1:ℝ)) : Fin 3 → ℝ) 2*(p.1*q.2-p.2*q.1)=0) := by
      intro q hq
      obtain ⟨qq,eq⟩ := mem_filter.mp hq
      refine mem_filter.mpr ⟨qq,?_⟩
      norm_num [Pi.single_apply, sub_eq_zero, show (0:Fin 3) ≠ 1 by decide, show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 0 by decide, show (1:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide]
      linarith
    have b := (card_le_card inc).trans small
    omega
  · rintro rfl
    have small := cap 2
    have inc : P.filter (fun q => q.2=m*q.1+0) ⊆ P.filter (fun q =>
      ((Pi.single (2:Fin 3) (1:ℝ)) : Fin 3 → ℝ) 0*(p.2-q.2)+((Pi.single (2:Fin 3) (1:ℝ)) : Fin 3 → ℝ) 1*(q.1-p.1)+
      ((Pi.single (2:Fin 3) (1:ℝ)) : Fin 3 → ℝ) 2*(p.1*q.2-p.2*q.1)=0) := by
      intro q hq
      obtain ⟨qq,eq⟩ := mem_filter.mp hq
      refine mem_filter.mpr ⟨qq,?_⟩
      norm_num [Pi.single_apply, sub_eq_zero, show (0:Fin 3) ≠ 1 by decide, show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 0 by decide, show (1:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide]
      rw [linep,eq]
      ring
    have b := (card_le_card inc).trans small
    omega

end LogPencil101

namespace LogPencil101
open Finset Real
open scoped Classical

/-- Once a quadrant is missing, four witnesses include a pair in exactly the same quadrant. -/
theorem repeat_quadrant {α : Type*} [DecidableEq α] (L : Finset α) (tag : α → Bool × Bool)
    (m : Bool × Bool) (four : L.card=4) (missing : ∀ p ∈ L, tag p≠m) :
    ∃ p ∈ L, ∃ q ∈ L, p≠q ∧ tag p=tag q := by
  classical
  by_contra! none
  have inj : Set.InjOn tag (L : Set _) := by
    intro p hp q hq eq
    by_contra ne
    exact none p hp q hq ne eq
  have inc : L.image tag ⊆ (univ : Finset (Bool × Bool)).erase m := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    exact mem_erase.mpr ⟨missing p hp,mem_univ _⟩
  have b := card_le_card inc
  rw [card_image_of_injOn inj,four] at b
  have eq := card_erase_add_one (mem_univ m)
  have total : (univ : Finset (Bool × Bool)).card = 4 := by decide
  omega

/-- On the x-sign branch j, the normalized quantity is 1+exp U>0, so the
y-sign must be k. Thus one of the four quadrants is entirely absent. -/
theorem absent (j k x y : Bool) (u : ℝ)
    (h : let s := fun b : Bool => if b then (1:ℝ) else -1
      y=decide (0<s k*(1+s j*s x*exp u))) : (x,y)≠(j,!k) := by
  intro eq
  have ex := congrArg Prod.fst eq
  have ey := congrArg Prod.snd eq
  change x=j at ex
  change y=(!k) at ey
  subst x y
  have plus : 0<1+exp u := by positivity
  cases j <;> cases k <;> simp [plus] at h <;> linarith [exp_pos u]

end LogPencil101

namespace LogPencil101
open Real
open scoped Classical

/-- In signed-log coordinates, an additive midpoint yields a multiplicative midpoint when
the two endpoints have the same sign. The midpoint sign itself is immaterial. -/
theorem square_midpoint (p q r : Bool × ℝ) (parity : p.1=q.1) (mid : 2*r.2=p.2+q.2) :
    let X := fun z : Bool × ℝ => (if z.1 then (1:ℝ) else -1)*exp z.2
    X r ^ 2 = X p * X q := by
  intro X
  have m : exp r.2 ^ 2 = exp p.2 * exp q.2 := by
    rw [sq,←exp_add,←exp_add]
    exact congrArg exp (by linarith)
  rcases p with ⟨s,u⟩; rcases q with ⟨t,v⟩; rcases r with ⟨l,w⟩
  change s=t at parity
  subst t
  cases s <;> cases l <;> simpa [X] using m

/-- A genuine affine graph cannot carry three distinct simultaneous geometric progressions
in the two coordinates. In one quadrant its logarithmic image has no three-term progression. -/
theorem no_progression (m k px qx rx : ℝ) (mn : m≠0) (kn : k≠0)
    (xmid : rx^2=px*qx) (ymid : (m*rx+k)^2=(m*px+k)*(m*qx+k)) : px=qx := by
  have z : (m*k)*(2*rx-px-qx)=0 := by
    linear_combination ymid - m^2*xmid
  have a := (mul_eq_zero.mp z).resolve_left (mul_ne_zero mn kn)
  have eq : rx=(px+qx)/2 := by linarith
  rw [eq] at xmid
  have sq : (px-qx)^2=0 := by nlinarith only [xmid]
  exact sub_eq_zero.mp ((sq_eq_zero_iff).mp sq)
end LogPencil101
namespace OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R2_H2_R1_H2_R2
open scoped Classical
/-- Four-witness incidence estimate when all the witnesses use a single sign quadrant.
In that quadrant every carrier is a translate of log |1±exp U| on a fixed sign branch, and its log-magnitudes contain no nonconstant three-term progression. -/
def H1 : Prop :=
  let Z := (Bool × ℝ) × (Bool × ℝ)
  let s := fun b : Bool => if b then (1:ℝ) else -1
  let x := fun (z : Bool × ℝ) => s z.1*Real.exp z.2
  let d := fun (p : Z) => ((p.2.1 == p.1.1),p.2.2-p.1.2)
  let I := fun (a : Fin 3 → ℝ) (p q : Z) =>
    if a=Pi.single 0 1 then p.2=q.2 else if a=Pi.single 1 1 then p.1=q.1 else
    if a=Pi.single 2 1 then d p=d q else a 0*(x p.2-x q.2)+a 1*(x q.1-x p.1)+a 2*(x p.1*x q.2-x p.2*x q.1)=0
  let F := fun (T : Finset Z) (u v : ℝ) (j k : Bool) => T.filter fun p =>
    let z := 1+s j*s p.1.1*Real.exp (p.1.2+u)
    z≠0 ∧ p.2=(decide (0<s k*z),v+Real.log |z|)
  let one := fun (L : Finset Z) => ∀ p ∈ L, ∀ q ∈ L, p.1.1=q.1.1 ∧ p.2.1=q.2.1
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ (T : Finset Z) (A : Finset (Fin 3 → ℝ)),
    let full := fun p => ∀ a ∈ A, (T.filter (I a p)).card=3
    N ≤ T.card → A.card=5 → (∀ i : Fin 3, Pi.single i 1 ∈ A) →
    (∀ a ∈ A, ∀ b ∈ A, a≠b → ∀ t : ℝ, a≠t • b) → (∀ a ∈ A, ∀ p ∈ T, (T.filter (I a p)).card ≤ 3) →
    (∀ u v j k, (F T u v j k).card ≤ 4) →
    (((T ×ˢ T).filter fun e => e.1≠e.2 ∧ full e.1 ∧ full e.2 ∧ ∃ u v j k,
      let L := F T u v j k
      L.card=4 ∧ e.1 ∈ L ∧ e.2 ∈ L ∧ one L ∧ ∀ p ∈ L, ∀ q ∈ L, ∀ r ∈ L, p≠q →
        (2*r.1.2,2*r.2.2)≠(p.1.2+q.1.2,p.2.2+q.2.2)).card : ℝ) < δ*(T.card : ℝ)^2

/-- Mixed-quadrant incidence estimate. Witnesses now occur on several branches but the two
real translation parameters are shared across every branch of the carrier. -/
def H2 : Prop :=
  let Z := (Bool × ℝ) × (Bool × ℝ)
  let s := fun b : Bool => if b then (1:ℝ) else -1
  let x := fun (z : Bool × ℝ) => s z.1*Real.exp z.2
  let d := fun (p : Z) => ((p.2.1 == p.1.1),p.2.2-p.1.2)
  let I := fun (a : Fin 3 → ℝ) (p q : Z) =>
    if a=Pi.single 0 1 then p.2=q.2 else if a=Pi.single 1 1 then p.1=q.1 else
    if a=Pi.single 2 1 then d p=d q else a 0*(x p.2-x q.2)+a 1*(x q.1-x p.1)+a 2*(x p.1*x q.2-x p.2*x q.1)=0
  let F := fun (T : Finset Z) (u v : ℝ) (j k : Bool) => T.filter fun p =>
    let z := 1+s j*s p.1.1*Real.exp (p.1.2+u)
    z≠0 ∧ p.2=(decide (0<s k*z),v+Real.log |z|)
  let one := fun (L : Finset Z) => ∀ p ∈ L, ∀ q ∈ L, p.1.1=q.1.1 ∧ p.2.1=q.2.1
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ (T : Finset Z) (A : Finset (Fin 3 → ℝ)),
    let full := fun p => ∀ a ∈ A, (T.filter (I a p)).card=3
    N ≤ T.card → A.card=5 → (∀ i : Fin 3, Pi.single i 1 ∈ A) →
    (∀ a ∈ A, ∀ b ∈ A, a≠b → ∀ t : ℝ, a≠t • b) → (∀ a ∈ A, ∀ p ∈ T, (T.filter (I a p)).card ≤ 3) →
    (∀ u v j k, (F T u v j k).card ≤ 4) →
    (((T ×ˢ T).filter fun e => e.1≠e.2 ∧ full e.1 ∧ full e.2 ∧ ∃ u v j k,
      let L := F T u v j k
      L.card=4 ∧ e.1 ∈ L ∧ e.2 ∈ L ∧ ¬one L ∧ ∃ p ∈ L, ∃ q ∈ L, p≠q ∧ p.1.1=q.1.1 ∧ p.2.1=q.2.1).card : ℝ) < δ*(T.card : ℝ)^2

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R2_H2_R1.H2 := by
  classical
  intro single mixed δ dp
  obtain ⟨N,singleBound⟩ := single (δ/2) (half_pos dp)
  obtain ⟨M,mixedBound⟩ := mixed (δ/2) (half_pos dp)
  refine ⟨max N M,?_⟩
  intro P A oldFiber oldFull oldLine size acard canonical sep nz cap graphs
  let Z := (Bool × ℝ) × (Bool × ℝ)
  let sign := fun b : Bool => if b then (1:ℝ) else -1
  let key := fun t : ℝ => (decide (0<t),Real.log |t|)
  let pack := fun p : ℝ × ℝ => (key p.1,key p.2)
  let X := fun (z : Bool × ℝ) => sign z.1*Real.exp z.2
  let d := fun (p : Z) => ((p.2.1 == p.1.1),p.2.2-p.1.2)
  let I := fun (a : Fin 3 → ℝ) (p q : Z) =>
    if a=Pi.single 0 1 then p.2=q.2 else if a=Pi.single 1 1 then p.1=q.1 else
    if a=Pi.single 2 1 then d p=d q else a 0*(X p.2-X q.2)+a 1*(X q.1-X p.1)+a 2*(X p.1*X q.2-X p.2*X q.1)=0
  let T := P.image pack
  let hit := fun (u v : ℝ) (j k : Bool) (p : Z) =>
    let z := 1+sign j*sign p.1.1*Real.exp (p.1.2+u)
    z≠0 ∧ p.2=(decide (0<sign k*z),v+Real.log |z|)
  let F := fun u v j k => T.filter (hit u v j k)
  let one := fun (L : Finset Z) => ∀ p ∈ L, ∀ q ∈ L, p.1.1=q.1.1 ∧ p.2.1=q.2.1
  let simple := fun (L : Finset Z) => one L ∧ ∀ p ∈ L, ∀ q ∈ L, ∀ r ∈ L, p≠q →
    (2*r.1.2,2*r.2.2)≠(p.1.2+q.1.2,p.2.2+q.2.2)
  let mix := fun (L : Finset Z) => ¬one L ∧ ∃ p ∈ L, ∃ q ∈ L, p≠q ∧ p.1.1=q.1.1 ∧ p.2.1=q.2.1
  let full := fun p => ∀ a ∈ A, (T.filter (I a p)).card=3
  let E := fun (slot : Finset Z → Prop) => (T ×ˢ T).filter fun e =>
    e.1≠e.2 ∧ full e.1 ∧ full e.2 ∧ ∃ u v j k,
      (F u v j k).card=4 ∧ e.1 ∈ F u v j k ∧ e.2 ∈ F u v j k ∧ slot (F u v j k)
  have pi : Set.InjOn pack (P : Set _) := by
    intro p hp q hq eq
    exact Prod.ext (LogPencil101.tag_inj (nz p hp).1 (nz q hq).1 (congrArg Prod.fst eq))
      (LogPencil101.tag_inj (nz p hp).2 (nz q hq).2 (congrArg Prod.snd eq))
  have tc : T.card=P.card := Finset.card_image_of_injOn pi
  have fibers (a : Fin 3 → ℝ) (p) (hp : p ∈ P) : (T.filter (I a (pack p))).card=(oldFiber a p).card := by
    apply LogPencil101.fiber P pack pi
    intro q hq
    exact LogPencil101.anchored a p.1 p.2 q.1 q.2 (nz p hp).1 (nz p hp).2 (nz q hq).1 (nz q hq).2
  have fcap (a) (ha : a ∈ A) (p) (hp : p ∈ T) : (T.filter (I a p)).card ≤3 := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact (fibers a q hq).le.trans (cap a ha q hq)
  have whole (p) (hp : p ∈ P) (fp : oldFull p) : full (pack p) := by
    intro a ha
    exact (fibers a p hp).trans (fp a ha)
  let B := fun (v : ℝ) (k : Bool) => sign k*Real.exp v
  let S := fun (u v : ℝ) (j k : Bool) => B v k*(sign j*Real.exp u)
  have curve (u v) (j k) (p) (hp : p ∈ P) : hit u v j k (pack p) ↔ p.2=S u v j k*p.1+B v k :=
    LogPencil101.carrier p.1 p.2 u v j k (nz p hp).1 (nz p hp).2
  have count (u v) (j k) : (F u v j k).card=(oldLine (S u v j k) (B v k)).card :=
    LogPencil101.fiber P pack pi _ _ (curve u v j k)
  have gcap (u v) (j k) : (F u v j k).card ≤4 := (count ..).le.trans (graphs _ _)
  have first : ((E simple).card : ℝ) < δ/2*(T.card : ℝ)^2 :=
    singleBound T A (by rw [tc]; exact (le_max_left N M).trans size) acard canonical sep fcap gcap
  have second : ((E mix).card : ℝ) < δ/2*(T.card : ℝ)^2 :=
    mixedBound T A (by rw [tc]; exact (le_max_right N M).trans size) acard canonical sep fcap gcap
  let edges := (P ×ˢ P).filter fun e => e.1≠e.2 ∧ oldFull e.1 ∧ oldFull e.2 ∧
    ∃ m k, (oldLine m k).card=4 ∧ e.1 ∈ oldLine m k ∧ e.2 ∈ oldLine m k
  let pair := fun e : (ℝ × ℝ) × (ℝ × ℝ) => (pack e.1,pack e.2)
  have card : edges.card ≤ ((E simple) ∪ (E mix)).card := by
    apply Finset.card_le_card_of_injOn pair
    · intro e he
      obtain ⟨prod,ne,fu,fv,m,k,four,mu,mv⟩ := Finset.mem_filter.mp he
      obtain ⟨pu,pv⟩ := Finset.mem_product.mp prod
      obtain ⟨mn,kn⟩ := LogPencil101.genuine P e.1 m k (Finset.mem_filter.mp mu).2 four
        (fun i => cap _ (canonical i) _ pu)
      let u := Real.log |m/k|
      let v := Real.log |k|
      let j := decide ((0 : ℝ) < (m / k))
      let l := decide (0<k)
      have bk : B v l=k := LogPencil101.recover k kn
      have sm : S u v j l=m := by
        change B v l*(sign j*Real.exp u)=m
        rw [bk,show sign j*Real.exp u=m/k from LogPencil101.recover _ (div_ne_zero mn kn)]
        field_simp [kn]
      have four' : (F u v j l).card=4 := by rw [count,sm,bk]; exact four
      have image (p) (hp : p ∈ oldLine m k) : pack p ∈ F u v j l := by
        obtain ⟨pm,eq⟩ := Finset.mem_filter.mp hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem pack pm,(curve u v j l p pm).mpr ?_⟩
        simpa only [sm,bk] using eq
      have enter (slot : Finset Z → Prop) (hs : slot (F u v j l)) : pair e ∈ E slot :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem pack pu,Finset.mem_image_of_mem pack pv⟩,
          fun eq => ne (pi pu pv eq),whole _ pu fu,whole _ pv fv,u,v,j,l,four',image _ mu,image _ mv,hs⟩
      by_cases same : one (F u v j l)
      · refine Finset.mem_union_left _ (enter simple ⟨same,?_⟩)
        intro p hp q hq r hr ne mid
        obtain ⟨p,pm,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hp).1
        obtain ⟨q,qm,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hq).1
        obtain ⟨r,rm,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hr).1
        have both := same _ hp _ hq
        have xmid := LogPencil101.square_midpoint (key p.1) (key q.1) (key r.1) both.1 (congrArg Prod.fst mid)
        have ymid := LogPencil101.square_midpoint (key p.2) (key q.2) (key r.2) both.2 (congrArg Prod.snd mid)
        have recover (z) (zn : z≠0) : X (key z)=z := LogPencil101.recover _ zn
        change X (key r.1)^2=X (key p.1)*X (key q.1) at xmid
        change X (key r.2)^2=X (key p.2)*X (key q.2) at ymid
        rw [recover _ (nz _ rm).1,recover _ (nz _ pm).1,recover _ (nz _ qm).1] at xmid
        rw [recover _ (nz _ rm).2,recover _ (nz _ pm).2,recover _ (nz _ qm).2] at ymid
        have on {z} (zm : z ∈ P) (zh : pack z ∈ F u v j l) : z.2=m*z.1+k := by
          simpa only [sm,bk] using (curve u v j l z zm).mp (Finset.mem_filter.mp zh).2
        rw [on rm hr,on pm hp,on qm hq] at ymid
        have ex := LogPencil101.no_progression m k p.1 q.1 r.1 mn kn xmid ymid
        exact ne (congrArg pack (Prod.ext ex (by rw [on pm hp,on qm hq,ex])))
      · let tag := fun p : Z => (p.1.1,p.2.1)
        have missing (p : Z) (hp : p ∈ F u v j l) : tag p≠(j,!l) := by
          have ys := congrArg Prod.fst (Finset.mem_filter.mp hp).2.2
          exact LogPencil101.absent j l p.1.1 p.2.1 (p.1.2+u) ys
        obtain ⟨p,hp,q,hq,ne,eq⟩ := LogPencil101.repeat_quadrant _ tag (j,!l) four' missing
        exact Finset.mem_union_right _ (enter mix ⟨same,p,hp,q,hq,ne,congrArg (fun z : Bool × Bool => z.1) eq,congrArg (fun z : Bool × Bool => z.2) eq⟩)
    · intro e he f hf eq
      obtain ⟨e1,e2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp he).1
      obtain ⟨f1,f2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hf).1
      exact Prod.ext (pi e1 f1 (congrArg Prod.fst eq)) (pi e2 f2 (congrArg Prod.snd eq))
  change (edges.card : ℝ) < δ * (P.card : ℝ)^2
  calc
    (edges.card : ℝ) ≤ (((E simple).card + (E mix).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr (card.trans (Finset.card_union_le (E simple) (E mix)))
    _ = ((E simple).card : ℝ) + ((E mix).card : ℝ) := Nat.cast_add _ _
    _ < (δ/2) * (T.card : ℝ)^2 + (δ/2) * (T.card : ℝ)^2 := add_lt_add first second
    _ = δ * (P.card : ℝ)^2 := by rw [tc]; ring

end OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R2_H2_R1_H2_R2
