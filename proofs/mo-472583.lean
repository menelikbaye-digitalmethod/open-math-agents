import OMAStatements.S_mo_472583

import Mathlib


/-!
# A six-link cube path has length at least 11.105

The statement was formalized by @jarrettbranch. The geometric reduction in the CubePathPrior namespace is due to @UlteriorAI (LeftToSolve PR 113145, Apache-2.0). The rational certificates, analytic estimate and proofs of exhaustiveness are by @NOELOO6. Marco Ripà credits DR.LL with an earlier optimality argument in OEIS A373537.
-/

/-! Rational enclosures used for the remaining cube path inequalities.
The lower square root is rounded down to six decimal places. -/
namespace Conjectures.CubePath

structure Interval where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq, Repr

def Interval.Holds (a : Interval) (x : ℝ) : Prop := (a.lo : ℝ) ≤ x ∧ x ≤ (a.hi : ℝ)
def single (q : ℚ) : Interval := ⟨q,q⟩
def addI (a b : Interval) : Interval := ⟨a.lo+b.lo,a.hi+b.hi⟩
def scaleI (q : ℚ) (a : Interval) : Interval :=
  if 0 ≤ q then ⟨q*a.lo,q*a.hi⟩ else ⟨q*a.hi,q*a.lo⟩
def positiveI (a : Interval) : Interval := ⟨max 0 a.lo,max 0 a.hi⟩
def meetI (a b : Interval) : Interval := ⟨max a.lo b.lo,min a.hi b.hi⟩

lemma holds_single (q : ℚ) : (single q).Holds q := ⟨le_rfl,le_rfl⟩
lemma holds_add {a b : Interval} {x y : ℝ} (h : a.Holds x) (k : b.Holds y) :
    (addI a b).Holds (x+y) := by
  simpa [Interval.Holds,addI] using And.intro (add_le_add h.1 k.1) (add_le_add h.2 k.2)
lemma holds_scale (q : ℚ) {a : Interval} {x : ℝ} (h : a.Holds x) :
    (scaleI q a).Holds ((q:ℝ)*x) := by
  by_cases hq : 0≤ q
  · have h' : (0:ℝ)≤ q := by exact_mod_cast hq
    simpa [Interval.Holds,scaleI,hq] using And.intro (mul_le_mul_of_nonneg_left h.1 h') (mul_le_mul_of_nonneg_left h.2 h')
  · have h' : (q:ℝ)≤0 := by exact_mod_cast (le_of_not_ge hq)
    simpa [Interval.Holds,scaleI,hq] using And.intro (mul_le_mul_of_nonpos_left h.2 h') (mul_le_mul_of_nonpos_left h.1 h')
lemma holds_positive {a : Interval} {x : ℝ} (h : a.Holds x) (hx : 0≤ x) : (positiveI a).Holds x := by
  simpa [Interval.Holds,positiveI] using And.intro (max_le hx h.1) (le_max_of_le_right h.2)
lemma holds_meet {a b : Interval} {x : ℝ} (h : a.Holds x) (k : b.Holds x) :
    (meetI a b).Holds x := by
  simpa [Interval.Holds,meetI] using And.intro (max_le h.1 k.1) (le_min h.2 k.2)

def ratioI (a b : Interval) (cap : ℚ) : Interval :=
  ⟨if 0<b.hi then a.lo/b.hi else 0, if 0<b.lo then min cap (a.hi/b.lo) else cap⟩

lemma holds_ratio {a b : Interval} {x y : ℝ} {cap : ℚ} (ha : a.Holds (x*y)) (hb : b.Holds y)
    (hx : 0≤ x) (hc : x≤ (cap:ℝ)) : (ratioI a b cap).Holds x := by
  change ((if 0<b.hi then a.lo/b.hi else 0 : ℚ):ℝ)≤ x ∧ x≤ ((if 0<b.lo then min cap (a.hi/b.lo) else cap : ℚ):ℝ)
  constructor
  · split_ifs with hh
    · push_cast
      apply (div_le_iff₀ (by exact_mod_cast hh : (0:ℝ)<b.hi)).2
      exact ha.1.trans (mul_le_mul_of_nonneg_left hb.2 hx)
    · simpa using hx
  · split_ifs with hl
    · push_cast
      exact le_min hc ((le_div_iff₀ (by exact_mod_cast hl : (0:ℝ)<b.lo)).2
        ((mul_le_mul_of_nonneg_left hb.1 hx).trans ha.2))
    · exact hc

def mulPosI (a b : Interval) : Interval := ⟨a.lo*b.lo,a.hi*b.hi⟩
lemma holds_mulPos {a b : Interval} {x y : ℝ} (h : a.Holds x) (k : b.Holds y)
    (ha : 0≤ a.lo) (hb : 0≤ b.lo) : (mulPosI a b).Holds (x*y) := by
  have h₁ : (0:ℝ)≤ a.lo := by exact_mod_cast ha
  have h₂ : (0:ℝ)≤ b.lo := by exact_mod_cast hb
  simpa [Interval.Holds,mulPosI] using And.intro
    (mul_le_mul h.1 k.1 h₂ (h₁.trans h.1))
    (mul_le_mul h.2 k.2 (h₂.trans k.1) ((h₁.trans h.1).trans h.2))

def sqMin (a : Interval) : ℚ := (max 0 (max a.lo (-a.hi)))^2
lemma sqMin_le {a : Interval} {x : ℝ} (h : a.Holds x) : (sqMin a:ℝ) ≤ x^2 := by
  have hb : max 0 (max (a.lo:ℝ) (-(a.hi:ℝ))) ≤ |x| :=
    max_le (abs_nonneg _) (max_le (h.1.trans (le_abs_self _)) ((neg_le_neg h.2).trans (neg_le_abs _)))
  simpa [sqMin,sq_abs] using (pow_le_pow_left₀ (le_max_left 0 _) hb 2)

def rootLo (q : ℚ) : ℚ := (Nat.sqrt ⌊q*1000000000000⌋₊ : ℚ)/1000000

lemma rootLo_nonneg (q : ℚ) : 0≤ rootLo q := by unfold rootLo; positivity
lemma rootLo_sq (q : ℚ) (hq : 0≤ q) : rootLo q ^ 2 ≤ q := by
  have hs := Nat.sqrt_le ⌊q*1000000000000⌋₊
  have hQ : (Nat.sqrt ⌊q*1000000000000⌋₊ : ℚ)*(Nat.sqrt ⌊q*1000000000000⌋₊ : ℚ) ≤
      (⌊q*1000000000000⌋₊ : ℚ) := by exact_mod_cast hs
  have hf := Nat.floor_le (show (0:ℚ)≤ q*1000000000000 by positivity)
  unfold rootLo
  nlinarith only [hQ,hf]
lemma rootLo_le {q : ℚ} {r : ℝ} (hq : 0≤ q) (hr : 0≤ r) (h : (q:ℝ)≤ r^2) : (rootLo q:ℝ)≤ r := by
  have hs : (rootLo q:ℝ)^2≤ (q:ℝ) := by exact_mod_cast rootLo_sq q hq
  exact (sq_le_sq₀ (by exact_mod_cast rootLo_nonneg q) hr).1 (hs.trans h)
end Conjectures.CubePath

namespace Conjectures.CubePath

structure Triple (α : Type) where
  x : α
  y : α
  z : α
  deriving DecidableEq, Repr, Inhabited

theorem Triple.ext {α : Type} {a b : Triple α} (hx : a.x=b.x) (hy : a.y=b.y) (hz : a.z=b.z) : a=b := by
  cases a
  cases b
  simp_all

abbrev Box := Triple Interval
abbrev Rows := Triple (Triple ℚ)
def Triple.map {α β : Type} (f : α → β) (v : Triple α) : Triple β := ⟨f v.x,f v.y,f v.z⟩
def Triple.All {α : Type} (p : α → Prop) (v : Triple α) := p v.x ∧ p v.y ∧ p v.z

def BoxHolds (b : Box) (p : Triple ℝ) := b.x.Holds p.x ∧ b.y.Holds p.y ∧ b.z.Holds p.z

structure Aff where
  constant : ℚ
  coef : Triple ℚ
  deriving DecidableEq, Repr, Inhabited

def linear (r : Triple ℚ) (v : Triple ℝ) : ℝ := r.x*v.x+r.y*v.y+r.z*v.z
def linearI (r : Triple ℚ) (v : Box) : Interval :=
  addI (addI (scaleI r.x v.x) (scaleI r.y v.y)) (scaleI r.z v.z)
def affineI (a : Aff) (v : Box) : Interval := addI (single a.constant) (linearI a.coef v)
def affine (a : Aff) (v : Triple ℝ) : ℝ := a.constant + linear a.coef v
def imageI (m : Triple Aff) (b : Box) : Box := m.map (fun a => affineI a b)
def imageR (m : Triple Aff) (v : Triple ℝ) := m.map (fun a => affine a v)

lemma holds_linear {b : Box} {p : Triple ℝ} (h : BoxHolds b p) (r : Triple ℚ) :
    (linearI r b).Holds (linear r p) :=
  holds_add (holds_add (holds_scale r.x h.1) (holds_scale r.y h.2.1)) (holds_scale r.z h.2.2)
lemma holds_affine {b : Box} {p : Triple ℝ} (h : BoxHolds b p) (a : Aff) :
    (affineI a b).Holds (affine a p) := holds_add (holds_single _) (holds_linear h a.coef)
lemma holds_image {b : Box} {p : Triple ℝ} (h : BoxHolds b p) (m : Triple Aff) :
    BoxHolds (imageI m b) (imageR m p) :=
  ⟨holds_affine h _,holds_affine h _,holds_affine h _⟩

def sqLength (rows : Rows) (v : Triple ℝ) :=
  (linear rows.x v)^2+(linear rows.y v)^2+(linear rows.z v)^2
noncomputable def length3 (rows : Rows) (v : Triple ℝ) := Real.sqrt (sqLength rows v)
lemma sqLength_nonneg (rows : Rows) (v : Triple ℝ) : 0≤ sqLength rows v := by unfold sqLength; positivity
lemma length3_nonneg (rows : Rows) (v : Triple ℝ) : 0≤ length3 rows v := Real.sqrt_nonneg _
lemma length3_sq (rows : Rows) (v : Triple ℝ) : (length3 rows v)^2=sqLength rows v :=
  Real.sq_sqrt (sqLength_nonneg ..)

def normLower (rows : Rows) (b : Box) : ℚ :=
  rootLo (sqMin (linearI rows.x b) + sqMin (linearI rows.y b) + sqMin (linearI rows.z b))
lemma normLower_nonneg (rows : Rows) (b : Box) : 0≤ normLower rows b := rootLo_nonneg _
lemma normLower_le {b : Box} {p : Triple ℝ} (hb : BoxHolds b p) (rows : Rows) :
    (normLower rows b:ℝ) ≤ length3 rows p := by
  apply rootLo_le (q := sqMin (linearI rows.x b) + sqMin (linearI rows.y b) + sqMin (linearI rows.z b))
  · unfold sqMin; positivity
  · exact length3_nonneg ..
  · rw [length3_sq]
    push_cast
    exact add_le_add (add_le_add (sqMin_le (holds_linear hb _)) (sqMin_le (holds_linear hb _)))
      (sqMin_le (holds_linear hb _))

def coords (s t u : ℝ) : Triple ℝ := ⟨s*t*u,t*u,u⟩
def axis : Triple ℝ := ⟨1,0,0⟩
def axisBox : Box := ⟨single 1,single 0,single 0⟩
lemma axis_holds : BoxHolds axisBox axis := by norm_num [BoxHolds,axisBox,axis,Interval.Holds,single]
noncomputable def halfCost (r : Rows) (s t u : ℝ) :=
  (1+s)*length3 r axis+(1+t)*length3 r ⟨s,1,0⟩+(1+u)*length3 r ⟨s*t,t,1⟩
lemma norm_tip (r : Rows) (s t u : ℝ) (hu : 0≤ u) :
    length3 r (coords s t u)=u*length3 r ⟨s*t,t,1⟩ := by
  apply (sq_eq_sq₀ (length3_nonneg ..) (mul_nonneg hu (length3_nonneg ..))).mp
  rw [mul_pow,length3_sq,length3_sq]
  simp only [sqLength,linear,coords]
  ring

end Conjectures.CubePath

namespace Conjectures.CubePath

def feasible (b : Box) : Bool := decide (0≤ b.x.hi ∧ 0≤ b.y.hi ∧ 0≤ b.z.hi ∧
    b.x.lo≤11*b.y.hi ∧ b.y.lo≤11*b.z.hi)
structure Small (s t u : ℝ) : Prop where
  hs : 0≤ s
  ht : 0≤ t
  hu : 0≤ u
  cs : s≤11
  ct : t≤11

lemma feasible_of {b : Box} {s t u : ℝ} (h : BoxHolds b (coords s t u)) (k : Small s t u) :
    feasible b = true := by
  obtain ⟨hx,hy,hz⟩ := h
  change b.x.Holds (s*t*u) at hx
  change b.y.Holds (t*u) at hy
  change b.z.Holds u at hz
  apply decide_eq_true
  have v := mul_nonneg k.ht k.hu
  have w : 0≤ s*t*u := mul_nonneg (mul_nonneg k.hs k.ht) k.hu
  have c₁ : s*t*u≤11*t*u := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k.cs k.ht) k.hu
  have c₂ := mul_le_mul_of_nonneg_right k.ct k.hu
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact_mod_cast w.trans hx.2
  · exact_mod_cast v.trans hy.2
  · exact_mod_cast k.hu.trans hz.2
  · have : (b.x.lo:ℝ)≤11*(b.y.hi:ℝ) := by linarith [hx.1,hy.2,c₁]
    exact_mod_cast this
  · have : (b.y.lo:ℝ)≤11*(b.z.hi:ℝ) := by linarith [hy.1,hz.2,c₂]
    exact_mod_cast this

def halfLower (r : Rows) (b : Box) : ℚ :=
  let p := positiveI b.x
  let q := positiveI b.y
  let u := positiveI b.z
  let s := ratioI p q 11
  let t := ratioI q u 11
  let st := meetI (ratioI p u 121) (mulPosI s t)
  let n₁ := normLower r axisBox
  let n₂ := normLower r ⟨s,single 1,single 0⟩
  let n₃ := normLower r ⟨st,t,single 1⟩
  (1+s.lo)*n₁+(1+t.lo)*n₂+max ((1+u.lo)*n₃) (n₃+normLower r ⟨p,q,u⟩)

lemma ratio_pos_lo (a b : Interval) (cap : ℚ) (ha : 0≤ a.lo) : 0≤ (ratioI a b cap).lo := by
  unfold ratioI; split_ifs <;> first | positivity | exact le_rfl

lemma halfLower_le {b : Box} {s t u : ℝ} (h : BoxHolds b (coords s t u)) (k : Small s t u)
    (r : Rows) : (halfLower r b:ℝ) ≤ halfCost r s t u := by
  let p := positiveI b.x
  let q := positiveI b.y
  let U := positiveI b.z
  let S := ratioI p q 11
  let T := ratioI q U 11
  let ST := meetI (ratioI p U 121) (mulPosI S T)
  have p0 : 0≤ p.lo := le_max_left .. 
  have q0 : 0≤ q.lo := le_max_left ..
  have U0 : 0≤ U.lo := le_max_left ..
  have hp : p.Holds (s*t*u) := holds_positive h.1 (mul_nonneg (mul_nonneg k.hs k.ht) k.hu)
  have hq : q.Holds (t*u) := holds_positive h.2.1 (mul_nonneg k.ht k.hu)
  have hu : U.Holds u := holds_positive h.2.2 k.hu
  have hs : S.Holds s := holds_ratio (by simpa [mul_assoc] using hp) hq k.hs (by simpa using k.cs)
  have ht : T.Holds t := holds_ratio hq hu k.ht (by simpa using k.ct)
  have sc : s*t≤121 := by nlinarith [mul_nonneg (sub_nonneg.mpr k.cs) k.ht,k.ct]
  have hst : ST.Holds (s*t) := holds_meet (holds_ratio hp hu (mul_nonneg k.hs k.ht) (by simpa using sc))
    (holds_mulPos hs ht (ratio_pos_lo _ _ _ p0) (ratio_pos_lo _ _ _ q0))
  have h2box : BoxHolds ⟨S,single 1,single 0⟩ ⟨s,1,0⟩ := ⟨hs, by norm_num [single,Interval.Holds],by norm_num [single,Interval.Holds]⟩
  have h3box : BoxHolds ⟨ST,T,single 1⟩ ⟨s*t,t,1⟩ := ⟨hst,ht,by norm_num [single,Interval.Holds]⟩
  have htip : BoxHolds ⟨p,q,U⟩ (coords s t u) := ⟨hp,hq,hu⟩
  have h₁ := normLower_le axis_holds r
  have h₂ := normLower_le h2box r
  have h₃ := normLower_le h3box r
  have h₄ := normLower_le htip r
  rw [norm_tip _ _ _ _ k.hu] at h₄
  have loS : (S.lo:ℝ)≤ s := hs.1
  have loT : (T.lo:ℝ)≤ t := ht.1
  have loU : (U.lo:ℝ)≤ u := hu.1
  unfold halfLower halfCost
  change (((1+S.lo)*normLower r axisBox+(1+T.lo)*normLower r ⟨S,single 1,single 0⟩+
    max ((1+U.lo)*normLower r ⟨ST,T,single 1⟩)
      (normLower r ⟨ST,T,single 1⟩+normLower r ⟨p,q,U⟩) : ℚ):ℝ) ≤ _
  push_cast
  refine add_le_add (add_le_add ?_ ?_) (max_le ?_ ?_)
  · exact mul_le_mul (by linarith) h₁ (by exact_mod_cast normLower_nonneg ..) (by linarith [k.hs])
  · exact mul_le_mul (by linarith) h₂ (by exact_mod_cast normLower_nonneg ..) (by linarith [k.ht])
  · exact mul_le_mul (by linarith) h₃ (by exact_mod_cast normLower_nonneg ..) (by linarith [k.hu])
  · nlinarith only [h₃,h₄]

end Conjectures.CubePath

namespace Conjectures.CubePath

structure Configuration where
  left : Rows
  right : Rows
  change : Triple Aff
  deriving DecidableEq, Repr, Inhabited

def threshold : ℚ := 2221/200
def succeeds (c : Configuration) (b : Box) : Bool :=
  !(feasible b) || !(feasible (imageI c.change b)) ||
    decide (threshold ≤ halfLower c.left b+halfLower c.right (imageI c.change b))

inductive Axis where | x | y | z deriving DecidableEq,Repr
def Axis.next : Axis → Axis | .x => .y | .y => .z | .z => .x
def Interval.left (p : Interval) : Interval := ⟨p.lo,(p.lo+p.hi)/2⟩
def Interval.right (p : Interval) : Interval := ⟨(p.lo+p.hi)/2,p.hi⟩
def splitBox (b : Box) : Axis → Box × Box
  | .x => (⟨b.x.left,b.y,b.z⟩,⟨b.x.right,b.y,b.z⟩)
  | .y => (⟨b.x,b.y.left,b.z⟩,⟨b.x,b.y.right,b.z⟩)
  | .z => (⟨b.x,b.y,b.z.left⟩,⟨b.x,b.y,b.z.right⟩)

lemma subintervals {b : Interval} {x : ℝ} (h : b.Holds x) : b.left.Holds x ∨ b.right.Holds x := by
  rcases le_total x (((b.lo+b.hi)/2:ℚ):ℝ) with hl|hr
  · exact Or.inl ⟨h.1,hl⟩
  · exact Or.inr ⟨hr,h.2⟩

lemma subboxes {b : Box} {v : Triple ℝ} (h : BoxHolds b v) (i : Axis) :
    BoxHolds (splitBox b i).1 v ∨ BoxHolds (splitBox b i).2 v := by
  obtain ⟨hx,hy,hz⟩ := h
  cases i with
  | x => rcases subintervals hx with l|r; exact Or.inl ⟨l,hy,hz⟩; exact Or.inr ⟨r,hy,hz⟩
  | y => rcases subintervals hy with l|r; exact Or.inl ⟨hx,l,hz⟩; exact Or.inr ⟨hx,r,hz⟩
  | z => rcases subintervals hz with l|r; exact Or.inl ⟨hx,hy,l⟩; exact Or.inr ⟨hx,hy,r⟩

def checkBox (conf : Configuration) : ℕ → Axis → Box → Bool
  | 0,_,b => succeeds conf b
  | n+1,i,b => if succeeds conf b then true else
    checkBox conf n i.next (splitBox b i).1 && checkBox conf n i.next (splitBox b i).2

def GoodBox (c : Configuration) (b : Box) : Prop :=
  ∀ s t u S T U : ℝ, Small s t u → Small S T U → BoxHolds b (coords s t u) →
    imageR c.change (coords s t u) = coords S T U →
    (threshold:ℝ) ≤ halfCost c.left s t u + halfCost c.right S T U

lemma succeeds_sound {c : Configuration} {b : Box} (h : succeeds c b = true) : GoodBox c b := by
  intro s t u S T U k K hb eq
  have hi := holds_image hb c.change
  rw [eq] at hi
  have l := feasible_of hb k
  have r := feasible_of hi K
  have hl : threshold ≤ halfLower c.left b + halfLower c.right (imageI c.change b) := by
    simpa [succeeds,l,r] using h
  have lower : (threshold:ℝ)≤ (halfLower c.left b:ℝ)+(halfLower c.right (imageI c.change b):ℝ) := by
    exact_mod_cast hl
  exact lower.trans (add_le_add (halfLower_le hb k _) (halfLower_le hi K _))

lemma checkBox_sound {c : Configuration} (n : ℕ) (i : Axis) (b : Box)
    (h : checkBox c n i b = true) : GoodBox c b := by
  induction n generalizing i b with
  | zero => exact succeeds_sound h
  | succ n ih =>
    by_cases v : succeeds c b = true
    · exact succeeds_sound v
    have both : checkBox c n i.next (splitBox b i).1 = true ∧
        checkBox c n i.next (splitBox b i).2 = true := by simpa [checkBox,v] using h
    intro s t u S T U k K hb eq
    rcases subboxes hb i with l|r
    · exact ih _ _ both.1 _ _ _ _ _ _ k K l eq
    · exact ih _ _ both.2 _ _ _ _ _ _ k K r eq

def initial : Box := ⟨⟨0,32⟩,⟨0,32⟩,⟨0,32⟩⟩
def Certified (c : Configuration) : Prop := GoodBox c initial

end Conjectures.CubePath

namespace Conjectures.CubePath

def transpose (r : Rows) : Rows :=
  ⟨⟨r.x.x,r.y.x,r.z.x⟩,⟨r.x.y,r.y.y,r.z.y⟩,⟨r.x.z,r.y.z,r.z.z⟩⟩
def dotQ (a b : Triple ℚ) : ℚ := a.x*b.x+a.y*b.y+a.z*b.z
def timesQ (a b : Rows) : Rows := a.map (fun v => (transpose b).map (dotQ v))
def gram (r : Rows) : Rows := timesQ (transpose r) r
def timesR (a : Rows) (v : Triple ℝ) : Triple ℝ := a.map (fun r => linear r v)
def eye : Rows := ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩

lemma timesR_mul (a b : Rows) (v : Triple ℝ) : timesR (timesQ a b) v = timesR a (timesR b v) := by
  apply Triple.ext <;> simp [timesR,timesQ,transpose,dotQ,linear,Triple.map] <;> ring
lemma timesR_eye (v : Triple ℝ) : timesR eye v=v := by
  cases v; simp [timesR,eye,linear,Triple.map]

lemma sqLength_gram (r : Rows) (v : Triple ℝ) :
    sqLength r v = v.x*linear (gram r).x v + v.y*linear (gram r).y v + v.z*linear (gram r).z v := by
  simp [sqLength,gram,timesQ,transpose,Triple.map,linear,dotQ]
  ring
lemma length_gram {a b : Rows} (h : gram a=gram b) (v : Triple ℝ) : length3 a v=length3 b v := by
  unfold length3; congr 1
  rw [sqLength_gram,sqLength_gram,h]
lemma half_gram {a b : Rows} (h : gram a=gram b) (s t u : ℝ) : halfCost a s t u=halfCost b s t u := by
  simp only [halfCost,length_gram h]

def properRows (r : Rows) : Prop := 1≤ (gram r).x.x ∧ 1≤ (gram r).y.y ∧ 0≤ (gram r).x.y
instance (r : Rows) : Decidable (properRows r) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

lemma first_ge_one {r : Rows} (w : properRows r) : 1≤ length3 r axis := by
  have h := length3_sq r axis
  rw [sqLength_gram] at h
  simp [axis,linear] at h
  have v : (1:ℝ)≤ (gram r).x.x := by exact_mod_cast w.1
  change length3 r axis ^ 2 = (↑(gram r).x.x : ℝ) at h
  nlinarith [length3_nonneg r axis,sq_nonneg (length3 r axis - 1)]
lemma second_ge_one {r : Rows} (w : properRows r) {s : ℝ} (hs : 0≤ s) :
    1≤ length3 r ⟨s,1,0⟩ := by
  have h := length3_sq r ⟨s,1,0⟩
  rw [sqLength_gram] at h
  have comm : (gram r).y.x = (gram r).x.y := by simp [gram,timesQ,transpose,Triple.map,dotQ]; ring
  simp [linear,comm] at h
  have aa : (1:ℝ)≤ (gram r).x.x := by exact_mod_cast w.1
  have bb : (1:ℝ)≤ (gram r).y.y := by exact_mod_cast w.2.1
  have ab : (0:ℝ)≤ (gram r).x.y := by exact_mod_cast w.2.2
  nlinarith [length3_nonneg r ⟨s,1,0⟩,mul_nonneg (sq_nonneg s) (zero_le_one.trans aa),mul_nonneg hs ab]

lemma length_budget {r : Rows} (w : properRows r) {s t u : ℝ} (hs : 0≤ s) (ht : 0≤ t) (hu : 0≤ u) :
    2+s+t+length3 r (coords s t u) ≤ halfCost r s t u := by
  rw [norm_tip r s t u hu]
  unfold halfCost
  have a := first_ge_one w
  have b := second_ge_one w hs
  nlinarith only [length3_nonneg r ⟨s*t,t,1⟩,
    mul_nonneg (show 0≤1+s by linarith) (sub_nonneg.mpr a),
    mul_nonneg (show 0≤1+t by linarith) (sub_nonneg.mpr b)]

def rowSize (a : Triple ℚ) := |a.x|+|a.y|+|a.z|
def goodInverse (r inv : Rows) : Prop := timesQ inv r = eye ∧ inv.All (fun row => rowSize row≤4)
instance (r inv : Rows) : Decidable (goodInverse r inv) :=
  inferInstanceAs (Decidable (timesQ inv r = eye ∧ rowSize inv.x≤4 ∧ rowSize inv.y≤4 ∧ rowSize inv.z≤4))

lemma coord_le_length (r : Rows) (p : Triple ℝ) :
    (timesR r p).All (fun x => |x|≤ length3 r p) := by
  have e := length3_sq r p
  simp only [sqLength] at e
  have h := length3_nonneg r p
  change |linear r.x p|≤ length3 r p ∧ |linear r.y p|≤ length3 r p ∧ |linear r.z p|≤ length3 r p
  constructor
  · apply (sq_le_sq₀ (abs_nonneg _) h).1; rw [sq_abs]; nlinarith [sq_nonneg (linear r.y p),sq_nonneg (linear r.z p)]
  constructor
  · apply (sq_le_sq₀ (abs_nonneg _) h).1; rw [sq_abs]; nlinarith [sq_nonneg (linear r.x p),sq_nonneg (linear r.z p)]
  · apply (sq_le_sq₀ (abs_nonneg _) h).1; rw [sq_abs]; nlinarith [sq_nonneg (linear r.x p),sq_nonneg (linear r.y p)]

lemma linear_upper (v : Triple ℝ) (a : Triple ℚ) {N : ℝ} (h : v.All (fun x => |x|≤ N)) :
    linear a v ≤ (rowSize a:ℝ)*N := by
  unfold linear rowSize
  push_cast
  have each (q x : ℝ) (hx : |x|≤ N) : q*x≤|q| * N :=
    (le_abs_self (q*x)).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _))
  linarith only [each a.x v.x h.1,each a.y v.y h.2.1,each a.z v.z h.2.2]

lemma inside_initial {r inv : Rows} (hi : goodInverse r inv) {s t u : ℝ}
    (hs : 0≤ s) (ht : 0≤ t) (hu : 0≤ u) (hr : length3 r (coords s t u)≤8) :
    BoxHolds initial (coords s t u) := by
  let p := coords s t u
  have eq : timesR inv (timesR r p)=p := by rw [←timesR_mul,hi.1,timesR_eye]
  have row (a : Triple ℚ) (h : rowSize a≤4) : linear a (timesR r p)≤32 := by
    have h' : (rowSize a:ℝ)≤4 := by exact_mod_cast h
    have nn := length3_nonneg r p
    have b := linear_upper (timesR r p) a (coord_le_length r p)
    exact b.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr h') nn])
  have px := row inv.x hi.2.1
  have py := row inv.y hi.2.2.1
  have pz := row inv.z hi.2.2.2
  change (timesR inv (timesR r p)).x≤32 at px
  change (timesR inv (timesR r p)).y≤32 at py
  change (timesR inv (timesR r p)).z≤32 at pz
  rw [eq] at px py pz
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · simpa [initial,coords] using mul_nonneg (mul_nonneg hs ht) hu
  · simpa [initial,coords,p] using px
  · simpa [initial,coords] using mul_nonneg ht hu
  · simpa [initial,coords,p] using py
  · simpa [initial,coords] using hu
  · simpa [initial,coords,p] using pz

def Matched (a b : Configuration) : Prop :=
  gram a.left=gram b.left ∧ gram a.right=gram b.right ∧ a.change=b.change
instance (a b : Configuration) : Decidable (Matched a b) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

lemma certified_transfer {a b : Configuration} (h : Matched a b) (good : Certified b) : Certified a := by
  intro s t u S T U k K box eq
  rw [h.2.2] at eq
  rw [half_gram h.1,half_gram h.2.1]
  exact good s t u S T U k K box eq

lemma total_bound (c : Configuration) (inv : Rows) (good : Certified c) (hL : properRows c.left)
    (hR : properRows c.right) (hi : goodInverse c.left inv)
    (s t u S T U : ℝ) (hs : 0≤ s) (ht : 0≤ t) (hu : 0≤ u) (hS : 0≤ S) (hT : 0≤ T) (hU : 0≤ U)
    (eq : imageR c.change (coords s t u)=coords S T U) :
    (threshold:ℝ)≤ halfCost c.left s t u + halfCost c.right S T U := by
  by_contra! small
  have th : (threshold:ℝ)=11.105 := by norm_num [threshold]
  rw [th] at small
  have b := length_budget hL hs ht hu
  have B := length_budget hR hS hT hU
  have z := length3_nonneg c.left (coords s t u)
  have Z := length3_nonneg c.right (coords S T U)
  have low : length3 c.left (coords s t u)≤8 := by linarith
  have k : Small s t u := ⟨hs,ht,hu,by linarith,by linarith⟩
  have K : Small S T U := ⟨hS,hT,hU,by linarith,by linarith⟩
  have result := good s t u S T U k K (inside_initial hi hs ht hu low) eq
  linarith
end Conjectures.CubePath

namespace Conjectures.CubePath

abbrev QPt := Triple ℚ
abbrev RPt := Triple ℝ
def subQ (a b : QPt) : QPt := ⟨a.x-b.x,a.y-b.y,a.z-b.z⟩
def castP (a : QPt) : RPt := ⟨a.x,a.y,a.z⟩
def plusP (a b : RPt) : RPt := ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
def minusP (a b : RPt) : RPt := ⟨a.x-b.x,a.y-b.y,a.z-b.z⟩
def cross (a b : QPt) : QPt := ⟨a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x⟩
def inverse (r : Rows) : Rows :=
  let c := transpose r
  let den := dotQ c.x (cross c.y c.z)
  (⟨cross c.y c.z,cross c.z c.x,cross c.x c.y⟩ : Rows).map (fun v => v.map (fun x => x/den))
def detGram (r : Rows) : ℚ :=
  let g := gram r
  g.x.x*g.y.y*g.z.z + 2*g.x.y*g.x.z*g.y.z - g.x.x*g.y.z^2-g.y.y*g.x.z^2-g.z.z*g.x.y^2

structure Quad where
  a : QPt
  b : QPt
  c : QPt
  d : QPt
  deriving Repr, Inhabited

def Quad.rows (v : Quad) : Rows := transpose ⟨subQ v.b v.a,subQ v.b v.c,subQ v.d v.c⟩
def affineMapOf (inv r : Rows) (offset : QPt) : Triple Aff :=
  let coeffs := timesQ inv r
  ⟨⟨dotQ inv.x offset,coeffs.x⟩,⟨dotQ inv.y offset,coeffs.y⟩,⟨dotQ inv.z offset,coeffs.z⟩⟩
def quadConfig (v w : Quad) : Configuration :=
  ⟨v.rows,w.rows,affineMapOf (inverse w.rows) v.rows (subQ v.d w.d)⟩
def pointTip (v : Quad) (p : RPt) := plusP (castP v.d) (timesR v.rows p)

lemma affine_change (inv r : Rows) (d h : QPt) (p : RPt) :
    imageR (affineMapOf inv r (subQ d h)) p =
      timesR inv (minusP (plusP (castP d) (timesR r p)) (castP h)) := by
  apply Triple.ext <;> simp [imageR,affineMapOf,timesQ,transpose,Triple.map,dotQ,affine,linear,
    subQ,minusP,plusP,castP,timesR] <;> ring
lemma change_from_tip (v w : Quad) (p q : RPt) (hi : timesQ (inverse w.rows) w.rows=eye)
    (h : pointTip v p=pointTip w q) :
    imageR (quadConfig v w).change p=q := by
  change imageR (affineMapOf _ _ _) p=_
  rw [affine_change]
  change timesR _ (minusP (pointTip v p) (castP w.d))=_
  rw [h]
  have drop : minusP (pointTip w q) (castP w.d) = timesR w.rows q := by
    apply Triple.ext <;> simp [minusP,pointTip,plusP]
  rw [drop,←timesR_mul,hi,timesR_eye]

abbrev Point := EuclideanSpace ℝ (Fin 3)
noncomputable def epoint (v : QPt) : Point := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![(v.x:ℝ),(v.y:ℝ),(v.z:ℝ)]
def unpack (v : Point) : RPt := ⟨v 0,v 1,v 2⟩
def dimension (p : RPt) : ℝ := p.x^2+p.y^2+p.z^2

lemma norm_unpacked (v : Point) : ‖v‖^2=dimension (unpack v) := by
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (by positivity)]
  simp [dimension,unpack,Fin.sum_univ_succ,Real.norm_eq_abs,sq_abs]
  <;> ring
lemma norm_from_components {r : Rows} {p : RPt} {v : Point} (h : unpack v=timesR r p) :
    ‖v‖=length3 r p := by
  apply (sq_eq_sq₀ (norm_nonneg _) (length3_nonneg ..)).mp
  rw [norm_unpacked,h,length3_sq]
  rfl

noncomputable def edge1 (v : Quad) := epoint v.b-epoint v.a
noncomputable def edge2 (v : Quad) := epoint v.c-epoint v.b
noncomputable def edge3 (v : Quad) := epoint v.d-epoint v.c

lemma comb_components (w : Quad) (x y z : ℝ) :
    unpack (x • edge1 w - y • edge2 w + z • edge3 w) = timesR w.rows ⟨x,y,z⟩ := by
  apply Triple.ext <;> simp [unpack,edge1,edge2,edge3,epoint,Quad.rows,transpose,subQ,timesR,
    Triple.map,linear,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul] <;> ring

lemma edge_cost (w : Quad) (s t u : ℝ) :
    (1+s)*‖edge1 w‖+(1+t)*‖edge2 w - s • edge1 w‖+
      (1+u)*‖edge3 w-t • (edge2 w-s • edge1 w)‖ = halfCost w.rows s t u := by
  have a := norm_from_components (comb_components w 1 0 0)
  have b := norm_from_components (comb_components w s 1 0)
  have d := norm_from_components (comb_components w (s*t) t 1)
  have ne : edge2 w-s • edge1 w = -(s • edge1 w-edge2 w) := by abel
  have eq : edge3 w-t • (edge2 w-s • edge1 w) = (s*t) • edge1 w-t • edge2 w+edge3 w := by
    rw [smul_sub,smul_smul,mul_comm t s]; abel
  simp only [one_smul,zero_smul,sub_zero,add_zero] at a b d
  unfold halfCost
  change _=(1+s)*length3 w.rows ⟨1,0,0⟩+_+_
  rw [eq,ne,norm_neg,a,b,d]

lemma actual_tip (w : Quad) (s t u : ℝ) :
    unpack (epoint w.d+(s*t*u) • edge1 w + (t*u) • (epoint w.b-epoint w.c)+u • edge3 w) =
      pointTip w (coords s t u) := by
  apply Triple.ext <;> simp [unpack,pointTip,coords,epoint,edge1,edge3,Quad.rows,transpose,subQ,
    timesR,Triple.map,linear,castP,plusP,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul] <;> ring

lemma vec_inner (v w : Point) :
    inner ℝ v w = (unpack v).x*(unpack w).x+(unpack v).y*(unpack w).y+(unpack v).z*(unpack w).z := by
  simp [PiLp.inner_apply,unpack,Fin.sum_univ_succ,real_inner_comm,Real.inner_apply]
  <;> ring

lemma gram_determinant (w : Quad) :
    ‖edge1 w‖^2*‖edge2 w‖^2*‖edge3 w‖^2+
    2*inner ℝ (edge1 w) (edge2 w)*inner ℝ (edge1 w) (edge3 w)*inner ℝ (edge2 w) (edge3 w)-
    ‖edge1 w‖^2*(inner ℝ (edge2 w) (edge3 w))^2-
    ‖edge2 w‖^2*(inner ℝ (edge1 w) (edge3 w))^2-
    ‖edge3 w‖^2*(inner ℝ (edge1 w) (edge2 w))^2 = (detGram w.rows:ℝ) := by
  simp only [norm_unpacked,vec_inner]
  simp [detGram,gram,timesQ,transpose,Quad.rows,subQ,dotQ,Triple.map,dimension,unpack,edge1,edge2,edge3,
    epoint,PiLp.sub_apply]
  <;> ring

end Conjectures.CubePath

namespace Conjectures.CubePath

def vertex (i : Fin 8) : QPt :=
  ![⟨0,0,0⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨1,1,0⟩,⟨0,0,1⟩,⟨1,0,1⟩,⟨0,1,1⟩,⟨1,1,1⟩] i

def quad (a b c d : Fin 8) : Quad := ⟨vertex a,vertex b,vertex c,vertex d⟩
def firstQuad (l : List (Fin 8)) := quad (l.getD 0 0) (l.getD 1 0) (l.getD 2 0) (l.getD 3 0)
def nextQuad (l : List (Fin 8)) := firstQuad (l.drop 4)

def validGeom (v w : Quad) : Prop :=
  properRows v.rows ∧ properRows w.rows ∧ goodInverse v.rows (inverse v.rows) ∧
    goodInverse w.rows (inverse w.rows)
instance (v w : Quad) : Decidable (validGeom v w) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def orderRank : List (Fin 8) → ℕ
  | [] => 0
  | a::l => (l.filter (·<a)).length * l.length.factorial + orderRank l

abbrev OrderCodes := Array (Array ℕ)
def locate (ids : OrderCodes) (n : ℕ) : ℕ := ((ids[n/256]?.getD #[])[n%256]?).getD 0

def orderCheck (cases : Array Configuration) (ids : OrderCodes) (l : List (Fin 8)) : Bool :=
  let v := firstQuad l; let w := nextQuad l
  if detGram v.rows ≠ 1 then true else
  let code := locate ids (orderRank l)
  let model := cases[code/2]?.getD default
  decide (code/2<cases.size ∧ validGeom v w ∧ if code%2=0 then Matched (quadConfig v w) model else Matched (quadConfig w v) model)

def Covered (cases : Array Configuration) := ∀ i : ℕ, i<cases.size → Certified (cases[i]?.getD default)

def PairConclusion (v w : Quad) : Prop :=
  ∀ s t u S T U : ℝ, 0≤ s → 0≤ t → 0≤ u → 0≤ S → 0≤ T → 0≤ U →
    pointTip v (coords s t u)=pointTip w (coords S T U) →
    (threshold:ℝ)≤ halfCost v.rows s t u+halfCost w.rows S T U

lemma from_order_check (cases : Array Configuration) (ids : OrderCodes) (allGood : Covered cases)
    (l : List (Fin 8)) (verified : orderCheck cases ids l=true)
    (unit : detGram (firstQuad l).rows=1) : PairConclusion (firstQuad l) (nextQuad l) := by
  let v := firstQuad l; let w := nextQuad l
  let code := locate ids (orderRank l)
  let model := cases[code/2]?.getD default
  have pass : code/2<cases.size ∧ validGeom v w ∧ (if code%2=0 then Matched (quadConfig v w) model else Matched (quadConfig w v) model) := by
    simpa [orderCheck,unit,v,w,code,model] using verified
  obtain ⟨index,⟨hL,hR,iv,iw⟩,hm⟩ := pass
  have cert : Certified model := allGood (code/2) index
  intro s t u S T U hs ht hu hS hT hU eq
  change pointTip v _=pointTip w _ at eq
  by_cases parity : code%2=0
  · rw [if_pos parity] at hm
    exact total_bound (quadConfig v w) _ (certified_transfer hm cert) hL hR iv
      s t u S T U hs ht hu hS hT hU (change_from_tip v w _ _ iw.1 eq)
  · rw [if_neg parity] at hm
    rw [add_comm]
    exact total_bound (quadConfig w v) _ (certified_transfer hm cert) hR hL iw
      S T U s t u hS hT hU hs ht hu (change_from_tip w v _ _ iv.1 eq.symm)

noncomputable def boolCorner (v : Fin 3 → Bool) : Point :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => if v i then 1 else 0)

lemma all_vertices (v : Fin 3 → Bool) : ∃ i : Fin 8, epoint (vertex i)=boolCorner v := by
  refine ⟨if v 2 then (if v 1 then (if v 0 then 7 else 6) else (if v 0 then 5 else 4))
    else (if v 1 then (if v 0 then 3 else 2) else (if v 0 then 1 else 0)),?_⟩
  ext i
  fin_cases i <;> cases h₀ : v 0 <;> cases h₁ : v 1 <;> cases h₂ : v 2 <;>
    simp [epoint,vertex,boolCorner,h₀,h₁,h₂]

lemma vertex_distinct : Function.Injective (fun i => epoint (vertex i)) := by
  intro i j h
  have hx := congrArg (fun v : Point => v 0) h
  have hy := congrArg (fun v : Point => v 1) h
  have hz := congrArg (fun v : Point => v 2) h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [epoint,vertex] at *

lemma vertex_in_image (i : Fin 8) : epoint (vertex i) ∈ Finset.univ.image boolCorner := by
  classical
  refine Finset.mem_image.mpr ⟨fun k => decide (epoint (vertex i) k=1),Finset.mem_univ _,?_⟩
  ext k
  fin_cases i <;> fin_cases k <;> norm_num [epoint,vertex,boolCorner]

lemma covered_order (a b c d e f g h : Fin 8)
    (full : ({epoint (vertex a),epoint (vertex b),epoint (vertex c),epoint (vertex d)} ∪
      {epoint (vertex e),epoint (vertex f),epoint (vertex g),epoint (vertex h)} : Finset Point) =
      Finset.univ.image boolCorner) :
    [a,b,c,d,e,f,g,h] ∈ (List.finRange 8).permutations := by
  classical
  let l := [a,b,c,d,e,f,g,h]
  have every (i : Fin 8) : i ∈ l := by
    have hi := vertex_in_image i
    rw [←full] at hi
    simpa only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,vertex_distinct.eq_iff,
      List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false,l,or_assoc] using hi
  have allFin : l.toFinset=Finset.univ := Finset.eq_univ_of_forall (by simpa using every)
  have n : l.Nodup := by
    apply (Multiset.toFinset_card_eq_card_iff_nodup (m := (l : Multiset (Fin 8)))).mp
    change l.toFinset.card=l.length
    rw [allFin]
    change Fintype.card (Fin 8)=8
    decide
  apply List.mem_permutations.mpr
  apply (List.perm_ext_iff_of_nodup n (List.nodup_finRange _)).mpr
  intro i
  simp [every i]

end Conjectures.CubePath

namespace Conjectures.CubePath

inductive MotionStep where | flip | xy | yz
  deriving DecidableEq,Inhabited

def MotionStep.move {α : Type} [Ring α] (g : MotionStep) (p : Triple α) : Triple α :=
  match g with
  | .flip => ⟨1-p.x,p.y,p.z⟩
  | .xy => ⟨p.y,p.x,p.z⟩
  | .yz => ⟨p.x,p.z,p.y⟩

def MotionStep.vertexMap (g : MotionStep) : Fin 8 → Fin 8 :=
  match g with
  | .flip => ![1,0,3,2,5,4,7,6]
  | .xy => ![0,2,1,3,4,6,5,7]
  | .yz => ![0,1,4,5,2,3,6,7]

def MotionStep.onQuad (g : MotionStep) (v : Quad) : Quad :=
  ⟨g.move v.a,g.move v.b,g.move v.c,g.move v.d⟩

lemma step_vertex (g : MotionStep) (i : Fin 8) : vertex (g.vertexMap i)=g.move (vertex i) := by
  cases g <;> fin_cases i <;> norm_num [vertex,MotionStep.vertexMap,MotionStep.move] <;> rfl

lemma step_gram (g : MotionStep) (v : Quad) : gram (g.onQuad v).rows=gram v.rows := by
  cases g <;> apply Triple.ext <;> apply Triple.ext <;>
    simp [MotionStep.onQuad,MotionStep.move,Quad.rows,subQ,gram,timesQ,transpose,Triple.map,dotQ] <;> ring

lemma step_tip (g : MotionStep) (v : Quad) (p : RPt) : pointTip (g.onQuad v) p=g.move (pointTip v p) := by
  cases g <;> apply Triple.ext <;>
    simp [MotionStep.onQuad,MotionStep.move,pointTip,Quad.rows,subQ,timesR,transpose,Triple.map,
      plusP,linear,castP] <;> ring

def Obligation (v w : Quad) := detGram v.rows=1 → PairConclusion v w

lemma step_back (g : MotionStep) (v w : Quad) (h : Obligation (g.onQuad v) (g.onQuad w)) :
    Obligation v w := by
  intro unit s t u S T U hs ht hu hS hT hU eq
  have gu : detGram (g.onQuad v).rows=1 := by simpa only [detGram, step_gram] using unit
  have same : pointTip (g.onQuad v) (coords s t u)=pointTip (g.onQuad w) (coords S T U) := by
    rw [step_tip,step_tip,eq]
  have out := h gu s t u S T U hs ht hu hS hT hU same
  simpa only [half_gram (step_gram g v),half_gram (step_gram g w)] using out

def moveVertex : List MotionStep → Fin 8 → Fin 8
  | [],i => i
  | g::gs,i => moveVertex gs (g.vertexMap i)

lemma step_quad (g : MotionStep) (a b c d : Fin 8) :
    quad (g.vertexMap a) (g.vertexMap b) (g.vertexMap c) (g.vertexMap d)=g.onQuad (quad a b c d) := by
  simp [quad,MotionStep.onQuad,step_vertex]

lemma word_back (gs : List MotionStep) (a b c d e f g h : Fin 8)
    (verified : Obligation (quad (moveVertex gs a) (moveVertex gs b) (moveVertex gs c) (moveVertex gs d))
      (quad (moveVertex gs e) (moveVertex gs f) (moveVertex gs g) (moveVertex gs h))) :
    Obligation (quad a b c d) (quad e f g h) := by
  induction gs generalizing a b c d e f g h with
  | nil => exact verified
  | cons m ms ih =>
    apply step_back m
    rw [←step_quad,←step_quad]
    exact ih _ _ _ _ _ _ _ _ verified

lemma word_perm (gs : List MotionStep) : ((List.finRange 8).map (moveVertex gs)).Perm (List.finRange 8) := by
  induction gs with
  | nil => simp [moveVertex]
  | cons g gs ih =>
    have h : ((List.finRange 8).map g.vertexMap).Perm (List.finRange 8) := by
      cases g <;> decide
    have hm := h.map (moveVertex gs)
    simpa only [List.map_map, Function.comp_def, moveVertex] using hm.trans ih

end Conjectures.CubePath

namespace Conjectures.CubePath

def wordOf : Fin 48 → List MotionStep := ![[],[.flip],[.xy],[.yz],[.flip,.xy],[.flip,.yz],[.xy,.flip],[.xy,.yz],[.yz,.xy],[.flip,.xy,.flip],[.flip,.xy,.yz],[.flip,.yz,.xy],[.xy,.flip,.xy],[.xy,.flip,.yz],[.xy,.yz,.xy],[.yz,.xy,.flip],[.flip,.xy,.flip,.xy],[.flip,.xy,.flip,.yz],[.flip,.xy,.yz,.xy],[.flip,.yz,.xy,.flip],[.xy,.flip,.xy,.yz],[.xy,.flip,.yz,.xy],[.xy,.yz,.xy,.flip],[.yz,.xy,.flip,.xy],[.flip,.xy,.flip,.xy,.yz],[.flip,.xy,.flip,.yz,.xy],[.flip,.xy,.yz,.xy,.flip],[.flip,.yz,.xy,.flip,.xy],[.xy,.flip,.xy,.yz,.xy],[.xy,.flip,.yz,.xy,.flip],[.xy,.yz,.xy,.flip,.xy],[.yz,.xy,.flip,.xy,.yz],[.flip,.xy,.flip,.xy,.yz,.xy],[.flip,.xy,.flip,.yz,.xy,.flip],[.flip,.xy,.yz,.xy,.flip,.xy],[.flip,.yz,.xy,.flip,.xy,.yz],[.xy,.flip,.xy,.yz,.xy,.flip],[.xy,.flip,.yz,.xy,.flip,.xy],[.xy,.yz,.xy,.flip,.xy,.yz],[.flip,.xy,.flip,.xy,.yz,.xy,.flip],[.flip,.xy,.flip,.yz,.xy,.flip,.xy],[.flip,.xy,.yz,.xy,.flip,.xy,.yz],[.xy,.flip,.xy,.yz,.xy,.flip,.xy],[.xy,.flip,.yz,.xy,.flip,.xy,.yz],[.flip,.xy,.flip,.xy,.yz,.xy,.flip,.xy],[.flip,.xy,.flip,.yz,.xy,.flip,.xy,.yz],[.xy,.flip,.xy,.yz,.xy,.flip,.xy,.yz],[.flip,.xy,.flip,.xy,.yz,.xy,.flip,.xy,.yz]]

def fastVertex (m : Fin 48) (i : Fin 8) : Fin 8 := (![![0,1,2,3,4,5,6,7],![1,0,3,2,5,4,7,6],![0,2,1,3,4,6,5,7],![0,1,4,5,2,3,6,7],![2,0,3,1,6,4,7,5],![1,0,5,4,3,2,7,6],![1,3,0,2,5,7,4,6],![0,4,1,5,2,6,3,7],![0,2,4,6,1,3,5,7],![3,1,2,0,7,5,6,4],![4,0,5,1,6,2,7,3],![2,0,6,4,3,1,7,5],![2,3,0,1,6,7,4,5],![1,5,0,4,3,7,2,6],![0,4,2,6,1,5,3,7],![1,3,5,7,0,2,4,6],![3,2,1,0,7,6,5,4],![5,1,4,0,7,3,6,2],![4,0,6,2,5,1,7,3],![3,1,7,5,2,0,6,4],![4,5,0,1,6,7,2,3],![2,6,0,4,3,7,1,5],![1,5,3,7,0,4,2,6],![2,3,6,7,0,1,4,5],![5,4,1,0,7,6,3,2],![6,2,4,0,7,3,5,1],![5,1,7,3,4,0,6,2],![3,2,7,6,1,0,5,4],![4,6,0,2,5,7,1,3],![3,7,1,5,2,6,0,4],![2,6,3,7,0,4,1,5],![4,5,6,7,0,1,2,3],![6,4,2,0,7,5,3,1],![7,3,5,1,6,2,4,0],![6,2,7,3,4,0,5,1],![5,4,7,6,1,0,3,2],![5,7,1,3,4,6,0,2],![3,7,2,6,1,5,0,4],![4,6,5,7,0,2,1,3],![7,5,3,1,6,4,2,0],![7,3,6,2,5,1,4,0],![6,4,7,5,2,0,3,1],![6,7,2,3,4,5,0,1],![5,7,4,6,1,3,0,2],![7,6,3,2,5,4,1,0],![7,5,6,4,3,1,2,0],![6,7,4,5,2,3,0,1],![7,6,5,4,3,2,1,0]] : Fin 48 → Fin 8 → Fin 8) m i

theorem fast_vertex_correct : ∀ m : Fin 48, ∀ i : Fin 8, fastVertex m i=moveVertex (wordOf m) i := by decide +kernel

private def orientation0 : Array (Fin 48) := #[0,0,2,0,8,3,7,0,0,0,0,0,3,3,0,0,2,2,2,2,7,2,7,2,0,0,2,0,0,0,2,0,8,8,14,8,8,8,14,8,3,3,3,3,8,3,8,3,7,7,7,7,14,14,7,7,0,0,2,0,8,3,7,0,0,0,0,0,3,3,0,0,0,0,0,0,3,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,0,0,0,3,3,0,0,0,0,0,0,3,3,0,0]

private def orientation1 : Array (Fin 48) := #[2,2,2,2,7,2,7,2,2,2,2,2,2,2,2,2,2,2,2,2,7,2,7,2,2,2,2,2,2,2,2,2,7,7,7,7,7,7,7,7,2,2,2,2,7,2,7,2,7,7,7,7,7,7,7,7,2,2,2,2,7,2,7,2,0,0,2,0,0,0,2,0,0,0,0,0,0,0,0,0,2,2,2,2,2,2,2,2,0,0,2,0,0,0,2,0,0,0,2,0,0,0,2,0,0,0,0,0,0,0,0,0,2,2,2,2,2,2,2,2,0,0,2,0,0,0,2,0]

private def orientation2 : Array (Fin 48) := #[8,8,14,8,8,8,14,8,8,8,8,8,8,8,8,8,14,14,14,14,14,14,14,14,8,8,14,8,8,8,14,8,8,8,14,8,8,8,14,8,8,8,8,8,8,8,8,8,14,14,14,14,14,14,14,14,8,8,14,8,8,8,14,8,3,3,3,3,8,3,8,3,3,3,3,3,3,3,3,3,3,3,3,3,8,3,8,3,3,3,3,3,3,3,3,3,8,8,8,8,8,8,8,8,3,3,3,3,8,3,8,3,8,8,8,8,8,8,8,8,3,3,3,3,8,3,8,3]

private def orientation3 : Array (Fin 48) := #[7,7,7,7,14,14,7,7,7,7,7,7,14,14,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,7,7,7,7,14,14,7,7,7,7,7,7,14,14,7,7,0,0,2,0,8,3,7,0,0,0,0,0,3,3,0,0,2,2,2,2,7,2,7,2,0,0,2,0,0,0,2,0,8,8,14,8,8,8,14,8,3,3,3,3,8,3,8,3,7,7,7,7,14,14,7,7,0,0,2,0,8,3,7,0]

private def orientation4 : Array (Fin 48) := #[1,1,1,1,5,5,1,1,1,1,1,1,5,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,1,1,1,1,5,5,1,1,1,1,1,1,5,5,1,1,1,1,1,1,5,5,1,1,1,1,1,4,5,11,1,10,1,1,1,4,1,1,1,4,4,4,4,4,4,10,4,10,5,5,5,5,5,11,5,11,11,11,11,18,11,11,11,18,1,1,1,4,5,11,1,10,10,10,10,10,18,18,10,10]

private def orientation5 : Array (Fin 48) := #[1,1,1,1,1,1,1,1,1,1,1,4,1,1,1,4,1,1,1,4,1,1,1,4,4,4,4,4,4,4,4,4,1,1,1,1,1,1,1,1,1,1,1,4,1,1,1,4,1,1,1,4,1,1,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,10,4,10,4,4,4,4,4,4,4,4,4,4,4,4,4,10,4,10,4,4,4,4,4,10,4,10,10,10,10,10,10,10,10,10,4,4,4,4,4,10,4,10,10,10,10,10,10,10,10,10]

private def orientation6 : Array (Fin 48) := #[5,5,5,5,5,5,5,5,5,5,5,5,5,11,5,11,5,5,5,5,5,5,5,5,5,5,5,5,5,11,5,11,5,5,5,5,5,11,5,11,11,11,11,11,11,11,11,11,5,5,5,5,5,11,5,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,18,11,11,11,18,11,11,11,18,11,11,11,18,18,18,18,18,18,18,18,18,11,11,11,11,11,11,11,11,11,11,11,18,11,11,11,18,11,11,11,18,11,11,11,18,18,18,18,18,18,18,18,18]

private def orientation7 : Array (Fin 48) := #[1,1,1,1,5,5,1,1,1,1,1,4,5,11,1,10,1,1,1,4,1,1,1,4,4,4,4,4,4,10,4,10,5,5,5,5,5,11,5,11,11,11,11,18,11,11,11,18,1,1,1,4,5,11,1,10,10,10,10,10,18,18,10,10,10,10,10,10,18,18,10,10,10,10,10,10,18,18,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,18,10,10,10,10,18,18,10,10,10,10,10,10,18,18,10,10]

private def orientation8 : Array (Fin 48) := #[6,6,6,6,13,6,13,6,6,6,6,6,6,6,6,6,6,6,6,6,13,6,13,6,6,6,6,6,6,6,6,6,13,13,13,13,13,13,13,13,6,6,6,6,13,6,13,6,13,13,13,13,13,13,13,13,6,6,6,6,13,6,13,6,6,6,6,6,6,6,6,6,6,6,6,12,6,6,6,12,6,6,6,12,6,6,6,12,12,12,12,12,12,12,12,12,6,6,6,6,6,6,6,6,6,6,6,12,6,6,6,12,6,6,6,12,6,6,6,12,12,12,12,12,12,12,12,12]

private def orientation9 : Array (Fin 48) := #[6,6,6,6,13,6,13,6,6,6,6,12,6,6,6,12,6,6,6,12,13,6,21,20,12,12,12,12,12,12,20,20,13,13,13,13,13,13,21,21,6,6,6,12,13,6,21,20,21,21,21,28,21,21,21,28,20,20,20,20,28,20,28,20,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,20,20,12,12,12,12,12,12,20,20,12,12,12,12,12,12,20,20,12,12,12,12,12,12,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20]

private def orientation10 : Array (Fin 48) := #[13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,21,21,13,13,13,13,13,13,21,21,13,13,13,13,13,13,21,21,13,13,13,13,13,13,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,6,6,6,6,13,6,13,6,6,6,6,12,6,6,6,12,6,6,6,12,13,6,21,20,12,12,12,12,12,12,20,20,13,13,13,13,13,13,21,21,6,6,6,12,13,6,21,20,21,21,21,28,21,21,21,28,20,20,20,20,28,20,28,20]

private def orientation11 : Array (Fin 48) := #[21,21,21,21,21,21,21,21,21,21,21,28,21,21,21,28,21,21,21,28,21,21,21,28,28,28,28,28,28,28,28,28,21,21,21,21,21,21,21,21,21,21,21,28,21,21,21,28,21,21,21,28,21,21,21,28,28,28,28,28,28,28,28,28,20,20,20,20,28,20,28,20,20,20,20,20,20,20,20,20,20,20,20,20,28,20,28,20,20,20,20,20,20,20,20,20,28,28,28,28,28,28,28,28,20,20,20,20,28,20,28,20,28,28,28,28,28,28,28,28,20,20,20,20,28,20,28,20]

private def orientation12 : Array (Fin 48) := #[9,9,16,9,9,9,16,9,9,9,9,9,9,9,9,9,16,16,16,16,16,16,16,16,9,9,16,9,9,9,16,9,9,9,16,9,9,9,16,9,9,9,9,9,9,9,9,9,16,16,16,16,16,16,16,16,9,9,16,9,9,9,16,9,9,9,9,9,9,9,9,9,9,9,9,9,9,17,9,17,9,9,9,9,9,9,9,9,9,9,9,9,9,17,9,17,9,9,9,9,9,17,9,17,17,17,17,17,17,17,17,17,9,9,9,9,9,17,9,17,17,17,17,17,17,17,17,17]

private def orientation13 : Array (Fin 48) := #[16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,24,24,16,16,16,16,16,16,24,24,16,16,16,16,16,16,24,24,16,16,16,16,16,16,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,9,9,16,9,9,9,16,9,9,9,9,9,9,17,9,17,16,16,16,16,16,16,24,24,9,9,16,9,9,17,24,25,9,9,16,9,9,17,24,25,17,17,17,17,17,17,25,25,24,24,24,24,24,32,24,32,25,25,32,25,25,25,32,25]

private def orientation14 : Array (Fin 48) := #[9,9,16,9,9,9,16,9,9,9,9,9,9,17,9,17,16,16,16,16,16,16,24,24,9,9,16,9,9,17,24,25,9,9,16,9,9,17,24,25,17,17,17,17,17,17,25,25,24,24,24,24,24,32,24,32,25,25,32,25,25,25,32,25,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,25,25,17,17,17,17,17,17,25,25,17,17,17,17,17,17,25,25,17,17,17,17,17,17,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25,25]

private def orientation15 : Array (Fin 48) := #[24,24,24,24,24,24,24,24,24,24,24,24,24,32,24,32,24,24,24,24,24,24,24,24,24,24,24,24,24,32,24,32,24,24,24,24,24,32,24,32,32,32,32,32,32,32,32,32,24,24,24,24,24,32,24,32,32,32,32,32,32,32,32,32,25,25,32,25,25,25,32,25,25,25,25,25,25,25,25,25,32,32,32,32,32,32,32,32,25,25,32,25,25,25,32,25,25,25,32,25,25,25,32,25,25,25,25,25,25,25,25,25,32,32,32,32,32,32,32,32,25,25,32,25,25,25,32,25]

private def orientation16 : Array (Fin 48) := #[15,15,22,15,15,15,22,15,15,15,15,15,15,15,15,15,22,22,22,22,22,22,22,22,15,15,22,15,15,15,22,15,15,15,22,15,15,15,22,15,15,15,15,15,15,15,15,15,22,22,22,22,22,22,22,22,15,15,22,15,15,15,22,15,15,15,15,15,15,15,15,15,15,15,15,15,15,23,15,23,15,15,15,15,15,15,15,15,15,15,15,15,15,23,15,23,15,15,15,15,15,23,15,23,23,23,23,23,23,23,23,23,15,15,15,15,15,23,15,23,23,23,23,23,23,23,23,23]

private def orientation17 : Array (Fin 48) := #[22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,22,30,30,22,22,22,22,22,22,30,30,22,22,22,22,22,22,30,30,22,22,22,22,22,22,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,30,15,15,22,15,15,15,22,15,15,15,15,15,15,23,15,23,22,22,22,22,22,22,30,30,15,15,22,15,15,23,30,31,15,15,22,15,15,23,30,31,23,23,23,23,23,23,31,31,30,30,30,30,30,38,30,38,31,31,38,31,31,31,38,31]

private def orientation18 : Array (Fin 48) := #[15,15,22,15,15,15,22,15,15,15,15,15,15,23,15,23,22,22,22,22,22,22,30,30,15,15,22,15,15,23,30,31,15,15,22,15,15,23,30,31,23,23,23,23,23,23,31,31,30,30,30,30,30,38,30,38,31,31,38,31,31,31,38,31,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,23,31,31,23,23,23,23,23,23,31,31,23,23,23,23,23,23,31,31,23,23,23,23,23,23,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31]

private def orientation19 : Array (Fin 48) := #[30,30,30,30,30,30,30,30,30,30,30,30,30,38,30,38,30,30,30,30,30,30,30,30,30,30,30,30,30,38,30,38,30,30,30,30,30,38,30,38,38,38,38,38,38,38,38,38,30,30,30,30,30,38,30,38,38,38,38,38,38,38,38,38,31,31,38,31,31,31,38,31,31,31,31,31,31,31,31,31,38,38,38,38,38,38,38,38,31,31,38,31,31,31,38,31,31,31,38,31,31,31,38,31,31,31,31,31,31,31,31,31,38,38,38,38,38,38,38,38,31,31,38,31,31,31,38,31]

private def orientation20 : Array (Fin 48) := #[19,19,19,19,27,19,27,19,19,19,19,19,19,19,19,19,19,19,19,19,27,19,27,19,19,19,19,19,19,19,19,19,27,27,27,27,27,27,27,27,19,19,19,19,27,19,27,19,27,27,27,27,27,27,27,27,19,19,19,19,27,19,27,19,19,19,19,19,19,19,19,19,19,19,19,26,19,19,19,26,19,19,19,26,19,19,19,26,26,26,26,26,26,26,26,26,19,19,19,19,19,19,19,19,19,19,19,26,19,19,19,26,19,19,19,26,19,19,19,26,26,26,26,26,26,26,26,26]

private def orientation21 : Array (Fin 48) := #[19,19,19,19,27,19,27,19,19,19,19,26,19,19,19,26,19,19,19,26,27,19,35,34,26,26,26,26,26,26,34,34,27,27,27,27,27,27,35,35,19,19,19,26,27,19,35,34,35,35,35,41,35,35,35,41,34,34,34,34,41,34,41,34,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,26,34,34,26,26,26,26,26,26,34,34,26,26,26,26,26,26,34,34,26,26,26,26,26,26,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34]

private def orientation22 : Array (Fin 48) := #[27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,35,35,27,27,27,27,27,27,35,35,27,27,27,27,27,27,35,35,27,27,27,27,27,27,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,35,19,19,19,19,27,19,27,19,19,19,19,26,19,19,19,26,19,19,19,26,27,19,35,34,26,26,26,26,26,26,34,34,27,27,27,27,27,27,35,35,19,19,19,26,27,19,35,34,35,35,35,41,35,35,35,41,34,34,34,34,41,34,41,34]

private def orientation23 : Array (Fin 48) := #[35,35,35,35,35,35,35,35,35,35,35,41,35,35,35,41,35,35,35,41,35,35,35,41,41,41,41,41,41,41,41,41,35,35,35,35,35,35,35,35,35,35,35,41,35,35,35,41,35,35,35,41,35,35,35,41,41,41,41,41,41,41,41,41,34,34,34,34,41,34,41,34,34,34,34,34,34,34,34,34,34,34,34,34,41,34,41,34,34,34,34,34,34,34,34,34,41,41,41,41,41,41,41,41,34,34,34,34,41,34,41,34,41,41,41,41,41,41,41,41,34,34,34,34,41,34,41,34]

private def orientation24 : Array (Fin 48) := #[29,29,29,29,37,37,29,29,29,29,29,29,37,37,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,29,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,29,29,29,29,37,37,29,29,29,29,29,29,37,37,29,29,29,29,29,29,37,37,29,29,29,29,29,36,37,43,29,42,29,29,29,36,29,29,29,36,36,36,36,36,36,42,36,42,37,37,37,37,37,43,37,43,43,43,43,46,43,43,43,46,29,29,29,36,37,43,29,42,42,42,42,42,46,46,42,42]

private def orientation25 : Array (Fin 48) := #[29,29,29,29,29,29,29,29,29,29,29,36,29,29,29,36,29,29,29,36,29,29,29,36,36,36,36,36,36,36,36,36,29,29,29,29,29,29,29,29,29,29,29,36,29,29,29,36,29,29,29,36,29,29,29,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,42,36,42,36,36,36,36,36,36,36,36,36,36,36,36,36,42,36,42,36,36,36,36,36,42,36,42,42,42,42,42,42,42,42,42,36,36,36,36,36,42,36,42,42,42,42,42,42,42,42,42]

private def orientation26 : Array (Fin 48) := #[37,37,37,37,37,37,37,37,37,37,37,37,37,43,37,43,37,37,37,37,37,37,37,37,37,37,37,37,37,43,37,43,37,37,37,37,37,43,37,43,43,43,43,43,43,43,43,43,37,37,37,37,37,43,37,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43,43,46,43,43,43,46,43,43,43,46,43,43,43,46,46,46,46,46,46,46,46,46,43,43,43,43,43,43,43,43,43,43,43,46,43,43,43,46,43,43,43,46,43,43,43,46,46,46,46,46,46,46,46,46]

private def orientation27 : Array (Fin 48) := #[29,29,29,29,37,37,29,29,29,29,29,36,37,43,29,42,29,29,29,36,29,29,29,36,36,36,36,36,36,42,36,42,37,37,37,37,37,43,37,43,43,43,43,46,43,43,43,46,29,29,29,36,37,43,29,42,42,42,42,42,46,46,42,42,42,42,42,42,46,46,42,42,42,42,42,42,46,46,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,42,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,42,42,42,42,46,46,42,42,42,42,42,42,46,46,42,42]

private def orientation28 : Array (Fin 48) := #[33,33,39,33,45,40,44,33,33,33,33,33,40,40,33,33,39,39,39,39,44,39,44,39,33,33,39,33,33,33,39,33,45,45,47,45,45,45,47,45,40,40,40,40,45,40,45,40,44,44,44,44,47,47,44,44,33,33,39,33,45,40,44,33,33,33,33,33,40,40,33,33,33,33,33,33,40,40,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,33,33,33,33,40,40,33,33,33,33,33,33,40,40,33,33]

private def orientation29 : Array (Fin 48) := #[39,39,39,39,44,39,44,39,39,39,39,39,39,39,39,39,39,39,39,39,44,39,44,39,39,39,39,39,39,39,39,39,44,44,44,44,44,44,44,44,39,39,39,39,44,39,44,39,44,44,44,44,44,44,44,44,39,39,39,39,44,39,44,39,33,33,39,33,33,33,39,33,33,33,33,33,33,33,33,33,39,39,39,39,39,39,39,39,33,33,39,33,33,33,39,33,33,33,39,33,33,33,39,33,33,33,33,33,33,33,33,33,39,39,39,39,39,39,39,39,33,33,39,33,33,33,39,33]

private def orientation30 : Array (Fin 48) := #[45,45,47,45,45,45,47,45,45,45,45,45,45,45,45,45,47,47,47,47,47,47,47,47,45,45,47,45,45,45,47,45,45,45,47,45,45,45,47,45,45,45,45,45,45,45,45,45,47,47,47,47,47,47,47,47,45,45,47,45,45,45,47,45,40,40,40,40,45,40,45,40,40,40,40,40,40,40,40,40,40,40,40,40,45,40,45,40,40,40,40,40,40,40,40,40,45,45,45,45,45,45,45,45,40,40,40,40,45,40,45,40,45,45,45,45,45,45,45,45,40,40,40,40,45,40,45,40]

private def orientation31 : Array (Fin 48) := #[44,44,44,44,47,47,44,44,44,44,44,44,47,47,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,47,44,44,44,44,47,47,44,44,44,44,44,44,47,47,44,44,33,33,39,33,45,40,44,33,33,33,33,33,40,40,33,33,39,39,39,39,44,39,44,39,33,33,39,33,33,33,39,33,45,45,47,45,45,45,47,45,40,40,40,40,45,40,45,40,44,44,44,44,47,47,44,44,33,33,39,33,45,40,44,33]

private def orientation : Array (Array (Fin 48)) := #[orientation0,orientation1,orientation2,orientation3,orientation4,orientation5,orientation6,orientation7,orientation8,orientation9,orientation10,orientation11,orientation12,orientation13,orientation14,orientation15,orientation16,orientation17,orientation18,orientation19,orientation20,orientation21,orientation22,orientation23,orientation24,orientation25,orientation26,orientation27,orientation28,orientation29,orientation30,orientation31]

private def normalizedPrefix0 : Array Bool := #[true,true,false,true,false,false,false,true,true,true,true,true,false,false,true,true,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,true,true,true,true,true,false,false,true,true,true,true,true,true,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,false,false,true,true,true,true,true,true,false,false,true,true]

private def normalizedPrefix1 : Array Bool := #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true,true,true,false,true,true,true,false,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true]

private def normalizedPrefix2 : Array Bool := #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]

private def normalizedPrefix3 : Array Bool := #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,true,true,true,true,true,false,false,true,true,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,true]

private def normalizedPrefix4 : Array Bool := #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]

private def normalizedPrefix5 : Array Bool := #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]

private def normalizedPrefix6 : Array Bool := #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]

private def normalizedPrefix7 : Array Bool := #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]

private def normalizedPrefix8 : Array Bool := #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]

private def normalizedPrefix9 : Array Bool := #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]

private def normalizedPrefix10 : Array Bool := #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]

private def normalizedPrefix11 : Array Bool := #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]

private def normalizedPrefix12 : Array Bool := #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]

private def normalizedPrefix13 : Array Bool := #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]

private def normalizedPrefix14 : Array Bool := #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]

private def normalizedPrefix15 : Array Bool := #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]

private def normalizedPrefix16 : Array Bool := #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]

private def normalizedPrefix17 : Array Bool := #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]

private def normalizedPrefix18 : Array Bool := #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]

private def normalizedPrefix19 : Array Bool := #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]

private def normalizedPrefix20 : Array Bool := #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]

private def normalizedPrefix21 : Array Bool := #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]

private def normalizedPrefix22 : Array Bool := #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]

private def normalizedPrefix23 : Array Bool := #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]

private def normalizedPrefix24 : Array Bool := #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]

private def normalizedPrefix25 : Array Bool := #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]

private def normalizedPrefix26 : Array Bool := #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]

private def normalizedPrefix27 : Array Bool := #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]

private def normalizedPrefix28 : Array Bool := #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]

private def normalizedPrefix29 : Array Bool := #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]

private def normalizedPrefix30 : Array Bool := #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]

private def normalizedPrefix31 : Array Bool := #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]

private def normalizedPrefix : Array (Array Bool) := #[normalizedPrefix0,normalizedPrefix1,normalizedPrefix2,normalizedPrefix3,normalizedPrefix4,normalizedPrefix5,normalizedPrefix6,normalizedPrefix7,normalizedPrefix8,normalizedPrefix9,normalizedPrefix10,normalizedPrefix11,normalizedPrefix12,normalizedPrefix13,normalizedPrefix14,normalizedPrefix15,normalizedPrefix16,normalizedPrefix17,normalizedPrefix18,normalizedPrefix19,normalizedPrefix20,normalizedPrefix21,normalizedPrefix22,normalizedPrefix23,normalizedPrefix24,normalizedPrefix25,normalizedPrefix26,normalizedPrefix27,normalizedPrefix28,normalizedPrefix29,normalizedPrefix30,normalizedPrefix31]

def prefixCode (a b c d : Fin 8) : ℕ := ((a.val*8+b.val)*8+c.val)*8+d.val

def orient (a b c d : Fin 8) : Fin 48 := let n := prefixCode a b c d; ((orientation[n/128]?.getD #[])[n%128]?).getD 0

def canonicalPrefix (a b c d : Fin 8) : Bool := let n := prefixCode a b c d; ((normalizedPrefix[n/128]?.getD #[])[n%128]?).getD false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem orient_canonical : ∀ a b c d : Fin 8, let m := orient a b c d
  canonicalPrefix (fastVertex m a) (fastVertex m b) (fastVertex m c) (fastVertex m d)=true := by decide +kernel

end Conjectures.CubePath

namespace Conjectures.CubePath

def remaining (p : List (Fin 8)) := (List.finRange 8).filter (fun v => decide (v∉p))

def prefixCheck (cases : Array Configuration) (ids : OrderCodes) (a b c d : Fin 8) : Bool :=
  let p := [a,b,c,d]
  if canonicalPrefix a b c d && decide p.Nodup then
    (remaining p).permutations'.all (fun suffix => orderCheck cases ids (p++suffix))
  else true

lemma remaining_perm (p s : List (Fin 8)) (full : (p++s).Perm (List.finRange 8)) :
    s.Perm (remaining p) := by
  have nd := full.nodup_iff.mpr (List.nodup_finRange _)
  have dj := (List.nodup_append'.mp nd).2.2
  let f := fun x : Fin 8 => decide (x∉p)
  have a : p.filter f=[] := List.filter_eq_nil_iff.mpr (by intro x hx; simp [f,hx])
  have b : s.filter f=s := List.filter_eq_self.mpr (by
    intro x hx
    have hn : x∉p := fun hp => dj hp hx
    simp [f,hn])
  have h := full.filter f
  simpa only [List.filter_append,a,b,List.nil_append,remaining,f] using h

lemma from_prefixes (cases : Array Configuration) (ids : OrderCodes) (certs : Covered cases)
    (checked : ∀ a b c d, prefixCheck cases ids a b c d=true)
    (a b c d e f g h : Fin 8) (mem : [a,b,c,d,e,f,g,h] ∈ (List.finRange 8).permutations) :
    Obligation (quad a b c d) (quad e f g h) := by
  let m := orient a b c d
  let v := fastVertex m
  let p := [v a,v b,v c,v d]
  let s := [v e,v f,v g,v h]
  have eq (i : Fin 8) : v i=moveVertex (wordOf m) i := fast_vertex_correct m i
  have perm : (p++s).Perm (List.finRange 8) := by
    have W := word_perm (wordOf m)
    have P := (List.mem_permutations.mp mem).map (moveVertex (wordOf m))
    simpa only [p,s,List.cons_append,List.nil_append,List.map_cons,List.map_nil,←eq] using P.trans W
  have can : canonicalPrefix (v a) (v b) (v c) (v d)=true := orient_canonical a b c d
  have nd : p.Nodup := (perm.nodup_iff.mpr (List.nodup_finRange _)).of_append_left
  have checks : (remaining p).permutations'.all (fun suffix => orderCheck cases ids (p++suffix))=true := by
    simpa only [prefixCheck,can,nd,decide_true,Bool.and_self,if_true,p] using checked (v a) (v b) (v c) (v d)
  have pass := List.all_eq_true.mp checks s (List.mem_permutations'.mpr (remaining_perm p s perm))
  have ob : Obligation (quad (v a) (v b) (v c) (v d)) (quad (v e) (v f) (v g) (v h)) :=
    fun unit => from_order_check cases ids certs (p++s) pass unit
  apply word_back (wordOf m)
  simpa only [←eq] using ob

end Conjectures.CubePath

/-! The source statement is by @jarrettbranch. The geometric reduction below is by @UlteriorAI, https://github.com/lefttosolve2/open-math-agents/pull/113145, used under its Apache-2.0 license. -/

namespace Conjectures.CubePathPriorStatement
def Claim : Prop := ∀ v : Fin 7 → EuclideanSpace ℝ (Fin 3),
    (∀ c : Fin 3 → Bool, ∃ i : Fin 6,
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => if c j then 1 else 0) ∈
        segment ℝ (v i.castSucc) (v i.succ)) →
    (11.105 : ℝ) ≤ ∑ i : Fin 6, dist (v i.succ) (v i.castSucc)
end Conjectures.CubePathPriorStatement


/-!
# Six-link cube paths with unit Gram determinant

Rinaldi and Ripà, arXiv:2212.11216v2, Lemma 2.1, give the three-link capacity bound.
We prove it here, shorten each half of the chain, and eliminate flat quadruples and
regular tetrahedra. The two hypotheses concern ordered cube tetrahedra of volume `1/6`.
The near-extremal rectangular configuration comes from Marco Ripà's MathOverflow 472583.

Contributor: @UlteriorAI.
-/
namespace Conjectures.CubePathPrior

open scoped Classical
open AffineMap

/-- Ordered tetrahedra of volume `1/6` with a body diagonal. -/
def H1 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  let corner (v : Fin 3 → Bool) : E :=
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => if v i then 1 else 0)
  let tip (a b c d : E) (s t u : ℝ) :=
    d + (s*t*u) • (b-a) + (t*u) • (b-c) + u • (d-c)
  let cost (a b c d : E) (s t u : ℝ) :=
    let q := b-a; let r := c-b; let k := d-c
    (1+s)*‖q‖ + (1+t)*‖r-s • q‖ + (1+u)*‖k-t • (r-s • q)‖
  ∀ a b c d e f g h : E,
    ({a,b,c,d} ∪ {e,f,g,h} : Finset E) = Finset.univ.image corner →
    let q := b-a; let r := c-b; let k := d-c
    ‖q‖^2*‖r‖^2*‖k‖^2 + 2*inner ℝ q r*inner ℝ q k*inner ℝ r k -
      ‖q‖^2*(inner ℝ r k)^2 - ‖r‖^2*(inner ℝ q k)^2 - ‖k‖^2*(inner ℝ q r)^2 = 1 →
    (∃ x ∈ ({a,b,c,d} : Finset E), ∃ y ∈ ({a,b,c,d} : Finset E), dist x y ^ 2 = 3) →
    ∀ s t u s' t' u' : ℝ, 0 ≤ s → 0 ≤ t → 0 ≤ u → 0 ≤ s' → 0 ≤ t' → 0 ≤ u' →
      tip a b c d s t u = tip e f g h s' t' u' →
      (11.105 : ℝ) ≤ cost a b c d s t u + cost e f g h s' t' u'

/-- Ordered tetrahedra of volume `1/6` without a body diagonal. -/
def H2 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  let corner (v : Fin 3 → Bool) : E :=
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => if v i then 1 else 0)
  let tip (a b c d : E) (s t u : ℝ) :=
    d + (s*t*u) • (b-a) + (t*u) • (b-c) + u • (d-c)
  let cost (a b c d : E) (s t u : ℝ) :=
    let q := b-a; let r := c-b; let k := d-c
    (1+s)*‖q‖ + (1+t)*‖r-s • q‖ + (1+u)*‖k-t • (r-s • q)‖
  ∀ a b c d e f g h : E,
    ({a,b,c,d} ∪ {e,f,g,h} : Finset E) = Finset.univ.image corner →
    let q := b-a; let r := c-b; let k := d-c
    ‖q‖^2*‖r‖^2*‖k‖^2 + 2*inner ℝ q r*inner ℝ q k*inner ℝ r k -
      ‖q‖^2*(inner ℝ r k)^2 - ‖r‖^2*(inner ℝ q k)^2 - ‖k‖^2*(inner ℝ q r)^2 = 1 →
    ¬ (∃ x ∈ ({a,b,c,d} : Finset E), ∃ y ∈ ({a,b,c,d} : Finset E), dist x y ^ 2 = 3) →
    ∀ s t u s' t' u' : ℝ, 0 ≤ s → 0 ≤ t → 0 ≤ u → 0 ≤ s' → 0 ≤ t' → 0 ≤ u' →
      tip a b c d s t u = tip e f g h s' t' u' →
      (11.105 : ℝ) ≤ cost a b c d s t u + cost e f g h s' t' u'

/-- The coordinate balance at a proposed fifth corner of three links is impossible. -/
lemma no_balance {ι : Type} (a b d e : ι → Bool) (bpos : ∃ k, b k = true)
    (dpos : ∃ k, d k = true) (had : a ≠ d) (heb : e ≠ b) (hae : a ≠ e)
    {X Y I J : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hi : X < I) (hj : Y < J)
    (bal : ∀ k, (if b k then I else 0) + (if d k then J else 0) =
      (if a k then X else 0) + (if e k then Y else 0)) : False := by
  obtain ⟨kb,hb⟩ := bpos
  obtain ⟨kd,hd⟩ := dpos
  have xpos : 0 < X := by
    have h := bal kd
    rw [hd] at h
    cases h₁ : b kd <;> cases h₂ : a kd <;> cases h₃ : e kd <;> simp [h₁,h₂,h₃] at h <;> linarith
  have ypos : 0 < Y := by
    have h := bal kb
    rw [hb] at h
    cases h₁ : d kb <;> cases h₂ : a kb <;> cases h₃ : e kb <;> simp [h₁,h₂,h₃] at h <;> linarith
  have ixy : I = X + Y := by
    by_contra hn
    apply had; funext k
    have h := bal k
    cases ha : a k <;> cases hd : d k <;> try rfl
    all_goals cases hb : b k <;> cases he : e k <;> simp [ha,hb,hd,he] at h <;> exfalso <;> apply hn <;> linarith
  have jxy : J = X + Y := by
    by_contra hn
    apply heb; funext k
    have h := bal k
    cases he : e k <;> cases hb : b k <;> try rfl
    all_goals cases hd : d k <;> cases ha : a k <;> simp [ha,hb,hd,he] at h <;> exfalso <;> apply hn <;> linarith
  apply hae; funext k
  have h := bal k
  cases ha : a k <;> cases he : e k <;> try rfl
  all_goals cases hb : b k <;> cases hd : d k <;> simp [ha,hb,hd,he] at h <;> exfalso <;> linarith

/-- A rational supporting line gives the needed bound for the symmetric rectangle family. -/
lemma rectangle_min {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (htu : t*u = 1/2) :
    5.5525 ≤ 1 + (1+t)*Real.sqrt 2 + (1+u)*Real.sqrt (1+2*t^2) := by
  have h₂ : 1.414213 ≤ Real.sqrt 2 := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _); rw [Real.sq_sqrt (by norm_num)]; norm_num
  have he : 0.750232*t + 0.847688 ≤ Real.sqrt (1+2*t^2) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _); rw [Real.sq_sqrt (by positivity)]
    nlinarith only [sq_nonneg ((2-(0.750232:ℝ)^2)*t-0.750232*0.847688)]
  have ham : (1.915483 : ℝ) ≤ (1.414213+0.750232)*t + 0.847688*u := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [sq_nonneg ((1.414213+0.750232)*t-0.847688*u),htu]
  nlinarith only [mul_nonneg (show 0 ≤ 1+t by positivity) (sub_nonneg.mpr h₂),
    mul_nonneg (show 0 ≤ 1+u by positivity) (sub_nonneg.mpr he), ham, htu]

lemma rectangle_tilt {s t u : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (htu : t*u = 1/2) :
    5.5525 ≤ 1+s + (1+t)*Real.sqrt (2+s^2) + (1+u)*Real.sqrt (2*t^2+(1-s*t)^2) := by
  let E := Real.sqrt (1+2*t^2)
  let W := Real.sqrt (2*t^2+(1-s*t)^2)
  have epos : 0 < E := Real.sqrt_pos.mpr (by positivity)
  have wpos : 0 ≤ W := Real.sqrt_nonneg _
  have es : E^2 = 1+2*t^2 := Real.sq_sqrt (by positivity)
  have ws : W^2 = 2*t^2+(1-s*t)^2 := Real.sq_sqrt (by positivity)
  have hangle : 1+2*t^2-s*t ≤ E*W := by
    apply le_of_sq_le_sq _ (mul_nonneg epos.le wpos)
    rw [mul_pow,es,ws]
    nlinarith only [sq_nonneg (s*t^2)]
  have hproj : t+1/2 ≤ E := by
    apply le_of_sq_le_sq _ epos.le; rw [es]; nlinarith only [sq_nonneg (t-1/2)]
  have tilt : (1+u)*E ≤ s+(1+u)*W := by
    apply le_of_mul_le_mul_left (a := E) _ epos
    nlinarith only [mul_nonneg (show 0 ≤ 1+u by positivity) (sub_nonneg.mpr hangle),
      mul_nonneg hs (sub_nonneg.mpr hproj), congrArg (fun x => s*x) htu,
      congrArg (fun x => (1+u)*x) es]
  have hroot : Real.sqrt 2 ≤ Real.sqrt (2+s^2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s])
  have hmin := rectangle_min ht hu htu
  change 5.5525 ≤ 1+(1+t)*Real.sqrt 2+(1+u)*E at hmin
  change 5.5525 ≤ 1+s+(1+t)*Real.sqrt (2+s^2)+(1+u)*W
  linarith [mul_nonneg (show 0 ≤ 1+t by positivity) (sub_nonneg.mpr hroot)]


lemma product_sum {s t u : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) (h : 1/2 ≤ s*t*u) :
    2 ≤ s+t+u := by
  by_contra! hsum
  have h₁ : 4*s*t ≤ (s+t)^2 := by nlinarith only [sq_nonneg (s-t)]
  have h₂ : (s+t)^2 ≤ (2-u)^2 := (sq_le_sq₀ (by positivity) (by linarith)).mpr (by linarith)
  nlinarith only [h,mul_nonneg hu (sub_nonneg.mpr (h₁.trans h₂)),
    mul_nonneg (show 0 ≤ 8/3-u by linarith) (sq_nonneg (u-2/3))]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
/-- One, two, and three consecutive links can cover at most two, three, and four corners. -/
lemma cube_capacities :
  let Point := EuclideanSpace ℝ (Fin 3)

  let corner (c : Fin 3 → Bool) : Point :=
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => if c j then 1 else 0)

  let cube : Finset Point := Finset.univ.image corner

  let hits (x y : Point) : Finset Point := cube.filter (· ∈ segment ℝ x y)

  (∀ x y : Point, (hits x y).card ≤ 2) ∧ (∀ x y z : Point, (hits x y ∪ hits y z).card ≤ 3) ∧
  (∀ x y z o : Point, ((hits x y ∪ hits y z) ∪ hits z o).card ≤ 4) := by
  let Point := EuclideanSpace ℝ (Fin 3)

  let corner (c : Fin 3 → Bool) : Point :=
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => if c j then 1 else 0)

  let cube : Finset Point := Finset.univ.image corner

  let hits (x y : Point) : Finset Point := cube.filter (· ∈ segment ℝ x y)

  have mem_hits {p x y : Point} : p ∈ hits x y ↔ p ∈ cube ∧ p ∈ segment ℝ x y :=
    Finset.mem_filter

  let ThreeLinkCapacity : Prop := ∀ x y z o : Point, ((hits x y ∪ hits y z) ∪ hits z o).card ≤ 4

  let extend (x y : Point) (s : ℝ) : Point := lineMap x y (1 + s)

  have extend_zero (x y : Point) : extend x y 0 = y := by simp [extend]

  have ray {a b y : Point} (hab : a ≠ b) (hb : Wbtw ℝ a b y) :
      ∃ s : ℝ, 0 ≤ s ∧ extend a b s = y := by
    obtain ⟨k,hk,he⟩ := hb.right_mem_image_Ici_of_left_ne hab
    exact ⟨k-1, sub_nonneg.mpr hk, by simpa [extend] using he⟩

  have ordered {x y a b : Point} (ha : a ∈ segment ℝ x y) (hb : b ∈ segment ℝ x y) :
      Wbtw ℝ a b y ∨ Wbtw ℝ b a y := by
    obtain ⟨m,hm,rfl⟩ := mem_segment_iff_wbtw.mp ha
    obtain ⟨n,hn,rfl⟩ := mem_segment_iff_wbtw.mp hb
    rcases le_total m n with h | h
    · exact Or.inl (by simpa using (Wbtw.of_le_of_le h hn.2).map (lineMap x y))
    · exact Or.inr (by simpa using (Wbtw.of_le_of_le h hm.2).map (lineMap x y))

  have ordered_pair {S : Finset Point} {x y : Point} (hc : S.card = 2)
      (hh : ∀ z ∈ S, z ∈ segment ℝ x y) :
      ∃ a b, S = {a,b} ∧ a ≠ b ∧ a ∈ segment ℝ x y ∧ Wbtw ℝ a b y := by
    obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hc
    have ha := hh a (by simp)
    have hb := hh b (by simp)
    rcases ordered ha hb with h | h
    · exact ⟨a,b,rfl,hab,ha,h⟩
    · exact ⟨b,a,Finset.pair_comm _ _,hab.symm,hb,h⟩

  have corner_apply (a : Fin 3 → Bool) (j : Fin 3) :
      corner a j = (if a j then (1 : ℝ) else 0) := rfl

  have extend_apply (x y : Point) (s : ℝ) (i : Fin 3) :
      extend x y s i = (1+s) * y i - s * x i := by
    dsimp only [extend]; rw [lineMap_apply]
    change (1+s) * (y i - x i) + x i = _
    ring

  let rounded (z : Point) : Point := corner (fun i => decide (1/2 < z i))

  have rounded_extend (a b : Fin 3 → Bool) {s : ℝ} (hs : 0 ≤ s) :
      rounded (extend (corner a) (corner b) s) = corner b := by
    apply congrArg corner
    funext j
    rw [extend_apply, corner_apply, corner_apply]
    cases ha : a j <;> cases hb : b j <;> simp <;> linarith

  have rounded_of_ray {a b : Point} (ha : a ∈ cube) (hb : b ∈ cube) {s : ℝ} (hs : 0 ≤ s) :
      rounded (extend a b s) = b := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hb
    exact rounded_extend a b hs

  have rounded_corner (a : Fin 3 → Bool) : rounded (corner a) = corner a := by
    simpa [extend_zero] using rounded_extend a a (s := 0) le_rfl

  have other_corner (x y : Point) : ((hits x y).erase (rounded y)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha',ha⟩ := Finset.mem_erase.mp ha
    obtain ⟨hb',hb⟩ := Finset.mem_erase.mp hb
    obtain ⟨hca,hsa⟩ := mem_hits.mp ha
    obtain ⟨hcb,hsb⟩ := mem_hits.mp hb
    by_contra hne
    rcases ordered hsa hsb with h | h
    · obtain ⟨s,hs,rfl⟩ := ray hne h
      exact hb' (rounded_of_ray hca hcb hs).symm
    · obtain ⟨s,hs,rfl⟩ := ray (Ne.symm hne) h
      exact ha' (rounded_of_ray hcb hca hs).symm

  have hits_comm (x y : Point) : hits x y = hits y x := by
    ext p; rw [mem_hits,mem_hits,segment_symm ℝ x y]

  have one_capacity (x y : Point) : (hits x y).card ≤ 2 := by
    have h := other_corner x y
    by_cases hm : rounded y ∈ hits x y
    · have := Finset.card_erase_add_one hm; omega
    · rw [Finset.erase_eq_of_notMem hm] at h; omega

  have two_capacity (x y z : Point) : (hits x y ∪ hits y z).card ≤ 3 := by
    let F := hits x y ∪ hits y z
    have he : (F.erase (rounded y)).card ≤ 2 := by
      dsimp [F]; rw [Finset.erase_union_distrib]
      have h := Finset.card_union_le ((hits x y).erase (rounded y)) ((hits y z).erase (rounded y))
      have h₁ := other_corner x y
      have h₂ := other_corner z y
      rw [hits_comm z y] at h₂
      omega
    change F.card ≤ 3
    by_cases hm : rounded y ∈ F
    · have := Finset.card_erase_add_one hm; omega
    · rw [Finset.erase_eq_of_notMem hm] at he; omega

  /- At a corner taken as the origin, the two incoming positive barycentric coefficients
  are strictly larger than the respective extensions. Each coordinate is a bit. -/

  let relative (c a : Fin 3 → Bool) : Fin 3 → Bool := fun i => xor (a i) (c i)

  have relative_inj (c : Fin 3 → Bool) : Function.Injective (relative c) := by
    intro a b h; funext i; have he := congrFun h i
    cases ha : a i <;> cases hb : b i <;> cases hc : c i <;> simp [relative,ha,hb,hc] at he ⊢

  have relative_pos {a c : Fin 3 → Bool} (h : corner a ≠ corner c) :
      ∃ i, relative c a i = true := by
    by_contra! hn
    apply h; apply congrArg corner; funext i
    have hi := hn i
    cases ha : a i <;> cases hc : c i <;> simp [relative,ha,hc] at hi ⊢

  have no_bridge {a b c d e : Point} (ha : a ∈ cube) (hb : b ∈ cube) (hc : c ∈ cube)
      (hd : d ∈ cube) (he : e ∈ cube) (hbc : b ≠ c) (hdc : d ≠ c)
      (had : a ≠ d) (heb : e ≠ b) (hae : a ≠ e) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
      (bridge : c ∈ segment ℝ (extend a b s) (extend e d t)) : False := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨l,r,hl,hr,hsum,h⟩ := bridge
    obtain hl | hl := hl.eq_or_lt
    · have hr1 : r = 1 := by linarith
      simp [←hl,hr1] at h
      exact hdc (by simpa [rounded_extend e d ht,rounded_corner] using congrArg rounded h)
    obtain hr | hr := hr.eq_or_lt
    · have hl1 : l = 1 := by linarith
      simp [←hr,hl1] at h
      exact hbc (by simpa [rounded_extend a b hs,rounded_corner] using congrArg rounded h)
    apply no_balance (relative c a) (relative c b) (relative c d) (relative c e)
      (relative_pos hbc) (relative_pos hdc) (fun h => had (congrArg corner (relative_inj c h)))
      (fun h => heb (congrArg corner (relative_inj c h))) (fun h => hae (congrArg corner (relative_inj c h)))
      (X := l*s) (Y := r*t) (I := l*(1+s)) (J := r*(1+t)) (by positivity) (by positivity)
      (by nlinarith) (by nlinarith)
    intro i
    have hh := congrArg (fun v : Point => v i) h
    change l * (extend _ _ s i) + r * (extend _ _ t i) = corner c i at hh
    simp only [extend_apply, corner_apply] at hh
    cases ha : a i <;> cases hb : b i <;> cases hc : c i <;> cases hd : d i <;> cases he : e i <;>
      simp only [relative, ha, hb, hc, hd, he, show xor false false = false by decide, show xor false true = true by decide,
        show xor true false = true by decide, show xor true true = false by decide,
        Bool.false_eq_true, if_false, if_true] at hh ⊢ <;>
      first | linear_combination hh | linear_combination hsum - hh

  /- Rinaldi and Ripà's three-link capacity lemma for the eight vertices of the cube. -/
  have three_link_capacity : ThreeLinkCapacity := by
    intro x y z o
    let F := hits x y
    let M := hits y z
    let T := hits z o
    change ((F ∪ M) ∪ T).card ≤ 4
    by_contra! h
    have hF : F.card ≤ 2 := one_capacity x y
    have hT : T.card ≤ 2 := one_capacity z o
    have hFM : (F ∪ M).card ≤ 3 := two_capacity x y z
    have hMT : (M ∪ T).card ≤ 3 := two_capacity y z o
    have cF : (F \ (M ∪ T)).card = 2 := by
      have h₁ := Finset.card_sdiff_add_card F (M ∪ T)
      rw [← Finset.union_assoc] at h₁
      have h₂ := Finset.card_le_card (Finset.sdiff_subset : F \ (M ∪ T) ⊆ F)
      omega
    have cT : (T \ (F ∪ M)).card = 2 := by
      have h₁ := Finset.card_sdiff_add_card T (F ∪ M)
      rw [Finset.union_comm T] at h₁
      have h₂ := Finset.card_le_card (Finset.sdiff_subset : T \ (F ∪ M) ⊆ T)
      omega
    have hM : M.Nonempty := by
      by_contra! hm
      rw [hm, Finset.union_empty] at h
      have := Finset.card_union_le F T; omega
    obtain ⟨c,hc⟩ := hM
    obtain ⟨a,b,hs,hab,_,hby⟩ := ordered_pair cF
      (fun _ h => (mem_hits.mp (Finset.mem_sdiff.mp h).1).2)
    obtain ⟨e,d,ht,hed,_,hdz⟩ := ordered_pair cT (x := o) (y := z) (fun p hp => by
      have hv : p ∈ hits z o := (Finset.mem_sdiff.mp hp).1
      rw [segment_symm]; exact (mem_hits.mp hv).2)
    have hA := Finset.mem_sdiff.mp (show a ∈ F \ (M ∪ T) by simp [hs])
    have hB := Finset.mem_sdiff.mp (show b ∈ F \ (M ∪ T) by simp [hs])
    have hD := Finset.mem_sdiff.mp (show d ∈ T \ (F ∪ M) by simp [ht])
    have hE := Finset.mem_sdiff.mp (show e ∈ T \ (F ∪ M) by simp [ht])
    obtain ⟨s,hsp,hey⟩ := ray hab hby
    obtain ⟨t,htp,hez⟩ := ray hed hdz
    apply no_bridge (mem_hits.mp hA.1).1 (mem_hits.mp hB.1).1 (mem_hits.mp hc).1
      (mem_hits.mp hD.1).1 (mem_hits.mp hE.1).1
      (fun heq => hB.2 (heq ▸ Finset.mem_union_left _ hc))
      (fun heq => hD.2 (heq ▸ Finset.mem_union_right _ hc))
      (fun heq => hA.2 (heq ▸ Finset.mem_union_right _ hD.1))
      (fun heq => hE.2 (heq ▸ Finset.mem_union_left _ hB.1))
      (fun heq => hA.2 (heq ▸ Finset.mem_union_right _ hE.1)) hsp htp
    rw [hey,hez]; exact (mem_hits.mp hc).2

  exact ⟨one_capacity,two_capacity,three_link_capacity⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
/-- The two remaining volume cases imply the bound for two normalized halves. -/
lemma normalized_bound (h₁ : H1) (h₂ : H2) :
  let Point := EuclideanSpace ℝ (Fin 3)

  let corner (c : Fin 3 → Bool) : Point :=
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => if c j then 1 else 0)

  let cube : Finset Point := Finset.univ.image corner

  let extend (x y : Point) (s : ℝ) : Point := lineMap x y (1 + s)

  /- Three links starting at `a` and passing successively through `b`, `c`, and `d`. -/
  let Half := Point × Point × Point × Point × ℝ × ℝ × ℝ
  let ptA (p : Half) := p.1
  let ptB (p : Half) := p.2.1
  let ptC (p : Half) := p.2.2.1
  let ptD (p : Half) := p.2.2.2.1
  let extS (p : Half) := p.2.2.2.2.1
  let extT (p : Half) := p.2.2.2.2.2.1
  let extU (p : Half) := p.2.2.2.2.2.2

  let firstBend (p : Half) := extend (ptA p) (ptB p) (extS p)
  let secondBend (p : Half) := extend (firstBend p) (ptC p) (extT p)
  let tip (p : Half) := extend (secondBend p) (ptD p) (extU p)
  let length (p : Half) :=
    dist (ptA p) (firstBend p) + dist (firstBend p) (secondBend p) + dist (secondBend p) (tip p)

  let forward (p : Half) : Prop := 0 ≤ (extS p) ∧ 0 ≤ (extT p) ∧ 0 ≤ (extU p)
  let corners (p : Half) : Finset Point := {(ptA p), (ptB p), (ptC p), (ptD p)}

  ∀ l r : Half, corners l ∪ corners r = cube → forward l → forward r → tip l = tip r → 11.105 ≤ length l + length r := by
  let Point := EuclideanSpace ℝ (Fin 3)

  let corner (c : Fin 3 → Bool) : Point :=
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => if c j then 1 else 0)

  let cube : Finset Point := Finset.univ.image corner

  have cube_card : cube.card = 8 := by
    have inj : Function.Injective corner := by
      intro a b h
      have h' := congrArg (WithLp.equiv 2 (Fin 3 → ℝ)) h
      funext i
      have hi := congrFun h' i
      change (if a i then (1 : ℝ) else 0) = (if b i then 1 else 0) at hi
      cases ha : a i <;> cases hb : b i <;> simp [ha,hb] at hi ⊢
    dsimp only [cube]; rw [Finset.card_image_of_injective _ inj, Finset.card_univ]
    norm_num

  let extend (x y : Point) (s : ℝ) : Point := lineMap x y (1 + s)

  /- Three links starting at `a` and passing successively through `b`, `c`, and `d`. -/
  let Half := Point × Point × Point × Point × ℝ × ℝ × ℝ
  let ptA (p : Half) := p.1
  let ptB (p : Half) := p.2.1
  let ptC (p : Half) := p.2.2.1
  let ptD (p : Half) := p.2.2.2.1
  let extS (p : Half) := p.2.2.2.2.1
  let extT (p : Half) := p.2.2.2.2.2.1
  let extU (p : Half) := p.2.2.2.2.2.2

  let firstBend (p : Half) := extend (ptA p) (ptB p) (extS p)
  let secondBend (p : Half) := extend (firstBend p) (ptC p) (extT p)
  let tip (p : Half) := extend (secondBend p) (ptD p) (extU p)
  let length (p : Half) :=
    dist (ptA p) (firstBend p) + dist (firstBend p) (secondBend p) + dist (secondBend p) (tip p)

  let forward (p : Half) : Prop := 0 ≤ (extS p) ∧ 0 ≤ (extT p) ∧ 0 ≤ (extU p)
  let corners (p : Half) : Finset Point := {(ptA p), (ptB p), (ptC p), (ptD p)}

  /- The common endpoint is affine in `s*t*u`, `t*u`, and `u`. -/
  have tipFormula (p : Half) : (tip p) = (ptD p) + ((extS p) * (extT p) * (extU p)) • ((ptB p) - (ptA p)) +
      ((extT p) * (extU p)) • ((ptB p) - (ptC p)) + (extU p) • ((ptD p) - (ptC p)) := by
    simp only [tip, secondBend, firstBend, extend, lineMap_apply, vsub_eq_sub, vadd_eq_add]
    module

  have extend_apply (x y : Point) (s : ℝ) (i : Fin 3) :
      extend x y s i = (1+s) * y i - s * x i := by
    dsimp only [extend]; rw [lineMap_apply]
    change (1+s) * (y i - x i) + x i = _
    ring

  /- The six inner products of the consecutive displacements of four corners. -/
  let Gram (R : Type) := R × R × R × R × R × R
  let qq {R : Type} (v : Gram R) := v.1
  let rr {R : Type} (v : Gram R) := v.2.1
  let kk {R : Type} (v : Gram R) := v.2.2.1
  let qr {R : Type} (v : Gram R) := v.2.2.2.1
  let qk {R : Type} (v : Gram R) := v.2.2.2.2.1
  let rk {R : Type} (v : Gram R) := v.2.2.2.2.2

  letI : DecidableEq (Gram ℤ) := inferInstanceAs (DecidableEq (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ))

  let gram (p : Half) : Gram ℝ :=
    let q := (ptB p) - (ptA p)
    let r := (ptC p) - (ptB p)
    let k := (ptD p) - (ptC p)
    ⟨‖q‖^2, ‖r‖^2, ‖k‖^2, inner ℝ q r, inner ℝ q k, inner ℝ r k⟩

  let energy (g : Gram ℝ) (s t u : ℝ) : ℝ :=
    let m := (rr g) - 2*s*(qr g) + s^2*(qq g)
    (1+s)*Real.sqrt (qq g) + (1+t)*Real.sqrt m +
      (1+u)*Real.sqrt ((kk g) - 2*t*(rk g) + 2*s*t*(qk g) + t^2*m)

  have extend_vec (x y : Point) (s : ℝ) : extend x y s = y + s • (y-x) := by
    simp only [extend, lineMap_apply, vsub_eq_sub, vadd_eq_add]; module

  have length_extend (x y : Point) {s : ℝ} (hs : 0 ≤ s) :
      dist x (extend x y s) = (1+s)*‖y-x‖ := by
    rw [dist_comm,dist_eq_norm,extend_vec]
    have h : y + s • (y-x) - x = (1+s) • (y-x) := by module
    rw [h,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith)]

  have lengthEqEnergy (p : Half) (fwd : (forward p)) :
      (length p) = (energy (gram p)) (extS p) (extT p) (extU p) := by
    obtain ⟨hs,ht,hu⟩ := fwd
    let q := (ptB p)-(ptA p)
    let r := (ptC p)-(ptB p)
    let k := (ptD p)-(ptC p)
    have h₂ : (ptC p) - (firstBend p) = r - (extS p) • q := by dsimp only [firstBend]; rw [extend_vec]; dsimp [r,q]; abel
    have h₃ : (ptD p) - (secondBend p) = k - (extT p) • (r - (extS p) • q) := by
      dsimp only [secondBend]; rw [extend_vec,h₂]; dsimp [k]; abel
    have m : ‖r - (extS p) • q‖^2 = ‖r‖^2 - 2*(extS p)*inner ℝ q r + (extS p)^2*‖q‖^2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm r q, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg hs]; ring
    have n : ‖k - (extT p) • (r - (extS p) • q)‖^2 = ‖k‖^2 - 2*(extT p)*inner ℝ r k +
        2*(extS p)*(extT p)*inner ℝ q k + (extT p)^2*(‖r‖^2 - 2*(extS p)*inner ℝ q r + (extS p)^2*‖q‖^2) := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht,
        real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_comm k r,
        real_inner_comm k q, mul_pow, m]; ring
    change dist (ptA p) (extend (ptA p) (ptB p) (extS p)) + dist (firstBend p) (extend (firstBend p) (ptC p) (extT p)) +
      dist (secondBend p) (extend (secondBend p) (ptD p) (extU p)) = _
    rw [length_extend _ _ hs,length_extend _ _ ht,length_extend _ _ hu,h₂,h₃]
    change (1+(extS p))*‖q‖ + (1+(extT p))*‖r-(extS p) • q‖ + (1+(extU p))*‖k-(extT p) • (r-(extS p) • q)‖ = _
    dsimp [energy, gram, qq, rr, kk, qr, qk, rk]
    change _ = (1+(extS p))*Real.sqrt (‖q‖^2) + (1+(extT p))*Real.sqrt _ + (1+(extU p))*Real.sqrt _
    rw [← n, ← m, Real.sqrt_sq (norm_nonneg q), Real.sqrt_sq (norm_nonneg (r-(extS p) • q)),
      Real.sqrt_sq (norm_nonneg (k-(extT p) • (r-(extS p) • q)))]

  /- The Gram determinant vanishes exactly when the three displacements are dependent. -/
  let det {R : Type} [CommRing R] (g : Gram R) : R :=
    (qq g)*(rr g)*(kk g) + 2*(qr g)*(qk g)*(rk g) - (qq g)*(rk g)^2 - (rr g)*(qk g)^2 - (kk g)*(qr g)^2

  let Triple := ℤ × ℤ × ℤ

  let minus (a b : Triple) : Triple := ⟨a.1-b.1, a.2.1-b.2.1, a.2.2-b.2.2⟩
  let dot (a b : Triple) : ℤ := a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2

  let vertices : Fin 8 → Triple :=
    ![⟨0,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨1,0,0⟩,⟨1,0,1⟩,⟨1,1,0⟩,⟨1,1,1⟩]

  let gramOf (a b c d : Fin 8) : Gram ℤ :=
    let q := minus (vertices b) (vertices a)
    let r := minus (vertices c) (vertices b)
    let k := minus (vertices d) (vertices c)
    ⟨dot q q,dot r r,dot k k,dot q r,dot q k,dot r k⟩

  let Plane := Triple × ℤ

  letI : DecidableEq Plane := inferInstanceAs (DecidableEq ((ℤ × ℤ × ℤ) × ℤ))

  let atVertex (p : Plane) (i : Fin 8) := dot p.1 (vertices i) + p.2

  let planes : List Plane := [
    ⟨⟨1,0,0⟩,0⟩, ⟨⟨-1,0,0⟩,1⟩, ⟨⟨0,1,0⟩,0⟩, ⟨⟨0,-1,0⟩,1⟩,
    ⟨⟨0,0,1⟩,0⟩, ⟨⟨0,0,-1⟩,1⟩,
    ⟨⟨1,1,0⟩,-1⟩, ⟨⟨-1,-1,0⟩,1⟩, ⟨⟨1,-1,0⟩,0⟩, ⟨⟨-1,1,0⟩,0⟩,
    ⟨⟨1,0,1⟩,-1⟩, ⟨⟨-1,0,-1⟩,1⟩, ⟨⟨1,0,-1⟩,0⟩, ⟨⟨-1,0,1⟩,0⟩,
    ⟨⟨0,1,1⟩,-1⟩, ⟨⟨0,-1,-1⟩,1⟩, ⟨⟨0,-1,1⟩,0⟩, ⟨⟨0,1,-1⟩,0⟩]

  let planarCases (a b c d : Fin 8) (p : Plane) : Prop :=
    (∀ j : Fin 8, j ≠ a → j ≠ b → j ≠ c → j ≠ d → (atVertex p) j = 0) ∧
    let A := (atVertex p) a; let B := (atVertex p) b; let C := (atVertex p) c; let D := (atVertex p) d
    (A = 1 ∧ B = 1 ∧ C = 1 ∧ D = 1) ∨ (A = -1 ∧ B = 1 ∧ C = -1 ∧ D = 1) ∨
    (A = -1 ∧ B = -1 ∧ C = 1 ∧ D = 1 ∧
      (gramOf a b c d = ⟨1,2,1,0,-1,0⟩ ∨ gramOf a b c d = ⟨1,3,1,-1,1,-1⟩)) ∨
    (A = -1 ∧ B = 1 ∧ C = 1 ∧ D = -1 ∧
      (gramOf a b c d = ⟨2,1,2,0,-2,0⟩ ∨ gramOf a b c d = ⟨3,1,3,-1,-1,-1⟩))

  letI planarCasesDecidable (a b c d : Fin 8) (p : Plane) : Decidable (planarCases a b c d p) := by
    unfold planarCases; infer_instance

  have planar_table : ∀ a b c d : Fin 8, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (det (gramOf a b c d)) = 1 ∨ (det (gramOf a b c d)) = 4 ∨ ∃ p ∈ planes, planarCases a b c d p := by decide

  have short_side {g : Gram ℝ} {s t u : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u)
      (htu : t*u = 1/2) (hg : g = ⟨1,2,1,0,-1,0⟩ ∨ g = ⟨1,3,1,-1,1,-1⟩) :
      5.5525 ≤ (energy g) s t u := by
    let m := (rr g) - 2*s*(qr g) + s^2*(qq g)
    have h₁ : Real.sqrt (qq g) = 1 := by rcases hg with rfl | rfl <;> exact Real.sqrt_one
    have h₂ : 2+s^2 ≤ m := by rcases hg with rfl | rfl <;> dsimp [m] <;> nlinarith
    have h₃ : 2*t^2+(1-s*t)^2 ≤ (kk g)-2*t*(rk g)+2*s*t*(qk g)+t^2*m := by
      rcases hg with rfl | rfl <;> dsimp [m] <;>
        nlinarith only [hs,ht,mul_nonneg hs ht,sq_nonneg t,mul_nonneg hs (sq_nonneg t)]
    apply (rectangle_tilt hs ht hu htu).trans
    change _ ≤ (1+s)*Real.sqrt (qq g)+(1+t)*Real.sqrt m+(1+u)*Real.sqrt _
    rw [h₁,mul_one]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h₂) (show 0 ≤ 1+t by positivity)))
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h₃) (by positivity))

  have long_side {g : Gram ℝ} {s t u : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u)
      (hst : 1 ≤ s*t) (hg : g = ⟨2,1,2,0,-2,0⟩ ∨ g = ⟨3,1,3,-1,-1,-1⟩) :
      5.5525 ≤ (energy g) s t u := by
    let m := (rr g) - 2*s*(qr g) + s^2*(qq g)
    have h₁ : 1.4 ≤ Real.sqrt (qq g) := by
      rcases hg with rfl | rfl <;> apply le_of_sq_le_sq _ (Real.sqrt_nonneg _) <;> norm_num
    have h₂ : 1 ≤ Real.sqrt m := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      have h : 1 ≤ m := by rcases hg with rfl | rfl <;> dsimp [m] <;> nlinarith [sq_nonneg s]
      rw [Real.sq_sqrt (by linarith)]; linarith
    have h₃ : t ≤ Real.sqrt ((kk g)-2*t*(rk g)+2*s*t*(qk g)+t^2*m) := by
      have h : t^2 ≤ (kk g)-2*t*(rk g)+2*s*t*(qk g)+t^2*m := by
        rcases hg with rfl | rfl <;> dsimp [m] <;>
          nlinarith only [sq_nonneg (1-s*t),sq_nonneg (s*t),mul_nonneg hs (sq_nonneg t),ht]
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _); rwa [Real.sq_sqrt ((sq_nonneg t).trans h)]
    have ham : (3.2 : ℝ) ≤ 1.4*s+2*t := by
      apply le_of_sq_le_sq _ (by positivity); nlinarith only [sq_nonneg (1.4*s-2*t),hst]
    change _ ≤ (1+s)*Real.sqrt (qq g)+(1+t)*Real.sqrt m+(1+u)*Real.sqrt _
    nlinarith only [ham,mul_nonneg (show 0 ≤ 1+s by positivity) (sub_nonneg.mpr h₁),
      mul_nonneg (show 0 ≤ 1+t by positivity) (sub_nonneg.mpr h₂),
      mul_nonneg (show 0 ≤ 1+u by positivity) (sub_nonneg.mpr h₃),mul_nonneg hu ht]

  let point (v : Triple) : Point :=
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![(v.1 : ℝ),(v.2.1 : ℝ),(v.2.2 : ℝ)]

  have cube_label {p : Point} (hp : p ∈ cube) : ∃ i, p = (point (vertices i)) := by
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hp
    cases h₀ : c 0 <;> cases h₁ : c 1 <;> cases h₂ : c 2
    case' false.false.false => refine ⟨0,?_⟩
    case' false.false.true => refine ⟨1,?_⟩
    case' false.true.false => refine ⟨2,?_⟩
    case' false.true.true => refine ⟨3,?_⟩
    case' true.false.false => refine ⟨4,?_⟩
    case' true.false.true => refine ⟨5,?_⟩
    case' true.true.false => refine ⟨6,?_⟩
    case' true.true.true => refine ⟨7,?_⟩
    all_goals
      apply (WithLp.equiv 2 (Fin 3 → ℝ)).injective; funext j; fin_cases j <;>
        simp [corner,point,vertices,h₀,h₁,h₂]

  have dot_point (a b c d : Triple) :
      inner ℝ ((point a)-(point b)) ((point c)-(point d)) = ((dot (minus a b) (minus c d) : ℤ) : ℝ) := by
    rw [PiLp.inner_apply]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, RCLike.inner_apply']
    change ((a.1:ℝ)-b.1)*(c.1-d.1) + (((a.2.1:ℝ)-b.2.1)*(c.2.1-d.2.1) + ((a.2.2:ℝ)-b.2.2)*(c.2.2-d.2.2)) = _
    simp [dot, minus]; ring

  let castReal (g : Gram ℤ) : Gram ℝ := ⟨((qq (R := ℤ) g : ℤ) : ℝ),((rr (R := ℤ) g : ℤ) : ℝ),((kk (R := ℤ) g : ℤ) : ℝ),((qr (R := ℤ) g : ℤ) : ℝ),((qk (R := ℤ) g : ℤ) : ℝ),((rk (R := ℤ) g : ℤ) : ℝ)⟩

  have norm_point (a b : Triple) : ‖point a-point b‖^2 = ((dot (minus a b) (minus a b) : ℤ) : ℝ) :=
    (real_inner_self_eq_norm_sq _).symm.trans (dot_point a b a b)

  have gram_labels (l : Half) {a b c d : Fin 8} (ha : (ptA l) = (point (vertices a)))
      (hb : (ptB l) = (point (vertices b))) (hc : (ptC l) = (point (vertices c))) (hd : (ptD l) = (point (vertices d))) :
      (gram l) = (castReal (gramOf a b c d)) := by
    simp only [gram, ha,hb,hc,hd, norm_point, dot_point]; rfl

  have det_cast (g : Gram ℤ) : (det (castReal g)) = ((det (R := ℤ) g : ℤ) : ℝ) := by
    simp [castReal,det,qq,rr,kk,qr,qk,rk]

  let value (p : Plane) (x : Point) : ℝ :=
    p.1.1*x 0 + p.1.2.1*x 1 + p.1.2.2*x 2 + p.2

  have valueVertex (p : Plane) (i : Fin 8) : (value p) (point (vertices i)) = (atVertex p) i := by
    simp [value,point,atVertex,dot]

  have valueTip (p : Plane) (l : Half) : (value p) (tip l) = (value p) (ptD l) +
      (extS l)*(extT l)*(extU l)*((value p) (ptB l)-(value p) (ptA l)) + (extT l)*(extU l)*((value p) (ptB l)-(value p) (ptC l)) +
      (extU l)*((value p) (ptD l)-(value p) (ptC l)) := by
    simp only [tip,secondBend,firstBend,value,extend_apply]; ring

  have distinct4 {a b c d : Point} (h : ({a,b,c,d} : Finset Point).card = 4) :
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    simp only [Finset.card_insert_eq_ite, Finset.card_singleton, Finset.mem_insert,
      Finset.mem_singleton] at h
    clear * - h
    grind

  have labels_disjoint (l r : Half) (cover : (corners l) ∪ (corners r) = cube) :
      (∃ a b c d : Fin 8, ptA l = point (vertices a) ∧ ptB l = point (vertices b) ∧
        ptC l = point (vertices c) ∧ ptD l = point (vertices d) ∧
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧ Disjoint (corners l) (corners r) := by
    have hl : (corners l).card ≤ 4 := Finset.card_le_four
    have hr : (corners r).card ≤ 4 := Finset.card_le_four
    have count := Finset.card_union_add_card_inter (corners l) (corners r)
    rw [cover,cube_card] at count
    refine ⟨?_, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))⟩
    have left_mem {x} (hx : x ∈ (corners l)) : x ∈ cube := cover ▸ Finset.mem_union_left _ hx
    obtain ⟨a,ha⟩ := cube_label (left_mem (show (ptA l) ∈ (corners l) by simp [corners]))
    obtain ⟨b,hb⟩ := cube_label (left_mem (show (ptB l) ∈ (corners l) by simp [corners]))
    obtain ⟨c,hc⟩ := cube_label (left_mem (show (ptC l) ∈ (corners l) by simp [corners]))
    obtain ⟨d,hd⟩ := cube_label (left_mem (show (ptD l) ∈ (corners l) by simp [corners]))
    obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := distinct4 (a:=(ptA l)) (b:=(ptB l)) (c:=(ptC l)) (d:=(ptD l))
      (show (corners l).card=4 by omega)
    rw [ha,hb] at hab; rw [ha,hc] at hac; rw [ha,hd] at had
    rw [hb,hc] at hbc; rw [hb,hd] at hbd; rw [hc,hd] at hcd
    exact ⟨a,b,c,d,ha,hb,hc,hd,fun h => hab (h ▸ rfl),fun h => hac (h ▸ rfl),
      fun h => had (h ▸ rfl),fun h => hbc (h ▸ rfl),fun h => hbd (h ▸ rfl),fun h => hcd (h ▸ rfl)⟩

  /- For a flat quadruple the other four corners lie on the zero plane of an integer affine
  functional. Its value at the common bend fixes the product of the extension parameters, or
  forces it above one. The estimate is uniform over all orders of the flat quadruple. -/
  have classify_half (l r : Half) (cover : (corners l) ∪ (corners r) = cube)
      (fl : (forward l)) (joined : (tip l) = (tip r)) :
      (det (gram l)) = 1 ∨ (det (gram l)) = 4 ∨ 5.5525 ≤ (energy (gram l)) (extS l) (extT l) (extU l) := by
    obtain ⟨⟨a,b,c,d,ha,hb,hc,hd,hab,hac,had,hbc,hbd,hcd⟩,disjoint⟩ := labels_disjoint l r cover
    have right_mem {x} (hx : x ∈ (corners r)) : x ∈ cube := cover ▸ Finset.mem_union_right _ hx
    have hg := gram_labels l ha hb hc hd
    rcases planar_table a b c d hab hac had hbc hbd hcd with one | four | ⟨p,_,other,pat⟩
    · left; rw [hg,det_cast,one]; norm_num
    · right; left; rw [hg,det_cast,four]; norm_num
    right; right
    have zero {x} (hx : x ∈ (corners r)) : (value p) x = 0 := by
      obtain ⟨i,hi⟩ := cube_label (right_mem hx)
      have notleft := Finset.disjoint_right.mp disjoint hx
      dsimp only [corners] at notleft; rw [ha,hb,hc,hd,hi] at notleft
      have neq : i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d := by
        refine ⟨?_,?_,?_,?_⟩ <;> rintro rfl <;> apply notleft <;> simp
      rw [hi,(valueVertex p),other i neq.1 neq.2.1 neq.2.2.1 neq.2.2.2,Int.cast_zero]
    have joinedValue := congrArg (value p) joined
    rw [(valueTip p),(valueTip p)] at joinedValue
    simp only [zero (show (ptA r) ∈ (corners r) by simp [corners]),
      zero (show (ptB r) ∈ (corners r) by simp [corners]), zero (show (ptC r) ∈ (corners r) by simp [corners]),
      zero (show (ptD r) ∈ (corners r) by simp [corners]), sub_self, mul_zero, add_zero,
      ha,hb,hc,hd,(valueVertex p)] at joinedValue
    obtain ⟨hs,ht,hu⟩ := fl
    rcases pat with ⟨ha',hb',hc',hd'⟩ | ⟨ha',hb',hc',hd'⟩ | ⟨ha',hb',hc',hd',g⟩ | ⟨ha',hb',hc',hd',g⟩
    · norm_num [ha',hb',hc',hd'] at joinedValue
    · norm_num [ha',hb',hc',hd'] at joinedValue
      nlinarith only [joinedValue, mul_nonneg (mul_nonneg hs ht) hu, mul_nonneg ht hu, hu]
    · norm_num [ha',hb',hc',hd'] at joinedValue
      apply short_side hs ht hu (by linarith) (by rcases g with g | g <;> rw [hg,g] <;> norm_num [castReal,qq,rr,kk,qr,qk,rk])
    · norm_num [ha',hb',hc',hd'] at joinedValue
      have hst : 1 ≤ (extS l)*(extT l) := by
        by_contra! h
        nlinarith only [joinedValue, mul_nonneg (sub_nonneg.mpr h.le) hu]
      apply long_side hs ht hu hst (by rcases g with g | g <;> rw [hg,g] <;> norm_num [castReal,qq,rr,kk,qr,qk,rk])

  let parity (i : Fin 8) : Bool :=
    ((vertices i).1 + (vertices i).2.1 + (vertices i).2.2) % 2 == 1

  /- Two minus the Hamming distance from the fixed cube vertex, extended affinely. -/
  let tetraPlane (a : Fin 8) : Plane :=
    let v := vertices a
    ⟨⟨2*v.1-1,2*v.2.1-1,2*v.2.2-1⟩,2-v.1-v.2.1-v.2.2⟩

  let regularGram (R : Type) [Ring R] : Gram R := ⟨2,2,2,-1,0,-1⟩

  have tetra_table : ∀ a b c d : Fin 8, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (det (gramOf a b c d)) = 4 → gramOf a b c d = regularGram ℤ ∧
      (atVertex (tetraPlane a)) a = 2 ∧ (atVertex (tetraPlane a)) b = 0 ∧
      (atVertex (tetraPlane a)) c = 0 ∧ (atVertex (tetraPlane a)) d = 0 ∧
      ∀ i : Fin 8, i ≠ a → i ≠ b → i ≠ c → i ≠ d → parity i ≠ parity a := by decide

  have same_parity_tetra : ∀ a b c d : Fin 8,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      parity b = parity a → parity c = parity a → parity d = parity a → (det (gramOf a b c d)) = 4 := by
    decide

  have tetra_score : ∀ a i : Fin 8, parity i ≠ parity a →
      (atVertex (tetraPlane a)) i = (if i = 7-a then -1 else 1) := by decide

  have regular_side (l r : Half) (cover : corners l ∪ corners r = cube)
      (fl : (forward l)) (fr : (forward r)) (joined : (tip l) = (tip r)) (reg : (det (gram l)) = 4) :
      (gram l) = regularGram ℝ ∧ (det (gram r)) = 4 ∧
      (1/2 ≤ (extS l)*(extT l)*(extU l) ∨ (extS r)*(extT r)*(extU r)+(extT r)*(extU r) = (extS l)*(extT l)*(extU l)+1/2) := by
    obtain ⟨⟨a,b,c,d,la,lb,lc,ld,ab,ac,ad,bc,bd,cd⟩,disjoint⟩ := labels_disjoint l r cover
    obtain ⟨⟨e,f,g,h₀,ra,rb,rc,rd,ef,eg,eh,fg,fh,gh⟩,_⟩ := labels_disjoint r l (by rwa [Finset.union_comm])
    have hl := gram_labels l la lb lc ld
    have hr := gram_labels r ra rb rc rd
    rw [hl,det_cast] at reg
    obtain ⟨hg,ha,hb,hc,hd,out⟩ := tetra_table _ _ _ _ ab ac ad bc bd cd (by exact_mod_cast reg)
    have parityOpp {i : Fin 8} (hi : (point (vertices i)) ∈ (corners r)) : parity i ≠ parity a := by
      have hm := Finset.disjoint_right.mp disjoint hi
      dsimp only [corners] at hm; rw [la,lb,lc,ld] at hm
      apply out i <;> intro hj <;> rw [hj] at hm <;> apply hm <;> simp
    have oa := parityOpp (show (point (vertices e)) ∈ (corners r) by rw [← ra]; simp [corners])
    have ob := parityOpp (show (point (vertices f)) ∈ (corners r) by rw [← rb]; simp [corners])
    have oc := parityOpp (show (point (vertices g)) ∈ (corners r) by rw [← rc]; simp [corners])
    have od := parityOpp (show (point (vertices h₀)) ∈ (corners r) by rw [← rd]; simp [corners])
    have eqParity {i : Fin 8} (hi : parity i ≠ parity a) : parity i = parity e := by
      cases x : parity a <;> cases y : parity e <;> cases z : parity i <;> simp [x,y,z] at hi oa ⊢
    have detR := same_parity_tetra _ _ _ _ ef eg eh fg fh gh (eqParity ob) (eqParity oc) (eqParity od)
    refine ⟨by rw [hl,hg]; norm_num [regularGram,castReal,qq,rr,kk,qr,qk,rk], by rw [hr,det_cast,detR]; norm_num,?_⟩
    have h := congrArg (value (tetraPlane a)) joined
    rw [valueTip,valueTip,la,lb,lc,ld,ra,rb,rc,rd] at h
    simp only [valueVertex,ha,hb,hc,hd,tetra_score a _ oa,tetra_score a _ ob,
      tetra_score a _ oc,tetra_score a _ od] at h
    obtain ⟨ls,lt,lu⟩ := fl; obtain ⟨rs,rt,ru⟩ := fr
    have H := mul_nonneg (mul_nonneg ls lt) lu
    have H' := mul_nonneg (mul_nonneg rs rt) ru
    have V' := mul_nonneg rt ru
    have distinct := And.intro ef (And.intro eg (And.intro eh (And.intro fg (And.intro fh gh))))
    clear * - h H H' V' distinct ls lt lu rs rt ru
    split_ifs at h <;> push_cast at h <;> first | (exfalso; grind) | (left; linarith) | (right; linarith)

  have regular_base {s t u : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) :
      1.4*(3+s+t+u) ≤ (energy (regularGram ℝ)) s t u := by
    let m : ℝ := 2-2*s*(-1)+s^2*2
    have mge : 2 ≤ m := by dsimp [m]; nlinarith [sq_nonneg s]
    have nge : 2 ≤ 2-2*t*(-1)+2*s*t*0+t^2*m := by nlinarith only [ht, mul_nonneg (sq_nonneg t) (by linarith : 0 ≤ m)]
    have root {x : ℝ} (hx : 2 ≤ x) : 1.4 ≤ Real.sqrt x := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _); rw [Real.sq_sqrt (by linarith)]; linarith
    change _ ≤ (1+s)*Real.sqrt 2+(1+t)*Real.sqrt m+(1+u)*Real.sqrt (2-2*t*(-1)+2*s*t*0+t^2*m)
    nlinarith only [mul_nonneg (show 0 ≤ 1+s by positivity) (sub_nonneg.mpr (root (show (2:ℝ) ≤ 2 by rfl))),
      mul_nonneg (show 0 ≤ 1+t by positivity) (sub_nonneg.mpr (root mge)),
      mul_nonneg (show 0 ≤ 1+u by positivity) (sub_nonneg.mpr (root nge))]

  have regular_bound (l r : Half) (cover : (corners l) ∪ (corners r) = cube)
      (fl : (forward l)) (fr : (forward r)) (joined : (tip l) = (tip r)) (reg : (det (gram l)) = 4) :
      11.105 ≤ (energy (gram l)) (extS l) (extT l) (extU l) + (energy (gram r)) (extS r) (extT r) (extU r) := by
    obtain ⟨hg,regR,h⟩ := regular_side l r cover fl fr joined reg
    obtain ⟨hg',_,h'⟩ := regular_side r l (by rwa [Finset.union_comm]) fr fl joined.symm regR
    rw [hg,hg']
    obtain ⟨ls,lt,lu⟩ := fl; obtain ⟨rs,rt,ru⟩ := fr
    have sum : 2 ≤ (extS l)+(extT l)+(extU l)+((extS r)+(extT r)+(extU r)) := by
      rcases h with h | h
      · linarith [product_sum ls lt lu h]
      rcases h' with h' | h'
      · linarith [product_sum rs rt ru h']
      have bound : 2 ≤ ((extT l)+(extU l))+((extT r)+(extU r)) := by
        apply le_of_sq_le_sq _ (by positivity)
        nlinarith only [sq_nonneg ((extT l)-(extU l)),sq_nonneg ((extT r)-(extU r)),
          mul_nonneg (add_nonneg lt lu) (add_nonneg rt ru),h,h']
      linarith
    linarith [regular_base ls lt lu,regular_base rs rt ru]

  have normCost (p : Half) (fwd : forward p) :
      length p = (1+extS p)*‖ptB p-ptA p‖ + (1+extT p)*‖ptC p-ptB p-(extS p) • (ptB p-ptA p)‖ +
      (1+extU p)*‖ptD p-ptC p-(extT p) • (ptC p-ptB p-(extS p) • (ptB p-ptA p))‖ := by
    obtain ⟨hs,ht,hu⟩ := fwd
    have h₂ : ptC p - firstBend p = ptC p-ptB p-(extS p) • (ptB p-ptA p) := by dsimp only [firstBend]; rw [extend_vec]; abel
    have h₃ : ptD p - secondBend p = ptD p-ptC p-(extT p) • (ptC p-ptB p-(extS p) • (ptB p-ptA p)) := by
      dsimp only [secondBend]; rw [extend_vec,h₂]; abel
    change dist (ptA p) (extend (ptA p) (ptB p) (extS p)) + dist (firstBend p) (extend (firstBend p) (ptC p) (extT p)) +
      dist (secondBend p) (extend (secondBend p) (ptD p) (extU p)) = _
    rw [length_extend _ _ hs,length_extend _ _ ht,length_extend _ _ hu,h₂,h₃]

  have unit_bound (l r : Half) (cover : corners l ∪ corners r = cube) (fl : forward l) (fr : forward r)
      (joined : tip l = tip r) (unit : det (gram l) = 1) : 11.105 ≤ length l + length r := by
    have meet := (tipFormula l).symm.trans (joined.trans (tipFormula r))
    rw [normCost l fl, normCost r fr]
    by_cases hd : ∃ x ∈ corners l, ∃ y ∈ corners l, dist x y ^ 2 = 3
    · exact h₁ _ _ _ _ _ _ _ _ cover unit hd _ _ _ _ _ _ fl.1 fl.2.1 fl.2.2 fr.1 fr.2.1 fr.2.2 meet
    · exact h₂ _ _ _ _ _ _ _ _ cover unit hd _ _ _ _ _ _ fl.1 fl.2.1 fl.2.2 fr.1 fr.2.1 fr.2.2 meet
  change ∀ l r : Half, corners l ∪ corners r = cube → forward l → forward r → tip l = tip r → 11.105 ≤ length l + length r
  intro l r cover fl fr joined
  have rev : corners r ∪ corners l = cube := by rwa [Finset.union_comm]
  rcases classify_half l r cover fl joined with u | reg | half
  · exact unit_bound l r cover fl fr joined u
  · rw [lengthEqEnergy l fl,lengthEqEnergy r fr]; exact regular_bound l r cover fl fr joined reg
  rcases classify_half r l rev fr joined.symm with u | reg | half'
  · rw [add_comm]; exact unit_bound r l rev fr fl joined.symm u
  · rw [add_comm,lengthEqEnergy l fl,lengthEqEnergy r fr]; exact regular_bound r l rev fr fl joined.symm reg
  rw [lengthEqEnergy l fl,lengthEqEnergy r fr]; linarith


set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → Conjectures.CubePathPriorStatement.Claim := by
  let Point := EuclideanSpace ℝ (Fin 3)

  let corner (c : Fin 3 → Bool) : Point :=
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => if c j then 1 else 0)

  let cube : Finset Point := Finset.univ.image corner

  have cube_card : cube.card = 8 := by
    have inj : Function.Injective corner := by
      intro a b h
      have h' := congrArg (WithLp.equiv 2 (Fin 3 → ℝ)) h
      funext i
      have hi := congrFun h' i
      change (if a i then (1 : ℝ) else 0) = (if b i then 1 else 0) at hi
      cases ha : a i <;> cases hb : b i <;> simp [ha,hb] at hi ⊢
    dsimp only [cube]; rw [Finset.card_image_of_injective _ inj, Finset.card_univ]
    norm_num

  let hits (x y : Point) : Finset Point := cube.filter (· ∈ segment ℝ x y)

  have mem_hits {p x y : Point} : p ∈ hits x y ↔ p ∈ cube ∧ p ∈ segment ℝ x y :=
    Finset.mem_filter

  let extend (x y : Point) (s : ℝ) : Point := lineMap x y (1 + s)

  have extend_zero (x y : Point) : extend x y 0 = y := by simp [extend]

  /- Three links starting at `a` and passing successively through `b`, `c`, and `d`. -/
  let Half := Point × Point × Point × Point × ℝ × ℝ × ℝ
  let ptA (p : Half) := p.1
  let ptB (p : Half) := p.2.1
  let ptC (p : Half) := p.2.2.1
  let ptD (p : Half) := p.2.2.2.1
  let extS (p : Half) := p.2.2.2.2.1
  let extT (p : Half) := p.2.2.2.2.2.1
  let extU (p : Half) := p.2.2.2.2.2.2

  let firstBend (p : Half) := extend (ptA p) (ptB p) (extS p)
  let secondBend (p : Half) := extend (firstBend p) (ptC p) (extT p)
  let tip (p : Half) := extend (secondBend p) (ptD p) (extU p)
  let length (p : Half) :=
    dist (ptA p) (firstBend p) + dist (firstBend p) (secondBend p) + dist (secondBend p) (tip p)

  let forward (p : Half) : Prop := 0 ≤ (extS p) ∧ 0 ≤ (extT p) ∧ 0 ≤ (extU p)
  let corners (p : Half) : Finset Point := {(ptA p), (ptB p), (ptC p), (ptD p)}

  have split_last {F T : Finset Point} {n : ℕ} (total : (F ∪ T).card = n+1)
      (front : F.card ≤ n) (last : T.card ≤ 2) :
      (F.card = n ∧ ∃ d, T \ F = {d}) ∨
      (F.card + 1 = n ∧ ∃ c d, c ≠ d ∧ T \ F = {c,d}) := by
    have hs := Finset.card_sdiff_add_card T F
    rw [Finset.union_comm T F] at hs
    have hb := (Finset.card_le_card (Finset.sdiff_subset : T \ F ⊆ T)).trans last
    by_cases he : F.card = n
    · exact Or.inl ⟨he, Finset.card_eq_one.mp (by omega)⟩
    · exact Or.inr ⟨by omega, Finset.card_eq_two.mp (by omega)⟩

  have ray {a b y : Point} (hab : a ≠ b) (hb : Wbtw ℝ a b y) :
      ∃ s : ℝ, 0 ≤ s ∧ extend a b s = y := by
    obtain ⟨k,hk,he⟩ := hb.right_mem_image_Ici_of_left_ne hab
    exact ⟨k-1, sub_nonneg.mpr hk, by simpa [extend] using he⟩

  have ordered {x y a b : Point} (ha : a ∈ segment ℝ x y) (hb : b ∈ segment ℝ x y) :
      Wbtw ℝ a b y ∨ Wbtw ℝ b a y := by
    obtain ⟨m,hm,rfl⟩ := mem_segment_iff_wbtw.mp ha
    obtain ⟨n,hn,rfl⟩ := mem_segment_iff_wbtw.mp hb
    rcases le_total m n with h | h
    · exact Or.inl (by simpa using (Wbtw.of_le_of_le h hn.2).map (lineMap x y))
    · exact Or.inr (by simpa using (Wbtw.of_le_of_le h hm.2).map (lineMap x y))

  have ordered_pair {S : Finset Point} {x y : Point} (hc : S.card = 2)
      (hh : ∀ z ∈ S, z ∈ segment ℝ x y) :
      ∃ a b, S = {a,b} ∧ a ≠ b ∧ a ∈ segment ℝ x y ∧ Wbtw ℝ a b y := by
    obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hc
    have ha := hh a (by simp)
    have hb := hh b (by simp)
    rcases ordered ha hb with h | h
    · exact ⟨a,b,rfl,hab,ha,h⟩
    · exact ⟨b,a,Finset.pair_comm _ _,hab.symm,hb,h⟩

  have caps : (∀ x y : Point, (hits x y).card ≤ 2) ∧ (∀ x y z : Point, (hits x y ∪ hits y z).card ≤ 3) ∧
      (∀ x y z o : Point, ((hits x y ∪ hits y z) ∪ hits z o).card ≤ 4) := cube_capacities
  obtain ⟨one_capacity,two_capacity,three_link_capacity⟩ := caps
  have from_one {x y a : Point} (ha : a ∈ segment ℝ x y) : dist a y ≤ dist x y := by
    linarith [dist_add_dist_of_mem_segment ha, dist_nonneg (x := x) (y := a)]

  have from_two {x y z a b : Point} (ha : a ∈ hits x y ∪ hits y z)
      (hb : b ∈ hits x y ∪ hits y z) :
      dist a b + min (dist a z) (dist b z) ≤ dist x y + dist y z := by
    have same {p q i j : Point} (hp : p ∈ segment ℝ i j) (hq : q ∈ segment ℝ i j) :
        dist p q + min (dist p z) (dist q z) ≤ dist i j + dist j z := by
      rcases ordered hp hq with h | h
      · have := dist_triangle q j z
        linarith [h.dist_add_dist, from_one hp, min_le_right (dist p z) (dist q z)]
      · rw [dist_comm p q]
        have := dist_triangle p j z
        linarith [h.dist_add_dist, from_one hq, min_le_left (dist p z) (dist q z)]
    have across {p q : Point} (hp : p ∈ hits x y) (hq : q ∈ hits y z) :
        dist p q + dist q z ≤ dist x y + dist y z := by
      linarith [dist_triangle p y q, from_one (mem_hits.mp hp).2,
        dist_add_dist_of_mem_segment (mem_hits.mp hq).2]
    rcases Finset.mem_union.mp ha with h | h <;> rcases Finset.mem_union.mp hb with k | k
    · exact same (mem_hits.mp h).2 (mem_hits.mp k).2
    · linarith [across h k, min_le_right (dist a z) (dist b z)]
    · rw [dist_comm a b]
      linarith [across k h, min_le_left (dist a z) (dist b z)]
    · have := same (mem_hits.mp h).2 (mem_hits.mp k).2
      rw [dist_self, add_zero] at this
      linarith [dist_nonneg (x := x) (y := y)]

  have union_new (S T : Finset Point) : S ∪ T = S ∪ (T \ S) :=
    Finset.union_sdiff_self_eq_union.symm

  have two_links {x y z : Point} (total : (hits x y ∪ hits y z).card = 3) :
      ∃ a b c : Point, ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ hits x y ∪ hits y z = {a,b,c} ∧
        extend (extend a b s) c t = z ∧
        dist a (extend a b s) + dist (extend a b s) z ≤ dist x y + dist y z := by
    rcases split_last (n := 2) total (one_capacity x y) (one_capacity y z) with
      ⟨hF,c,hc⟩ | ⟨hF,b₀,c₀,hbc,hpair⟩
    · have hc' := Finset.mem_sdiff.mp (show c ∈ hits y z \ hits x y by simp [hc])
      have hyc : y ≠ c := by
        rintro rfl
        exact hc'.2 (mem_hits.mpr ⟨(mem_hits.mp hc'.1).1, right_mem_segment ..⟩)
      obtain ⟨a,b,hpair,hab,ha,hb⟩ := ordered_pair hF (fun _ h => (mem_hits.mp h).2)
      obtain ⟨s,hs,hes⟩ := ray hab hb
      obtain ⟨t,ht,het⟩ := ray hyc (mem_segment_iff_wbtw.mp (mem_hits.mp hc'.1).2)
      refine ⟨a,b,c,s,t,hs,ht,?_,by rwa [hes],?_⟩
      · rw [union_new, hc, hpair]; ext p; simp
      · rw [hes]; linarith [from_one ha]
    · obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (show (hits x y).card = 1 by omega)
      have hA : a ∈ segment ℝ x y := (mem_hits.mp (show a ∈ hits x y by simp [ha])).2
      have hcard : (hits y z \ hits x y).card = 2 := by simp [hpair,hbc]
      obtain ⟨b,c,hs,hne,hb,hc⟩ := ordered_pair hcard
        (fun _ h => (mem_hits.mp (Finset.mem_sdiff.mp h).1).2)
      obtain ⟨t,ht,het⟩ := ray hne hc
      refine ⟨a,b,c,0,t,le_rfl,ht,?_,by simpa [extend_zero] using het,?_⟩
      · rw [union_new, hs, ha]; ext p; simp [or_left_comm]
      · simp only [extend_zero]
        linarith [dist_triangle a y b, from_one hA, dist_add_dist_of_mem_segment hb]

  have three_links {x y z o : Point}
      (total : ((hits x y ∪ hits y z) ∪ hits z o).card = 4) :
      ∃ p : Half, (hits x y ∪ hits y z) ∪ hits z o = (corners p) ∧ (forward p) ∧ (tip p) = o ∧
        (length p) ≤ dist x y + dist y z + dist z o := by
    rcases split_last (n := 3) total (two_capacity x y z) (one_capacity z o) with
      ⟨hF,d,hd⟩ | ⟨hF,c₀,d₀,hcd,hpair⟩
    · have hd' := Finset.mem_sdiff.mp (show d ∈ hits z o \ (hits x y ∪ hits y z) by simp [hd])
      have hzd : z ≠ d := by
        rintro rfl
        exact hd'.2 (Finset.mem_union_right _ (mem_hits.mpr ⟨(mem_hits.mp hd'.1).1, right_mem_segment ..⟩))
      obtain ⟨a,b,c,s,t,hs,ht,hcorn,he,hlen⟩ := two_links hF
      obtain ⟨u,hu,heu⟩ := ray hzd (mem_segment_iff_wbtw.mp (mem_hits.mp hd'.1).2)
      refine ⟨⟨a,b,c,d,s,t,u⟩,?_,⟨hs,ht,hu⟩,?_,?_⟩
      · change _ = {a,b,c,d}; rw [union_new, hd, hcorn]; ext p; simp
      · change extend (extend (extend a b s) c t) d u = o; rwa [he]
      · change dist a (extend a b s) + dist (extend a b s) (extend (extend a b s) c t) +
          dist (extend (extend a b s) c t) (extend (extend (extend a b s) c t) d u) ≤ _
        rw [he, heu]
        linarith only [hlen]
    · obtain ⟨a₀,b₀,_,hab⟩ := Finset.card_eq_two.mp (show (hits x y ∪ hits y z).card = 2 by omega)
      have orderedFront : ∃ a b, hits x y ∪ hits y z = {a,b} ∧
          dist a b + dist b z ≤ dist x y + dist y z := by
        have bound := from_two (show a₀ ∈ hits x y ∪ hits y z by simp [hab])
          (show b₀ ∈ hits x y ∪ hits y z by simp [hab])
        rcases le_total (dist b₀ z) (dist a₀ z) with h | h
        · exact ⟨a₀,b₀,hab,by simpa [min_eq_right h] using bound⟩
        · exact ⟨b₀,a₀,hab.trans (Finset.pair_comm _ _),by rwa [min_eq_left h, dist_comm a₀ b₀] at bound⟩
      obtain ⟨a,b,hfront,hlen⟩ := orderedFront
      have hcard : (hits z o \ (hits x y ∪ hits y z)).card = 2 := by simp [hpair,hcd]
      obtain ⟨c,d,hnew,hne,hc,hd⟩ := ordered_pair hcard
        (fun _ h => (mem_hits.mp (Finset.mem_sdiff.mp h).1).2)
      obtain ⟨u,hu,heu⟩ := ray hne hd
      refine ⟨⟨a,b,c,d,0,0,u⟩,?_,⟨le_rfl,le_rfl,hu⟩,?_,?_⟩
      · change _ = {a,b,c,d}; rw [union_new, hnew, hfront]; ext p; simp [or_left_comm]
      · simpa [tip, secondBend, firstBend, ptA, ptB, ptC, ptD, extS, extT, extU, extend_zero] using heu
      · simp only [length, tip, secondBend, firstBend, ptA, ptB, ptC, ptD, extS, extT, extU, extend_zero, heu]
        linarith only [hlen, dist_triangle b z c, dist_add_dist_of_mem_segment hc]

  intro h₁ h₂ v covered
  let L := (hits (v 0) (v 1) ∪ hits (v 1) (v 2)) ∪ hits (v 2) (v 3)
  let R := (hits (v 6) (v 5) ∪ hits (v 5) (v 4)) ∪ hits (v 4) (v 3)
  have full : L ∪ R = cube := by
    ext p
    constructor
    · clear * - L R mem_hits; simp only [L,R,Finset.mem_union,mem_hits]; tauto
    · intro hp
      obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨i,hi⟩ := covered c
      change corner c ∈ segment ℝ (v i.castSucc) (v i.succ) at hi
      simp only [L,R,Finset.mem_union,mem_hits]
      have hc : corner c ∈ cube := Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩
      fin_cases i
      all_goals first
        | exact Or.inl (Or.inl (Or.inl ⟨hc,hi⟩))
        | exact Or.inl (Or.inl (Or.inr ⟨hc,hi⟩))
        | exact Or.inl (Or.inr ⟨hc,hi⟩)
        | exact Or.inr (Or.inr ⟨hc,by rwa [segment_symm]⟩)
        | exact Or.inr (Or.inl (Or.inr ⟨hc,by rwa [segment_symm]⟩))
        | exact Or.inr (Or.inl (Or.inl ⟨hc,by rwa [segment_symm]⟩))
  have hL : L.card ≤ 4 := three_link_capacity _ _ _ _
  have hR : R.card ≤ 4 := three_link_capacity _ _ _ _
  have count := Finset.card_union_le L R
  rw [full, cube_card] at count
  obtain ⟨l,hcl,hl,hel,hll⟩ := three_links (show L.card = 4 by omega)
  obtain ⟨r,hcr,hr,her,hlr⟩ := three_links (show R.card = 4 by omega)
  have bound := normalized_bound h₁ h₂ l r (by change corners l ∪ corners r = cube; rwa [← hcl, ← hcr]) hl hr (hel.trans her.symm)
  change (11.105 : ℝ) ≤ length l + length r at bound
  simp only [Fin.sum_univ_succ, Fin.castSucc_zero, Fin.succ_zero_eq_one]
  change (11.105 : ℝ) ≤ dist (v 1) (v 0) + (dist (v 2) (v 1) + (dist (v 3) (v 2) +
    (dist (v 4) (v 3) + (dist (v 5) (v 4) + (dist (v 6) (v 5) + 0)))))
  rw [dist_comm (v 1) (v 0), dist_comm (v 2) (v 1), dist_comm (v 3) (v 2)]
  linarith only [bound, hll, hlr]


end Conjectures.CubePathPrior

namespace Conjectures.CubePath

/-- The only unimodular pair whose optimum approaches 11.105 to three decimals. -/
def tight : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨1,0,-1⟩,⟨0,1,0⟩,⟨1,0,0⟩⟩,
  ⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨0,-1,0⟩⟩,⟨0,⟨-1,0,2⟩⟩⟩⟩

lemma sqrt_shift (a d c : ℝ) (hd : 0≤ d) (hc : 0≤ c) :
    Real.sqrt (a^2+c) ≤ Real.sqrt ((a-d)^2+c)+d := by
  let W := Real.sqrt ((a-d)^2+c)
  have hw : W^2=(a-d)^2+c := Real.sq_sqrt (by positivity)
  have hW : 0≤ W := Real.sqrt_nonneg _
  have hle : a-d≤ W := (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) hW).1 (by rw [sq_abs,hw]; linarith))
  change _≤ W+d
  apply (Real.sqrt_le_left (by linarith)).2
  nlinarith [mul_nonneg hd (sub_nonneg.mpr hle)]

lemma tight_bounds {s t u S T U : ℝ} (k : Small s t u) (K : Small S T U)
    (ht : t≤1/2) (hu : u≤1/2) (X : S*T*U=u) (Y : T*U=1-t*u) (Z : U=2*u-s*t*u) :
    (threshold:ℝ) ≤ halfCost tight.left s t u+halfCost tight.right S T U := by
  have up : 0<u := lt_of_le_of_ne k.hu (by rintro rfl; simp_all)
  have htu : t*u≤1/4 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht) k.hu]
  let w := 1/(2*u)
  let v := (1-t*u)/(2*u)
  have hw : u*w=1/2 := by dsimp [w]; field_simp <;> ring
  have hv : 2*u*v=1-t*u := by dsimp [v]; field_simp
  have wp : 0≤ w := by dsimp [w]; positivity
  have vp : 0≤ v := by dsimp [v]; apply div_nonneg <;> linarith
  have wv : w-t/2=v := by dsimp [w,v]; field_simp <;> ring
  have hSv : S*v=1/2 := by
    apply (mul_left_cancel₀ (show 2*u≠0 by positivity))
    calc
      2*u*(S*v) = S*(2*u*v) := by ring
      _ = S*(T*U) := by rw [hv,Y]
      _ = 2*u*(1/2) := by linarith only [X]
  have leT : v≤ T := by
    apply le_of_mul_le_mul_left (a:=2*u) _ (by positivity)
    rw [hv,←Y]
    nlinarith only [mul_nonneg K.ht (show 0≤ s*t*u by exact mul_nonneg (mul_nonneg k.hs k.ht) k.hu),Z,
      congrArg (fun x => T*x) Z]
  let d := Real.sqrt (1/2+v^2)
  let D := Real.sqrt (1/2+w^2)
  let E := Real.sqrt (1+2*S^2)
  have dpos : 0≤ d := Real.sqrt_nonneg _
  have Dpos : 0≤ D := Real.sqrt_nonneg _
  have Epos : 0≤ E := Real.sqrt_nonneg _
  have dsq : d^2=1/2+v^2 := Real.sq_sqrt (by positivity)
  have Dsq : D^2=1/2+w^2 := Real.sq_sqrt (by positivity)
  have Esq : E^2=1+2*S^2 := Real.sq_sqrt (by positivity)
  have lip : D≤ d+t/2 := by
    have d0 := sqrt_shift w (t/2) (1/2) (by linarith [k.ht]) (by norm_num)
    rw [wv] at d0
    simpa [d,D,add_comm] using d0
  have tipLip : (1+2*u)*D ≤ (1+2*u)*d+t := by
    nlinarith only [mul_nonneg (show 0≤1+2*u by linarith [k.hu]) (sub_nonneg.mpr lip),
      mul_nonneg (sub_nonneg.mpr hu) k.ht]
  have rounded : (1+w)*Real.sqrt (1+2*u^2)=(1+2*u)*D := by
    have DW : D=w*Real.sqrt (1+2*u^2) := by
      apply (sq_eq_sq₀ Dpos (mul_nonneg wp (Real.sqrt_nonneg _))).mp
      rw [Dsq,mul_pow,Real.sq_sqrt (by positivity)]
      have := congrArg (fun x : ℝ => x^2) hw
      nlinarith only [this]
    rw [DW]
    linear_combination (-2*Real.sqrt (1+2*u^2))*hw
  have L1 : length3 tight.left axis=1 := by norm_num [tight,axis,length3,sqLength,linear]
  have L2 : 1≤ length3 tight.left ⟨s,1,0⟩ := by
    apply (sq_le_sq₀ (by norm_num) (length3_nonneg ..)).1
    rw [length3_sq]; simp [tight,sqLength,linear]; positivity
  have L3 : Real.sqrt 2≤ length3 tight.left ⟨s*t,t,1⟩+s*t := by
    have dr := sqrt_shift 1 (s*t) 1 (mul_nonneg k.hs k.ht) (by norm_num)
    norm_num only [one_pow,one_add_one_eq_two] at dr
    refine dr.trans (add_le_add_left ?_ _)
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (length3_nonneg ..)).1
    rw [Real.sq_sqrt (by positivity),length3_sq]
    simp [tight,sqLength,linear]
    nlinarith only [sq_nonneg t]
  have R1 : length3 tight.right axis=Real.sqrt 2 := by norm_num [tight,axis,length3,sqLength,linear]
  have R2 : length3 tight.right ⟨S,1,0⟩=E := by
    apply (sq_eq_sq₀ (length3_nonneg ..) Epos).mp
    rw [length3_sq,Esq]; simp [tight,sqLength,linear]; ring
  have R3 : d≤ length3 tight.right ⟨S*T,T,1⟩ := by
    apply (sq_le_sq₀ dpos (length3_nonneg ..)).1
    rw [dsq,length3_sq]; simp [tight,sqLength,linear]
    nlinarith only [sq_nonneg (S*T-1/2),pow_le_pow_left₀ vp leT 2]
  have Rtip : 2*u*d≤ length3 tight.right (coords S T U)+u*(s*t) := by
    have c : 0≤ (1-t*u)^2+u^2 := by positivity
    have A : 2*u*d=Real.sqrt (u^2+((1-t*u)^2+u^2)) := by
      apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (by positivity),mul_pow,dsq,←hv]; ring
    rw [A]
    have B := sqrt_shift u (u*(s*t)) ((1-t*u)^2+u^2)
      (mul_nonneg k.hu (mul_nonneg k.hs k.ht)) c
    refine B.trans (add_le_add_left ?_ _)
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (length3_nonneg ..)).1
    rw [Real.sq_sqrt (by positivity),length3_sq]
    simp only [tight,coords,sqLength,linear]
    rw [X,Y,Z]
    norm_num; nlinarith
  rw [norm_tip _ _ _ _ K.hu] at Rtip
  have cancel : (1+2*u)*s*t≤ s := by
    have h : (1+2*u)*t≤1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) k.ht]
    nlinarith only [mul_nonneg k.hs (sub_nonneg.mpr h)]
  have m₁ := Conjectures.CubePathPrior.rectangle_min k.hu wp hw
  have m₂ := Conjectures.CubePathPrior.rectangle_min K.hs vp hSv
  rw [rounded] at m₁
  change 5.5525≤1+(1+S)*Real.sqrt 2+(1+v)*E at m₂
  unfold halfCost
  rw [L1,R1,R2]
  norm_num [threshold]
  nlinarith only [m₁,m₂,cancel,tipLip,R3,Rtip,
    mul_nonneg (show 0≤1+t by linarith [k.ht]) (sub_nonneg.mpr L2),
    mul_nonneg (show 0≤1+u by linarith [k.hu]) (sub_nonneg.mpr L3),
    mul_nonneg (sub_nonneg.mpr leT) Epos]

lemma tight_region (b : Box) (hU : b.z.hi≤1/2) (hT : b.y.hi≤ b.z.lo/2) : GoodBox tight b := by
  intro s t u S T U k K box eq
  have X := congrArg Triple.x eq
  have Y := congrArg Triple.y eq
  have Z := congrArg Triple.z eq
  simp [tight,imageR,affine,linear,coords,Triple.map] at X Y Z
  have X' : S*T*U=u := by linarith
  have Y' : T*U=1-t*u := by linarith
  have Z' : U=2*u-s*t*u := by linarith
  have up : 0<u := by
    apply lt_of_le_of_ne k.hu
    rintro rfl
    have U0 : U=0 := by simpa using Z'
    rw [U0] at Y'
    norm_num at Y'
  have a : t*u≤ (b.y.hi:ℝ) := box.2.1.2
  have b₁ : (b.z.lo:ℝ)≤ u := box.2.2.1
  have b₂ : u≤ (b.z.hi:ℝ) := box.2.2.2
  have A : (b.y.hi:ℝ)≤ (b.z.lo:ℝ)/2 := by exact_mod_cast hT
  have B : (b.z.hi:ℝ)≤1/2 := by
    have h := (Rat.cast_le (K:=ℝ)).mpr hU
    norm_num at h ⊢
    exact h
  have ht : t≤1/2 := by apply le_of_mul_le_mul_right (a:=u) _ up; linarith
  exact tight_bounds k K ht (b₂.trans B) X' Y' Z'
end Conjectures.CubePath

namespace Conjectures.CubePath
inductive Trace where
  | leaf
  | analytic
  | split (left right : Trace)
  deriving Inhabited

def inspect (c : Configuration) (i : Axis) (b : Box) : Trace → Bool
  | .leaf => succeeds c b
  | .analytic => decide (c=tight ∧ b.z.hi≤1/2 ∧ b.y.hi≤b.z.lo/2)
  | .split l r => inspect c i.next (splitBox b i).1 l && inspect c i.next (splitBox b i).2 r

lemma inspect_sound (c : Configuration) (tree : Trace) (i : Axis) (b : Box)
    (h : inspect c i b tree=true) : GoodBox c b := by
  induction tree generalizing i b with
  | leaf => exact succeeds_sound h
  | analytic =>
    obtain ⟨rfl,h₁,h₂⟩ : c=tight ∧ b.z.hi≤1/2 ∧ b.y.hi≤b.z.lo/2 := of_decide_eq_true h
    exact tight_region b h₁ h₂
  | split l r il ir =>
    have both : inspect c i.next (splitBox b i).1 l=true ∧ inspect c i.next (splitBox b i).2 r=true := by
      simpa only [inspect,Bool.and_eq_true] using h
    intro s t u S T U k K hb eq
    rcases subboxes hb i with l|r
    · exact il _ _ both.1 _ _ _ _ _ _ k K l eq
    · exact ir _ _ both.2 _ _ _ _ _ _ k K r eq

end Conjectures.CubePath

namespace Conjectures.CubePath

def chart000 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨0,1,1⟩,⟨-1,-1,0⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨0,1,0⟩⟩,⟨-2,⟨1,0,0⟩⟩⟩⟩
def chart001 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨0,0,-1⟩,⟨-1,-1,0⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨0,1,0⟩⟩,⟨0,⟨-1,-1,0⟩⟩⟩⟩
def chart002 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨-1,-1,0⟩,⟨0,1,1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨-1,-1,-1⟩⟩,⟨-2,⟨1,0,0⟩⟩⟩⟩
def chart003 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨-1,-1,0⟩,⟨0,0,-1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨-1,-1,-1⟩⟩,⟨0,⟨0,1,1⟩⟩⟩⟩
def chart004 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨0,0,-1⟩,⟨0,1,1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨-1,⟨1,0,-1⟩⟩,⟨0,⟨-1,-1,0⟩⟩⟩⟩
def chart005 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨0,1,1⟩,⟨0,0,-1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨-1,⟨1,0,-1⟩⟩,⟨0,⟨0,1,1⟩⟩⟩⟩
def chart006 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨0,1,1⟩,⟨1,0,0⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨1,⟨0,1,0⟩⟩,⟨-2,⟨1,0,0⟩⟩⟩⟩
def chart007 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨0,0,-1⟩,⟨1,0,0⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨1,⟨0,1,0⟩⟩,⟨0,⟨-1,-1,0⟩⟩⟩⟩
def chart008 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨-1,-1,0⟩,⟨1,0,0⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨2,⟨-1,0,1⟩⟩,⟨-2,⟨1,0,0⟩⟩⟩⟩
def chart009 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨-1,-1,0⟩,⟨1,0,0⟩,⟨0,0,-1⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨2,⟨-1,0,1⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart010 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨0,0,-1⟩,⟨1,0,0⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨0,⟨1,1,1⟩⟩,⟨0,⟨-1,-1,0⟩⟩⟩⟩
def chart011 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨0,1,1⟩,⟨1,0,0⟩,⟨0,0,-1⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨0,⟨1,1,1⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart012 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨1,0,0⟩,⟨0,1,1⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨1,⟨-1,-1,-1⟩⟩,⟨-2,⟨1,0,0⟩⟩⟩⟩
def chart013 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨1,0,0⟩,⟨0,0,-1⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨1,⟨-1,-1,-1⟩⟩,⟨0,⟨0,1,1⟩⟩⟩⟩
def chart014 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨1,0,0⟩,⟨-1,-1,0⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨2,⟨-1,0,1⟩⟩,⟨-2,⟨1,0,0⟩⟩⟩⟩
def chart015 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨1,0,0⟩,⟨-1,-1,0⟩,⟨0,0,-1⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨2,⟨-1,0,1⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart016 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨1,0,0⟩,⟨0,0,-1⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨0,⟨0,-1,0⟩⟩,⟨0,⟨0,1,1⟩⟩⟩⟩
def chart017 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,-1⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨0,⟨0,-1,0⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart018 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨0,0,-1⟩,⟨0,1,1⟩,⟨-1,-1,0⟩⟩,⟨⟨1,⟨-1,0,0⟩⟩,⟨-1,⟨1,0,-1⟩⟩,⟨0,⟨-1,-1,0⟩⟩⟩⟩
def chart019 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨0,1,1⟩,⟨0,0,-1⟩,⟨-1,-1,0⟩⟩,⟨⟨1,⟨-1,0,0⟩⟩,⟨-1,⟨1,0,-1⟩⟩,⟨0,⟨0,1,1⟩⟩⟩⟩
def chart020 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨0,1,1⟩,⟨-1,-1,0⟩,⟨0,0,-1⟩⟩,⟨⟨1,⟨-1,0,0⟩⟩,⟨0,⟨1,1,1⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart021 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨-1,-1,0⟩,⟨0,0,-1⟩,⟨0,1,1⟩⟩,⟨⟨1,⟨-1,0,0⟩⟩,⟨0,⟨0,-1,0⟩⟩,⟨0,⟨0,1,1⟩⟩⟩⟩
def chart022 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨-1,-1,0⟩,⟨0,1,1⟩,⟨0,0,-1⟩⟩,⟨⟨1,⟨-1,0,0⟩⟩,⟨0,⟨0,-1,0⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart023 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,1⟩,⟨-1,-1,0⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨0,1,0⟩⟩,⟨0,⟨1,1,2⟩⟩⟩⟩
def chart024 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨-1,-1,-1⟩,⟨-1,-1,0⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨0,1,0⟩⟩,⟨-2,⟨-1,-2,-2⟩⟩⟩⟩
def chart025 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,1⟩,⟨0,1,1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨-1,⟨-1,-2,-3⟩⟩,⟨0,⟨1,1,2⟩⟩⟩⟩
def chart026 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨-1,-1,-1⟩,⟨0,0,-1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨-1,⟨-1,-2,-3⟩⟩,⟨0,⟨0,1,1⟩⟩⟩⟩
def chart027 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨0,1,0⟩,⟨0,1,1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨1,1,1⟩⟩,⟨-2,⟨-1,-2,-2⟩⟩⟩⟩
def chart028 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨0,1,0⟩,⟨0,0,-1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨1,1,1⟩⟩,⟨0,⟨0,1,1⟩⟩⟩⟩
def chart029 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨1,1,1⟩,⟨1,0,0⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨1,⟨0,1,0⟩⟩,⟨0,⟨1,1,2⟩⟩⟩⟩
def chart030 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨1,0,-1⟩,⟨1,0,0⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨1,⟨0,1,0⟩⟩,⟨-2,⟨-1,-2,-2⟩⟩⟩⟩
def chart031 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨0,-1,0⟩,⟨1,0,0⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨0,⟨-1,-1,-1⟩⟩,⟨0,⟨1,1,2⟩⟩⟩⟩
def chart032 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨0,-1,0⟩,⟨1,0,0⟩,⟨0,0,-1⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨0,⟨-1,-1,-1⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart033 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨1,0,-1⟩,⟨1,0,0⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨2,⟨1,2,3⟩⟩,⟨-2,⟨-1,-2,-2⟩⟩⟩⟩
def chart034 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨1,1,1⟩,⟨1,0,0⟩,⟨0,0,-1⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨2,⟨1,2,3⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart035 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨1,1,1⟩,⟨0,1,1⟩,⟨-1,-1,0⟩⟩,⟨⟨1,⟨1,2,2⟩⟩,⟨-1,⟨-1,-2,-3⟩⟩,⟨0,⟨1,1,2⟩⟩⟩⟩
def chart036 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨1,0,-1⟩,⟨0,0,-1⟩,⟨-1,-1,0⟩⟩,⟨⟨1,⟨1,2,2⟩⟩,⟨-1,⟨-1,-2,-3⟩⟩,⟨0,⟨0,1,1⟩⟩⟩⟩
def chart037 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨0,-1,0⟩,⟨-1,-1,0⟩,⟨0,1,1⟩⟩,⟨⟨1,⟨1,2,2⟩⟩,⟨0,⟨-1,-1,-1⟩⟩,⟨0,⟨1,1,2⟩⟩⟩⟩
def chart038 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨0,-1,0⟩,⟨-1,-1,0⟩,⟨0,0,-1⟩⟩,⟨⟨1,⟨1,2,2⟩⟩,⟨0,⟨-1,-1,-1⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart039 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨1,0,-1⟩,⟨0,0,-1⟩,⟨0,1,1⟩⟩,⟨⟨1,⟨1,2,2⟩⟩,⟨0,⟨0,-1,0⟩⟩,⟨0,⟨0,1,1⟩⟩⟩⟩
def chart040 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨1,1,1⟩,⟨0,1,1⟩,⟨0,0,-1⟩⟩,⟨⟨1,⟨1,2,2⟩⟩,⟨0,⟨0,-1,0⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart041 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨0,1,0⟩,⟨0,1,1⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨-1,-1,-2⟩⟩,⟨1,⟨1,1,1⟩⟩,⟨-2,⟨-1,-2,-2⟩⟩⟩⟩
def chart042 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨0,1,0⟩,⟨0,0,-1⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨-1,-1,-2⟩⟩,⟨1,⟨1,1,1⟩⟩,⟨0,⟨0,1,1⟩⟩⟩⟩
def chart043 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨-1,-1,-1⟩,⟨-1,-1,0⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨-1,-1,-2⟩⟩,⟨2,⟨1,2,3⟩⟩,⟨-2,⟨-1,-2,-2⟩⟩⟩⟩
def chart044 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,1⟩,⟨-1,-1,0⟩,⟨0,0,-1⟩⟩,⟨⟨-1,⟨-1,-1,-2⟩⟩,⟨2,⟨1,2,3⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart045 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨-1,-1,-1⟩,⟨0,0,-1⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨-1,-1,-2⟩⟩,⟨0,⟨0,-1,0⟩⟩,⟨0,⟨0,1,1⟩⟩⟩⟩
def chart046 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,1⟩,⟨0,1,1⟩,⟨0,0,-1⟩⟩,⟨⟨-1,⟨-1,-1,-2⟩⟩,⟨0,⟨0,-1,0⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart047 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨-1,-1,0⟩,⟨-1,0,1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨-1,-1,-1⟩⟩,⟨0,⟨0,-1,1⟩⟩⟩⟩
def chart048 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨-1,-1,0⟩,⟨-1,-1,-1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨-1,-1,-1⟩⟩,⟨-2,⟨1,2,0⟩⟩⟩⟩
def chart049 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨0,1,1⟩,⟨-1,0,1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨-1,⟨1,2,-1⟩⟩,⟨0,⟨0,-1,1⟩⟩⟩⟩
def chart050 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨0,0,-1⟩,⟨-1,-1,-1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨-1,⟨1,2,-1⟩⟩,⟨0,⟨-1,-1,0⟩⟩⟩⟩
def chart051 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨0,1,1⟩,⟨0,1,0⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨0,-1,0⟩⟩,⟨-2,⟨1,2,0⟩⟩⟩⟩
def chart052 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨0,0,-1⟩,⟨0,1,0⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨0,-1,0⟩⟩,⟨0,⟨-1,-1,0⟩⟩⟩⟩
def chart053 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨1,0,0⟩,⟨1,1,1⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨1,⟨-1,-1,-1⟩⟩,⟨0,⟨0,-1,1⟩⟩⟩⟩
def chart054 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨1,0,0⟩,⟨1,0,-1⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨1,⟨-1,-1,-1⟩⟩,⟨-2,⟨1,2,0⟩⟩⟩⟩
def chart055 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨1,0,0⟩,⟨0,-1,0⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨0,⟨0,1,0⟩⟩,⟨0,⟨0,-1,1⟩⟩⟩⟩
def chart056 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨1,0,0⟩,⟨0,-1,0⟩,⟨0,0,-1⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨0,⟨0,1,0⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart057 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨1,0,0⟩,⟨1,0,-1⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨2,⟨-1,-2,1⟩⟩,⟨-2,⟨1,2,0⟩⟩⟩⟩
def chart058 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨1,0,0⟩,⟨1,1,1⟩,⟨0,0,-1⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨2,⟨-1,-2,1⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart059 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨0,1,1⟩,⟨1,1,1⟩,⟨-1,-1,0⟩⟩,⟨⟨1,⟨-1,-2,0⟩⟩,⟨-1,⟨1,2,-1⟩⟩,⟨0,⟨0,-1,1⟩⟩⟩⟩
def chart060 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨0,0,-1⟩,⟨1,0,-1⟩,⟨-1,-1,0⟩⟩,⟨⟨1,⟨-1,-2,0⟩⟩,⟨-1,⟨1,2,-1⟩⟩,⟨0,⟨-1,-1,0⟩⟩⟩⟩
def chart061 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨-1,-1,0⟩,⟨0,-1,0⟩,⟨0,1,1⟩⟩,⟨⟨1,⟨-1,-2,0⟩⟩,⟨0,⟨0,1,0⟩⟩,⟨0,⟨0,-1,1⟩⟩⟩⟩
def chart062 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨-1,-1,0⟩,⟨0,-1,0⟩,⟨0,0,-1⟩⟩,⟨⟨1,⟨-1,-2,0⟩⟩,⟨0,⟨0,1,0⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart063 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨0,0,-1⟩,⟨1,0,-1⟩,⟨0,1,1⟩⟩,⟨⟨1,⟨-1,-2,0⟩⟩,⟨0,⟨1,1,1⟩⟩,⟨0,⟨-1,-1,0⟩⟩⟩⟩
def chart064 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨0,1,1⟩,⟨0,1,0⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨0,1,-1⟩⟩,⟨1,⟨0,-1,0⟩⟩,⟨-2,⟨1,2,0⟩⟩⟩⟩
def chart065 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨0,0,-1⟩,⟨0,1,0⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨0,1,-1⟩⟩,⟨1,⟨0,-1,0⟩⟩,⟨0,⟨-1,-1,0⟩⟩⟩⟩
def chart066 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨-1,-1,0⟩,⟨-1,-1,-1⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨0,1,-1⟩⟩,⟨2,⟨-1,-2,1⟩⟩,⟨-2,⟨1,2,0⟩⟩⟩⟩
def chart067 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨-1,-1,0⟩,⟨-1,0,1⟩,⟨0,0,-1⟩⟩,⟨⟨-1,⟨0,1,-1⟩⟩,⟨2,⟨-1,-2,1⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart068 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨0,1,1⟩,⟨-1,0,1⟩,⟨0,0,-1⟩⟩,⟨⟨-1,⟨0,1,-1⟩⟩,⟨0,⟨1,1,1⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart069 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨-1,-1,-1⟩,⟨-1,0,1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨-1,⟨-1,0,-3⟩⟩,⟨0,⟨0,-1,1⟩⟩⟩⟩
def chart070 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,1⟩,⟨-1,-1,-1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨-1,⟨-1,0,-3⟩⟩,⟨0,⟨1,1,2⟩⟩⟩⟩
def chart071 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨0,1,0⟩,⟨-1,0,1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨1,1,1⟩⟩,⟨0,⟨0,-1,1⟩⟩⟩⟩
def chart072 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨0,1,0⟩,⟨-1,-1,-1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨1,1,1⟩⟩,⟨-2,⟨-1,0,-2⟩⟩⟩⟩
def chart073 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,1⟩,⟨0,1,0⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨0,-1,0⟩⟩,⟨0,⟨1,1,2⟩⟩⟩⟩
def chart074 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨-1,-1,-1⟩,⟨0,1,0⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨0,-1,0⟩⟩,⟨-2,⟨-1,0,-2⟩⟩⟩⟩
def chart075 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨1,0,-1⟩,⟨1,1,1⟩,⟨-1,-1,0⟩⟩,⟨⟨1,⟨1,0,2⟩⟩,⟨-1,⟨-1,0,-3⟩⟩,⟨0,⟨0,-1,1⟩⟩⟩⟩
def chart076 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨1,1,1⟩,⟨1,0,-1⟩,⟨-1,-1,0⟩⟩,⟨⟨1,⟨1,0,2⟩⟩,⟨-1,⟨-1,0,-3⟩⟩,⟨0,⟨1,1,2⟩⟩⟩⟩
def chart077 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,1,1⟩⟩,⟨⟨1,⟨1,0,2⟩⟩,⟨0,⟨0,1,0⟩⟩,⟨0,⟨0,-1,1⟩⟩⟩⟩
def chart078 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,0,-1⟩⟩,⟨⟨1,⟨1,0,2⟩⟩,⟨0,⟨0,1,0⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart079 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨0,-1,0⟩,⟨1,0,-1⟩,⟨0,1,1⟩⟩,⟨⟨1,⟨1,0,2⟩⟩,⟨0,⟨-1,-1,-1⟩⟩,⟨0,⟨1,1,2⟩⟩⟩⟩
def chart080 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨0,-1,0⟩,⟨1,1,1⟩,⟨0,0,-1⟩⟩,⟨⟨1,⟨1,0,2⟩⟩,⟨0,⟨-1,-1,-1⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart081 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨0,1,0⟩,⟨1,1,1⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨-1,-1,-2⟩⟩,⟨1,⟨1,1,1⟩⟩,⟨0,⟨0,-1,1⟩⟩⟩⟩
def chart082 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨0,1,0⟩,⟨1,0,-1⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨-1,-1,-2⟩⟩,⟨1,⟨1,1,1⟩⟩,⟨-2,⟨-1,0,-2⟩⟩⟩⟩
def chart083 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨-1,-1,-1⟩,⟨0,-1,0⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨-1,-1,-2⟩⟩,⟨0,⟨0,1,0⟩⟩,⟨0,⟨0,-1,1⟩⟩⟩⟩
def chart084 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,1⟩,⟨0,-1,0⟩,⟨0,0,-1⟩⟩,⟨⟨-1,⟨-1,-1,-2⟩⟩,⟨0,⟨0,1,0⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart085 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨-1,-1,-1⟩,⟨1,0,-1⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨-1,-1,-2⟩⟩,⟨2,⟨1,0,3⟩⟩,⟨-2,⟨-1,0,-2⟩⟩⟩⟩
def chart086 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,1⟩,⟨1,1,1⟩,⟨0,0,-1⟩⟩,⟨⟨-1,⟨-1,-1,-2⟩⟩,⟨2,⟨1,0,3⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart087 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨1,1,1⟩,⟨0,1,0⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨0,1,-1⟩⟩,⟨1,⟨0,-1,0⟩⟩,⟨0,⟨1,1,2⟩⟩⟩⟩
def chart088 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨1,0,-1⟩,⟨0,1,0⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨0,1,-1⟩⟩,⟨1,⟨0,-1,0⟩⟩,⟨-2,⟨-1,0,-2⟩⟩⟩⟩
def chart089 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨0,-1,0⟩,⟨-1,-1,-1⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨0,1,-1⟩⟩,⟨0,⟨-1,-1,-1⟩⟩,⟨0,⟨1,1,2⟩⟩⟩⟩
def chart090 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨0,-1,0⟩,⟨-1,0,1⟩,⟨0,0,-1⟩⟩,⟨⟨-1,⟨0,1,-1⟩⟩,⟨0,⟨-1,-1,-1⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart091 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨1,0,-1⟩,⟨-1,-1,-1⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨0,1,-1⟩⟩,⟨2,⟨1,0,3⟩⟩,⟨-2,⟨-1,0,-2⟩⟩⟩⟩
def chart092 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨1,1,1⟩,⟨-1,0,1⟩,⟨0,0,-1⟩⟩,⟨⟨-1,⟨0,1,-1⟩⟩,⟨2,⟨1,0,3⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart093 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨1,1,1⟩,⟨-1,-1,0⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨0,1,0⟩⟩,⟨-2,⟨1,-1,-2⟩⟩⟩⟩
def chart094 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨1,0,-1⟩,⟨-1,-1,0⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨0,1,0⟩⟩,⟨0,⟨-1,0,2⟩⟩⟩⟩
def chart095 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨0,-1,0⟩,⟨0,1,1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨-1,0,1⟩⟩,⟨-2,⟨1,-1,-2⟩⟩⟩⟩
def chart096 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨0,-1,0⟩,⟨0,0,-1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨-1,0,1⟩⟩,⟨0,⟨0,1,1⟩⟩⟩⟩
def chart097 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨1,0,-1⟩,⟨0,1,1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨-1,⟨1,-1,-3⟩⟩,⟨0,⟨-1,0,2⟩⟩⟩⟩
def chart098 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨1,1,1⟩,⟨0,0,-1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨-1,⟨1,-1,-3⟩⟩,⟨0,⟨0,1,1⟩⟩⟩⟩
def chart099 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,1⟩,⟨1,0,0⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨1,⟨0,1,0⟩⟩,⟨-2,⟨1,-1,-2⟩⟩⟩⟩
def chart100 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨-1,-1,-1⟩,⟨1,0,0⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨1,⟨0,1,0⟩⟩,⟨0,⟨-1,0,2⟩⟩⟩⟩
def chart101 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,1⟩,⟨1,0,0⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨2,⟨-1,1,3⟩⟩,⟨-2,⟨1,-1,-2⟩⟩⟩⟩
def chart102 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨-1,-1,-1⟩,⟨1,0,0⟩,⟨0,0,-1⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨2,⟨-1,1,3⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart103 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨0,1,0⟩,⟨1,0,0⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨0,⟨1,0,-1⟩⟩,⟨0,⟨-1,0,2⟩⟩⟩⟩
def chart104 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨0,1,0⟩,⟨1,0,0⟩,⟨0,0,-1⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨0,⟨1,0,-1⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart105 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨0,-1,0⟩,⟨0,1,1⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨1,0,-2⟩⟩,⟨1,⟨-1,0,1⟩⟩,⟨-2,⟨1,-1,-2⟩⟩⟩⟩
def chart106 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨1,1,1⟩,⟨-1,-1,0⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨1,0,-2⟩⟩,⟨2,⟨-1,1,3⟩⟩,⟨-2,⟨1,-1,-2⟩⟩⟩⟩
def chart107 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨1,0,-1⟩,⟨-1,-1,0⟩,⟨0,0,-1⟩⟩,⟨⟨-1,⟨1,0,-2⟩⟩,⟨2,⟨-1,1,3⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart108 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨1,0,-1⟩,⟨0,1,1⟩,⟨0,0,-1⟩⟩,⟨⟨-1,⟨1,0,-2⟩⟩,⟨0,⟨0,-1,0⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart109 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨-1,-1,-1⟩,⟨0,1,1⟩,⟨-1,-1,0⟩⟩,⟨⟨1,⟨-1,1,2⟩⟩,⟨-1,⟨1,-1,-3⟩⟩,⟨0,⟨-1,0,2⟩⟩⟩⟩
def chart110 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,1⟩,⟨0,0,-1⟩,⟨-1,-1,0⟩⟩,⟨⟨1,⟨-1,1,2⟩⟩,⟨-1,⟨1,-1,-3⟩⟩,⟨0,⟨0,1,1⟩⟩⟩⟩
def chart111 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨0,1,0⟩,⟨-1,-1,0⟩,⟨0,1,1⟩⟩,⟨⟨1,⟨-1,1,2⟩⟩,⟨0,⟨1,0,-1⟩⟩,⟨0,⟨-1,0,2⟩⟩⟩⟩
def chart112 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,1⟩,⟨0,0,-1⟩,⟨0,1,1⟩⟩,⟨⟨1,⟨-1,1,2⟩⟩,⟨0,⟨0,-1,0⟩⟩,⟨0,⟨0,1,1⟩⟩⟩⟩
def chart113 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨0,0,1⟩,⟨-1,-1,0⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨0,1,0⟩⟩,⟨0,⟨1,0,0⟩⟩⟩⟩
def chart114 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨0,-1,-1⟩,⟨-1,-1,0⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨0,1,0⟩⟩,⟨-2,⟨-1,-1,0⟩⟩⟩⟩
def chart115 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨0,0,1⟩,⟨0,1,1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨-1,⟨-1,-1,-1⟩⟩,⟨0,⟨1,0,0⟩⟩⟩⟩
def chart116 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨0,-1,-1⟩,⟨0,0,-1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨-1,⟨-1,-1,-1⟩⟩,⟨0,⟨0,1,1⟩⟩⟩⟩
def chart117 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨1,1,0⟩,⟨0,1,1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨1,0,-1⟩⟩,⟨-2,⟨-1,-1,0⟩⟩⟩⟩
def chart118 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨1,1,0⟩,⟨0,0,-1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨1,0,-1⟩⟩,⟨0,⟨0,1,1⟩⟩⟩⟩
def chart119 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨0,0,1⟩,⟨1,0,0⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨1,⟨0,1,0⟩⟩,⟨0,⟨1,0,0⟩⟩⟩⟩
def chart120 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨0,-1,-1⟩,⟨1,0,0⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨1,⟨0,1,0⟩⟩,⟨-2,⟨-1,-1,0⟩⟩⟩⟩
def chart121 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨0,-1,-1⟩,⟨1,0,0⟩,⟨0,0,-1⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨0,⟨-1,0,1⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart122 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨1,1,0⟩,⟨1,0,0⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨2,⟨1,1,1⟩⟩,⟨-2,⟨-1,-1,0⟩⟩⟩⟩
def chart123 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨1,1,0⟩,⟨1,0,0⟩,⟨0,0,-1⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨2,⟨1,1,1⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart124 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,0⟩,⟨0,1,1⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨1,⟨1,0,-1⟩⟩,⟨-2,⟨-1,-1,0⟩⟩⟩⟩
def chart125 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,0⟩,⟨0,0,-1⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨1,⟨1,0,-1⟩⟩,⟨0,⟨0,1,1⟩⟩⟩⟩
def chart126 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,0⟩,⟨-1,-1,0⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨2,⟨1,1,1⟩⟩,⟨-2,⟨-1,-1,0⟩⟩⟩⟩
def chart127 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,0⟩,⟨-1,-1,0⟩,⟨0,0,-1⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨2,⟨1,1,1⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart128 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,0⟩,⟨0,0,-1⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨0,⟨0,-1,0⟩⟩,⟨0,⟨0,1,1⟩⟩⟩⟩
def chart129 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,-1⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,0⟩,⟨0,1,1⟩,⟨0,0,-1⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨0,⟨0,-1,0⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart130 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨0,-1,0⟩,⟨-1,0,1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨-1,0,1⟩⟩,⟨0,⟨0,-1,1⟩⟩⟩⟩
def chart131 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨0,-1,0⟩,⟨-1,-1,-1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨-1,0,1⟩⟩,⟨-2,⟨1,1,-2⟩⟩⟩⟩
def chart132 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨1,1,1⟩,⟨-1,0,1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨-1,⟨1,1,-3⟩⟩,⟨0,⟨0,-1,1⟩⟩⟩⟩
def chart133 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨1,0,-1⟩,⟨-1,-1,-1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨-1,⟨1,1,-3⟩⟩,⟨0,⟨-1,0,2⟩⟩⟩⟩
def chart134 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨1,1,1⟩,⟨0,1,0⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨0,-1,0⟩⟩,⟨-2,⟨1,1,-2⟩⟩⟩⟩
def chart135 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨1,0,-1⟩,⟨0,1,0⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨0,-1,0⟩⟩,⟨0,⟨-1,0,2⟩⟩⟩⟩
def chart136 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨0,-1,0⟩,⟨1,1,1⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨1,0,-2⟩⟩,⟨1,⟨-1,0,1⟩⟩,⟨0,⟨0,-1,1⟩⟩⟩⟩
def chart137 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨0,-1,0⟩,⟨1,0,-1⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨1,0,-2⟩⟩,⟨1,⟨-1,0,1⟩⟩,⟨-2,⟨1,1,-2⟩⟩⟩⟩
def chart138 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨1,0,-2⟩⟩,⟨0,⟨0,1,0⟩⟩,⟨0,⟨0,-1,1⟩⟩⟩⟩
def chart139 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,0,-1⟩⟩,⟨⟨-1,⟨1,0,-2⟩⟩,⟨0,⟨0,1,0⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart140 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨1,1,1⟩,⟨1,0,-1⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨1,0,-2⟩⟩,⟨2,⟨-1,-1,3⟩⟩,⟨-2,⟨1,1,-2⟩⟩⟩⟩
def chart141 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨1,0,-1⟩,⟨1,1,1⟩,⟨0,0,-1⟩⟩,⟨⟨-1,⟨1,0,-2⟩⟩,⟨2,⟨-1,-1,3⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart142 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,1⟩,⟨1,1,1⟩,⟨-1,-1,0⟩⟩,⟨⟨1,⟨-1,-1,2⟩⟩,⟨-1,⟨1,1,-3⟩⟩,⟨0,⟨0,-1,1⟩⟩⟩⟩
def chart143 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨-1,-1,-1⟩,⟨1,0,-1⟩,⟨-1,-1,0⟩⟩,⟨⟨1,⟨-1,-1,2⟩⟩,⟨-1,⟨1,1,-3⟩⟩,⟨0,⟨-1,0,2⟩⟩⟩⟩
def chart144 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,1⟩,⟨0,-1,0⟩,⟨0,1,1⟩⟩,⟨⟨1,⟨-1,-1,2⟩⟩,⟨0,⟨0,1,0⟩⟩,⟨0,⟨0,-1,1⟩⟩⟩⟩
def chart145 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨0,1,0⟩,⟨1,0,-1⟩,⟨0,1,1⟩⟩,⟨⟨1,⟨-1,-1,2⟩⟩,⟨0,⟨1,0,-1⟩⟩,⟨0,⟨-1,0,2⟩⟩⟩⟩
def chart146 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,1⟩,⟨0,1,0⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨0,1,-1⟩⟩,⟨1,⟨0,-1,0⟩⟩,⟨-2,⟨1,1,-2⟩⟩⟩⟩
def chart147 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨-1,-1,-1⟩,⟨0,1,0⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨0,1,-1⟩⟩,⟨1,⟨0,-1,0⟩⟩,⟨0,⟨-1,0,2⟩⟩⟩⟩
def chart148 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,1⟩,⟨-1,-1,-1⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨0,1,-1⟩⟩,⟨2,⟨-1,-1,3⟩⟩,⟨-2,⟨1,1,-2⟩⟩⟩⟩
def chart149 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨-1,-1,-1⟩,⟨-1,0,1⟩,⟨0,0,-1⟩⟩,⟨⟨-1,⟨0,1,-1⟩⟩,⟨2,⟨-1,-1,3⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart150 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨0,1,0⟩,⟨-1,-1,-1⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨0,1,-1⟩⟩,⟨0,⟨1,0,-1⟩⟩,⟨0,⟨-1,0,2⟩⟩⟩⟩
def chart151 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨0,1,0⟩,⟨-1,0,1⟩,⟨0,0,-1⟩⟩,⟨⟨-1,⟨0,1,-1⟩⟩,⟨0,⟨1,0,-1⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart152 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨0,-1,-1⟩,⟨-1,0,1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨-1,⟨-1,1,-1⟩⟩,⟨0,⟨0,-1,1⟩⟩⟩⟩
def chart153 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨0,0,1⟩,⟨-1,-1,-1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨-1,⟨-1,1,-1⟩⟩,⟨0,⟨1,0,0⟩⟩⟩⟩
def chart154 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨1,1,0⟩,⟨-1,0,1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨1,0,-1⟩⟩,⟨0,⟨0,-1,1⟩⟩⟩⟩
def chart155 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨1,1,0⟩,⟨-1,-1,-1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨1,0,-1⟩⟩,⟨-2,⟨-1,1,0⟩⟩⟩⟩
def chart156 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨0,0,1⟩,⟨0,1,0⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨0,-1,0⟩⟩,⟨0,⟨1,0,0⟩⟩⟩⟩
def chart157 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨0,-1,-1⟩,⟨0,1,0⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨0,-1,0⟩⟩,⟨-2,⟨-1,1,0⟩⟩⟩⟩
def chart158 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨0,-1,-1⟩,⟨1,1,1⟩,⟨-1,-1,0⟩⟩,⟨⟨1,⟨1,-1,0⟩⟩,⟨-1,⟨-1,1,-1⟩⟩,⟨0,⟨0,-1,1⟩⟩⟩⟩
def chart159 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨0,0,1⟩,⟨1,0,-1⟩,⟨-1,-1,0⟩⟩,⟨⟨1,⟨1,-1,0⟩⟩,⟨-1,⟨-1,1,-1⟩⟩,⟨0,⟨1,0,0⟩⟩⟩⟩
def chart160 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨1,1,0⟩,⟨0,-1,0⟩,⟨0,1,1⟩⟩,⟨⟨1,⟨1,-1,0⟩⟩,⟨0,⟨0,1,0⟩⟩,⟨0,⟨0,-1,1⟩⟩⟩⟩
def chart161 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,0⟩,⟨1,1,1⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨1,⟨1,0,-1⟩⟩,⟨0,⟨0,-1,1⟩⟩⟩⟩
def chart162 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,0⟩,⟨1,0,-1⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨1,⟨1,0,-1⟩⟩,⟨-2,⟨-1,1,0⟩⟩⟩⟩
def chart163 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,0⟩,⟨0,-1,0⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨0,⟨0,1,0⟩⟩,⟨0,⟨0,-1,1⟩⟩⟩⟩
def chart164 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,0⟩,⟨0,-1,0⟩,⟨0,0,-1⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨0,⟨0,1,0⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart165 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,0⟩,⟨1,0,-1⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨2,⟨1,-1,1⟩⟩,⟨-2,⟨-1,1,0⟩⟩⟩⟩
def chart166 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,0⟩,⟨1,1,1⟩,⟨0,0,-1⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨2,⟨1,-1,1⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart167 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨0,-1,-1⟩,⟨0,1,0⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨0,1,-1⟩⟩,⟨1,⟨0,-1,0⟩⟩,⟨-2,⟨-1,1,0⟩⟩⟩⟩
def chart168 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨1,1,0⟩,⟨-1,-1,-1⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨0,1,-1⟩⟩,⟨2,⟨1,-1,1⟩⟩,⟨-2,⟨-1,1,0⟩⟩⟩⟩
def chart169 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,0⟩,⟨0,0,1⟩⟩,⟨⟨1,1,0⟩,⟨-1,0,1⟩,⟨0,0,-1⟩⟩,⟨⟨-1,⟨0,1,-1⟩⟩,⟨2,⟨1,-1,1⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart170 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨-1,-1,0⟩,⟨-1,0,1⟩,⟨1,0,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨2,⟨-1,0,1⟩⟩,⟨-1,⟨0,-2,-1⟩⟩⟩⟩
def chart171 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨-1,-1,0⟩,⟨-1,-1,-1⟩,⟨1,0,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨2,⟨-1,0,1⟩⟩,⟨-2,⟨1,2,0⟩⟩⟩⟩
def chart172 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨0,1,1⟩,⟨-1,0,1⟩,⟨1,0,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨0,⟨1,3,1⟩⟩,⟨-1,⟨0,-2,-1⟩⟩⟩⟩
def chart173 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨0,0,-1⟩,⟨-1,-1,-1⟩,⟨1,0,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨0,⟨1,3,1⟩⟩,⟨0,⟨-1,-1,0⟩⟩⟩⟩
def chart174 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨0,1,1⟩,⟨0,1,0⟩,⟨1,0,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨1,⟨0,-1,0⟩⟩,⟨-2,⟨1,2,0⟩⟩⟩⟩
def chart175 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨1,0,0⟩,⟨1,1,1⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨2,⟨-1,0,1⟩⟩,⟨-1,⟨0,-2,-1⟩⟩⟩⟩
def chart176 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨1,0,0⟩,⟨1,0,-1⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨2,⟨-1,0,1⟩⟩,⟨-2,⟨1,2,0⟩⟩⟩⟩
def chart177 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨1,0,0⟩,⟨0,-1,0⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨0,⟨0,1,0⟩⟩,⟨-1,⟨0,-2,-1⟩⟩⟩⟩
def chart178 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨1,0,0⟩,⟨1,0,-1⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨1,⟨-1,-3,-1⟩⟩,⟨-2,⟨1,2,0⟩⟩⟩⟩
def chart179 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨1,0,0⟩,⟨1,1,1⟩,⟨0,0,-1⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨1,⟨-1,-3,-1⟩⟩,⟨0,⟨0,1,1⟩⟩⟩⟩
def chart180 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨0,1,1⟩,⟨1,1,1⟩,⟨-1,-1,0⟩⟩,⟨⟨1,⟨-1,-2,0⟩⟩,⟨0,⟨1,3,1⟩⟩,⟨-1,⟨0,-2,-1⟩⟩⟩⟩
def chart181 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨0,0,-1⟩,⟨1,0,-1⟩,⟨-1,-1,0⟩⟩,⟨⟨1,⟨-1,-2,0⟩⟩,⟨0,⟨1,3,1⟩⟩,⟨0,⟨-1,-1,0⟩⟩⟩⟩
def chart182 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨-1,-1,0⟩,⟨0,-1,0⟩,⟨0,1,1⟩⟩,⟨⟨1,⟨-1,-2,0⟩⟩,⟨0,⟨0,1,0⟩⟩,⟨-1,⟨0,-2,-1⟩⟩⟩⟩
def chart183 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨0,1,1⟩,⟨0,1,0⟩,⟨-1,-1,0⟩⟩,⟨⟨0,⟨0,2,1⟩⟩,⟨1,⟨0,-1,0⟩⟩,⟨-2,⟨1,2,0⟩⟩⟩⟩
def chart184 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨-1,-1,0⟩,⟨-1,-1,-1⟩,⟨0,1,1⟩⟩,⟨⟨0,⟨0,2,1⟩⟩,⟨1,⟨-1,-3,-1⟩⟩,⟨-2,⟨1,2,0⟩⟩⟩⟩
def chart185 : Configuration := ⟨⟨⟨1,1,0⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨-1,-1,0⟩,⟨-1,0,1⟩,⟨0,0,-1⟩⟩,⟨⟨0,⟨0,2,1⟩⟩,⟨1,⟨-1,-3,-1⟩⟩,⟨0,⟨0,1,1⟩⟩⟩⟩
def chart186 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨0,-1,0⟩,⟨-1,0,1⟩,⟨1,0,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨0,⟨-1,-1,-1⟩⟩,⟨-1,⟨0,-2,-1⟩⟩⟩⟩
def chart187 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨0,-1,0⟩,⟨-1,-1,-1⟩,⟨1,0,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨0,⟨-1,-1,-1⟩⟩,⟨0,⟨1,3,2⟩⟩⟩⟩
def chart188 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨1,1,1⟩,⟨-1,0,1⟩,⟨1,0,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨2,⟨1,4,3⟩⟩,⟨-1,⟨0,-2,-1⟩⟩⟩⟩
def chart189 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨1,0,-1⟩,⟨-1,-1,-1⟩,⟨1,0,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨2,⟨1,4,3⟩⟩,⟨-2,⟨-1,-2,-2⟩⟩⟩⟩
def chart190 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨1,1,1⟩,⟨0,1,0⟩,⟨1,0,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨1,⟨0,-1,0⟩⟩,⟨0,⟨1,3,2⟩⟩⟩⟩
def chart191 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨1,0,-1⟩,⟨0,1,0⟩,⟨1,0,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨1,⟨0,-1,0⟩⟩,⟨-2,⟨-1,-2,-2⟩⟩⟩⟩
def chart192 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨0,-1,0⟩,⟨1,1,1⟩,⟨-1,-1,0⟩⟩,⟨⟨1,⟨1,2,2⟩⟩,⟨0,⟨-1,-1,-1⟩⟩,⟨-1,⟨0,-2,-1⟩⟩⟩⟩
def chart193 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨0,-1,0⟩,⟨1,0,-1⟩,⟨-1,-1,0⟩⟩,⟨⟨1,⟨1,2,2⟩⟩,⟨0,⟨-1,-1,-1⟩⟩,⟨0,⟨1,3,2⟩⟩⟩⟩
def chart194 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,1,1⟩⟩,⟨⟨1,⟨1,2,2⟩⟩,⟨0,⟨0,1,0⟩⟩,⟨-1,⟨0,-2,-1⟩⟩⟩⟩
def chart195 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨1,1,1⟩,⟨1,0,-1⟩,⟨0,1,1⟩⟩,⟨⟨1,⟨1,2,2⟩⟩,⟨-1,⟨-1,-4,-3⟩⟩,⟨0,⟨1,3,2⟩⟩⟩⟩
def chart196 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨1,0,-1⟩,⟨1,1,1⟩,⟨0,0,-1⟩⟩,⟨⟨1,⟨1,2,2⟩⟩,⟨-1,⟨-1,-4,-3⟩⟩,⟨0,⟨0,1,1⟩⟩⟩⟩
def chart197 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨-1,0,1⟩,⟨1,1,1⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨-1,-3,-2⟩⟩,⟨2,⟨1,4,3⟩⟩,⟨-1,⟨0,-2,-1⟩⟩⟩⟩
def chart198 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨-1,-1,-1⟩,⟨1,0,-1⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨-1,-3,-2⟩⟩,⟨2,⟨1,4,3⟩⟩,⟨-2,⟨-1,-2,-2⟩⟩⟩⟩
def chart199 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨-1,0,1⟩,⟨0,-1,0⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨-1,-3,-2⟩⟩,⟨0,⟨0,1,0⟩⟩,⟨-1,⟨0,-2,-1⟩⟩⟩⟩
def chart200 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨0,1,0⟩,⟨1,0,-1⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨-1,-3,-2⟩⟩,⟨1,⟨1,1,1⟩⟩,⟨-2,⟨-1,-2,-2⟩⟩⟩⟩
def chart201 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨-1,0,1⟩,⟨0,1,0⟩,⟨-1,-1,0⟩⟩,⟨⟨0,⟨0,2,1⟩⟩,⟨1,⟨0,-1,0⟩⟩,⟨0,⟨1,3,2⟩⟩⟩⟩
def chart202 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨-1,-1,-1⟩,⟨0,1,0⟩,⟨-1,-1,0⟩⟩,⟨⟨0,⟨0,2,1⟩⟩,⟨1,⟨0,-1,0⟩⟩,⟨-2,⟨-1,-2,-2⟩⟩⟩⟩
def chart203 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨-1,0,1⟩,⟨-1,-1,-1⟩,⟨0,1,1⟩⟩,⟨⟨0,⟨0,2,1⟩⟩,⟨-1,⟨-1,-4,-3⟩⟩,⟨0,⟨1,3,2⟩⟩⟩⟩
def chart204 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨-1,-1,-1⟩,⟨-1,0,1⟩,⟨0,0,-1⟩⟩,⟨⟨0,⟨0,2,1⟩⟩,⟨-1,⟨-1,-4,-3⟩⟩,⟨0,⟨0,1,1⟩⟩⟩⟩
def chart205 : Configuration := ⟨⟨⟨1,1,1⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨0,1,0⟩,⟨-1,-1,-1⟩,⟨0,1,1⟩⟩,⟨⟨0,⟨0,2,1⟩⟩,⟨1,⟨1,1,1⟩⟩,⟨-2,⟨-1,-2,-2⟩⟩⟩⟩
def chart206 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨-1,-1,-1⟩,⟨-1,0,1⟩,⟨1,0,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨2,⟨-1,3,3⟩⟩,⟨-1,⟨0,-2,-1⟩⟩⟩⟩
def chart207 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨-1,0,1⟩,⟨-1,-1,-1⟩,⟨1,0,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨2,⟨-1,3,3⟩⟩,⟨-2,⟨1,-1,-2⟩⟩⟩⟩
def chart208 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨0,1,0⟩,⟨-1,0,1⟩,⟨1,0,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨0,⟨1,0,-1⟩⟩,⟨-1,⟨0,-2,-1⟩⟩⟩⟩
def chart209 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨0,1,0⟩,⟨-1,-1,-1⟩,⟨1,0,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨0,⟨1,0,-1⟩⟩,⟨0,⟨-1,2,2⟩⟩⟩⟩
def chart210 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨-1,0,1⟩,⟨0,1,0⟩,⟨1,0,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨1,⟨0,-1,0⟩⟩,⟨-2,⟨1,-1,-2⟩⟩⟩⟩
def chart211 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨-1,-1,-1⟩,⟨0,1,0⟩,⟨1,0,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨1,⟨0,-1,0⟩⟩,⟨0,⟨-1,2,2⟩⟩⟩⟩
def chart212 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨1,0,-1⟩,⟨1,1,1⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨1,-2,-2⟩⟩,⟨2,⟨-1,3,3⟩⟩,⟨-1,⟨0,-2,-1⟩⟩⟩⟩
def chart213 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨1,1,1⟩,⟨1,0,-1⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨1,-2,-2⟩⟩,⟨2,⟨-1,3,3⟩⟩,⟨-2,⟨1,-1,-2⟩⟩⟩⟩
def chart214 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨1,-2,-2⟩⟩,⟨0,⟨0,1,0⟩⟩,⟨-1,⟨0,-2,-1⟩⟩⟩⟩
def chart215 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨0,-1,0⟩,⟨1,0,-1⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨1,-2,-2⟩⟩,⟨1,⟨-1,0,1⟩⟩,⟨-2,⟨1,-1,-2⟩⟩⟩⟩
def chart216 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨0,1,0⟩,⟨1,1,1⟩,⟨-1,-1,0⟩⟩,⟨⟨1,⟨-1,1,2⟩⟩,⟨0,⟨1,0,-1⟩⟩,⟨-1,⟨0,-2,-1⟩⟩⟩⟩
def chart217 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨0,1,0⟩,⟨1,0,-1⟩,⟨-1,-1,0⟩⟩,⟨⟨1,⟨-1,1,2⟩⟩,⟨0,⟨1,0,-1⟩⟩,⟨0,⟨-1,2,2⟩⟩⟩⟩
def chart218 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨-1,-1,-1⟩,⟨1,0,-1⟩,⟨0,1,1⟩⟩,⟨⟨1,⟨-1,1,2⟩⟩,⟨-1,⟨1,-3,-3⟩⟩,⟨0,⟨-1,2,2⟩⟩⟩⟩
def chart219 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨-1,0,1⟩,⟨1,1,1⟩,⟨0,0,-1⟩⟩,⟨⟨1,⟨-1,1,2⟩⟩,⟨-1,⟨1,-3,-3⟩⟩,⟨0,⟨0,1,1⟩⟩⟩⟩
def chart220 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨1,1,1⟩,⟨0,1,0⟩,⟨-1,-1,0⟩⟩,⟨⟨0,⟨0,2,1⟩⟩,⟨1,⟨0,-1,0⟩⟩,⟨-2,⟨1,-1,-2⟩⟩⟩⟩
def chart221 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨1,0,-1⟩,⟨0,1,0⟩,⟨-1,-1,0⟩⟩,⟨⟨0,⟨0,2,1⟩⟩,⟨1,⟨0,-1,0⟩⟩,⟨0,⟨-1,2,2⟩⟩⟩⟩
def chart222 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨1,0,-1⟩,⟨-1,-1,-1⟩,⟨0,1,1⟩⟩,⟨⟨0,⟨0,2,1⟩⟩,⟨-1,⟨1,-3,-3⟩⟩,⟨0,⟨-1,2,2⟩⟩⟩⟩
def chart223 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨1,1,1⟩,⟨-1,0,1⟩,⟨0,0,-1⟩⟩,⟨⟨0,⟨0,2,1⟩⟩,⟨-1,⟨1,-3,-3⟩⟩,⟨0,⟨0,1,1⟩⟩⟩⟩
def chart224 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨0,-1,-1⟩,⟨-1,0,1⟩,⟨1,0,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨0,⟨-1,2,1⟩⟩,⟨-1,⟨0,-2,-1⟩⟩⟩⟩
def chart225 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨0,0,1⟩,⟨-1,-1,-1⟩,⟨1,0,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨0,⟨-1,2,1⟩⟩,⟨0,⟨1,0,0⟩⟩⟩⟩
def chart226 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨1,1,0⟩,⟨-1,0,1⟩,⟨1,0,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨2,⟨1,1,1⟩⟩,⟨-1,⟨0,-2,-1⟩⟩⟩⟩
def chart227 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨1,1,0⟩,⟨-1,-1,-1⟩,⟨1,0,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨2,⟨1,1,1⟩⟩,⟨-2,⟨-1,1,0⟩⟩⟩⟩
def chart228 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨0,-1,-1⟩,⟨0,1,0⟩,⟨1,0,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨1,⟨0,-1,0⟩⟩,⟨-2,⟨-1,1,0⟩⟩⟩⟩
def chart229 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨0,-1,-1⟩,⟨1,1,1⟩,⟨-1,-1,0⟩⟩,⟨⟨1,⟨1,-1,0⟩⟩,⟨0,⟨-1,2,1⟩⟩,⟨-1,⟨0,-2,-1⟩⟩⟩⟩
def chart230 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨0,0,1⟩,⟨1,0,-1⟩,⟨-1,-1,0⟩⟩,⟨⟨1,⟨1,-1,0⟩⟩,⟨0,⟨-1,2,1⟩⟩,⟨0,⟨1,0,0⟩⟩⟩⟩
def chart231 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨-1,0,0⟩,⟨1,1,1⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨2,⟨1,1,1⟩⟩,⟨-1,⟨0,-2,-1⟩⟩⟩⟩
def chart232 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨-1,0,0⟩,⟨1,0,-1⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨2,⟨1,1,1⟩⟩,⟨-2,⟨-1,1,0⟩⟩⟩⟩
def chart233 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨-1,0,0⟩,⟨0,-1,0⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨0,⟨0,1,0⟩⟩,⟨-1,⟨0,-2,-1⟩⟩⟩⟩
def chart234 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨-1,0,0⟩,⟨1,0,-1⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨1,⟨1,-2,-1⟩⟩,⟨-2,⟨-1,1,0⟩⟩⟩⟩
def chart235 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨-1,0,0⟩,⟨1,1,1⟩,⟨0,0,-1⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨1,⟨1,-2,-1⟩⟩,⟨0,⟨0,1,1⟩⟩⟩⟩
def chart236 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨1,1,0⟩,⟨-1,-1,-1⟩,⟨0,1,1⟩⟩,⟨⟨0,⟨0,2,1⟩⟩,⟨1,⟨1,-2,-1⟩⟩,⟨-2,⟨-1,1,0⟩⟩⟩⟩
def chart237 : Configuration := ⟨⟨⟨1,0,0⟩,⟨0,-1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨1,1,0⟩,⟨-1,0,1⟩,⟨0,0,-1⟩⟩,⟨⟨0,⟨0,2,1⟩⟩,⟨1,⟨1,-2,-1⟩⟩,⟨0,⟨0,1,1⟩⟩⟩⟩
def chart238 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,0⟩,⟨0,0,1⟩⟩,⟨⟨1,1,1⟩,⟨-1,-1,0⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨-1,-1,-1⟩⟩,⟨-2,⟨2,1,-1⟩⟩⟩⟩
def chart239 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,0⟩,⟨0,0,1⟩⟩,⟨⟨1,0,-1⟩,⟨-1,-1,0⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨-1,-1,-1⟩⟩,⟨0,⟨-1,0,2⟩⟩⟩⟩
def chart240 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,0⟩,⟨0,0,1⟩⟩,⟨⟨1,0,-1⟩,⟨0,1,1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨-1,⟨2,1,-2⟩⟩,⟨0,⟨-1,0,2⟩⟩⟩⟩
def chart241 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,0⟩,⟨0,0,1⟩⟩,⟨⟨1,1,1⟩,⟨0,0,-1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨-1,⟨2,1,-2⟩⟩,⟨0,⟨-1,-1,0⟩⟩⟩⟩
def chart242 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,0⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,1⟩,⟨1,0,0⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨1,⟨-1,-1,-1⟩⟩,⟨-2,⟨2,1,-1⟩⟩⟩⟩
def chart243 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,0⟩,⟨0,0,1⟩⟩,⟨⟨-1,-1,-1⟩,⟨1,0,0⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨1,⟨-1,-1,-1⟩⟩,⟨0,⟨-1,0,2⟩⟩⟩⟩
def chart244 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,0⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,1⟩,⟨1,0,0⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨2,⟨-2,-1,2⟩⟩,⟨-2,⟨2,1,-1⟩⟩⟩⟩
def chart245 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,0⟩,⟨0,0,1⟩⟩,⟨⟨-1,-1,-1⟩,⟨1,0,0⟩,⟨0,0,-1⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨2,⟨-2,-1,2⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart246 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,0⟩,⟨0,0,1⟩⟩,⟨⟨1,1,1⟩,⟨-1,-1,0⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨1,0,-2⟩⟩,⟨2,⟨-2,-1,2⟩⟩,⟨-2,⟨2,1,-1⟩⟩⟩⟩
def chart247 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,0⟩,⟨0,0,1⟩⟩,⟨⟨1,0,-1⟩,⟨-1,-1,0⟩,⟨0,0,-1⟩⟩,⟨⟨-1,⟨1,0,-2⟩⟩,⟨2,⟨-2,-1,2⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart248 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,0⟩,⟨0,0,1⟩⟩,⟨⟨-1,-1,-1⟩,⟨0,1,1⟩,⟨-1,-1,0⟩⟩,⟨⟨1,⟨-2,-1,1⟩⟩,⟨-1,⟨2,1,-2⟩⟩,⟨0,⟨-1,0,2⟩⟩⟩⟩
def chart249 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,0⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,1⟩,⟨0,0,-1⟩,⟨-1,-1,0⟩⟩,⟨⟨1,⟨-2,-1,1⟩⟩,⟨-1,⟨2,1,-2⟩⟩,⟨0,⟨-1,-1,0⟩⟩⟩⟩
def chart250 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,1,0⟩,⟨0,0,1⟩⟩,⟨⟨0,0,1⟩,⟨-1,-1,0⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨-1,-1,-1⟩⟩,⟨0,⟨1,0,0⟩⟩⟩⟩
def chart251 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,1,0⟩,⟨0,0,1⟩⟩,⟨⟨0,-1,-1⟩,⟨-1,-1,0⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨-1,-1,-1⟩⟩,⟨-2,⟨0,1,1⟩⟩⟩⟩
def chart252 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,1,0⟩,⟨0,0,1⟩⟩,⟨⟨1,1,0⟩,⟨0,1,1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨1,0,-1⟩⟩,⟨-2,⟨0,1,1⟩⟩⟩⟩
def chart253 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,1,0⟩,⟨0,0,1⟩⟩,⟨⟨1,1,0⟩,⟨0,0,-1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨1,0,-1⟩⟩,⟨0,⟨-1,-1,0⟩⟩⟩⟩
def chart254 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,1,0⟩,⟨0,0,1⟩⟩,⟨⟨0,-1,-1⟩,⟨1,0,0⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨1,⟨-1,-1,-1⟩⟩,⟨-2,⟨0,1,1⟩⟩⟩⟩
def chart255 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,1,0⟩,⟨0,0,1⟩⟩,⟨⟨1,1,0⟩,⟨1,0,0⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨2,⟨0,-1,0⟩⟩,⟨-2,⟨0,1,1⟩⟩⟩⟩
def chart256 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,1,0⟩,⟨0,0,1⟩⟩,⟨⟨1,1,0⟩,⟨1,0,0⟩,⟨0,0,-1⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨2,⟨0,-1,0⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart257 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,1,0⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,0⟩,⟨0,1,1⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨1,⟨1,0,-1⟩⟩,⟨-2,⟨0,1,1⟩⟩⟩⟩
def chart258 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,1,0⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,0⟩,⟨0,0,-1⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨1,⟨1,0,-1⟩⟩,⟨0,⟨-1,-1,0⟩⟩⟩⟩
def chart259 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,1,0⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,0⟩,⟨-1,-1,0⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨2,⟨0,-1,0⟩⟩,⟨-2,⟨0,1,1⟩⟩⟩⟩
def chart260 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,1,0⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,0⟩,⟨-1,-1,0⟩,⟨0,0,-1⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨2,⟨0,-1,0⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart261 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨0,-1,0⟩,⟨-1,0,1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨-1,0,1⟩⟩,⟨0,⟨1,1,2⟩⟩⟩⟩
def chart262 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨0,-1,0⟩,⟨-1,-1,-1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨-1,0,1⟩⟩,⟨-2,⟨0,-1,-3⟩⟩⟩⟩
def chart263 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨1,1,1⟩,⟨-1,0,1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨-1,⟨0,-1,-4⟩⟩,⟨0,⟨1,1,2⟩⟩⟩⟩
def chart264 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨1,0,-1⟩,⟨-1,-1,-1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨-1,⟨0,-1,-4⟩⟩,⟨0,⟨-1,0,2⟩⟩⟩⟩
def chart265 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨1,1,1⟩,⟨0,1,0⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨1,1,1⟩⟩,⟨-2,⟨0,-1,-3⟩⟩⟩⟩
def chart266 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨1,0,-1⟩,⟨0,1,0⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨1,1,1⟩⟩,⟨0,⟨-1,0,2⟩⟩⟩⟩
def chart267 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨0,-1,0⟩,⟨1,1,1⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨1,0,-2⟩⟩,⟨1,⟨-1,0,1⟩⟩,⟨0,⟨1,1,2⟩⟩⟩⟩
def chart268 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨0,-1,0⟩,⟨1,0,-1⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨1,0,-2⟩⟩,⟨1,⟨-1,0,1⟩⟩,⟨-2,⟨0,-1,-3⟩⟩⟩⟩
def chart269 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨1,1,1⟩,⟨1,0,-1⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨1,0,-2⟩⟩,⟨2,⟨0,1,4⟩⟩,⟨-2,⟨0,-1,-3⟩⟩⟩⟩
def chart270 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨1,0,-1⟩,⟨1,1,1⟩,⟨0,0,-1⟩⟩,⟨⟨-1,⟨1,0,-2⟩⟩,⟨2,⟨0,1,4⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart271 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,1⟩,⟨1,1,1⟩,⟨-1,-1,0⟩⟩,⟨⟨1,⟨0,1,3⟩⟩,⟨-1,⟨0,-1,-4⟩⟩,⟨0,⟨1,1,2⟩⟩⟩⟩
def chart272 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨-1,-1,-1⟩,⟨1,0,-1⟩,⟨-1,-1,0⟩⟩,⟨⟨1,⟨0,1,3⟩⟩,⟨-1,⟨0,-1,-4⟩⟩,⟨0,⟨-1,0,2⟩⟩⟩⟩
def chart273 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,1⟩,⟨0,1,0⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨-1,-1,-2⟩⟩,⟨1,⟨1,1,1⟩⟩,⟨-2,⟨0,-1,-3⟩⟩⟩⟩
def chart274 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨-1,-1,-1⟩,⟨0,1,0⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨-1,-1,-2⟩⟩,⟨1,⟨1,1,1⟩⟩,⟨0,⟨-1,0,2⟩⟩⟩⟩
def chart275 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,1⟩,⟨-1,-1,-1⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨-1,-1,-2⟩⟩,⟨2,⟨0,1,4⟩⟩,⟨-2,⟨0,-1,-3⟩⟩⟩⟩
def chart276 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨-1,-1,-1⟩,⟨-1,0,1⟩,⟨0,0,-1⟩⟩,⟨⟨-1,⟨-1,-1,-2⟩⟩,⟨2,⟨0,1,4⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart277 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨0,-1,-1⟩,⟨-1,0,1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨-1,⟨-2,-1,-2⟩⟩,⟨0,⟨1,1,2⟩⟩⟩⟩
def chart278 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨0,0,1⟩,⟨-1,-1,-1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨-1,⟨-2,-1,-2⟩⟩,⟨0,⟨1,0,0⟩⟩⟩⟩
def chart279 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨1,1,0⟩,⟨-1,0,1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨1,0,-1⟩⟩,⟨0,⟨1,1,2⟩⟩⟩⟩
def chart280 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨1,1,0⟩,⟨-1,-1,-1⟩,⟨1,0,0⟩⟩,⟨⟨0,⟨0,0,1⟩⟩,⟨1,⟨1,0,-1⟩⟩,⟨-2,⟨-2,-1,-1⟩⟩⟩⟩
def chart281 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨0,-1,-1⟩,⟨1,1,1⟩,⟨-1,-1,0⟩⟩,⟨⟨1,⟨2,1,1⟩⟩,⟨-1,⟨-2,-1,-2⟩⟩,⟨0,⟨1,1,2⟩⟩⟩⟩
def chart282 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,0⟩,⟨1,1,1⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨1,⟨1,0,-1⟩⟩,⟨0,⟨1,1,2⟩⟩⟩⟩
def chart283 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,0⟩,⟨1,0,-1⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨1,⟨1,0,-1⟩⟩,⟨-2,⟨-2,-1,-1⟩⟩⟩⟩
def chart284 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,0⟩,⟨1,0,-1⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨2,⟨2,1,2⟩⟩,⟨-2,⟨-2,-1,-1⟩⟩⟩⟩
def chart285 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨-1,0,0⟩,⟨1,1,1⟩,⟨0,0,-1⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨2,⟨2,1,2⟩⟩,⟨-1,⟨0,0,-1⟩⟩⟩⟩
def chart286 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,1,1⟩,⟨0,0,1⟩⟩,⟨⟨1,1,0⟩,⟨-1,-1,-1⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨-1,-1,-2⟩⟩,⟨2,⟨2,1,2⟩⟩,⟨-2,⟨-2,-1,-1⟩⟩⟩⟩
def chart287 : Configuration := ⟨⟨⟨1,1,1⟩,⟨1,1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨1,1,1⟩,⟨-1,-1,0⟩,⟨1,0,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨2,⟨-1,0,1⟩⟩,⟨-1,⟨2,2,1⟩⟩⟩⟩
def chart288 : Configuration := ⟨⟨⟨1,1,1⟩,⟨1,1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨1,0,-1⟩,⟨-1,-1,0⟩,⟨1,0,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨2,⟨-1,0,1⟩⟩,⟨-2,⟨-1,-2,-2⟩⟩⟩⟩
def chart289 : Configuration := ⟨⟨⟨1,1,1⟩,⟨1,1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨1,0,-1⟩,⟨0,1,1⟩,⟨1,0,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨1,⟨2,3,2⟩⟩,⟨-2,⟨-1,-2,-2⟩⟩⟩⟩
def chart290 : Configuration := ⟨⟨⟨1,1,1⟩,⟨1,1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨-1,0,1⟩,⟨1,0,0⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨2,⟨-1,0,1⟩⟩,⟨-1,⟨2,2,1⟩⟩⟩⟩
def chart291 : Configuration := ⟨⟨⟨1,1,1⟩,⟨1,1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨-1,-1,-1⟩,⟨1,0,0⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨2,⟨-1,0,1⟩⟩,⟨-2,⟨-1,-2,-2⟩⟩⟩⟩
def chart292 : Configuration := ⟨⟨⟨1,1,1⟩,⟨1,1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨-1,0,1⟩,⟨1,0,0⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨0,⟨-2,-3,-2⟩⟩,⟨-1,⟨2,2,1⟩⟩⟩⟩
def chart293 : Configuration := ⟨⟨⟨1,1,1⟩,⟨1,1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨1,1,1⟩,⟨-1,-1,0⟩,⟨0,1,1⟩⟩,⟨⟨1,⟨1,2,2⟩⟩,⟨0,⟨-2,-3,-2⟩⟩,⟨-1,⟨2,2,1⟩⟩⟩⟩
def chart294 : Configuration := ⟨⟨⟨1,1,1⟩,⟨1,1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨-1,-1,-1⟩,⟨0,1,1⟩,⟨-1,-1,0⟩⟩,⟨⟨0,⟨-2,-2,-1⟩⟩,⟨1,⟨2,3,2⟩⟩,⟨-2,⟨-1,-2,-2⟩⟩⟩⟩
def chart295 : Configuration := ⟨⟨⟨1,1,1⟩,⟨1,1,0⟩,⟨0,-1,0⟩⟩,⟨⟨-1,0,1⟩,⟨1,0,0⟩,⟨0,-1,0⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨0,⟨0,1,0⟩⟩,⟨-1,⟨2,2,1⟩⟩⟩⟩
def chart296 : Configuration := ⟨⟨⟨1,1,1⟩,⟨1,1,0⟩,⟨0,-1,0⟩⟩,⟨⟨-1,-1,-1⟩,⟨1,0,0⟩,⟨0,-1,0⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨0,⟨0,1,0⟩⟩,⟨0,⟨-2,-3,-1⟩⟩⟩⟩
def chart297 : Configuration := ⟨⟨⟨1,1,1⟩,⟨1,1,0⟩,⟨0,-1,0⟩⟩,⟨⟨-1,0,1⟩,⟨1,0,0⟩,⟨1,1,1⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨2,⟨-3,-4,-1⟩⟩,⟨-1,⟨2,2,1⟩⟩⟩⟩
def chart298 : Configuration := ⟨⟨⟨1,1,1⟩,⟨1,1,0⟩,⟨0,-1,0⟩⟩,⟨⟨-1,-1,-1⟩,⟨1,0,0⟩,⟨1,0,-1⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨2,⟨-3,-4,-1⟩⟩,⟨-2,⟨1,2,0⟩⟩⟩⟩
def chart299 : Configuration := ⟨⟨⟨1,1,1⟩,⟨1,1,0⟩,⟨0,-1,0⟩⟩,⟨⟨0,1,0⟩,⟨1,0,0⟩,⟨1,1,1⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨1,⟨1,1,1⟩⟩,⟨0,⟨-2,-3,-1⟩⟩⟩⟩
def chart300 : Configuration := ⟨⟨⟨1,1,1⟩,⟨1,1,0⟩,⟨0,-1,0⟩⟩,⟨⟨0,1,0⟩,⟨1,0,0⟩,⟨1,0,-1⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨1,⟨1,1,1⟩⟩,⟨-2,⟨1,2,0⟩⟩⟩⟩
def chart301 : Configuration := ⟨⟨⟨1,1,1⟩,⟨1,1,0⟩,⟨0,-1,0⟩⟩,⟨⟨1,1,1⟩,⟨-1,-1,0⟩,⟨0,-1,0⟩⟩,⟨⟨1,⟨-1,-2,0⟩⟩,⟨0,⟨0,1,0⟩⟩,⟨-1,⟨2,2,1⟩⟩⟩⟩
def chart302 : Configuration := ⟨⟨⟨1,1,1⟩,⟨1,1,0⟩,⟨0,-1,0⟩⟩,⟨⟨1,0,-1⟩,⟨-1,-1,0⟩,⟨0,-1,0⟩⟩,⟨⟨1,⟨-1,-2,0⟩⟩,⟨0,⟨0,1,0⟩⟩,⟨0,⟨-2,-3,-1⟩⟩⟩⟩
def chart303 : Configuration := ⟨⟨⟨1,1,1⟩,⟨1,1,0⟩,⟨0,-1,0⟩⟩,⟨⟨1,0,-1⟩,⟨0,1,1⟩,⟨1,1,1⟩⟩,⟨⟨1,⟨-1,-2,0⟩⟩,⟨-1,⟨3,4,1⟩⟩,⟨0,⟨-2,-3,-1⟩⟩⟩⟩
def chart304 : Configuration := ⟨⟨⟨1,1,1⟩,⟨1,1,0⟩,⟨0,-1,0⟩⟩,⟨⟨1,1,1⟩,⟨-1,-1,0⟩,⟨-1,0,1⟩⟩,⟨⟨-1,⟨2,3,1⟩⟩,⟨2,⟨-3,-4,-1⟩⟩,⟨-1,⟨2,2,1⟩⟩⟩⟩
def chart305 : Configuration := ⟨⟨⟨1,1,1⟩,⟨1,1,0⟩,⟨0,-1,0⟩⟩,⟨⟨1,0,-1⟩,⟨-1,-1,0⟩,⟨-1,-1,-1⟩⟩,⟨⟨-1,⟨2,3,1⟩⟩,⟨2,⟨-3,-4,-1⟩⟩,⟨-2,⟨1,2,0⟩⟩⟩⟩
def chart306 : Configuration := ⟨⟨⟨1,1,1⟩,⟨1,1,0⟩,⟨0,-1,0⟩⟩,⟨⟨0,1,0⟩,⟨-1,-1,0⟩,⟨-1,0,1⟩⟩,⟨⟨0,⟨-2,-2,-1⟩⟩,⟨1,⟨1,1,1⟩⟩,⟨0,⟨-2,-3,-1⟩⟩⟩⟩
def chart307 : Configuration := ⟨⟨⟨1,1,1⟩,⟨1,1,0⟩,⟨0,-1,0⟩⟩,⟨⟨0,1,0⟩,⟨-1,-1,0⟩,⟨-1,-1,-1⟩⟩,⟨⟨0,⟨-2,-2,-1⟩⟩,⟨1,⟨1,1,1⟩⟩,⟨-2,⟨1,2,0⟩⟩⟩⟩
def chart308 : Configuration := ⟨⟨⟨1,1,1⟩,⟨1,1,0⟩,⟨0,-1,0⟩⟩,⟨⟨-1,-1,-1⟩,⟨0,1,1⟩,⟨-1,0,1⟩⟩,⟨⟨0,⟨-2,-2,-1⟩⟩,⟨-1,⟨3,4,1⟩⟩,⟨0,⟨-2,-3,-1⟩⟩⟩⟩
def chart309 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨0,-1,-1⟩,⟨-1,-1,0⟩,⟨1,0,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨2,⟨-1,0,1⟩⟩,⟨-3,⟨0,0,-1⟩⟩⟩⟩
def chart310 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨1,1,0⟩,⟨0,1,1⟩,⟨1,0,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨2,⟨1,1,1⟩⟩,⟨-3,⟨0,0,-1⟩⟩⟩⟩
def chart311 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨1,1,0⟩,⟨1,0,0⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨2,⟨0,-1,0⟩⟩,⟨-3,⟨0,0,-1⟩⟩⟩⟩
def chart312 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨-1,0,0⟩,⟨0,1,1⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨2,⟨1,1,1⟩⟩,⟨-3,⟨0,0,-1⟩⟩⟩⟩
def chart313 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,1,0⟩,⟨0,-1,-1⟩⟩,⟨⟨-1,0,0⟩,⟨-1,-1,0⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨2,⟨0,-1,0⟩⟩,⟨-3,⟨0,0,-1⟩⟩⟩⟩
def chart314 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,1⟩,⟨0,-1,-1⟩⟩,⟨⟨-1,0,1⟩,⟨0,-1,0⟩,⟨1,0,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨0,⟨-1,-1,-1⟩⟩,⟨-2,⟨1,-1,-2⟩⟩⟩⟩
def chart315 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,1⟩,⟨0,-1,-1⟩⟩,⟨⟨-1,-1,-1⟩,⟨0,-1,0⟩,⟨1,0,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨0,⟨-1,-1,-1⟩⟩,⟨1,⟨0,2,3⟩⟩⟩⟩
def chart316 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,1⟩,⟨0,-1,-1⟩⟩,⟨⟨-1,0,1⟩,⟨1,1,1⟩,⟨1,0,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨3,⟨0,3,4⟩⟩,⟨-2,⟨1,-1,-2⟩⟩⟩⟩
def chart317 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,1⟩,⟨0,-1,-1⟩⟩,⟨⟨-1,-1,-1⟩,⟨1,0,-1⟩,⟨1,0,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨3,⟨0,3,4⟩⟩,⟨-2,⟨-1,-2,-2⟩⟩⟩⟩
def chart318 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,1⟩,⟨0,-1,-1⟩⟩,⟨⟨0,1,0⟩,⟨1,1,1⟩,⟨1,0,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨0,⟨1,0,-1⟩⟩,⟨1,⟨0,2,3⟩⟩⟩⟩
def chart319 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,1⟩,⟨0,-1,-1⟩⟩,⟨⟨0,1,0⟩,⟨1,0,-1⟩,⟨1,0,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨0,⟨1,0,-1⟩⟩,⟨-2,⟨-1,-2,-2⟩⟩⟩⟩
def chart320 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,1⟩,⟨0,-1,-1⟩⟩,⟨⟨1,0,-1⟩,⟨0,-1,0⟩,⟨-1,-1,0⟩⟩,⟨⟨1,⟨1,2,2⟩⟩,⟨0,⟨-1,-1,-1⟩⟩,⟨1,⟨0,2,3⟩⟩⟩⟩
def chart321 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,1⟩,⟨0,-1,-1⟩⟩,⟨⟨1,0,-1⟩,⟨1,1,1⟩,⟨0,1,1⟩⟩,⟨⟨1,⟨1,2,2⟩⟩,⟨-2,⟨0,-3,-4⟩⟩,⟨1,⟨0,2,3⟩⟩⟩⟩
def chart322 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,1⟩,⟨0,-1,-1⟩⟩,⟨⟨1,1,1⟩,⟨-1,0,1⟩,⟨-1,-1,0⟩⟩,⟨⟨-2,⟨0,-2,-3⟩⟩,⟨3,⟨0,3,4⟩⟩,⟨-2,⟨1,-1,-2⟩⟩⟩⟩
def chart323 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,1⟩,⟨0,-1,-1⟩⟩,⟨⟨1,0,-1⟩,⟨-1,-1,-1⟩,⟨-1,-1,0⟩⟩,⟨⟨-2,⟨0,-2,-3⟩⟩,⟨3,⟨0,3,4⟩⟩,⟨-2,⟨-1,-2,-2⟩⟩⟩⟩
def chart324 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,1⟩,⟨0,-1,-1⟩⟩,⟨⟨0,1,0⟩,⟨-1,0,1⟩,⟨-1,-1,0⟩⟩,⟨⟨1,⟨-1,1,2⟩⟩,⟨0,⟨1,0,-1⟩⟩,⟨1,⟨0,2,3⟩⟩⟩⟩
def chart325 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,1⟩,⟨0,-1,-1⟩⟩,⟨⟨-1,-1,-1⟩,⟨-1,0,1⟩,⟨0,1,1⟩⟩,⟨⟨1,⟨-1,1,2⟩⟩,⟨-2,⟨0,-3,-4⟩⟩,⟨1,⟨0,2,3⟩⟩⟩⟩
def chart326 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,0⟩,⟨0,-1,0⟩⟩,⟨⟨-1,0,1⟩,⟨1,0,0⟩,⟨0,-1,0⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨0,⟨0,1,0⟩⟩,⟨-2,⟨2,1,-1⟩⟩⟩⟩
def chart327 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,0⟩,⟨0,-1,0⟩⟩,⟨⟨-1,-1,-1⟩,⟨1,0,0⟩,⟨0,-1,0⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨0,⟨0,1,0⟩⟩,⟨1,⟨-2,-2,1⟩⟩⟩⟩
def chart328 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,0⟩,⟨0,-1,0⟩⟩,⟨⟨-1,0,1⟩,⟨1,0,0⟩,⟨1,1,1⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨3,⟨-3,-3,1⟩⟩,⟨-2,⟨2,1,-1⟩⟩⟩⟩
def chart329 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,0⟩,⟨0,-1,0⟩⟩,⟨⟨-1,-1,-1⟩,⟨1,0,0⟩,⟨1,0,-1⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨3,⟨-3,-3,1⟩⟩,⟨-2,⟨1,2,0⟩⟩⟩⟩
def chart330 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,0⟩,⟨0,-1,0⟩⟩,⟨⟨0,1,0⟩,⟨1,0,0⟩,⟨1,1,1⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨0,⟨1,0,-1⟩⟩,⟨1,⟨-2,-2,1⟩⟩⟩⟩
def chart331 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,0⟩,⟨0,-1,0⟩⟩,⟨⟨0,1,0⟩,⟨1,0,0⟩,⟨1,0,-1⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨0,⟨1,0,-1⟩⟩,⟨-2,⟨1,2,0⟩⟩⟩⟩
def chart332 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,0⟩,⟨0,-1,0⟩⟩,⟨⟨1,0,-1⟩,⟨-1,-1,0⟩,⟨0,-1,0⟩⟩,⟨⟨1,⟨-1,-2,0⟩⟩,⟨0,⟨0,1,0⟩⟩,⟨1,⟨-2,-2,1⟩⟩⟩⟩
def chart333 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,0⟩,⟨0,-1,0⟩⟩,⟨⟨1,1,1⟩,⟨-1,-1,0⟩,⟨-1,0,1⟩⟩,⟨⟨-2,⟨2,2,-1⟩⟩,⟨3,⟨-3,-3,1⟩⟩,⟨-2,⟨2,1,-1⟩⟩⟩⟩
def chart334 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,0⟩,⟨0,-1,0⟩⟩,⟨⟨1,0,-1⟩,⟨-1,-1,0⟩,⟨-1,-1,-1⟩⟩,⟨⟨-2,⟨2,2,-1⟩⟩,⟨3,⟨-3,-3,1⟩⟩,⟨-2,⟨1,2,0⟩⟩⟩⟩
def chart335 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,0⟩,⟨0,-1,0⟩⟩,⟨⟨0,1,0⟩,⟨-1,-1,0⟩,⟨-1,0,1⟩⟩,⟨⟨1,⟨-2,-1,1⟩⟩,⟨0,⟨1,0,-1⟩⟩,⟨1,⟨-2,-2,1⟩⟩⟩⟩
def chart336 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,1,1⟩,⟨0,-1,0⟩⟩,⟨⟨-1,0,0⟩,⟨1,1,1⟩,⟨0,-1,0⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨0,⟨0,1,0⟩⟩,⟨1,⟨2,0,1⟩⟩⟩⟩
def chart337 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,1,1⟩,⟨0,-1,0⟩⟩,⟨⟨-1,0,0⟩,⟨1,0,-1⟩,⟨0,-1,0⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨0,⟨0,1,0⟩⟩,⟨-2,⟨-2,-1,-1⟩⟩⟩⟩
def chart338 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,1,1⟩,⟨0,-1,0⟩⟩,⟨⟨-1,0,0⟩,⟨0,-1,0⟩,⟨1,1,1⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨0,⟨-1,-1,-1⟩⟩,⟨1,⟨2,0,1⟩⟩⟩⟩
def chart339 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,1,1⟩,⟨0,-1,0⟩⟩,⟨⟨-1,0,0⟩,⟨0,-1,0⟩,⟨1,0,-1⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨0,⟨-1,-1,-1⟩⟩,⟨-2,⟨-1,1,0⟩⟩⟩⟩
def chart340 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,1,1⟩,⟨0,-1,0⟩⟩,⟨⟨-1,0,0⟩,⟨1,0,-1⟩,⟨1,1,1⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨3,⟨3,0,1⟩⟩,⟨-2,⟨-2,-1,-1⟩⟩⟩⟩
def chart341 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,1,1⟩,⟨0,-1,0⟩⟩,⟨⟨-1,0,0⟩,⟨1,1,1⟩,⟨1,0,-1⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨3,⟨3,0,1⟩⟩,⟨-2,⟨-1,1,0⟩⟩⟩⟩
def chart342 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,1,1⟩,⟨0,-1,0⟩⟩,⟨⟨1,1,0⟩,⟨-1,-1,-1⟩,⟨-1,0,1⟩⟩,⟨⟨-2,⟨-2,0,-1⟩⟩,⟨3,⟨3,0,1⟩⟩,⟨-2,⟨-2,-1,-1⟩⟩⟩⟩
def chart343 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,1,1⟩,⟨0,-1,0⟩⟩,⟨⟨1,1,0⟩,⟨-1,0,1⟩,⟨-1,-1,-1⟩⟩,⟨⟨-2,⟨-2,0,-1⟩⟩,⟨3,⟨3,0,1⟩⟩,⟨-2,⟨-1,1,0⟩⟩⟩⟩
def chart344 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,0,-1⟩,⟨0,-1,-1⟩⟩,⟨⟨0,-1,-1⟩,⟨-1,0,1⟩,⟨1,0,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨1,⟨-2,1,2⟩⟩,⟨-2,⟨1,-1,-2⟩⟩⟩⟩
def chart345 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,0,-1⟩,⟨0,-1,-1⟩⟩,⟨⟨1,1,0⟩,⟨-1,0,1⟩,⟨1,0,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨2,⟨1,1,1⟩⟩,⟨-2,⟨1,-1,-2⟩⟩⟩⟩
def chart346 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,0,-1⟩,⟨0,-1,-1⟩⟩,⟨⟨1,1,0⟩,⟨-1,-1,-1⟩,⟨1,0,0⟩⟩,⟨⟨-1,⟨0,-1,-1⟩⟩,⟨2,⟨1,1,1⟩⟩,⟨-1,⟨-2,0,1⟩⟩⟩⟩
def chart347 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,0,-1⟩,⟨0,-1,-1⟩⟩,⟨⟨-1,0,0⟩,⟨1,1,1⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨2,⟨1,1,1⟩⟩,⟨-2,⟨1,-1,-2⟩⟩⟩⟩
def chart348 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,0,-1⟩,⟨0,-1,-1⟩⟩,⟨⟨-1,0,0⟩,⟨1,0,-1⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨2,⟨1,1,1⟩⟩,⟨-1,⟨-2,0,1⟩⟩⟩⟩
def chart349 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,0,-1⟩,⟨0,-1,-1⟩⟩,⟨⟨-1,0,0⟩,⟨1,0,-1⟩,⟨0,1,1⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨0,⟨2,-1,-2⟩⟩,⟨-1,⟨-2,0,1⟩⟩⟩⟩
def chart350 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,0,-1⟩,⟨0,-1,0⟩⟩,⟨⟨-1,0,0⟩,⟨1,0,-1⟩,⟨0,-1,0⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨0,⟨0,1,0⟩⟩,⟨-1,⟨-2,0,1⟩⟩⟩⟩
def chart351 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,0,-1⟩,⟨0,-1,0⟩⟩,⟨⟨-1,0,0⟩,⟨0,-1,0⟩,⟨1,0,-1⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨1,⟨-1,0,1⟩⟩,⟨-2,⟨-1,1,0⟩⟩⟩⟩
def chart352 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,0,-1⟩,⟨0,-1,0⟩⟩,⟨⟨-1,0,0⟩,⟨1,0,-1⟩,⟨1,1,1⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨2,⟨3,-1,-1⟩⟩,⟨-1,⟨-2,0,1⟩⟩⟩⟩
def chart353 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,0,-1⟩,⟨0,-1,0⟩⟩,⟨⟨-1,0,0⟩,⟨1,1,1⟩,⟨1,0,-1⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨2,⟨3,-1,-1⟩⟩,⟨-2,⟨-1,1,0⟩⟩⟩⟩
def chart354 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,0,-1⟩,⟨0,-1,0⟩⟩,⟨⟨1,1,0⟩,⟨-1,-1,-1⟩,⟨-1,0,1⟩⟩,⟨⟨-1,⟨-2,1,1⟩⟩,⟨2,⟨3,-1,-1⟩⟩,⟨-1,⟨-2,0,1⟩⟩⟩⟩
def chart355 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,0,-1⟩,⟨0,-1,0⟩⟩,⟨⟨1,1,0⟩,⟨-1,0,1⟩,⟨-1,-1,-1⟩⟩,⟨⟨-1,⟨-2,1,1⟩⟩,⟨2,⟨3,-1,-1⟩⟩,⟨-2,⟨-1,1,0⟩⟩⟩⟩
def chart356 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,1⟩,⟨1,1,0⟩⟩,⟨⟨-1,-1,-1⟩,⟨-1,0,1⟩,⟨1,0,0⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨2,⟨-4,-3,0⟩⟩,⟨-1,⟨2,2,1⟩⟩⟩⟩
def chart357 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,1⟩,⟨1,1,0⟩⟩,⟨⟨-1,0,1⟩,⟨-1,-1,-1⟩,⟨1,0,0⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨2,⟨-4,-3,0⟩⟩,⟨-2,⟨2,1,-1⟩⟩⟩⟩
def chart358 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,1⟩,⟨1,1,0⟩⟩,⟨⟨1,0,-1⟩,⟨1,1,1⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨3,2,0⟩⟩,⟨2,⟨-4,-3,0⟩⟩,⟨-1,⟨2,2,1⟩⟩⟩⟩
def chart359 : Configuration := ⟨⟨⟨1,0,-1⟩,⟨1,1,1⟩,⟨1,1,0⟩⟩,⟨⟨1,1,1⟩,⟨1,0,-1⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨3,2,0⟩⟩,⟨2,⟨-4,-3,0⟩⟩,⟨-2,⟨2,1,-1⟩⟩⟩⟩
def chart360 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,1,1⟩,⟨1,1,0⟩⟩,⟨⟨1,1,0⟩,⟨-1,0,1⟩,⟨1,0,0⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨2,⟨0,-1,0⟩⟩,⟨-1,⟨2,2,1⟩⟩⟩⟩
def chart361 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,1,1⟩,⟨1,1,0⟩⟩,⟨⟨1,1,0⟩,⟨-1,-1,-1⟩,⟨1,0,0⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨2,⟨0,-1,0⟩⟩,⟨-2,⟨-2,-1,-1⟩⟩⟩⟩
def chart362 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,1,1⟩,⟨1,1,0⟩⟩,⟨⟨-1,0,0⟩,⟨1,1,1⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨2,⟨0,-1,0⟩⟩,⟨-1,⟨2,2,1⟩⟩⟩⟩
def chart363 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,1,1⟩,⟨1,1,0⟩⟩,⟨⟨-1,0,0⟩,⟨1,0,-1⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨2,⟨0,-1,0⟩⟩,⟨-2,⟨-2,-1,-1⟩⟩⟩⟩
def chart364 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,0,-1⟩,⟨1,1,0⟩⟩,⟨⟨1,1,0⟩,⟨-1,0,1⟩,⟨1,0,0⟩⟩,⟨⟨-1,⟨1,1,0⟩⟩,⟨2,⟨0,-1,0⟩⟩,⟨-2,⟨2,1,-1⟩⟩⟩⟩
def chart365 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,0,-1⟩,⟨1,1,0⟩⟩,⟨⟨-1,0,0⟩,⟨1,0,-1⟩,⟨-1,-1,0⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨2,⟨0,-1,0⟩⟩,⟨-1,⟨-2,0,1⟩⟩⟩⟩
def chart366 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,0,-1⟩,⟨1,1,1⟩⟩,⟨⟨-1,0,0⟩,⟨1,0,-1⟩,⟨1,1,1⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨2,⟨4,1,0⟩⟩,⟨-1,⟨-2,0,1⟩⟩⟩⟩
def chart367 : Configuration := ⟨⟨⟨1,0,0⟩,⟨1,0,-1⟩,⟨1,1,1⟩⟩,⟨⟨-1,0,0⟩,⟨1,1,1⟩,⟨1,0,-1⟩⟩,⟨⟨-1,⟨-1,0,0⟩⟩,⟨2,⟨4,1,0⟩⟩,⟨-2,⟨-2,-1,-1⟩⟩⟩⟩

def charts : Array Configuration := #[
  chart000,chart001,chart002,chart003,chart004,chart005,chart006,chart007,chart008,chart009,chart010,chart011,chart012,chart013,
  chart014,chart015,chart016,chart017,chart018,chart019,chart020,chart021,chart022,chart023,chart024,chart025,chart026,chart027,
  chart028,chart029,chart030,chart031,chart032,chart033,chart034,chart035,chart036,chart037,chart038,chart039,chart040,chart041,
  chart042,chart043,chart044,chart045,chart046,chart047,chart048,chart049,chart050,chart051,chart052,chart053,chart054,chart055,
  chart056,chart057,chart058,chart059,chart060,chart061,chart062,chart063,chart064,chart065,chart066,chart067,chart068,chart069,
  chart070,chart071,chart072,chart073,chart074,chart075,chart076,chart077,chart078,chart079,chart080,chart081,chart082,chart083,
  chart084,chart085,chart086,chart087,chart088,chart089,chart090,chart091,chart092,chart093,chart094,chart095,chart096,chart097,
  chart098,chart099,chart100,chart101,chart102,chart103,chart104,chart105,chart106,chart107,chart108,chart109,chart110,chart111,
  chart112,chart113,chart114,chart115,chart116,chart117,chart118,chart119,chart120,chart121,chart122,chart123,chart124,chart125,
  chart126,chart127,chart128,chart129,chart130,chart131,chart132,chart133,chart134,chart135,chart136,chart137,chart138,chart139,
  chart140,chart141,chart142,chart143,chart144,chart145,chart146,chart147,chart148,chart149,chart150,chart151,chart152,chart153,
  chart154,chart155,chart156,chart157,chart158,chart159,chart160,chart161,chart162,chart163,chart164,chart165,chart166,chart167,
  chart168,chart169,chart170,chart171,chart172,chart173,chart174,chart175,chart176,chart177,chart178,chart179,chart180,chart181,
  chart182,chart183,chart184,chart185,chart186,chart187,chart188,chart189,chart190,chart191,chart192,chart193,chart194,chart195,
  chart196,chart197,chart198,chart199,chart200,chart201,chart202,chart203,chart204,chart205,chart206,chart207,chart208,chart209,
  chart210,chart211,chart212,chart213,chart214,chart215,chart216,chart217,chart218,chart219,chart220,chart221,chart222,chart223,
  chart224,chart225,chart226,chart227,chart228,chart229,chart230,chart231,chart232,chart233,chart234,chart235,chart236,chart237,
  chart238,chart239,chart240,chart241,chart242,chart243,chart244,chart245,chart246,chart247,chart248,chart249,chart250,chart251,
  chart252,chart253,chart254,chart255,chart256,chart257,chart258,chart259,chart260,chart261,chart262,chart263,chart264,chart265,
  chart266,chart267,chart268,chart269,chart270,chart271,chart272,chart273,chart274,chart275,chart276,chart277,chart278,chart279,
  chart280,chart281,chart282,chart283,chart284,chart285,chart286,chart287,chart288,chart289,chart290,chart291,chart292,chart293,
  chart294,chart295,chart296,chart297,chart298,chart299,chart300,chart301,chart302,chart303,chart304,chart305,chart306,chart307,
  chart308,chart309,chart310,chart311,chart312,chart313,chart314,chart315,chart316,chart317,chart318,chart319,chart320,chart321,
  chart322,chart323,chart324,chart325,chart326,chart327,chart328,chart329,chart330,chart331,chart332,chart333,chart334,chart335,
  chart336,chart337,chart338,chart339,chart340,chart341,chart342,chart343,chart344,chart345,chart346,chart347,chart348,chart349,
  chart350,chart351,chart352,chart353,chart354,chart355,chart356,chart357,chart358,chart359,chart360,chart361,chart362,chart363,
  chart364,chart365,chart366,chart367
]

private def orderCodes000 : Array ℕ := #[
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,
  32,34,36,38,39,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,
  110,112,114,116,118,120,122,124,126,77,128,130,132,134,85,136,138,140,142,144,146,148,150,152,154,156,158,160,162,164,166,168,170,172,174,176,178,180,182,184,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,186,188,190,192,194,196,198,200,202,204,206,208,210,127,212,214,
  79,216,218,220,222,137,224,93,226,228,230,232,234,236,238,240,233,242,244,246,9,21,11,23,33,35,248,250,252,254,256,258,260,262,264,266,268,270,272,274,
  276,278,280,282,284,286,288,169,290,181,292,294,296,298,300,302,304,306,308,310,312,314,316,318,320,113,193,65,322,324,326,328,330,332,105,334,57,209,336,338,
  12,14,16,18,20,22,0,2,4,6,8,10,28,30,24,26
]

private def orderCodes001 : Array ℕ := #[
  34,32,39,40,36,38,44,42,58,60,62,64,66,68,46,48,50,52,54,56,74,76,70,72,80,78,86,88,82,84,92,90,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,110,112,106,108,116,114,122,124,118,120,77,126,94,96,98,100,102,104,134,132,136,85,128,130,
  154,156,150,152,160,158,166,168,162,164,172,170,138,140,142,144,146,148,180,178,184,182,174,176,198,200,202,204,206,208,186,188,190,192,194,196,212,214,210,127,
  216,79,222,137,218,220,93,224,238,240,233,242,244,246,226,228,230,232,234,236,11,23,9,21,35,33,252,254,248,250,258,256,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,276,278,272,274,282,280,288,169,284,286,181,290,260,262,264,266,268,270,298,296,302,300,292,294,
  320,113,316,318,65,193,326,328,322,324,332,330,304,306,308,310,312,314,209,57,338,336,105,334,340,342,344,346,348,335,350,352,354,321,356,358,360,362,364,123,
  211,75,366,129,368,370,83,223,372,374,376,378,380,382,384,386
]

private def orderCodes002 : Array ℕ := #[
  388,277,390,392,394,396,398,167,400,179,402,404,406,408,410,301,354,321,350,352,358,356,364,123,360,362,75,211,340,342,344,346,348,335,370,368,223,83,366,129,
  388,277,384,386,392,390,398,167,394,396,179,400,372,374,376,378,380,382,408,406,301,410,402,404,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,412,414,416,418,420,422,424,426,428,155,430,159,432,434,399,289,436,438,440,442,401,291,444,446,448,450,452,454,315,456,458,460,
  355,111,191,63,462,464,466,327,468,470,103,349,55,207,472,474,428,155,424,426,159,430,399,289,432,434,438,436,412,414,416,418,420,422,291,401,446,444,440,442,
  355,111,458,460,63,191,466,327,462,464,470,468,448,450,452,454,315,456,207,55,474,472,103,349,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,6,0,2,10,8,24,26,
  28,30,32,34,12,14,16,18,20,22,38,36,42,44,39,40
]

private def orderCodes003 : Array ℕ := #[
  94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126,77,128,130,132,134,85,136,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,
  78,80,82,84,86,88,90,92,140,138,146,148,142,144,152,150,158,160,154,156,174,176,178,180,182,184,162,164,166,168,170,172,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,190,192,186,188,196,194,210,127,212,214,79,216,198,200,202,204,206,208,220,218,224,93,222,137,
  260,262,264,266,268,270,272,274,276,278,280,282,284,286,288,169,290,181,292,294,296,298,300,302,226,228,230,232,234,236,238,240,233,242,244,246,9,21,11,23,
  33,35,248,250,252,254,256,258,306,304,312,314,308,310,318,316,193,65,320,113,105,334,57,209,336,338,322,324,326,328,330,332,16,18,12,14,22,20,28,30,
  24,26,34,32,0,2,4,6,8,10,40,39,44,42,36,38,62,64,58,60,68,66,74,76,70,72,80,78,46,48,50,52,54,56,88,86,92,90,82,84,
  110,112,106,108,116,114,122,124,118,120,77,126,94,96,98,100
]

private def orderCodes004 : Array ℕ := #[
  102,104,134,132,136,85,128,130,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,156,154,160,158,150,152,168,166,
  172,170,162,164,180,178,184,182,174,176,138,140,142,144,146,148,340,342,344,346,348,335,350,352,354,321,356,358,360,362,364,123,211,75,366,129,368,370,83,223,
  372,374,376,378,380,382,384,386,388,277,390,392,394,396,398,167,400,179,402,404,406,408,410,301,354,321,350,352,358,356,364,123,360,362,75,211,340,342,344,346,
  348,335,370,368,223,83,366,129,388,277,384,386,392,390,398,167,394,396,179,400,372,374,376,378,380,382,408,406,301,410,402,404,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,198,200,202,204,206,208,186,188,190,192,194,196,212,214,210,127,216,79,222,137,218,220,93,224,
  238,240,233,242,244,246,226,228,230,232,234,236,11,23,9,21,35,33,252,254,248,250,258,256,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,276,278,272,274,282,280,288,169
]

private def orderCodes005 : Array ℕ := #[
  284,286,181,290,260,262,264,266,268,270,298,296,302,300,292,294,320,113,316,318,65,193,326,328,322,324,332,330,304,306,308,310,312,314,209,57,338,336,105,334,
  414,412,420,422,416,418,426,424,430,159,428,155,440,442,401,291,444,446,432,434,399,289,436,438,450,448,315,456,452,454,460,458,191,63,355,111,103,349,55,207,
  472,474,462,464,466,327,468,470,155,428,159,430,424,426,289,399,438,436,432,434,291,401,446,444,440,442,412,414,416,418,420,422,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,355,111,458,460,63,191,466,327,462,464,470,468,448,450,452,454,315,456,207,55,474,472,103,349,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,476,478,461,319,480,482,484,486,488,490,475,339,363,121,492,494,
  73,215,496,498,371,135,221,89,500,502,227,239,504,506,507,508,237,247,510,512,3,15,7,19,27,31,514,516,518,520,251,255,522,524,526,528,530,532,534,536,
  393,283,538,540,542,544,439,173,447,185,546,548,550,552,409,299
]

private def orderCodes006 : Array ℕ := #[
  554,556,558,560,307,451,562,483,359,117,197,69,564,566,471,333,568,570,101,347,53,205,572,491,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,461,319,476,478,482,480,363,121,492,494,73,215,484,486,488,490,475,339,498,496,221,89,371,135,522,524,526,528,530,532,534,536,
  393,283,538,540,542,544,439,173,447,185,546,548,550,552,409,299,500,502,227,239,504,506,507,508,237,247,510,512,3,15,7,19,27,31,514,516,518,520,251,255,
  556,554,307,451,558,560,483,562,197,69,359,117,101,347,53,205,572,491,564,566,471,333,568,570,574,576,459,317,578,563,580,582,584,573,473,337,361,119,586,493,
  71,213,588,497,369,133,219,87,459,317,574,576,563,578,361,119,586,493,71,213,580,582,584,573,473,337,497,588,219,87,369,133,590,592,594,596,598,600,602,604,
  385,273,606,535,608,610,433,163,441,175,612,614,616,549,405,295,602,604,385,273,606,535,590,592,594,596,598,600,433,163,608,610,175,441,616,549,612,614,295,405,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0
]

private def orderCodes007 : Array ℕ := #[
  0,0,0,0,0,0,0,0,503,618,229,241,620,509,505,621,235,245,622,511,1,13,5,17,25,29,624,515,626,519,249,253,628,630,632,634,636,638,607,640,
  391,281,642,539,644,646,437,171,445,183,648,617,650,551,407,297,652,654,656,658,660,662,605,664,387,275,641,537,666,668,435,165,443,177,670,613,649,547,403,293,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,672,674,676,678,680,682,655,593,631,525,375,263,661,599,637,531,
  381,269,684,686,419,145,423,149,628,630,632,634,636,638,607,640,391,281,642,539,644,646,437,171,445,183,648,617,650,551,407,297,503,618,229,241,620,509,505,621,
  235,245,622,511,1,13,5,17,25,29,624,515,626,519,249,253,605,664,387,275,641,537,652,654,656,658,660,662,435,165,666,668,177,443,649,547,670,613,293,403,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,655,593,631,525,375,263,672,674,676,678,680,682,637,531,661,599,
  269,381,419,145,684,686,149,423,688,555,690,692,305,449,579,481
]

private def orderCodes008 : Array ℕ := #[
  357,115,195,67,694,696,469,331,698,569,99,345,51,203,585,489,555,688,305,449,690,692,481,579,195,67,357,115,99,345,51,203,585,489,694,696,469,331,698,569,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,675,700,679,702,704,706,653,591,629,523,373,261,663,601,639,533,
  383,271,708,710,417,143,421,147,653,591,629,523,373,261,675,700,679,702,704,706,639,533,663,601,271,383,417,143,708,710,147,421,24,26,28,30,32,34,4,6,
  0,2,10,8,16,18,12,14,22,20,42,44,38,36,40,39,106,108,110,112,114,116,94,96,98,100,102,104,122,124,118,120,77,126,132,134,128,130,136,85,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,62,64,58,60,68,66,74,76,70,72,80,78,46,48,50,52,
  54,56,88,86,92,90,82,84,158,160,152,150,156,154,178,180,174,176,184,182,140,138,146,148,142,144,168,166,172,170,162,164,28,30,24,26,34,32,16,18,
  12,14,22,20,4,6,0,2,10,8,44,42,40,39,38,36
]

private def orderCodes009 : Array ℕ := #[
  110,112,106,108,116,114,122,124,118,120,77,126,94,96,98,100,102,104,134,132,136,85,128,130,62,64,58,60,68,66,74,76,70,72,80,78,46,48,50,52,
  54,56,88,86,92,90,82,84,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,160,158,156,154,152,150,180,178,
  184,182,174,176,168,166,172,170,162,164,140,138,146,148,142,144,350,352,354,321,356,358,340,342,344,346,348,335,364,123,360,362,75,211,368,370,366,129,223,83,
  354,321,350,352,358,356,364,123,360,362,75,211,340,342,344,346,348,335,370,368,223,83,366,129,372,374,376,378,380,382,384,386,388,277,390,392,394,396,398,167,
  400,179,402,404,406,408,410,301,384,386,388,277,390,392,372,374,376,378,380,382,398,167,394,396,179,400,406,408,402,404,301,410,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  190,192,186,188,196,194,210,127,212,214,79,216,198,200,202,204
]

private def orderCodes010 : Array ℕ := #[
  206,208,220,218,224,93,222,137,260,262,264,266,268,270,272,274,276,278,280,282,284,286,288,169,290,181,292,294,296,298,300,302,226,228,230,232,234,236,238,240,
  233,242,244,246,9,21,11,23,33,35,248,250,252,254,256,258,306,304,312,314,308,310,318,316,193,65,320,113,105,334,57,209,336,338,322,324,326,328,330,332,
  190,192,186,188,196,194,210,127,212,214,79,216,198,200,202,204,206,208,220,218,224,93,222,137,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,272,274,276,278,280,282,260,262,264,266,268,270,288,169,284,286,181,290,296,298,292,294,302,300,238,240,233,242,244,246,226,228,
  230,232,234,236,11,23,9,21,35,33,252,254,248,250,258,256,318,316,193,65,320,113,306,304,312,314,308,310,57,209,105,334,338,336,326,328,322,324,332,330,
  430,159,426,424,155,428,401,291,440,442,446,444,414,412,420,422,416,418,289,399,438,436,432,434,159,430,155,428,426,424,291,401,446,444,440,442,289,399,438,436,
  432,434,414,412,420,422,416,418,0,0,0,0,0,0,0,0
]

private def orderCodes011 : Array ℕ := #[
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,450,448,315,456,452,454,460,458,191,63,355,111,103,349,55,207,472,474,462,464,466,327,468,470,
  460,458,191,63,355,111,450,448,315,456,452,454,55,207,103,349,474,472,466,327,462,464,470,468,484,486,488,490,475,339,476,478,461,319,480,482,492,494,363,121,
  215,73,371,135,496,498,89,221,507,508,237,247,510,512,500,502,227,239,504,506,7,19,3,15,31,27,518,520,514,516,255,251,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,393,283,534,536,540,538,439,173,542,544,185,447,522,524,526,528,530,532,552,550,299,409,546,548,
  359,117,562,483,69,197,471,333,564,566,570,568,554,556,558,560,307,451,205,53,491,572,101,347,580,582,584,573,473,337,574,576,459,317,578,563,586,493,361,119,
  213,71,369,133,588,497,87,219,590,592,594,596,598,600,602,604,385,273,606,535,608,610,433,163,441,175,612,614,616,549,405,295,459,317,574,576,563,578,361,119,
  586,493,71,213,580,582,584,573,473,337,497,588,219,87,369,133
]

private def orderCodes012 : Array ℕ := #[
  385,273,602,604,535,606,433,163,608,610,175,441,590,592,594,596,598,600,549,616,295,405,612,614,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,505,621,235,245,622,511,503,618,229,241,620,509,5,17,1,13,29,25,626,519,624,515,253,249,652,654,656,658,660,662,605,664,
  387,275,641,537,666,668,435,165,443,177,670,613,649,547,403,293,628,630,632,634,636,638,607,640,391,281,642,539,644,646,437,171,445,183,648,617,650,551,407,297,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,676,678,672,674,682,680,661,599,637,531,381,269,655,593,631,525,
  375,263,686,684,423,149,419,145,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,461,319,476,478,482,480,363,121,
  492,494,73,215,484,486,488,490,475,339,498,496,221,89,371,135,522,524,526,528,530,532,534,536,393,283,538,540,542,544,439,173,447,185,546,548,550,552,409,299,
  500,502,227,239,504,506,507,508,237,247,510,512,3,15,7,19
]

private def orderCodes013 : Array ℕ := #[
  27,31,514,516,518,520,251,255,556,554,307,451,558,560,483,562,197,69,359,117,101,347,53,205,572,491,564,566,471,333,568,570,391,281,607,640,539,642,437,171,
  644,646,183,445,628,630,632,634,636,638,551,650,297,407,648,617,387,275,605,664,537,641,435,165,666,668,177,443,652,654,656,658,660,662,547,649,293,403,670,613,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,503,618,229,241,620,509,505,621,235,245,622,511,1,13,5,17,
  25,29,624,515,626,519,249,253,525,631,263,375,655,593,531,637,269,381,661,599,145,419,149,423,684,686,672,674,676,678,680,682,357,115,579,481,67,195,469,331,
  694,696,569,698,688,555,690,692,305,449,203,51,489,585,99,345,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  679,702,675,700,706,704,663,601,639,533,383,271,653,591,629,523,373,261,710,708,421,147,417,143,555,688,305,449,690,692,481,579,195,67,357,115,99,345,51,203,
  585,489,694,696,469,331,698,569,523,629,261,373,653,591,533,639
]

private def orderCodes014 : Array ℕ := #[
  271,383,663,601,143,417,147,421,708,710,675,700,679,702,704,706,580,582,584,573,473,337,574,576,459,317,578,563,586,493,361,119,213,71,369,133,588,497,87,219,
  590,592,594,596,598,600,602,604,385,273,606,535,608,610,433,163,441,175,612,614,616,549,405,295,459,317,574,576,563,578,361,119,586,493,71,213,580,582,584,573,
  473,337,497,588,219,87,369,133,385,273,602,604,535,606,433,163,608,610,175,441,590,592,594,596,598,600,549,616,295,405,612,614,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,484,486,488,490,475,339,476,478,461,319,480,482,492,494,363,121,215,73,371,135,496,498,89,221,
  507,508,237,247,510,512,500,502,227,239,504,506,7,19,3,15,31,27,518,520,514,516,255,251,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,393,283,534,536,540,538,439,173,542,544,185,447,522,524,526,528,530,532,552,550,299,409,546,548,359,117,562,483,69,197,471,333,
  564,566,570,568,554,556,558,560,307,451,205,53,491,572,101,347
]

private def orderCodes015 : Array ℕ := #[
  652,654,656,658,660,662,605,664,387,275,641,537,666,668,435,165,443,177,670,613,649,547,403,293,505,621,235,245,622,511,503,618,229,241,620,509,5,17,1,13,
  29,25,626,519,624,515,253,249,607,640,391,281,642,539,628,630,632,634,636,638,437,171,644,646,183,445,650,551,648,617,297,407,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,661,599,637,531,381,269,676,678,672,674,682,680,631,525,655,593,263,375,423,149,686,684,145,419,
  461,319,476,478,482,480,363,121,492,494,73,215,484,486,488,490,475,339,498,496,221,89,371,135,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,534,536,393,283,538,540,522,524,526,528,530,532,439,173,542,544,185,447,550,552,546,548,299,409,507,508,237,247,510,512,500,502,
  227,239,504,506,7,19,3,15,31,27,518,520,514,516,255,251,483,562,197,69,359,117,556,554,307,451,558,560,53,205,101,347,491,572,471,333,564,566,570,568,
  387,275,605,664,537,641,435,165,666,668,177,443,652,654,656,658
]

private def orderCodes016 : Array ℕ := #[
  660,662,547,649,293,403,670,613,391,281,607,640,539,642,437,171,644,646,183,445,628,630,632,634,636,638,551,650,297,407,648,617,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,505,621,235,245,622,511,503,618,229,241,620,509,5,17,1,13,29,25,626,519,624,515,253,249,
  531,637,269,381,661,599,525,631,263,375,655,593,149,423,145,419,686,684,676,678,672,674,682,680,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,357,115,579,481,67,195,469,331,694,696,569,698,688,555,690,692,305,449,203,51,489,585,99,345,663,601,639,533,383,271,679,702,
  675,700,706,704,629,523,653,591,261,373,421,147,710,708,143,417,481,579,195,67,357,115,555,688,305,449,690,692,51,203,99,345,489,585,469,331,694,696,569,698,
  533,639,271,383,663,601,523,629,261,373,653,591,147,421,143,417,710,708,679,702,675,700,706,704,712,714,709,685,711,687,716,718,425,151,427,153,609,667,395,285,
  645,543,611,669,397,287,647,545,693,561,720,722,311,455,575,477
]

private def orderCodes017 : Array ℕ := #[
  351,107,187,59,724,726,463,323,695,565,97,343,49,201,583,487,425,151,716,718,153,427,395,285,609,667,543,645,712,714,709,685,711,687,287,397,545,647,611,669,
  351,107,575,477,59,187,463,323,724,726,565,695,693,561,720,722,311,455,201,49,487,583,97,343,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,714,712,711,687,709,685,718,716,427,153,425,151,611,669,397,287,647,545,609,667,395,285,645,543,561,693,311,455,720,722,477,575,
  187,59,351,107,97,343,49,201,583,487,724,726,463,323,695,565,151,425,153,427,716,718,285,395,543,645,609,667,287,397,545,647,611,669,712,714,709,685,711,687,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,351,107,575,477,59,187,463,323,724,726,565,695,693,561,720,722,
  311,455,201,49,487,583,97,343,691,559,728,721,309,453,577,479,353,109,189,61,727,730,465,325,697,567,95,341,47,199,581,485,559,691,309,453,728,721,479,577,
  189,61,353,109,95,341,47,199,581,485,727,730,465,325,697,567
]

private def orderCodes018 : Array ℕ := #[
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,681,705,683,707,732,734,657,595,633,527,377,265,659,597,635,529,
  379,267,713,715,413,139,415,141,657,595,633,527,377,265,681,705,683,707,732,734,635,529,659,597,267,379,413,139,713,715,141,415,427,153,718,716,151,425,397,287,
  611,669,545,647,714,712,711,687,709,685,285,395,543,645,609,667,153,427,151,425,718,716,287,397,545,647,611,669,285,395,543,645,609,667,714,712,711,687,709,685,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,561,693,311,455,720,722,477,575,187,59,351,107,97,343,49,201,
  583,487,724,726,463,323,695,565,477,575,187,59,351,107,561,693,311,455,720,722,49,201,97,343,487,583,463,323,724,726,565,695,353,109,577,479,61,189,465,325,
  727,730,567,697,691,559,728,721,309,453,199,47,485,581,95,341,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  683,707,681,705,734,732,659,597,635,529,379,267,657,595,633,527
]

private def orderCodes019 : Array ℕ := #[
  377,265,715,713,415,141,413,139,559,691,309,453,728,721,479,577,189,61,353,109,95,341,47,199,581,485,727,730,465,325,697,567,527,633,265,377,657,595,529,635,
  267,379,659,597,139,413,141,415,713,715,681,705,683,707,732,734,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  353,109,577,479,61,189,465,325,727,730,567,697,691,559,728,721,309,453,199,47,485,581,95,341,659,597,635,529,379,267,683,707,681,705,734,732,633,527,657,595,
  265,377,415,141,715,713,139,413,479,577,189,61,353,109,559,691,309,453,728,721,47,199,95,341,485,581,465,325,727,730,567,697,529,635,267,379,659,597,527,633,
  265,377,657,595,141,415,139,413,715,713,683,707,681,705,734,732,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  228,226,234,236,230,232,240,238,244,246,233,242,248,250,252,254,256,258,9,21,11,23,33,35,188,186,194,196,190,192,200,198,206,208,202,204,218,220,222,137,
  224,93,210,127,212,214,79,216,308,310,304,306,314,312,322,324
]

def chartCodes : OrderCodes := #[
  orderCodes000,orderCodes001,orderCodes002,orderCodes003,orderCodes004,orderCodes005,orderCodes006,orderCodes007,
  orderCodes008,orderCodes009,orderCodes010,orderCodes011,orderCodes012,orderCodes013,orderCodes014,orderCodes015,
  orderCodes016,orderCodes017,orderCodes018,orderCodes019
]

end Conjectures.CubePath

namespace Conjectures.CubePath


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem canonical_origin : ∀ a b c d : Fin 8, a=0 ∨ canonicalPrefix a b c d=false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedPrefix0 : ∀ c d : Fin 8, prefixCheck charts chartCodes 0 0 c d=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedPrefix1 : ∀ c d : Fin 8, prefixCheck charts chartCodes 0 1 c d=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedPrefix2 : ∀ c d : Fin 8, prefixCheck charts chartCodes 0 2 c d=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedPrefix3 : ∀ c d : Fin 8, prefixCheck charts chartCodes 0 3 c d=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedPrefix4 : ∀ c d : Fin 8, prefixCheck charts chartCodes 0 4 c d=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedPrefix5 : ∀ c d : Fin 8, prefixCheck charts chartCodes 0 5 c d=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedPrefix6 : ∀ c d : Fin 8, prefixCheck charts chartCodes 0 6 c d=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedPrefix7 : ∀ c d : Fin 8, prefixCheck charts chartCodes 0 7 c d=true := by decide +kernel

theorem checkedPrefixes : ∀ a b c d : Fin 8, prefixCheck charts chartCodes a b c d=true := by
  intro a b c d
  rcases canonical_origin a b c d with h|h
  · subst a
    fin_cases b
    · exact checkedPrefix0 c d
    · exact checkedPrefix1 c d
    · exact checkedPrefix2 c d
    · exact checkedPrefix3 c d
    · exact checkedPrefix4 c d
    · exact checkedPrefix5 c d
    · exact checkedPrefix6 c d
    · exact checkedPrefix7 c d
  · simp [prefixCheck,h]

end Conjectures.CubePath

namespace Conjectures.CubePath

private abbrev L := Trace.leaf
private abbrev A := Trace.analytic
private abbrev B := Trace.split

private def tree135 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B A (B L (B (B A L) L))) L)) (B L (B (B
   (B L (B L L)) (B L L)) (B L L)))) (B L L)) (B (B A (B (B (B (B (B (B (B L (B (B A L) L)) (B L (B L L))) (B (B L L)
   (B L L))) (B (B A (B (B (B (B L L) (B L L)) L) (B (B A (B L L)) (B A L)))) (B A (B L (B L L))))) (B (B (B (B L L) (B
   L L)) (B L L)) (B (B (B (B (B L L) L) (B (B (B L L) (B L L)) (B L L))) (B (B L L) (B (B L L) L))) (B (B L L) (B L
   L))))) (B (B L (B (B A L) L)) (B L (B (B (B L L) (B L L)) L)))) (B (B A (B (B (B (B (B (B (B L L) (B L L)) (B (B L
   L) L)) (B (B A (B L L)) (B A L))) (B (B (B (B L L) L) (B L L)) (B (B (B L L) L) (B L L)))) (B (B (B L L) (B L L)) (B
   L L))) (B (B A (B (B (B L L) L) (B L L))) (B A (B L L))))) (B A (B (B (B (B L L) (B L L)) (B L L)) (B (B A (B L L))
   (B A L))))))) (B A (B (B (B L (B L L)) L) (B (B A (B L L)) (B A L)))))) (B (B (B (B L (B (B (B L L) L) L)) (B L (B
   (B L L) L))) (B L L)) (B (B (B (B (B (B (B (B (B L L) L) (B L L)) (B (B (B L (B L L)) (B L L)) (B (B L L) (B L L))))
   (B (B L L) (B (B (B L L) L) (B L L)))) (B (B L (B (B L L) L)) (B L (B (B L L) L)))) (B (B (B (B (B (B (B (B L L) L)
   (B L L)) (B L L)) (B (B L L) (B L L))) (B (B (B (B L L) L) (B L L)) (B (B L L) (B L L)))) (B (B (B (B L L) (B L L))
   (B (B L L) L)) (B (B (B L L) L) (B L L)))) (B (B (B (B (B L L) L) (B L L)) (B (B L L) L)) (B (B (B L L) L) (B L
   L))))) (B (B (B (B L (B L L)) (B L L)) (B (B L L) (B L L))) (B (B (B (B L L) L) (B L L)) (B (B L L) (B L L))))) (B
   (B (B (B (B L L) (B L L)) (B L L)) (B (B (B L L) (B L L)) (B L (B L L)))) (B (B (B (B L L) L) (B L L)) (B (B (B L L)
   (B L L)) (B L L))))))) (B (B L (B (B A (B L L)) L)) (B L (B (B (B L L) (B L L)) (B L L))))) (B (B (B (B (B (B (B (B
   (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) L) (B L L)) (B (B L L) L)) L) (B (B (B L L) (B L L)) L)) (B (B (B
   (B (B L L) L) (B L L)) L) (B (B (B L L) (B L L)) L))) L) (B (B (B (B (B (B L L) (B L L)) L) (B (B L L) L)) (B (B (B
   L L) L) (B L L))) L)) (B (B (B (B (B (B (B L L) (B L L)) L) (B (B (B L L) (B L L)) L)) (B (B (B (B L L) (B L L)) L)
   (B (B L L) L))) L) (B (B (B (B (B L L) L) L) (B (B L L) L)) L))) L) (B (B (B (B (B (B L L) (B L L)) L) (B (B (B L L)
   L) L)) (B (B (B (B L L) (B L L)) L) (B (B L L) L))) L)) (B (B (B (B (B (B (B (B (B (B L L) L) L) (B (B L L) L)) (B
   (B (B L L) L) (B L L))) L) (B (B (B L L) (B L L)) L)) (B (B (B (B (B L L) L) (B (B L L) L)) L) (B (B (B L L) (B L
   L)) L))) L) (B (B (B (B (B (B L L) L) L) (B L L)) (B (B (B L L) L) L)) L))) L) (B (B (B (B (B (B (B L L) L) (B L L))
   L) (B (B L L) L)) (B (B (B (B L L) (B L L)) L) (B L L))) L)) (B (B (B (B (B (B (B (B (B (B L L) (B L L)) L) (B (B (B
   L L) L) L)) (B (B (B (B L L) (B L L)) L) (B (B L L) L))) (B L L)) (B (B (B (B L L) L) (B L L)) L)) (B (B (B (B (B (B
   L L) L) (B L L)) (B (B L L) L)) (B L L)) (B (B (B L L) (B L L)) L))) (B (B L L) (B L L))) (B (B (B (B (B (B L L) L)
   L) L) (B (B L L) L)) (B L L)))) (B L (B L L))) (B (B (B (B (B (B L L) (B L L)) L) L) (B (B (B L L) L) L)) (B L L)))
   (B (B (B (B (B (B (B (B (B (B L L) (B L L)) (B L L)) (B (B L L) L)) (B (B (B (B L L) L) L) (B L L))) (B (B L L) (B L
   L))) (B (B (B L L) (B L L)) (B L L))) (B (B (B (B (B L L) L) (B L L)) (B (B L L) (B L L))) (B (B L L) L))) (B (B (B
   (B L L) L) L) (B (B (B L L) L) L))) (B (B (B (B L L) L) (B L L)) (B L L)))) (B (B L L) (B (B (B L (B L L)) L) (B L
   L)))) (B (B (B (B (B L L) L) L) (B L L)) (B L L))) (B (B (B (B (B (B (B (B (B (B L L) L) (B L L)) L) (B (B L L) L))
   (B (B (B L L) L) (B L L))) (B (B L L) L)) (B (B (B (B L L) L) (B L L)) L)) (B (B (B (B (B L L) L) (B L L)) L) (B (B
   (B L L) L) L))) (B (B L L) L))) (B (B (B (B L L) L) L) (B (B (B (B L L) (B L L)) (B L L)) L)))) (B (B (B (B (B (B (B
   L L) L) (B L L)) (B (B (B (B (B (B L L) L) (B L L)) (B (B L L) (B L L))) (B L L)) (B (B (B (B L L) L) (B (B L L) L))
   (B L L)))) (B L L)) (B (B L (B (B (B L L) (B L L)) (B L L))) (B L L))) (B (B (B (B (B (B L L) L) (B (B L L) L)) L)
   L) (B (B (B (B L L) L) L) L)))) (B (B (B (B L (B L L)) L) (B (B L (B L L)) (B L L))) (B (B (B (B L (B (B L L) L)) (B
   L L)) (B L (B L L))) (B (B (B L L) L) (B L L))))) (B (B (B (B (B L L) L) L) L) (B L L))) (B (B (B (B (B (B (B L L)
   L) (B (B L L) L)) L) L) (B (B (B (B (B L L) L) (B (B L L) L)) L) L)) L)) (B (B (B (B (B L L) (B (B (B L (B L L)) L)
   L)) (B L (B L L))) L) (B (B (B (B L L) L) (B (B L L) L)) L))) L) L) (B (B (B (B (B (B (B L L) L) L) (B (B (B L L) L)
   L)) (B L (B L L))) L) L)) L) L) (B (B (B (B (B (B (B L L) L) L) L) (B L L)) L) L)) L) L) (B (B (B (B (B L L) L) L)
   L) L)) L) L) (B (B (B (B (B L L) L) L) L) L))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart135 : Certified chart135 :=
  inspect_sound chart135 tree135 .x initial (by decide +kernel)

end Conjectures.CubePath

namespace Conjectures.CubePath


private def tree009 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart009 : Certified chart009 :=
  inspect_sound chart009 tree009 .x initial (by decide +kernel)

private def tree029 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart029 : Certified chart029 :=
  inspect_sound chart029 tree029 .x initial (by decide +kernel)

private def tree040 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart040 : Certified chart040 :=
  inspect_sound chart040 tree040 .x initial (by decide +kernel)

private def tree066 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L L) L) L)) (B L L)) L) (B L (B (B L L) L))) (B (B L L)
   L)) L) L) (B L L)) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart066 : Certified chart066 :=
  inspect_sound chart066 tree066 .x initial (by decide +kernel)

private def tree068 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart068 : Certified chart068 :=
  inspect_sound chart068 tree068 .x initial (by decide +kernel)

private def tree071 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) L) L) L) L) L) L) L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart071 : Certified chart071 :=
  inspect_sound chart071 tree071 .x initial (by decide +kernel)

private def tree082 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart082 : Certified chart082 :=
  inspect_sound chart082 tree082 .x initial (by decide +kernel)

private def tree098 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L (B L L)) L) L)) L) L) (B (B (B (B (B L L) (B L L)) (B L
   L)) L) L)) L) L) (B (B (B (B (B L L) L) (B L L)) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L)) L) L) (B (B (B (B (B
   L L) L) L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart098 : Certified chart098 :=
  inspect_sound chart098 tree098 .x initial (by decide +kernel)

private def tree101 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart101 : Certified chart101 :=
  inspect_sound chart101 tree101 .x initial (by decide +kernel)

private def tree113 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) L) L) (B L L)) L) L) (B L L)) L) L) L) L) L) L) L) L) L)
   L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart113 : Certified chart113 :=
  inspect_sound chart113 tree113 .x initial (by decide +kernel)

private def tree120 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart120 : Certified chart120 :=
  inspect_sound chart120 tree120 .x initial (by decide +kernel)

private def tree141 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart141 : Certified chart141 :=
  inspect_sound chart141 tree141 .x initial (by decide +kernel)

private def tree153 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L (B L L)) L) L)) L) L) (B (B (B (B (B (B (B L L) L) L)
   L) (B L L)) (B (B L L) L)) L)) (B L (B L L))) L) (B (B (B (B L L) L) L) L)) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart153 : Certified chart153 :=
  inspect_sound chart153 tree153 .x initial (by decide +kernel)

private def tree155 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L (B L L)) L) L)) L) L) (B (B (B (B L L) L) L) L)) (B L L)) L) L)
   L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart155 : Certified chart155 :=
  inspect_sound chart155 tree155 .x initial (by decide +kernel)

private def tree170 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart170 : Certified chart170 :=
  inspect_sound chart170 tree170 .x initial (by decide +kernel)

private def tree187 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart187 : Certified chart187 :=
  inspect_sound chart187 tree187 .x initial (by decide +kernel)

private def tree197 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart197 : Certified chart197 :=
  inspect_sound chart197 tree197 .x initial (by decide +kernel)

private def tree208 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart208 : Certified chart208 :=
  inspect_sound chart208 tree208 .x initial (by decide +kernel)

private def tree226 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart226 : Certified chart226 :=
  inspect_sound chart226 tree226 .x initial (by decide +kernel)

private def tree245 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart245 : Certified chart245 :=
  inspect_sound chart245 tree245 .x initial (by decide +kernel)

private def tree264 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart264 : Certified chart264 :=
  inspect_sound chart264 tree264 .x initial (by decide +kernel)

private def tree275 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart275 : Certified chart275 :=
  inspect_sound chart275 tree275 .x initial (by decide +kernel)

private def tree285 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart285 : Certified chart285 :=
  inspect_sound chart285 tree285 .x initial (by decide +kernel)

private def tree292 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) L) L) L) L) L) L) L) L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart292 : Certified chart292 :=
  inspect_sound chart292 tree292 .x initial (by decide +kernel)

private def tree306 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart306 : Certified chart306 :=
  inspect_sound chart306 tree306 .x initial (by decide +kernel)

private def tree317 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart317 : Certified chart317 :=
  inspect_sound chart317 tree317 .x initial (by decide +kernel)

private def tree332 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) (B L L)) (B (B L L) (B L L))) (B (B (B L L)
   L) (B (B (B (B (B L L) (B L L)) (B (B L L) (B L L))) (B L (B (B L L) L))) (B (B (B L L) (B (B L L) (B L L))) L))))
   (B (B (B (B L L) L) (B (B L L) (B L L))) L)) (B (B (B (B L (B L L)) (B L (B L L))) (B (B (B (B (B (B L L) (B L L))
   (B (B L L) (B L (B L L)))) (B (B (B (B (B L L) (B L L)) L) (B (B L (B L L)) L)) (B (B (B (B L L) (B L L)) (B L (B L
   L))) (B (B (B L L) (B L L)) L)))) (B (B (B (B L L) (B L L)) (B (B L (B L L)) (B L L))) (B L (B (B L L) L)))) (B (B
   (B (B (B L L) (B L (B L L))) (B (B L L) (B L L))) (B (B (B (B (B L (B L L)) (B L (B L L))) (B (B L L) (B (B L L)
   L))) (B (B (B (B L L) L) (B (B L L) (B L L))) L)) (B (B (B (B L (B L L)) (B L (B L L))) (B (B (B L L) L) (B (B L L)
   L))) (B (B (B (B L L) (B L L)) (B (B L L) (B L L))) L)))) (B (B (B (B L (B L L)) (B L (B L L))) (B (B L (B L L)) (B
   L (B L L)))) (B (B (B L L) L) (B (B (B L L) L) L)))))) (B (B (B (B L L) (B L L)) (B (B L L) (B L L))) (B (B (B (B (B
   L L) (B (B L L) L)) L) L) (B (B (B (B (B L L) L) (B (B L L) L)) L) (B L L)))))) (B L (B (B (B L (B (B (B L L) L) L))
   L) L))) (B (B (B (B L L) L) (B (B L L) (B L L))) L)) (B (B (B (B (B (B (B L L) (B L L)) (B (B (B (B (B (B L L) (B L
   L)) (B (B L L) (B L L))) (B (B (B (B (B L L) (B L L)) (B (B (B L L) L) (B (B L L) L))) (B (B (B L L) (B L L)) L)) (B
   (B (B (B L L) (B L L)) (B (B L L) (B L L))) (B (B (B L L) (B L L)) L)))) (B (B (B (B L L) (B L L)) (B (B L L) (B L
   L))) (B (B (B L L) L) (B (B L L) L)))) (B (B (B (B L (B L L)) (B L L)) (B (B (B (B L L) (B L L)) (B (B (B L L) (B L
   L)) L)) (B (B L L) (B L L)))) (B (B (B (B L L) (B L L)) (B L L)) (B (B (B L L) L) (B L L)))))) (B (B (B (B L L) (B L
   L)) (B L L)) (B (B (B (B (B (B L L) L) (B L L)) L) (B L L)) (B (B (B (B L L) L) L) (B L L))))) (B (B (B (B L L) L)
   (B (B (B (B (B L L) L) (B (B (B L L) L) (B L L))) (B (B (B L L) (B L L)) L)) (B (B L (B (B L L) L)) (B L L)))) (B (B
   (B L L) (B L L)) (B (B (B L L) L) (B L L))))) (B (B (B (B (B (B (B L L) L) L) (B (B (B L L) L) L)) L) L) (B (B (B (B
   L L) (B L L)) L) L))) (B (B (B (B L L) (B L L)) (B (B L L) (B L L))) L))) L) (B (B (B (B L L) L) (B (B L L) L)) L))
   (B (B (B (B (B (B (B (B L (B (B (B L L) L) (B L L))) (B L L)) (B (B L L) (B L L))) (B (B (B L L) L) (B L L))) (B (B
   (B (B L L) L) (B L L)) L)) (B (B (B (B L L) L) L) (B L L))) L) (B (B (B (B L L) L) (B (B L L) L)) L))) L) L) (B (B
   (B (B (B (B (B L L) L) L) (B (B (B L L) L) L)) (B L L)) L) L)) L) L) (B (B (B (B L L) L) L) L)) L) L) (B L L)) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart332 : Certified chart332 :=
  inspect_sound chart332 tree332 .x initial (by decide +kernel)

private def tree333 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B L L) L)) (B (B (B (B L L) L) (B L L)) L)) (B L (B L (B (B L
   L) L)))) (B L (B (B L L) (B L L)))) (B (B L (B (B L L) L)) L)) (B (B L (B (B L (B L L)) L)) (B (B (B (B L L) L) L)
   L))) L) (B L L)) (B (B (B (B L (B L L)) L) L) (B L L))) L) L) (B L L)) L) L) (B L L)) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart333 : Certified chart333 :=
  inspect_sound chart333 tree333 .x initial (by decide +kernel)

private def tree337 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart337 : Certified chart337 :=
  inspect_sound chart337 tree337 .x initial (by decide +kernel)

private def tree346 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart346 : Certified chart346 :=
  inspect_sound chart346 tree346 .x initial (by decide +kernel)

private def tree360 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) (B L L)) (B L (B L L))) L) (B (B (B L L) (B L L)) L)) (B
   (B (B L L) L) (B L L))) (B L L)) (B (B (B (B (B L L) L) L) L) L)) L) L) (B (B (B (B L L) L) L) L)) L) L) L) L) L) L)
   L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart360 : Certified chart360 :=
  inspect_sound chart360 tree360 .x initial (by decide +kernel)

end Conjectures.CubePath

namespace Conjectures.CubePath


private def tree008 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart008 : Certified chart008 :=
  inspect_sound chart008 tree008 .x initial (by decide +kernel)

private def tree027 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart027 : Certified chart027 :=
  inspect_sound chart027 tree027 .x initial (by decide +kernel)

private def tree039 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart039 : Certified chart039 :=
  inspect_sound chart039 tree039 .x initial (by decide +kernel)

private def tree051 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L L) (B L L)) (B L L))) (B L (B L L))) (B L L)) (B (B (B
   (B L L) L) L) L)) (B (B (B (B L L) L) L) L)) L) L) (B (B (B (B L L) L) L) L)) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart051 : Certified chart051 :=
  inspect_sound chart051 tree051 .x initial (by decide +kernel)

private def tree052 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) L) (B (B L L) L)) L) L) L) L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart052 : Certified chart052 :=
  inspect_sound chart052 tree052 .x initial (by decide +kernel)

private def tree067 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart067 : Certified chart067 :=
  inspect_sound chart067 tree067 .x initial (by decide +kernel)

private def tree081 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart081 : Certified chart081 :=
  inspect_sound chart081 tree081 .x initial (by decide +kernel)

private def tree093 : Trace :=
  (B (B (B (B (B (B (B (B (B (B L (B L L)) L) L) (B (B (B (B L L) L) L) L)) L) L) (B (B (B (B L L) L) L) L)) L) L) (B (B
   (B (B L L) L) L) L))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart093 : Certified chart093 :=
  inspect_sound chart093 tree093 .x initial (by decide +kernel)

private def tree100 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart100 : Certified chart100 :=
  inspect_sound chart100 tree100 .x initial (by decide +kernel)

private def tree105 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L (B L L)) L) L)) L) L) (B (B (B (B (B L L) (B L L)) (B L L)) L) (B L
   L))) L) L) (B (B (B (B (B L L) L) L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L)) L) L) (B (B (B (B (B L L) L) L)
   L) L))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart105 : Certified chart105 :=
  inspect_sound chart105 tree105 .x initial (by decide +kernel)

private def tree109 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L (B L L)) L) L)) L) L) (B (B (B (B L (B L L)) (B L L)) L)
   (B L L))) L) L) (B (B (B (B L L) L) L) L)) L) L) (B (B (B (B L L) L) L) L)) L) L) (B (B (B (B L L) L) L) L)) L) L)
   (B (B (B (B L L) L) L) L))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart109 : Certified chart109 :=
  inspect_sound chart109 tree109 .x initial (by decide +kernel)

private def tree119 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart119 : Certified chart119 :=
  inspect_sound chart119 tree119 .x initial (by decide +kernel)

private def tree136 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L (B L (B L L))) L) (B (B L (B (B L L) L)) L))) L) (B (B L
   (B (B L L) L)) L)) (B (B (B (B (B L L) (B L L)) (B L L)) L) (B (B (B (B L L) L) (B L L)) L))) L) (B (B (B (B L L) L)
   (B (B L L) L)) L)) (B (B (B (B (B L L) (B L (B L L))) (B L L)) L) (B L L))) L) L) (B (B (B (B (B L L) L) L) L) L))
   L) L) (B (B (B (B (B L L) L) L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart136 : Certified chart136 :=
  inspect_sound chart136 tree136 .x initial (by decide +kernel)

private def tree139 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart139 : Certified chart139 :=
  inspect_sound chart139 tree139 .x initial (by decide +kernel)

private def tree140 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L (B (B L (B L L)) L))) L) (B (B L (B (B L L) L)) L)) (B (B (B (B
   (B L L) (B L L)) (B L L)) L) (B (B (B (B L L) L) L) L))) L) (B (B (B (B L L) L) (B (B L L) L)) L)) (B (B (B (B (B L
   L) (B L (B L L))) (B L L)) L) (B L L))) L) L) (B (B (B (B (B L L) L) L) L) L)) L) L) (B (B (B (B (B L L) L) L) L)
   L)) L) L) (B (B (B (B (B L L) L) L) L) L))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart140 : Certified chart140 :=
  inspect_sound chart140 tree140 .x initial (by decide +kernel)

private def tree145 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L (B L L))) L) (B (B L (B (B L L) (B L L))) L))
   (B (B (B (B L (B L L)) L) L) (B (B (B (B L L) (B L L)) L) (B L L)))) L) (B (B (B (B (B L (B (B L L) L)) L) (B L L))
   (B (B (B (B (B L L) L) L) (B L (B L (B L L)))) (B L (B L (B (B L L) (B L L)))))) L)) (B (B (B (B (B L L) (B L (B (B
   L (B L L)) L))) L) (B L (B L (B L L)))) (B (B (B (B L (B (B (B L L) (B L L)) (B L L))) (B L (B (B (B L L) (B L L))
   L))) L) (B (B L (B (B L L) L)) (B (B (B L L) L) (B (B (B L (B L L)) (B L L)) L)))))) L) (B (B (B (B (B (B (B L L) L)
   (B (B L (B (B (B L L) L) L)) L)) (B L (B L (B L L)))) (B L L)) (B (B L (B (B (B (B L (B L (B L L))) L) (B (B L L)
   L)) (B (B (B (B (B L L) (B L L)) L) L) (B L (B L L))))) (B L (B (B (B L L) L) (B (B L L) L))))) (B L (B L L)))) (B
   (B (B (B (B L (B (B L L) L)) (B L (B (B (B L L) (B L (B L L))) L))) L) (B (B L L) (B L (B (B L L) L)))) (B (B (B (B
   L (B (B (B L (B L L)) (B L (B L L))) L)) (B L (B (B L L) L))) L) (B (B (B (B L (B L (B L L))) L) (B (B L L) L)) (B
   (B (B (B (B L L) L) L) L) (B (B L L) L)))))) L) (B (B (B (B L L) L) (B (B L (B (B L L) (B (B L L) L))) L)) L)) (B (B
   (B (B (B L (B (B L L) L)) (B L (B (B (B L L) (B L L)) L))) L) (B (B L L) (B L L))) (B (B (B (B L L) L) L) (B L (B L
   L))))) L) (B L L)) (B (B (B (B (B L L) (B L L)) L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L)) L) L) (B (B (B (B
   (B L L) L) L) L) L))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart145 : Certified chart145 :=
  inspect_sound chart145 tree145 .x initial (by decide +kernel)

private def tree159 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L (B L L)) L) L)) L) L) (B (B (B (B (B (B (B L (B (B L L)
   L)) L) L) (B (B L (B (B L L) L)) L)) (B L (B L L))) (B (B L L) L)) (B (B L (B (B L L) L)) L))) (B L (B L L))) L) (B
   (B (B (B L (B L L)) L) L) (B (B (B (B L L) L) L) L))) L) L) (B L L)) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart159 : Certified chart159 :=
  inspect_sound chart159 tree159 .x initial (by decide +kernel)

private def tree236 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) L) L) L) (B L L)) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart236 : Certified chart236 :=
  inspect_sound chart236 tree236 .x initial (by decide +kernel)

private def tree250 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L L)) (B L (B L L))) (B (B (B L (B L L)) (B L
   L)) (B L L))) (B (B (B L L) L) (B L L))) L) (B (B (B (B (B (B (B L L) L) L) L) (B L L)) (B (B L L) L)) L)) (B (B L
   L) (B L L))) L) (B (B (B (B (B (B (B L L) L) L) L) L) L) L)) (B L L)) L) L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart250 : Certified chart250 :=
  inspect_sound chart250 tree250 .x initial (by decide +kernel)

private def tree298 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L L)) (B L L)) (B (B L L) L)) L) L) (B (B (B (B (B L L) L) L)
   L) L)) L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart298 : Certified chart298 :=
  inspect_sound chart298 tree298 .x initial (by decide +kernel)

private def tree303 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) L) L) L) L) L) L) L) L) L) L) L) L) L) L) L)
   L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart303 : Certified chart303 :=
  inspect_sound chart303 tree303 .x initial (by decide +kernel)

private def tree307 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) L) L) L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart307 : Certified chart307 :=
  inspect_sound chart307 tree307 .x initial (by decide +kernel)

end Conjectures.CubePath

namespace Conjectures.CubePath


private def tree007 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart007 : Certified chart007 :=
  inspect_sound chart007 tree007 .x initial (by decide +kernel)

private def tree013 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L (B L (B L L)))) (B L (B L (B (B L L) L)))) (B (B (B (B
   L L) L) L) (B (B (B (B L L) L) L) L))) (B (B (B (B L L) L) (B (B L L) L)) L)) (B (B (B (B L L) L) L) L)) (B L L)) (B
   (B (B (B L L) L) L) L)) L) L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart013 : Certified chart013 :=
  inspect_sound chart013 tree013 .x initial (by decide +kernel)

private def tree026 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart026 : Certified chart026 :=
  inspect_sound chart026 tree026 .x initial (by decide +kernel)

private def tree028 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) L) L) L) L) L) L) L) L) L) L) L) L) L) L) L) L) L)
   L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart028 : Certified chart028 :=
  inspect_sound chart028 tree028 .x initial (by decide +kernel)

private def tree038 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart038 : Certified chart038 :=
  inspect_sound chart038 tree038 .x initial (by decide +kernel)

private def tree062 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart062 : Certified chart062 :=
  inspect_sound chart062 tree062 .x initial (by decide +kernel)

private def tree063 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) L) L) L) L) L) L) L) L) L) L) L) L) L)
   L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart063 : Certified chart063 :=
  inspect_sound chart063 tree063 .x initial (by decide +kernel)

private def tree073 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) (B (B (B L (B (B L L) L)) (B L (B L
   L))) (B L L))) (B L (B (B (B L L) L) L))) (B L L)) (B (B (B (B (B (B (B (B (B L L) (B L L)) L) (B (B (B L (B L L))
   (B L L)) L)) (B (B (B L L) L) (B (B (B L L) L) L))) (B L L)) (B (B (B (B (B (B (B (B L L) L) (B (B L L) L)) (B L L))
   L) (B (B (B (B L L) L) (B L L)) L)) (B (B (B (B L L) L) L) (B (B L L) L))) L)) (B (B (B (B L (B (B L L) L)) (B L L))
   (B L L)) (B (B (B (B L L) L) (B L L)) L))) (B L (B L L)))) (B (B (B (B L L) L) L) (B (B (B (B L L) L) (B L L)) (B L
   L)))) (B (B (B L L) L) (B L L))) (B (B (B (B (B (B (B (B (B (B (B (B L L) L) L) (B L L)) (B L L)) L) (B (B L L) L))
   (B (B (B L L) L) L)) (B L L)) (B (B L L) L)) (B (B (B L L) L) L)) (B L L))) (B (B (B (B L L) L) L) L)) (B (B (B (B L
   L) L) L) (B L L))) (B (B L L) L)) (B L L)) (B (B (B (B L L) L) L) L)) L) L) (B (B (B (B L L) L) L) L)) L) L) L) L)
   L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart073 : Certified chart073 :=
  inspect_sound chart073 tree073 .x initial (by decide +kernel)

private def tree080 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart080 : Certified chart080 :=
  inspect_sound chart080 tree080 .x initial (by decide +kernel)

private def tree089 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) L) L) L) L) L) L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart089 : Certified chart089 :=
  inspect_sound chart089 tree089 .x initial (by decide +kernel)

private def tree094 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L L) L) L)) (B L L)) (B L L)) (B (B L L) L))
   (B L L)) (B (B L L) L)) L) (B L L)) (B (B (B (B L L) L) L) L)) L) L) (B (B (B (B L L) L) L) L)) L) L) (B (B (B (B (B
   L L) L) L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart094 : Certified chart094 :=
  inspect_sound chart094 tree094 .x initial (by decide +kernel)

private def tree099 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart099 : Certified chart099 :=
  inspect_sound chart099 tree099 .x initial (by decide +kernel)

private def tree117 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart117 : Certified chart117 :=
  inspect_sound chart117 tree117 .x initial (by decide +kernel)

private def tree129 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart129 : Certified chart129 :=
  inspect_sound chart129 tree129 .x initial (by decide +kernel)

private def tree134 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L (B (B L (B L L)) L))) L) (B (B (B (B (B L L) L) L) (B (B L L)
   L)) L)) (B (B (B (B L (B (B (B L L) L) L)) (B L (B L L))) L) (B (B (B (B L L) L) (B L L)) L))) L) L) (B (B (B (B (B
   L L) (B L L)) (B L L)) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L)) L) L) (B
   (B (B (B (B L L) L) L) L) L))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart134 : Certified chart134 :=
  inspect_sound chart134 tree134 .x initial (by decide +kernel)

private def tree150 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L (B L L)) (B L (B L L))) L)) (B L (B (B (B L (B L L)) L)
   L))) L) (B (B (B (B L (B L (B L L))) (B L L)) (B (B L (B (B L L) (B L L))) L)) (B L (B L L)))) (B (B (B (B L (B L
   L)) L) L) (B (B (B (B L (B (B L L) L)) L) L) (B (B L L) (B L L))))) L) (B (B (B (B L L) L) (B (B L L) L)) L)) (B (B
   (B (B (B L L) (B L (B (B L L) L))) L) L) (B L L))) L) L) (B (B (B (B (B L L) L) L) L) L)) L) L) (B (B (B (B (B L L)
   L) L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart150 : Certified chart150 :=
  inspect_sound chart150 tree150 .x initial (by decide +kernel)

private def tree158 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L L) L) L)) L) L) (B (B (B (B L (B (B L L) L)) L) (B (B L
   L) L)) (B (B L (B (B L L) L)) L))) (B L (B L L))) L) (B (B (B (B L L) L) L) (B (B (B L L) L) L))) (B L L)) L) L) L)
   L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart158 : Certified chart158 :=
  inspect_sound chart158 tree158 .x initial (by decide +kernel)

private def tree169 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart169 : Certified chart169 :=
  inspect_sound chart169 tree169 .x initial (by decide +kernel)

private def tree186 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart186 : Certified chart186 :=
  inspect_sound chart186 tree186 .x initial (by decide +kernel)

private def tree196 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart196 : Certified chart196 :=
  inspect_sound chart196 tree196 .x initial (by decide +kernel)

private def tree207 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart207 : Certified chart207 :=
  inspect_sound chart207 tree207 .x initial (by decide +kernel)

private def tree225 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart225 : Certified chart225 :=
  inspect_sound chart225 tree225 .x initial (by decide +kernel)

private def tree235 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart235 : Certified chart235 :=
  inspect_sound chart235 tree235 .x initial (by decide +kernel)

private def tree248 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B L (B L L)) L)) (B (B L L) (B L (B L L)))) L) (B (B
   (B (B L L) (B L L)) L) (B L (B L L)))) (B L L)) (B L L)) (B (B (B (B L L) L) L) L)) (B L L)) L) (B L L)) L) L) L) L)
   L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart248 : Certified chart248 :=
  inspect_sound chart248 tree248 .x initial (by decide +kernel)

private def tree252 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L (B (B L L) L))) L) L) (B (B (B (B L L) (B L L)) L) L)) (B L
   L)) L) (B (B (B (B L L) L) L) L)) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart252 : Certified chart252 :=
  inspect_sound chart252 tree252 .x initial (by decide +kernel)

private def tree254 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L (B (B L L) L))) (B L (B L L))) (B (B (B (B L L) L) L) L)) (B
   (B (B (B L L) L) L) L)) (B L L)) L) L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart254 : Certified chart254 :=
  inspect_sound chart254 tree254 .x initial (by decide +kernel)

private def tree263 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart263 : Certified chart263 :=
  inspect_sound chart263 tree263 .x initial (by decide +kernel)

private def tree274 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart274 : Certified chart274 :=
  inspect_sound chart274 tree274 .x initial (by decide +kernel)

private def tree284 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart284 : Certified chart284 :=
  inspect_sound chart284 tree284 .x initial (by decide +kernel)

private def tree290 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) L) L) L) L) (B L L)) L) L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart290 : Certified chart290 :=
  inspect_sound chart290 tree290 .x initial (by decide +kernel)

private def tree299 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart299 : Certified chart299 :=
  inspect_sound chart299 tree299 .x initial (by decide +kernel)

private def tree316 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart316 : Certified chart316 :=
  inspect_sound chart316 tree316 .x initial (by decide +kernel)

private def tree330 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L (B L (B L L)))) (B L (B L (B (B L (B L L)) L)))) (B (B
   (B (B L (B L (B L L))) L) L) (B L (B (B (B L L) L) (B L L))))) (B (B (B (B L L) L) (B (B L L) L)) (B L (B (B L L)
   L)))) (B L (B (B (B L L) L) (B (B L L) L)))) (B (B (B (B L (B L L)) L) L) (B L L))) (B (B L (B (B L L) L)) L)) (B L
   (B (B (B L L) L) L))) L) L) (B L L)) L) L) (B L L)) L) L) (B L L)) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart330 : Certified chart330 :=
  inspect_sound chart330 tree330 .x initial (by decide +kernel)

private def tree336 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart336 : Certified chart336 :=
  inspect_sound chart336 tree336 .x initial (by decide +kernel)

private def tree345 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart345 : Certified chart345 :=
  inspect_sound chart345 tree345 .x initial (by decide +kernel)

private def tree361 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart361 : Certified chart361 :=
  inspect_sound chart361 tree361 .x initial (by decide +kernel)

end Conjectures.CubePath

namespace Conjectures.CubePath


private def tree006 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart006 : Certified chart006 :=
  inspect_sound chart006 tree006 .x initial (by decide +kernel)

private def tree019 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L L) L) L)) L) L) (B (B (B (B L L) L) L) L)) L) L) L) L) L)
   L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart019 : Certified chart019 :=
  inspect_sound chart019 tree019 .x initial (by decide +kernel)

private def tree025 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart025 : Certified chart025 :=
  inspect_sound chart025 tree025 .x initial (by decide +kernel)

private def tree037 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart037 : Certified chart037 :=
  inspect_sound chart037 tree037 .x initial (by decide +kernel)

private def tree047 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) L) (B L L)) (B (B (B L L) (B L L)) (B L (B
   L L)))) (B (B L (B L L)) (B (B (B L L) L) L))) (B (B (B (B L L) (B L L)) (B (B L L) L)) (B (B (B L L) L) L))) L) (B
   (B (B (B L L) L) (B (B L L) L)) L)) (B (B (B (B (B L L) (B L L)) (B L L)) L) (B L L))) L) (B (B (B (B L L) L) L) L))
   (B (B (B (B L L) L) L) L)) L) L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart047 : Certified chart047 :=
  inspect_sound chart047 tree047 .x initial (by decide +kernel)

private def tree058 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart058 : Certified chart058 :=
  inspect_sound chart058 tree058 .x initial (by decide +kernel)

private def tree065 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) L) L) L) L) L) L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart065 : Certified chart065 :=
  inspect_sound chart065 tree065 .x initial (by decide +kernel)

private def tree079 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart079 : Certified chart079 :=
  inspect_sound chart079 tree079 .x initial (by decide +kernel)

private def tree092 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart092 : Certified chart092 :=
  inspect_sound chart092 tree092 .x initial (by decide +kernel)

private def tree095 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L (B L L)) L) L)) L) L) (B (B (B (B (B L L) (B L L)) (B L L)) L) (B L
   L))) L) L) (B (B (B (B (B L L) L) L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L)) L) L) (B (B (B (B (B L L) L) L)
   L) L))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart095 : Certified chart095 :=
  inspect_sound chart095 tree095 .x initial (by decide +kernel)

private def tree111 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B L L) L)) L) L) (B (B (B (B L L) L) L) (B L L))) L) L)
   (B (B (B (B (B L L) (B L L)) L) L) (B (B L L) L))) L) L) (B (B (B (B (B L L) (B L L)) L) L) (B L L))) L) L) (B (B (B
   (B (B L L) L) L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart111 : Certified chart111 :=
  inspect_sound chart111 tree111 .x initial (by decide +kernel)

private def tree116 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart116 : Certified chart116 :=
  inspect_sound chart116 tree116 .x initial (by decide +kernel)

private def tree128 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart128 : Certified chart128 :=
  inspect_sound chart128 tree128 .x initial (by decide +kernel)

private def tree166 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart166 : Certified chart166 :=
  inspect_sound chart166 tree166 .x initial (by decide +kernel)

private def tree179 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L L)) (B L (B L L))) L) (B (B (B (B L L) L) (B (B L L)
   L)) L)) (B (B (B (B L L) L) L) L)) L) (B (B (B (B L L) L) L) L)) L) L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart179 : Certified chart179 :=
  inspect_sound chart179 tree179 .x initial (by decide +kernel)

private def tree182 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart182 : Certified chart182 :=
  inspect_sound chart182 tree182 .x initial (by decide +kernel)

private def tree195 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart195 : Certified chart195 :=
  inspect_sound chart195 tree195 .x initial (by decide +kernel)

private def tree206 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart206 : Certified chart206 :=
  inspect_sound chart206 tree206 .x initial (by decide +kernel)

private def tree224 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart224 : Certified chart224 :=
  inspect_sound chart224 tree224 .x initial (by decide +kernel)

private def tree234 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart234 : Certified chart234 :=
  inspect_sound chart234 tree234 .x initial (by decide +kernel)

private def tree243 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L (B L (B L L)))) (B L (B L (B (B L L) L)))) (B (B (B (B
   L (B L (B L L))) (B L (B L L))) (B L L)) (B (B (B (B L L) L) L) L))) (B (B L (B L L)) (B L L))) (B (B (B (B L L) L)
   L) L)) (B (B (B (B L L) L) L) L)) (B L L)) L) L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart243 : Certified chart243 :=
  inspect_sound chart243 tree243 .x initial (by decide +kernel)

private def tree244 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B L (B L L)) L)) (B (B (B (B L L) L) L) (B L (B L L)))) L) (B
   (B (B (B (B (B L L) L) L) L) L) (B L (B L L)))) (B (B (B (B L L) L) (B (B L L) L)) L)) (B L (B L L))) (B L L)) L) (B
   L L)) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart244 : Certified chart244 :=
  inspect_sound chart244 tree244 .x initial (by decide +kernel)

private def tree249 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) L) L) L) L) (B L L)) L) L) (B L L)) L) L) (B L L)) L)
   L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart249 : Certified chart249 :=
  inspect_sound chart249 tree249 .x initial (by decide +kernel)

private def tree255 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L L) L) (B (B (B L L) L) L))) (B L L)) (B (B L (B (B (B L L) L)
   L)) (B L L))) L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart255 : Certified chart255 :=
  inspect_sound chart255 tree255 .x initial (by decide +kernel)

private def tree262 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart262 : Certified chart262 :=
  inspect_sound chart262 tree262 .x initial (by decide +kernel)

private def tree267 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L L)) L) (B L L)) L) L) L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart267 : Certified chart267 :=
  inspect_sound chart267 tree267 .x initial (by decide +kernel)

private def tree273 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart273 : Certified chart273 :=
  inspect_sound chart273 tree273 .x initial (by decide +kernel)

private def tree283 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart283 : Certified chart283 :=
  inspect_sound chart283 tree283 .x initial (by decide +kernel)

private def tree294 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart294 : Certified chart294 :=
  inspect_sound chart294 tree294 .x initial (by decide +kernel)

private def tree315 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart315 : Certified chart315 :=
  inspect_sound chart315 tree315 .x initial (by decide +kernel)

private def tree325 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart325 : Certified chart325 :=
  inspect_sound chart325 tree325 .x initial (by decide +kernel)

private def tree331 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L (B L (B L L))) (B (B L (B L L)) L)) (B L (B (B (B L (B
   L (B L L))) L) (B (B L L) L))))) (B (B (B L L) (B L (B L L))) (B L (B (B (B (B (B L L) L) (B L L)) L) L)))) (B L (B
   (B (B L (B L L)) L) (B (B L L) L)))) (B (B (B (B L (B L L)) L) L) (B L L))) (B (B (B (B L L) L) (B (B L L) L)) L))
   (B L (B (B (B L L) L) L))) L) (B L L)) (B L L)) L) L) (B L L)) L) L) (B L L)) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart331 : Certified chart331 :=
  inspect_sound chart331 tree331 .x initial (by decide +kernel)

private def tree334 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L L) L) (B (B L (B (B L L) L)) (B (B (B L L) L) L)))) (B
   (B (B L L) (B L L)) L)) (B (B L (B (B L (B L (B (B L L) L))) L)) (B (B (B L L) L) (B (B (B L L) L) (B (B L L) L)))))
   (B L (B (B (B (B (B (B (B L L) L) L) L) (B (B L L) L)) L) L))) (B (B L (B (B L L) L)) L)) (B (B (B (B L (B L (B (B L
   L) L))) L) (B (B (B (B (B L L) L) L) L) (B L L))) (B (B (B (B L L) L) L) L))) L) (B L L)) (B (B (B (B (B L L) (B L
   L)) L) L) (B L L))) L) L) (B L L)) L) L) (B L L)) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart334 : Certified chart334 :=
  inspect_sound chart334 tree334 .x initial (by decide +kernel)

private def tree344 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart344 : Certified chart344 :=
  inspect_sound chart344 tree344 .x initial (by decide +kernel)

private def tree353 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart353 : Certified chart353 :=
  inspect_sound chart353 tree353 .x initial (by decide +kernel)

private def tree354 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L (B (B L (B L (B (B L L) L))) L))) L) (B (B (B (B (B (B L (B
   (B (B L L) L) L)) (B L (B (B L L) L))) L) (B (B (B (B (B L L) L) (B L L)) (B (B L L) L)) (B L (B L L)))) (B (B (B (B
   (B L L) (B L L)) (B L L)) L) (B L (B (B L L) (B L L))))) L)) (B (B (B (B L (B (B (B L L) L) L)) (B L (B L L))) L) (B
   (B (B (B L (B (B L (B L L)) L)) L) L) (B (B L (B (B L L) L)) (B L (B L L)))))) L) (B (B (B (B (B (B (B L (B (B L L)
   L)) L) L) (B (B L (B L L)) (B (B (B L L) L) (B L L)))) (B L (B L L))) (B (B L (B (B (B L L) L) L)) L)) (B (B L (B (B
   L L) L)) (B (B (B L (B L (B L L))) L) (B (B (B (B L L) L) L) L))))) (B (B (B (B L (B L (B (B L L) L))) L) L) (B L (B
   (B (B (B L L) L) (B L L)) L)))) L) (B (B (B (B L (B L (B (B L L) L))) L) L) (B (B (B L L) L) (B L L)))) L) L) (B (B
   (B (B L L) L) L) L)) L) L) (B L L)) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart354 : Certified chart354 :=
  inspect_sound chart354 tree354 .x initial (by decide +kernel)

end Conjectures.CubePath

namespace Conjectures.CubePath


private def tree000 : Trace :=
  (B (B (B (B (B (B (B (B (B (B L L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart000 : Certified chart000 :=
  inspect_sound chart000 tree000 .x initial (by decide +kernel)

private def tree001 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart001 : Certified chart001 :=
  inspect_sound chart001 tree001 .x initial (by decide +kernel)

private def tree024 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart024 : Certified chart024 :=
  inspect_sound chart024 tree024 .x initial (by decide +kernel)

private def tree036 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart036 : Certified chart036 :=
  inspect_sound chart036 tree036 .x initial (by decide +kernel)

private def tree049 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L L) (B (B L L) L)) L)) (B (B (B L (B L L)) L)
   (B L L))) L) (B (B (B (B L (B L L)) L) (B (B L L) L)) (B (B L L) L))) (B (B (B (B L L) L) L) (B L L))) (B L L)) (B
   (B (B (B L L) L) L) L)) (B (B (B (B L L) L) L) L)) L) (B L L)) (B (B (B (B L L) L) L) L)) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart049 : Certified chart049 :=
  inspect_sound chart049 tree049 .x initial (by decide +kernel)

private def tree056 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart056 : Certified chart056 :=
  inspect_sound chart056 tree056 .x initial (by decide +kernel)

private def tree064 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L L) L) L)) (B L (B L L))) L) (B (B (B (B L (B (B L L)
   L)) L) L) (B (B L L) L))) (B (B (B (B L L) L) L) L)) L) L) (B (B L L) L)) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart064 : Certified chart064 :=
  inspect_sound chart064 tree064 .x initial (by decide +kernel)

private def tree078 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart078 : Certified chart078 :=
  inspect_sound chart078 tree078 .x initial (by decide +kernel)

private def tree087 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L L)) (B L L)) L) L) L) L) L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart087 : Certified chart087 :=
  inspect_sound chart087 tree087 .x initial (by decide +kernel)

private def tree091 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart091 : Certified chart091 :=
  inspect_sound chart091 tree091 .x initial (by decide +kernel)

private def tree115 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart115 : Certified chart115 :=
  inspect_sound chart115 tree115 .x initial (by decide +kernel)

private def tree127 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart127 : Certified chart127 :=
  inspect_sound chart127 tree127 .x initial (by decide +kernel)

private def tree131 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L (B (B L (B L L)) L))) L) (B (B L (B (B L L) (B L L))) L)) (B (B
   (B (B (B (B L L) L) (B (B (B L L) L) L)) (B L (B L L))) L) (B (B (B (B L L) L) (B L L)) L))) L) (B (B (B (B L L) L)
   (B (B L L) L)) L)) (B (B (B (B (B L L) (B L L)) (B L L)) L) (B (B (B L L) L) L))) L) L) (B (B (B (B (B L L) (B L L))
   L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart131 : Certified chart131 :=
  inspect_sound chart131 tree131 .x initial (by decide +kernel)

private def tree146 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L (B (B L (B L (B L L))) L))) L) (B (B (B (B (B L (B L L)) L) L)
   (B (B (B (B (B L L) L) (B L L)) L) L)) L)) (B (B (B (B L (B (B (B L L) L) L)) (B L (B L L))) L) (B (B (B (B L (B L
   (B L L))) L) (B (B L (B (B L L) (B L L))) L)) (B L (B L L))))) L) L) (B (B (B (B (B (B (B L L) L) L) (B (B (B L L)
   L) (B (B L L) (B L L)))) (B L (B L (B (B L L) L)))) L) L)) L) L) (B (B (B (B (B L L) L) (B L L)) L) L)) L) L) (B (B
   (B (B (B L L) L) L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart146 : Certified chart146 :=
  inspect_sound chart146 tree146 .x initial (by decide +kernel)

private def tree165 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart165 : Certified chart165 :=
  inspect_sound chart165 tree165 .x initial (by decide +kernel)

private def tree178 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) (B (B (B L L) (B L L)) L)) (B (B L L) L)) L) (B (B (B (B L L)
   L) L) L)) L) L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart178 : Certified chart178 :=
  inspect_sound chart178 tree178 .x initial (by decide +kernel)

private def tree180 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart180 : Certified chart180 :=
  inspect_sound chart180 tree180 .x initial (by decide +kernel)

private def tree183 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) (B L L)) L) L) (B (B (B (B L L) L) L) L)) L) L) (B L L)) L) L)
   L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart183 : Certified chart183 :=
  inspect_sound chart183 tree183 .x initial (by decide +kernel)

private def tree185 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) (B L L)) (B (B L L) (B L L))) (B L
   L)) (B (B (B L L) (B (B L L) L)) L)) (B (B (B (B (B (B L L) L) (B L L)) (B (B (B L L) L) (B L L))) L) (B (B (B (B L
   L) L) L) L))) L) (B (B (B (B L L) (B L L)) (B (B L L) L)) L)) (B (B (B L L) L) L)) L) (B (B (B (B L L) L) L) L)) L)
   L) (B (B (B (B L L) L) L) L)) L) L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart185 : Certified chart185 :=
  inspect_sound chart185 tree185 .x initial (by decide +kernel)

private def tree194 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart194 : Certified chart194 :=
  inspect_sound chart194 tree194 .x initial (by decide +kernel)

private def tree205 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart205 : Certified chart205 :=
  inspect_sound chart205 tree205 .x initial (by decide +kernel)

private def tree223 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L (B L L)) L) L)) L) L) (B (B (B (B (B L L) L) (B L L)) L)
   L)) L) L) (B (B (B (B (B L L) L) (B L L)) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L)) L) L) (B (B (B (B (B L L) L)
   L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart223 : Certified chart223 :=
  inspect_sound chart223 tree223 .x initial (by decide +kernel)

private def tree300 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) L) L) L) L) L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart300 : Certified chart300 :=
  inspect_sound chart300 tree300 .x initial (by decide +kernel)

private def tree329 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L L) L) (B (B L (B (B L L) (B L (B L (B L L))))) (B (B (B
   L L) (B L (B L L))) (B L (B (B (B L L) L) L)))))) (B (B (B L L) (B L L)) (B L (B (B L L) L)))) (B (B L (B (B L (B L
   (B (B (B L L) L) (B L L)))) (B L (B L (B (B L L) L))))) (B (B (B L L) (B L L)) (B (B (B (B (B L L) (B L L)) L) L) (B
   (B (B (B L L) L) L) L))))) (B (B (B (B L (B (B (B L (B L L)) L) L)) L) L) (B (B (B (B (B (B (B (B L L) L) (B L L))
   L) L) (B (B (B (B L L) L) L) L)) L) L))) (B (B (B (B L L) L) (B (B L L) L)) L)) (B (B (B (B L (B L (B (B (B L L) L)
   (B L L)))) (B L (B L (B (B L L) L)))) (B (B (B (B (B (B L L) L) (B L L)) L) L) (B (B (B (B L L) L) L) L))) (B (B (B
   (B L L) L) (B L L)) L))) L) L) (B (B (B (B (B L (B (B L L) L)) (B L L)) L) L) L)) L) L) (B (B (B (B L L) L) L) L))
   L) L) (B L L)) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart329 : Certified chart329 :=
  inspect_sound chart329 tree329 .x initial (by decide +kernel)

private def tree357 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L L)) (B L L)) (B L L)) L) L) (B (B L L) L)) L) L) L) L) L) L)
   L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart357 : Certified chart357 :=
  inspect_sound chart357 tree357 .x initial (by decide +kernel)

private def tree358 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L L)) (B L (B (B L (B L L)) L))) (B L L)) (B (B (B
   (B L L) (B L L)) (B (B (B L (B L L)) L) (B (B L L) L))) (B L L))) (B L L)) L) (B (B (B (B (B (B (B L L) L) (B (B L
   L) L)) L) (B (B L L) L)) L) L)) L) L) L) L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart358 : Certified chart358 :=
  inspect_sound chart358 tree358 .x initial (by decide +kernel)

private def tree364 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) L) (B (B (B (B L L) L) L) (B (B L L) L))) (B L L)) (B (B L (B (B L
   L) L)) (B L L))) L) L) (B (B (B (B L (B L L)) L) L) L)) L) L) (B (B (B (B L L) L) L) L)) L) L) (B L L)) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart364 : Certified chart364 :=
  inspect_sound chart364 tree364 .x initial (by decide +kernel)

end Conjectures.CubePath

namespace Conjectures.CubePath


private def tree016 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L L)) (B L (B L L))) L) (B (B (B (B L L) L) (B (B L L)
   L)) L)) (B (B (B (B L (B L L)) L) L) (B L L))) L) (B (B (B (B L L) L) L) L)) L) L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart016 : Certified chart016 :=
  inspect_sound chart016 tree016 .x initial (by decide +kernel)

private def tree018 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) L) L) L) L) L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart018 : Certified chart018 :=
  inspect_sound chart018 tree018 .x initial (by decide +kernel)

private def tree022 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart022 : Certified chart022 :=
  inspect_sound chart022 tree022 .x initial (by decide +kernel)

private def tree035 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart035 : Certified chart035 :=
  inspect_sound chart035 tree035 .x initial (by decide +kernel)

private def tree046 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart046 : Certified chart046 :=
  inspect_sound chart046 tree046 .x initial (by decide +kernel)

private def tree054 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L (B L (B (B L L) L))) (B (B L (B L L)) L)) (B (B L L)
   L))) (B (B (B L (B L L)) (B L L)) (B L L))) (B (B L L) L)) (B (B (B (B L L) L) L) L)) (B (B (B (B L L) L) L) L)) L)
   L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart054 : Certified chart054 :=
  inspect_sound chart054 tree054 .x initial (by decide +kernel)

private def tree059 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L L) L) (B L (B L (B L L))))) (B (B (B L L) L)
   (B L (B (B L L) L)))) (B L (B L (B (B L L) L)))) (B (B (B (B L (B (B (B L (B L L)) L) L)) L) L) (B (B (B (B (B L L)
   L) (B L L)) L) L))) (B (B (B (B L L) L) (B (B L L) L)) L)) (B (B L (B (B (B L L) L) (B L L))) (B L L))) L) (B (B L
   L) L)) (B (B L L) L)) L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart059 : Certified chart059 :=
  inspect_sound chart059 tree059 .x initial (by decide +kernel)

private def tree076 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart076 : Certified chart076 :=
  inspect_sound chart076 tree076 .x initial (by decide +kernel)

private def tree077 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) L) L) L) L) (B L L)) L) L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart077 : Certified chart077 :=
  inspect_sound chart077 tree077 .x initial (by decide +kernel)

private def tree090 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart090 : Certified chart090 :=
  inspect_sound chart090 tree090 .x initial (by decide +kernel)

private def tree097 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L (B L L)) L) L)) L) L) (B (B (B (B (B (B (B L L) L) L) (B L
   L)) (B L L)) L) (B (B L (B L L)) L))) L) L) (B (B (B (B (B L L) (B L L)) (B L L)) L) (B L L))) L) L) (B (B (B (B (B
   L L) L) L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart097 : Certified chart097 :=
  inspect_sound chart097 tree097 .x initial (by decide +kernel)

private def tree114 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart114 : Certified chart114 :=
  inspect_sound chart114 tree114 .x initial (by decide +kernel)

private def tree126 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart126 : Certified chart126 :=
  inspect_sound chart126 tree126 .x initial (by decide +kernel)

private def tree164 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart164 : Certified chart164 :=
  inspect_sound chart164 tree164 .x initial (by decide +kernel)

private def tree168 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L L) L) L)) L) L) (B (B (B (B L L) L) L) (B (B L L) L))) (B L L))
   L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart168 : Certified chart168 :=
  inspect_sound chart168 tree168 .x initial (by decide +kernel)

private def tree177 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart177 : Certified chart177 :=
  inspect_sound chart177 tree177 .x initial (by decide +kernel)

private def tree193 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart193 : Certified chart193 :=
  inspect_sound chart193 tree193 .x initial (by decide +kernel)

private def tree204 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart204 : Certified chart204 :=
  inspect_sound chart204 tree204 .x initial (by decide +kernel)

private def tree215 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L (B L L)) L) L)) L) L) (B (B (B (B (B L L) (B L L)) (B L L)) L) L))
   L) L) (B (B (B (B (B L L) L) L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart215 : Certified chart215 :=
  inspect_sound chart215 tree215 .x initial (by decide +kernel)

private def tree216 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart216 : Certified chart216 :=
  inspect_sound chart216 tree216 .x initial (by decide +kernel)

private def tree233 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart233 : Certified chart233 :=
  inspect_sound chart233 tree233 .x initial (by decide +kernel)

private def tree260 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart260 : Certified chart260 :=
  inspect_sound chart260 tree260 .x initial (by decide +kernel)

private def tree261 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) (B (B L L) L)) (B L (B L L))) (B L L))
   (B (B (B (B (B L L) L) (B L L)) (B (B L L) L)) (B L L))) (B (B (B (B L L) L) L) (B (B (B L L) L) L))) (B (B L L) (B
   L L))) (B (B (B (B (B (B L L) L) L) L) (B (B L L) L)) (B L L))) (B (B (B (B L L) L) L) (B L L))) (B (B (B (B L L) L)
   L) (B L L))) (B (B (B L L) L) L)) (B (B (B (B L L) L) L) L)) (B (B (B (B L L) L) L) L)) L) (B (B (B (B L L) L) L)
   L)) (B L L)) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart261 : Certified chart261 :=
  inspect_sound chart261 tree261 .x initial (by decide +kernel)

private def tree272 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart272 : Certified chart272 :=
  inspect_sound chart272 tree272 .x initial (by decide +kernel)

private def tree282 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart282 : Certified chart282 :=
  inspect_sound chart282 tree282 .x initial (by decide +kernel)

private def tree293 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart293 : Certified chart293 :=
  inspect_sound chart293 tree293 .x initial (by decide +kernel)

private def tree302 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) L) L) L) L) L) L) L) L) L) L) L) L) L) L) L) L)
   L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart302 : Certified chart302 :=
  inspect_sound chart302 tree302 .x initial (by decide +kernel)

private def tree314 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart314 : Certified chart314 :=
  inspect_sound chart314 tree314 .x initial (by decide +kernel)

private def tree323 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart323 : Certified chart323 :=
  inspect_sound chart323 tree323 .x initial (by decide +kernel)

private def tree324 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) L) L) (B (B (B L L) L) L)) L) L) (B (B L L) L)) L) L) (B
   L L)) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart324 : Certified chart324 :=
  inspect_sound chart324 tree324 .x initial (by decide +kernel)

private def tree326 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) (B (B (B (B L L) L) (B L (B L L))) (B L L))) (B L (B L L))) (B
   L (B L L))) (B (B (B (B L L) L) (B (B L L) L)) L)) (B (B L L) (B (B (B (B L L) L) (B L L)) L))) L) (B L L)) (B (B (B
   (B L (B L L)) L) L) (B L L))) L) L) (B (B (B (B L L) L) L) L)) L) L) (B L L)) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart326 : Certified chart326 :=
  inspect_sound chart326 tree326 .x initial (by decide +kernel)

private def tree327 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L L)) (B L (B L (B (B L L) (B L L))))) (B L (B (B (B L L)
   L) L))) (B (B (B (B L L) L) (B (B L L) L)) L)) (B (B (B (B L (B L (B (B L L) (B L L)))) (B L (B L (B L L)))) (B (B
   (B (B (B L L) (B L L)) L) L) (B (B (B L L) L) L))) (B (B (B (B L L) L) (B (B L L) L)) L))) L) (B (B L (B (B L L) L))
   L)) (B (B (B (B (B (B (B L (B L L)) (B L L)) (B (B L L) L)) (B (B (B L L) L) L)) (B (B L L) (B L L))) L) (B (B (B (B
   L L) L) (B L L)) L))) L) L) (B (B (B (B (B L L) (B L L)) L) L) L)) L) L) (B L L)) L) L) (B L L)) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart327 : Certified chart327 :=
  inspect_sound chart327 tree327 .x initial (by decide +kernel)

private def tree335 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L L)) L) (B (B L (B L L)) L)) (B (B (B (B L L)
   L) (B L (B L L))) (B L (B (B L (B L L)) (B L L))))) (B L (B L (B (B L (B L (B (B L L) L))) L)))) (B (B (B (B L (B L
   (B L (B L L)))) (B L (B L L))) (B (B L (B (B (B L (B L L)) L) L)) L)) (B L (B (B (B L (B (B L L) L)) L) (B L L)))))
   (B (B (B (B L L) L) (B (B L (B (B (B L L) L) (B L L))) (B L L))) (B L (B (B (B L (B L L)) L) L)))) (B L (B (B (B L
   (B L L)) L) (B (B L (B L L)) L)))) (B (B (B (B L (B L L)) L) L) (B L (B (B L L) L)))) (B (B (B (B L L) L) (B (B L (B
   L (B L L))) L)) L)) (B L (B (B (B L L) L) (B (B L L) L)))) (B L (B L L))) (B (B L (B (B L L) L)) L)) (B L (B (B (B L
   L) L) L))) L) L) (B L (B L L))) L) L) (B L L)) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart335 : Certified chart335 :=
  inspect_sound chart335 tree335 .x initial (by decide +kernel)

private def tree343 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart343 : Certified chart343 :=
  inspect_sound chart343 tree343 .x initial (by decide +kernel)

private def tree352 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart352 : Certified chart352 :=
  inspect_sound chart352 tree352 .x initial (by decide +kernel)

private def tree367 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart367 : Certified chart367 :=
  inspect_sound chart367 tree367 .x initial (by decide +kernel)

end Conjectures.CubePath

namespace Conjectures.CubePath


private def tree014 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L L) L) L)) L) L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart014 : Certified chart014 :=
  inspect_sound chart014 tree014 .x initial (by decide +kernel)

private def tree020 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart020 : Certified chart020 :=
  inspect_sound chart020 tree020 .x initial (by decide +kernel)

private def tree021 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L L) L) L)) (B L L)) L) (B (B (B (B L L) L) L) L)) L) L) L)
   L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart021 : Certified chart021 :=
  inspect_sound chart021 tree021 .x initial (by decide +kernel)

private def tree034 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart034 : Certified chart034 :=
  inspect_sound chart034 tree034 .x initial (by decide +kernel)

private def tree045 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart045 : Certified chart045 :=
  inspect_sound chart045 tree045 .x initial (by decide +kernel)

private def tree048 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L L) L) L)) (B (B (B L L) L) (B L L))) L) (B L L)) (B (B
   (B (B L L) L) L) L)) L) L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart048 : Certified chart048 :=
  inspect_sound chart048 tree048 .x initial (by decide +kernel)

private def tree075 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart075 : Certified chart075 :=
  inspect_sound chart075 tree075 .x initial (by decide +kernel)

private def tree088 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart088 : Certified chart088 :=
  inspect_sound chart088 tree088 .x initial (by decide +kernel)

private def tree108 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart108 : Certified chart108 :=
  inspect_sound chart108 tree108 .x initial (by decide +kernel)

private def tree125 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart125 : Certified chart125 :=
  inspect_sound chart125 tree125 .x initial (by decide +kernel)

private def tree130 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L L)) L) (B (B L L) L)) (B (B (B L L) L) (B L L)))
   (B L L)) (B (B (B (B (B L L) (B L L)) (B (B L L) (B L L))) (B (B L L) (B L L))) (B (B L (B (B L L) L)) L))) (B (B (B
   L L) L) (B L L))) (B (B L (B (B L L) L)) L)) (B (B (B (B (B (B (B L (B L L)) L) (B L L)) (B (B (B (B L L) L) (B L
   L)) (B L L))) (B L (B L L))) (B (B L L) L)) (B (B (B (B L (B L L)) L) (B (B L L) L)) (B L L)))) L) (B (B (B (B L L)
   L) (B (B L L) L)) L)) (B (B (B (B (B (B (B L L) L) L) (B (B (B L L) L) L)) (B L (B L L))) L) (B (B (B (B L L) L) (B
   (B L L) L)) L))) L) (B (B (B (B L L) L) L) L)) (B (B (B (B (B L L) (B L L)) L) L) (B L L))) L) L) (B (B (B (B (B L
   L) L) L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart130 : Certified chart130 :=
  inspect_sound chart130 tree130 .x initial (by decide +kernel)

private def tree144 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L L)) L) (B L L)) (B (B (B (B L L) (B L L)) L)
   (B L L))) (B L (B L L))) (B L L)) (B (B (B (B (B (B (B L L) L) L) L) (B L L)) (B (B L L) (B L L))) L)) (B (B L L) (B
   L L))) L) (B (B (B (B (B (B (B L L) L) (B (B L L) L)) L) (B L L)) (B (B L L) (B L L))) L)) (B (B L L) (B L L))) L)
   (B (B (B (B (B (B (B L L) L) (B (B L L) L)) L) (B L L)) (B (B L L) (B L L))) L)) (B L L)) L) (B (B (B (B (B L L) L)
   (B L L)) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart144 : Certified chart144 :=
  inspect_sound chart144 tree144 .x initial (by decide +kernel)

private def tree148 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L (B (B L (B L L)) L))) L) (B (B (B (B L L) (B L L)) (B (B L L)
   L)) L)) (B (B (B (B L (B L L)) (B L L)) L) (B (B (B (B L L) L) L) L))) L) (B (B (B (B L L) L) (B (B L L) L)) L)) (B
   (B (B (B (B L L) (B L (B L L))) (B L L)) L) (B L L))) L) L) (B (B (B (B (B L L) L) L) L) L)) L) L) (B (B (B (B (B L
   L) L) L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart148 : Certified chart148 :=
  inspect_sound chart148 tree148 .x initial (by decide +kernel)

private def tree154 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L L) L) L)) (B L L)) (B L L)) (B (B (B (B L
   L) L) (B L L)) (B L L))) (B L (B L L))) (B (B L L) (B L L))) L) (B (B (B (B L (B L L)) L) L) L)) (B (B L L) (B L
   L))) L) (B (B (B (B L L) L) (B (B L L) L)) L)) (B (B L L) (B L L))) L) (B L L)) (B L L)) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart154 : Certified chart154 :=
  inspect_sound chart154 tree154 .x initial (by decide +kernel)

private def tree156 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L L)) (B (B L L) (B (B L L) (B (B L L) (B L L))))) (B
   L (B L L))) (B (B (B (B L (B L (B L L))) (B L L)) (B (B L (B (B L L) (B L L))) (B L L))) (B (B L L) (B (B L L) L))))
   (B (B (B (B L (B L L)) L) (B (B L L) L)) (B (B (B (B L L) (B L L)) (B L L)) (B (B L L) L)))) (B (B L L) (B L L))) (B
   (B (B (B (B (B (B L L) L) (B (B L L) L)) L) L) (B (B L L) L)) L)) (B (B (B (B L (B L L)) L) L) (B (B (B L L) L) L)))
   L) L) (B L L)) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart156 : Certified chart156 :=
  inspect_sound chart156 tree156 .x initial (by decide +kernel)

private def tree163 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart163 : Certified chart163 :=
  inspect_sound chart163 tree163 .x initial (by decide +kernel)

private def tree175 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart175 : Certified chart175 :=
  inspect_sound chart175 tree175 .x initial (by decide +kernel)

private def tree192 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart192 : Certified chart192 :=
  inspect_sound chart192 tree192 .x initial (by decide +kernel)

private def tree203 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart203 : Certified chart203 :=
  inspect_sound chart203 tree203 .x initial (by decide +kernel)

private def tree214 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart214 : Certified chart214 :=
  inspect_sound chart214 tree214 .x initial (by decide +kernel)

private def tree222 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L (B L L)) L) L)) L) L) (B (B (B (B (B L L) L) (B L L)) L)
   L)) L) L) (B (B (B (B (B L L) L) (B L L)) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L)) L) L) (B (B (B (B (B L L) L)
   L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart222 : Certified chart222 :=
  inspect_sound chart222 tree222 .x initial (by decide +kernel)

private def tree232 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart232 : Certified chart232 :=
  inspect_sound chart232 tree232 .x initial (by decide +kernel)

private def tree242 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B L (B L (B L L))) L)) (B (B (B (B L L) L) (B L L)) (B L L)))
   (B L L)) (B (B (B (B (B (B L L) L) L) L) L) L)) (B (B (B (B L L) L) L) L)) L) L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart242 : Certified chart242 :=
  inspect_sound chart242 tree242 .x initial (by decide +kernel)

private def tree259 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart259 : Certified chart259 :=
  inspect_sound chart259 tree259 .x initial (by decide +kernel)

private def tree271 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart271 : Certified chart271 :=
  inspect_sound chart271 tree271 .x initial (by decide +kernel)

private def tree281 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart281 : Certified chart281 :=
  inspect_sound chart281 tree281 .x initial (by decide +kernel)

private def tree291 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart291 : Certified chart291 :=
  inspect_sound chart291 tree291 .x initial (by decide +kernel)

private def tree295 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L L)) (B L (B L L))) (B L (B (B L L) L))) (B (B L (B L
   L)) L)) (B (B (B (B L (B L L)) (B L L)) (B (B (B L L) L) L)) (B L L))) (B L L)) (B L L)) (B (B (B (B (B (B (B L L)
   L) L) L) (B L L)) L) L)) L) L) (B (B (B (B L L) L) L) L)) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart295 : Certified chart295 :=
  inspect_sound chart295 tree295 .x initial (by decide +kernel)

private def tree301 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) (B L L)) (B (B L (B L L)) (B L L))) L) (B L L)) (B (B
   (B (B (B L L) L) (B (B L L) L)) L) L)) L) L) L) L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart301 : Certified chart301 :=
  inspect_sound chart301 tree301 .x initial (by decide +kernel)

private def tree305 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) (B L L)) (B (B L L) L)) L) L) L) L) L) L) L) L) L) L) L) L) L)
   L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart305 : Certified chart305 :=
  inspect_sound chart305 tree305 .x initial (by decide +kernel)

private def tree313 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart313 : Certified chart313 :=
  inspect_sound chart313 tree313 .x initial (by decide +kernel)

private def tree322 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart322 : Certified chart322 :=
  inspect_sound chart322 tree322 .x initial (by decide +kernel)

private def tree342 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart342 : Certified chart342 :=
  inspect_sound chart342 tree342 .x initial (by decide +kernel)

private def tree351 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart351 : Certified chart351 :=
  inspect_sound chart351 tree351 .x initial (by decide +kernel)

private def tree359 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L L)) L) (B L L)) L) L) (B (B L L) L)) L) L) L) L) L) L) L) L)
   L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart359 : Certified chart359 :=
  inspect_sound chart359 tree359 .x initial (by decide +kernel)

private def tree366 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart366 : Certified chart366 :=
  inspect_sound chart366 tree366 .x initial (by decide +kernel)

end Conjectures.CubePath

namespace Conjectures.CubePath


private def tree012 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L L) L) L)) L) L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart012 : Certified chart012 :=
  inspect_sound chart012 tree012 .x initial (by decide +kernel)

private def tree017 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart017 : Certified chart017 :=
  inspect_sound chart017 tree017 .x initial (by decide +kernel)

private def tree033 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart033 : Certified chart033 :=
  inspect_sound chart033 tree033 .x initial (by decide +kernel)

private def tree044 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart044 : Certified chart044 :=
  inspect_sound chart044 tree044 .x initial (by decide +kernel)

private def tree074 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart074 : Certified chart074 :=
  inspect_sound chart074 tree074 .x initial (by decide +kernel)

private def tree086 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart086 : Certified chart086 :=
  inspect_sound chart086 tree086 .x initial (by decide +kernel)

private def tree096 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L L)) (B L L)) (B (B L L) (B L L))) (B (B (B
   L L) (B L L)) (B (B L L) (B L L)))) (B (B (B (B L L) (B L L)) (B L L)) (B (B (B L L) L) (B (B L L) L)))) (B (B (B (B
   L L) L) (B L L)) (B L (B L L)))) (B (B (B (B L L) L) (B (B L L) L)) (B L L))) (B (B (B (B (B (B L L) L) (B L L)) (B
   L (B L L))) (B (B L L) L)) (B (B (B (B L L) L) (B L L)) (B L L)))) (B L L)) (B (B (B (B L L) L) (B (B L L) L)) L))
   (B (B (B (B (B (B (B L L) L) L) (B L L)) (B L L)) L) (B (B (B L L) L) L))) L) L) (B (B (B (B (B (B (B L L) L) L) (B
   L L)) (B L L)) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L)) L) L) (B (B (B
   (B (B L L) L) L) L) L))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart096 : Certified chart096 :=
  inspect_sound chart096 tree096 .x initial (by decide +kernel)

private def tree107 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart107 : Certified chart107 :=
  inspect_sound chart107 tree107 .x initial (by decide +kernel)

private def tree124 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart124 : Certified chart124 :=
  inspect_sound chart124 tree124 .x initial (by decide +kernel)

private def tree132 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L (B (B L (B L L)) L))) L) (B (B (B (B L L) L) (B (B L L)
   L)) L)) (B (B (B (B (B (B L L) L) (B (B (B L L) L) L)) (B L (B L L))) L) (B (B (B (B L L) L) (B (B L L) L)) L))) L)
   (B (B (B (B L L) L) (B (B L L) L)) L)) (B (B (B (B (B (B (B L L) L) L) (B (B (B L L) L) L)) (B L (B L L))) L) (B (B
   (B (B L L) L) (B L L)) L))) L) (B (B (B (B L L) L) (B (B L L) L)) L)) (B (B (B (B (B L L) (B L L)) (B L L)) L) (B (B
   (B L L) L) L))) L) L) (B (B (B (B (B L L) (B L L)) L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L)) L) L) (B (B (B
   (B (B L L) L) L) L) L))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart132 : Certified chart132 :=
  inspect_sound chart132 tree132 .x initial (by decide +kernel)

private def tree147 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L (B L L)) (B L (B L L))) L)) (B L (B (B (B L (B L L)) (B
   L L)) L))) L) (B (B (B (B L (B (B L L) (B L L))) L) (B (B L (B (B L L) (B L L))) L)) (B (B L L) (B L L)))) (B (B (B
   (B L (B L L)) (B L L)) L) (B (B (B (B L (B (B L L) L)) L) (B L L)) (B (B L L) (B L L))))) L) L) (B (B (B (B (B L L)
   (B L (B (B L L) L))) (B L L)) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L))
   L) L) (B (B (B (B (B L L) L) L) L) L))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart147 : Certified chart147 :=
  inspect_sound chart147 tree147 .x initial (by decide +kernel)

private def tree162 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart162 : Certified chart162 :=
  inspect_sound chart162 tree162 .x initial (by decide +kernel)

private def tree174 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart174 : Certified chart174 :=
  inspect_sound chart174 tree174 .x initial (by decide +kernel)

private def tree191 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart191 : Certified chart191 :=
  inspect_sound chart191 tree191 .x initial (by decide +kernel)

private def tree202 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart202 : Certified chart202 :=
  inspect_sound chart202 tree202 .x initial (by decide +kernel)

private def tree212 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart212 : Certified chart212 :=
  inspect_sound chart212 tree212 .x initial (by decide +kernel)

private def tree217 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B L L) L)) L) L) (B (B (B (B (B L L) L) (B L L)) L) (B L
   L))) L) L) (B (B (B (B (B L L) (B L L)) (B L L)) L) (B (B L L) L))) L) L) (B (B (B (B (B L (B L L)) (B L L)) L) L)
   (B L L))) L) L) (B (B (B (B (B L L) L) L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L)) L) L) (B (B (B (B (B L L) L)
   L) L) L))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart217 : Certified chart217 :=
  inspect_sound chart217 tree217 .x initial (by decide +kernel)

private def tree219 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L (B L L)) L) L)) L) L) (B (B (B (B (B L L) L) (B L L)) L)
   L)) L) L) (B (B (B (B (B L L) L) (B L L)) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L)) L) L) (B (B (B (B (B L L) L)
   L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart219 : Certified chart219 :=
  inspect_sound chart219 tree219 .x initial (by decide +kernel)

private def tree220 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L (B L L)) L) L)) L) L) (B (B (B (B (B L L) L) (B L L)) L) L)) L) L)
   (B (B (B (B (B L L) L) L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart220 : Certified chart220 :=
  inspect_sound chart220 tree220 .x initial (by decide +kernel)

private def tree230 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) (B L L)) (B L (B L L))) (B L L)) (B L (B L L))) (B (B
   L L) (B L L))) L) (B L L)) (B L (B L L))) L) L) (B L L)) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart230 : Certified chart230 :=
  inspect_sound chart230 tree230 .x initial (by decide +kernel)

private def tree231 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart231 : Certified chart231 :=
  inspect_sound chart231 tree231 .x initial (by decide +kernel)

private def tree241 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) L) L) L) L) L) L) L) L) L) L) L) L) L) L) L) L) L) L)
   L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart241 : Certified chart241 :=
  inspect_sound chart241 tree241 .x initial (by decide +kernel)

private def tree253 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L L) L) L)) L) L) L) L) L) L) L) L) L) L) L) L) L) L)
   L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart253 : Certified chart253 :=
  inspect_sound chart253 tree253 .x initial (by decide +kernel)

private def tree258 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart258 : Certified chart258 :=
  inspect_sound chart258 tree258 .x initial (by decide +kernel)

private def tree266 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L L) L) L)) L) L) (B (B (B L L) L) L)) (B L
   L)) L) L) L) L) L) L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart266 : Certified chart266 :=
  inspect_sound chart266 tree266 .x initial (by decide +kernel)

private def tree270 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart270 : Certified chart270 :=
  inspect_sound chart270 tree270 .x initial (by decide +kernel)

private def tree280 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart280 : Certified chart280 :=
  inspect_sound chart280 tree280 .x initial (by decide +kernel)

private def tree289 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart289 : Certified chart289 :=
  inspect_sound chart289 tree289 .x initial (by decide +kernel)

private def tree308 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) L) L) L) L) L) L) L) L) L) L) L) L) L)
   L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart308 : Certified chart308 :=
  inspect_sound chart308 tree308 .x initial (by decide +kernel)

private def tree312 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart312 : Certified chart312 :=
  inspect_sound chart312 tree312 .x initial (by decide +kernel)

private def tree321 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart321 : Certified chart321 :=
  inspect_sound chart321 tree321 .x initial (by decide +kernel)

private def tree328 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B L L) L)) (B (B (B (B L L) L) (B L L)) (B L (B (B L L) L))))
   (B L (B L (B (B L L) L)))) (B (B (B (B L (B L L)) L) L) (B (B L L) L))) (B (B (B (B L L) L) (B (B L L) L)) L)) (B (B
   L (B (B L L) L)) (B (B (B (B L L) L) (B L L)) L))) L) L) (B (B (B (B L (B L L)) L) L) L)) L) L) (B (B (B (B L L) L)
   L) L)) L) L) (B L L)) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart328 : Certified chart328 :=
  inspect_sound chart328 tree328 .x initial (by decide +kernel)

private def tree341 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart341 : Certified chart341 :=
  inspect_sound chart341 tree341 .x initial (by decide +kernel)

private def tree350 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart350 : Certified chart350 :=
  inspect_sound chart350 tree350 .x initial (by decide +kernel)

private def tree355 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L (B L (B L L))) L) (B (B L L) L))) L) (B (B L (B (B L L) L)) L))
   (B (B (B (B L (B L (B (B L L) L))) L) L) (B L (B (B (B (B L L) L) (B L L)) L)))) (B L L)) (B (B (B (B L L) L) L) (B
   L (B L L)))) L) L) (B (B (B (B L L) L) L) L)) L) L) (B L L)) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart355 : Certified chart355 :=
  inspect_sound chart355 tree355 .x initial (by decide +kernel)

private def tree365 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart365 : Certified chart365 :=
  inspect_sound chart365 tree365 .x initial (by decide +kernel)

end Conjectures.CubePath

namespace Conjectures.CubePath


private def tree003 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L L)) (B L (B L L))) (B (B L L) (B L L)))
   (B (B (B (B L L) L) (B (B L L) L)) (B L L))) (B (B (B (B L L) L) L) (B (B (B L L) L) L))) (B (B (B (B L L) (B L L))
   L) (B L L))) L) (B (B (B (B L L) L) L) L)) (B (B (B (B L L) L) L) L)) L) (B L L)) (B (B (B (B L L) L) L) L)) L) L)
   L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart003 : Certified chart003 :=
  inspect_sound chart003 tree003 .x initial (by decide +kernel)

private def tree004 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) L) L) L) L) L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart004 : Certified chart004 :=
  inspect_sound chart004 tree004 .x initial (by decide +kernel)

private def tree015 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart015 : Certified chart015 :=
  inspect_sound chart015 tree015 .x initial (by decide +kernel)

private def tree032 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart032 : Certified chart032 :=
  inspect_sound chart032 tree032 .x initial (by decide +kernel)

private def tree043 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart043 : Certified chart043 :=
  inspect_sound chart043 tree043 .x initial (by decide +kernel)

private def tree055 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L L)) (B L (B L (B (B L L) (B L L))))) L) (B (B (B (B L
   L) L) (B (B L L) (B L L))) L)) (B (B (B (B L (B L (B (B L L) (B L L)))) (B L (B L L))) (B (B (B (B L L) L) L) (B (B
   (B L L) L) L))) (B (B (B (B L L) L) L) L))) L) (B (B (B (B L L) L) (B (B L L) L)) L)) (B (B (B (B (B (B (B L L) L)
   L) (B L L)) L) L) (B L L))) L) L) (B (B L L) L)) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart055 : Certified chart055 :=
  inspect_sound chart055 tree055 .x initial (by decide +kernel)

private def tree061 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) (B L L)) (B (B L L) (B L L))) L) (B (B (B (B
   L L) (B L L)) (B (B L L) (B L L))) L)) (B (B (B (B (B L L) (B L L)) (B L L)) (B (B (B L L) (B L L)) (B (B (B L (B L
   L)) L) (B (B L (B L L)) L)))) (B (B (B (B L L) (B L L)) (B L L)) (B L L)))) L) (B (B (B (B L L) L) (B (B L L) (B L
   L))) L)) (B (B (B (B (B (B (B L L) L) (B (B (B (B (B L L) (B L L)) L) (B (B (B L L) L) L)) (B (B L L) (B L L)))) (B
   (B (B L L) L) (B L L))) (B (B L (B (B (B L L) L) (B (B L L) L))) (B L L))) (B L L)) (B (B (B (B L L) L) L) L))) L)
   (B (B (B (B L L) L) (B (B L L) L)) L)) (B (B (B (B (B (B (B (B L L) L) L) L) L) L) L) (B L L))) L) L) L) L) L) L) L)
   L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart061 : Certified chart061 :=
  inspect_sound chart061 tree061 .x initial (by decide +kernel)

private def tree072 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart072 : Certified chart072 :=
  inspect_sound chart072 tree072 .x initial (by decide +kernel)

private def tree085 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart085 : Certified chart085 :=
  inspect_sound chart085 tree085 .x initial (by decide +kernel)

private def tree104 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart104 : Certified chart104 :=
  inspect_sound chart104 tree104 .x initial (by decide +kernel)

private def tree106 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L (B L L)) L) L)) L) L) (B (B (B (B L L) L) L) L)) L) L) (B (B (B (B
   L L) L) L) L)) L) L) (B (B (B (B L L) L) L) L)) L) L) (B (B (B (B L L) L) L) L))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart106 : Certified chart106 :=
  inspect_sound chart106 tree106 .x initial (by decide +kernel)

private def tree112 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L (B L L)) L) L)) L) L) (B (B (B (B (B (B (B L L) L) L) L)
   (B L L)) L) L)) L) L) (B (B (B (B (B L L) L) (B L L)) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L)) L) L) (B (B (B
   (B (B L L) L) L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart112 : Certified chart112 :=
  inspect_sound chart112 tree112 .x initial (by decide +kernel)

private def tree123 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart123 : Certified chart123 :=
  inspect_sound chart123 tree123 .x initial (by decide +kernel)

private def tree137 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L (B (B L (B L (B L L))) L))) L) (B (B L (B (B (B L (B L L)) L) (B
   L L))) L)) (B (B (B (B (B (B L L) L) (B (B (B (B L L) L) L) L)) (B L (B L (B L (B L L))))) L) (B (B (B (B L L) (B L
   L)) (B (B L (B L (B L L))) L)) L))) L) (B (B (B (B (B L L) L) L) (B (B L L) L)) L)) (B (B (B (B (B (B (B L L) L) (B
   L L)) (B (B (B L L) L) (B L (B (B L L) (B L L))))) (B L (B L (B (B L L) L)))) L) (B (B (B (B L (B L (B L L))) L) (B
   L L)) L))) L) (B L L)) (B (B (B (B (B L (B (B L L) L)) (B L (B (B L L) L))) L) L) L)) L) L) (B (B (B (B (B L L) L)
   L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart137 : Certified chart137 :=
  inspect_sound chart137 tree137 .x initial (by decide +kernel)

private def tree161 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart161 : Certified chart161 :=
  inspect_sound chart161 tree161 .x initial (by decide +kernel)

private def tree167 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L L) L) (B (B L L) L))) L) L) L) (B L L)) L) L) L) L) L) L) L) L)
   L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart167 : Certified chart167 :=
  inspect_sound chart167 tree167 .x initial (by decide +kernel)

private def tree173 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart173 : Certified chart173 :=
  inspect_sound chart173 tree173 .x initial (by decide +kernel)

private def tree190 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart190 : Certified chart190 :=
  inspect_sound chart190 tree190 .x initial (by decide +kernel)

private def tree200 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart200 : Certified chart200 :=
  inspect_sound chart200 tree200 .x initial (by decide +kernel)

private def tree211 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart211 : Certified chart211 :=
  inspect_sound chart211 tree211 .x initial (by decide +kernel)

private def tree213 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L (B L L)) L) L)) L) L) (B (B (B (B (B L L) L) (B L L)) L) L)) L) L)
   (B (B (B (B (B L L) L) L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart213 : Certified chart213 :=
  inspect_sound chart213 tree213 .x initial (by decide +kernel)

private def tree218 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L (B L L)) L) L)) L) L) (B (B (B (B (B L L) L) (B L L)) L)
   L)) L) L) (B (B (B (B (B L L) L) (B L L)) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L)) L) L) (B (B (B (B (B L L) L)
   L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart218 : Certified chart218 :=
  inspect_sound chart218 tree218 .x initial (by decide +kernel)

private def tree229 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart229 : Certified chart229 :=
  inspect_sound chart229 tree229 .x initial (by decide +kernel)

private def tree237 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B L L) L)) (B L L)) (B L L)) (B (B (B (B
   (B L L) (B L L)) (B (B L L) L)) (B L L)) (B (B L L) L))) (B L L)) (B (B (B (B L L) L) (B (B L L) L)) L)) (B (B (B (B
   (B (B (B L L) L) L) (B L L)) L) L) (B (B (B (B L L) L) L) L))) L) (B (B (B (B L L) (B L L)) (B (B L L) L)) L)) L) L)
   (B (B (B (B L L) L) L) L)) L) L) (B (B (B (B L L) L) L) L)) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart237 : Certified chart237 :=
  inspect_sound chart237 tree237 .x initial (by decide +kernel)

private def tree238 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B L (B L L)) L)) (B (B L L) (B L L))) L) (B (B (B (B L L) L)
   L) L)) (B L L)) L) L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart238 : Certified chart238 :=
  inspect_sound chart238 tree238 .x initial (by decide +kernel)

private def tree246 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L L)) L) (B (B L L) L)) (B L L)) L) (B L L)) L) L) L) L) L) L) L)
   L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart246 : Certified chart246 :=
  inspect_sound chart246 tree246 .x initial (by decide +kernel)

private def tree251 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L L)) (B L (B L L))) L) (B (B (B (B L L) L) L) L)) (B L L)) L)
   L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart251 : Certified chart251 :=
  inspect_sound chart251 tree251 .x initial (by decide +kernel)

private def tree257 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart257 : Certified chart257 :=
  inspect_sound chart257 tree257 .x initial (by decide +kernel)

private def tree269 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart269 : Certified chart269 :=
  inspect_sound chart269 tree269 .x initial (by decide +kernel)

private def tree278 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart278 : Certified chart278 :=
  inspect_sound chart278 tree278 .x initial (by decide +kernel)

private def tree288 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart288 : Certified chart288 :=
  inspect_sound chart288 tree288 .x initial (by decide +kernel)

private def tree311 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart311 : Certified chart311 :=
  inspect_sound chart311 tree311 .x initial (by decide +kernel)

private def tree320 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart320 : Certified chart320 :=
  inspect_sound chart320 tree320 .x initial (by decide +kernel)

private def tree340 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart340 : Certified chart340 :=
  inspect_sound chart340 tree340 .x initial (by decide +kernel)

private def tree349 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart349 : Certified chart349 :=
  inspect_sound chart349 tree349 .x initial (by decide +kernel)

private def tree363 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart363 : Certified chart363 :=
  inspect_sound chart363 tree363 .x initial (by decide +kernel)

end Conjectures.CubePath

namespace Conjectures.CubePath


private def tree002 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L L) L) L)) L) L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart002 : Certified chart002 :=
  inspect_sound chart002 tree002 .x initial (by decide +kernel)

private def tree005 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L L) L) L)) L) L) (B (B (B (B L L) L) L) L)) L) L) (B L L))
   L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart005 : Certified chart005 :=
  inspect_sound chart005 tree005 .x initial (by decide +kernel)

private def tree011 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart011 : Certified chart011 :=
  inspect_sound chart011 tree011 .x initial (by decide +kernel)

private def tree023 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) L) L) (B (B L L) L)) L) (B L L)) L) L) (B
   (B L L) L)) L) L) (B L L)) L) L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart023 : Certified chart023 :=
  inspect_sound chart023 tree023 .x initial (by decide +kernel)

private def tree031 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart031 : Certified chart031 :=
  inspect_sound chart031 tree031 .x initial (by decide +kernel)

private def tree042 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart042 : Certified chart042 :=
  inspect_sound chart042 tree042 .x initial (by decide +kernel)

private def tree050 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) L) L) L) L) L) L) L) L) L) L) L) L) L) L) L) L) L) L)
   L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart050 : Certified chart050 :=
  inspect_sound chart050 tree050 .x initial (by decide +kernel)

private def tree057 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L L) (B (B L L) L)) (B (B L L) (B L (B L L))))) (B (B (B
   L L) L) (B L (B (B L L) L)))) (B (B L (B L L)) (B L (B (B (B L L) L) L)))) (B (B (B (B L (B (B (B L (B (B L L) L))
   L) L)) L) L) (B (B (B (B (B (B L L) L) L) (B (B L L) (B L L))) L) L))) (B (B (B (B L L) L) (B (B L L) L)) L)) (B (B
   L (B (B (B (B L L) L) L) (B L L))) (B (B (B L L) L) L))) L) L) (B (B (B (B L L) L) L) L)) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart057 : Certified chart057 :=
  inspect_sound chart057 tree057 .x initial (by decide +kernel)

private def tree070 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart070 : Certified chart070 :=
  inspect_sound chart070 tree070 .x initial (by decide +kernel)

private def tree084 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart084 : Certified chart084 :=
  inspect_sound chart084 tree084 .x initial (by decide +kernel)

private def tree103 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart103 : Certified chart103 :=
  inspect_sound chart103 tree103 .x initial (by decide +kernel)

private def tree110 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L (B L L)) L) L)) L) L) (B (B (B (B (B (B (B L L) L) L) (B L
   L)) (B L L)) L) L)) L) L) (B (B (B (B (B L L) L) (B L L)) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L)) L) L) (B (B
   (B (B (B L L) L) L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart110 : Certified chart110 :=
  inspect_sound chart110 tree110 .x initial (by decide +kernel)

private def tree118 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) (B L L)) L) (B (B (B L L) (B L L)) (B L
   L))) (B L (B (B (B L L) L) L))) (B (B L L) (B L L))) (B (B (B (B L L) L) (B L L)) (B L L))) (B (B (B (B L L) L) (B L
   L)) L)) (B (B L L) (B L L))) L) (B (B (B (B L L) L) L) L)) (B (B L L) (B L L))) L) L) (B (B L L) L)) L) L) L) L) L)
   L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart118 : Certified chart118 :=
  inspect_sound chart118 tree118 .x initial (by decide +kernel)

private def tree122 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart122 : Certified chart122 :=
  inspect_sound chart122 tree122 .x initial (by decide +kernel)

private def tree133 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L (B (B L (B L (B L L))) L))) L) (B (B (B (B (B L (B L
   L)) L) (B L L)) (B (B (B (B (B L L) L) L) L) (B L L))) L)) (B (B (B (B (B (B L L) L) (B (B (B L L) L) L)) (B L (B L
   L))) L) (B (B (B (B L L) (B L L)) (B (B L L) L)) L))) L) (B (B (B (B (B (B (B L L) L) L) L) (B L L)) (B (B L L) (B L
   L))) L)) (B (B (B (B (B (B (B L L) L) L) (B (B (B L L) L) L)) (B L (B L L))) L) (B (B (B (B L L) L) (B L L)) L))) L)
   (B (B (B (B L L) L) (B (B L L) L)) L)) (B (B (B (B (B L L) (B L L)) (B L L)) L) (B (B (B L L) L) L))) L) L) (B (B (B
   (B (B L L) (B L L)) L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart133 : Certified chart133 :=
  inspect_sound chart133 tree133 .x initial (by decide +kernel)

private def tree138 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L (B L L)) L) L)) L) L) (B (B (B (B (B L L) L) (B L L)) L)
   L)) L) L) (B (B (B (B (B L L) L) (B L L)) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L)) L) L) (B (B (B (B (B L L) L)
   L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart138 : Certified chart138 :=
  inspect_sound chart138 tree138 .x initial (by decide +kernel)

private def tree142 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L (B (B L (B L L)) L))) L) (B (B (B (B L L) L) (B (B L L)
   L)) L)) (B (B (B (B (B (B L L) L) (B (B (B L L) L) L)) (B L (B L L))) L) (B (B (B (B L L) L) (B (B L (B L L)) L))
   L))) L) (B (B (B (B L L) L) (B (B L (B L (B L L))) L)) L)) (B (B (B (B (B L L) (B L (B L (B L L)))) (B L L)) L) (B
   (B (B (B L (B (B (B L L) L) L)) L) (B L L)) (B L (B L L))))) L) (B (B (B (B L (B L (B L L))) L) (B (B L L) L)) L))
   (B (B (B (B (B L L) (B L (B (B L L) L))) (B L L)) L) (B L L))) L) L) (B (B (B (B (B L L) L) L) L) L)) L) L) (B (B (B
   (B (B L L) L) L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart142 : Certified chart142 :=
  inspect_sound chart142 tree142 .x initial (by decide +kernel)

private def tree151 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart151 : Certified chart151 :=
  inspect_sound chart151 tree151 .x initial (by decide +kernel)

private def tree172 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart172 : Certified chart172 :=
  inspect_sound chart172 tree172 .x initial (by decide +kernel)

private def tree184 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) (B (B (B L L) L) L)) L) L) (B L L)) L) L) L) L) L) L) L) L) L)
   L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart184 : Certified chart184 :=
  inspect_sound chart184 tree184 .x initial (by decide +kernel)

private def tree189 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart189 : Certified chart189 :=
  inspect_sound chart189 tree189 .x initial (by decide +kernel)

private def tree199 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart199 : Certified chart199 :=
  inspect_sound chart199 tree199 .x initial (by decide +kernel)

private def tree201 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) L) (B L L)) (B (B L L) L)) L) (B L L)) (B
   (B L L) L)) L) (B (B L L) L)) L) L) (B (B (B (B L L) L) L) L)) L) L) (B (B L L) L)) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart201 : Certified chart201 :=
  inspect_sound chart201 tree201 .x initial (by decide +kernel)

private def tree210 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart210 : Certified chart210 :=
  inspect_sound chart210 tree210 .x initial (by decide +kernel)

private def tree228 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart228 : Certified chart228 :=
  inspect_sound chart228 tree228 .x initial (by decide +kernel)

private def tree256 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart256 : Certified chart256 :=
  inspect_sound chart256 tree256 .x initial (by decide +kernel)

private def tree268 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart268 : Certified chart268 :=
  inspect_sound chart268 tree268 .x initial (by decide +kernel)

private def tree277 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart277 : Certified chart277 :=
  inspect_sound chart277 tree277 .x initial (by decide +kernel)

private def tree279 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) (B (B (B L L) (B L L)) L)) (B L (B L
   L))) L) (B (B (B (B (B (B L L) (B L L)) L) (B L L)) (B (B L L) L)) L)) (B (B (B (B L L) L) L) (B (B (B L L) L) L)))
   (B L L)) (B (B (B (B L L) L) (B L L)) L)) (B (B (B (B L L) L) L) L)) (B L L)) L) (B (B (B (B L L) L) L) L)) (B (B L
   L) L)) L) (B (B (B (B L L) L) L) L)) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart279 : Certified chart279 :=
  inspect_sound chart279 tree279 .x initial (by decide +kernel)

private def tree287 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart287 : Certified chart287 :=
  inspect_sound chart287 tree287 .x initial (by decide +kernel)

private def tree310 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart310 : Certified chart310 :=
  inspect_sound chart310 tree310 .x initial (by decide +kernel)

private def tree319 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart319 : Certified chart319 :=
  inspect_sound chart319 tree319 .x initial (by decide +kernel)

private def tree339 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart339 : Certified chart339 :=
  inspect_sound chart339 tree339 .x initial (by decide +kernel)

private def tree348 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart348 : Certified chart348 :=
  inspect_sound chart348 tree348 .x initial (by decide +kernel)

private def tree356 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L L)) (B L (B L L))) (B L (B (B L L) L))) (B L L)) (B (B
   (B (B L L) (B L L)) L) L)) L) L) (B L L)) L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart356 : Certified chart356 :=
  inspect_sound chart356 tree356 .x initial (by decide +kernel)

private def tree362 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart362 : Certified chart362 :=
  inspect_sound chart362 tree362 .x initial (by decide +kernel)

end Conjectures.CubePath

namespace Conjectures.CubePath


private def tree010 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart010 : Certified chart010 :=
  inspect_sound chart010 tree010 .x initial (by decide +kernel)

private def tree030 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart030 : Certified chart030 :=
  inspect_sound chart030 tree030 .x initial (by decide +kernel)

private def tree041 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart041 : Certified chart041 :=
  inspect_sound chart041 tree041 .x initial (by decide +kernel)

private def tree053 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L (B L (B L L)))) (B L (B L (B (B L L) L)))) (B (B (B (B
   L (B L L)) L) L) (B (B (B (B L L) L) L) L))) (B (B (B (B L L) L) (B (B L L) L)) (B L L))) (B (B (B (B L L) L) L) L))
   (B L L)) (B (B (B (B L L) L) L) L)) L) L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart053 : Certified chart053 :=
  inspect_sound chart053 tree053 .x initial (by decide +kernel)

private def tree060 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) L) (B L L)) L) L) (B (B L L) L)) L) L) (B (B (B (B L
   L) L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L)) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart060 : Certified chart060 :=
  inspect_sound chart060 tree060 .x initial (by decide +kernel)

private def tree069 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart069 : Certified chart069 :=
  inspect_sound chart069 tree069 .x initial (by decide +kernel)

private def tree083 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart083 : Certified chart083 :=
  inspect_sound chart083 tree083 .x initial (by decide +kernel)

private def tree102 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart102 : Certified chart102 :=
  inspect_sound chart102 tree102 .x initial (by decide +kernel)

private def tree121 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart121 : Certified chart121 :=
  inspect_sound chart121 tree121 .x initial (by decide +kernel)

private def tree143 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L (B (B L (B L L)) L))) L) (B (B (B (B (B L (B L L)) L)
   (B L L)) (B (B L L) (B L L))) L)) (B (B (B (B (B (B L L) L) (B (B (B L L) L) L)) (B L (B L L))) L) (B (B (B (B L L)
   (B L (B L L))) (B (B L (B L L)) L)) L))) L) (B (B (B (B L L) (B L L)) (B (B L (B L (B L L))) L)) L)) (B (B (B (B (B
   L L) (B L (B L (B L L)))) (B L L)) L) (B (B (B (B L (B (B (B L L) L) L)) L) (B L L)) (B L (B L L))))) L) (B (B (B (B
   L L) L) (B (B L L) L)) L)) (B (B (B (B (B L L) (B L (B (B L L) L))) (B L L)) L) (B L L))) L) L) (B (B (B (B (B L L)
   L) L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart143 : Certified chart143 :=
  inspect_sound chart143 tree143 .x initial (by decide +kernel)

private def tree149 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart149 : Certified chart149 :=
  inspect_sound chart149 tree149 .x initial (by decide +kernel)

private def tree152 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L L) L) L)) L) L) (B (B (B (B L L) L) (B (B L L) L)) L))
   (B L (B (B (B L L) L) L))) L) (B (B (B (B L L) L) (B (B L L) L)) L)) (B L (B L L))) L) (B L L)) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart152 : Certified chart152 :=
  inspect_sound chart152 tree152 .x initial (by decide +kernel)

private def tree157 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L L) L) L)) L) L) L) (B L L)) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart157 : Certified chart157 :=
  inspect_sound chart157 tree157 .x initial (by decide +kernel)

private def tree160 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) L) (B (B L L) L)) L) (B L L)) (B (B (B (B (B L L) L)
   (B (B L L) L)) (B (B (B L L) L) (B (B L L) L))) (B L L))) L) (B L L)) (B (B (B (B (B L L) L) L) L) (B L L))) L) (B L
   L)) (B (B L L) L)) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart160 : Certified chart160 :=
  inspect_sound chart160 tree160 .x initial (by decide +kernel)

private def tree171 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart171 : Certified chart171 :=
  inspect_sound chart171 tree171 .x initial (by decide +kernel)

private def tree176 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L L)) L) L) (B (B (B (B L L) L) L) L)) L) L) L) L) L) L) L) L) L)
   L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart176 : Certified chart176 :=
  inspect_sound chart176 tree176 .x initial (by decide +kernel)

private def tree181 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) L) L) L) L) L) L) L) L) L) L) L) L) L)
   L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart181 : Certified chart181 :=
  inspect_sound chart181 tree181 .x initial (by decide +kernel)

private def tree188 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart188 : Certified chart188 :=
  inspect_sound chart188 tree188 .x initial (by decide +kernel)

private def tree198 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart198 : Certified chart198 :=
  inspect_sound chart198 tree198 .x initial (by decide +kernel)

private def tree209 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart209 : Certified chart209 :=
  inspect_sound chart209 tree209 .x initial (by decide +kernel)

private def tree221 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) L) (B L L)) (B (B (B L L) L) (B L L))) L)
   (B (B L L) L)) (B (B (B (B L L) L) L) (B L L))) L) (B (B (B (B L L) (B L L)) L) L)) (B (B L L) L)) L) (B (B (B (B (B
   L L) L) (B L L)) L) L)) L) L) (B (B (B (B (B (B (B L L) L) L) L) (B L L)) L) L)) L) L) (B (B (B (B (B L L) L) (B L
   L)) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L)) L) L) (B (B (B (B (B L L) L) L) L) L))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart221 : Certified chart221 :=
  inspect_sound chart221 tree221 .x initial (by decide +kernel)

private def tree227 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart227 : Certified chart227 :=
  inspect_sound chart227 tree227 .x initial (by decide +kernel)

private def tree239 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B (B L L) (B L L)) L)) (B L (B (B (B L L)
   (B L L)) L))) (B L (B L L))) (B (B (B (B (B (B L L) (B L L)) L) (B (B L L) L)) (B (B (B (B L L) (B L L)) (B L L)) (B
   L L))) (B L (B L L)))) (B (B (B (B L (B (B (B L L) L) L)) (B L (B L L))) (B (B L L) (B L L))) (B (B (B (B (B (B L L)
   L) L) L) (B (B L L) L)) (B L L)))) (B (B (B (B L L) L) L) (B (B (B L L) L) L))) (B (B (B L L) L) L)) (B (B (B (B (B
   (B (B L L) (B L L)) L) L) (B L L)) (B (B L L) (B L L))) L)) (B (B (B (B L L) L) L) (B L L))) L) (B (B (B (B (B (B (B
   L L) L) L) L) L) L) L)) (B (B (B (B L L) L) L) L)) L) L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart239 : Certified chart239 :=
  inspect_sound chart239 tree239 .x initial (by decide +kernel)

private def tree240 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B (B L (B L (B L L))) L)) (B (B (B (B L L) L) L) (B L
   L))) L) (B (B (B (B (B (B L L) L) L) (B L L)) (B (B L L) L)) L)) (B (B (B (B L L) L) L) (B L L))) L) (B (B (B (B (B
   (B (B L L) L) L) L) (B L L)) (B L L)) L)) (B (B (B (B L L) L) L) L)) L) (B (B (B (B L L) L) L) L)) (B L L)) L) L) L)
   L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart240 : Certified chart240 :=
  inspect_sound chart240 tree240 .x initial (by decide +kernel)

private def tree247 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart247 : Certified chart247 :=
  inspect_sound chart247 tree247 .x initial (by decide +kernel)

private def tree265 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart265 : Certified chart265 :=
  inspect_sound chart265 tree265 .x initial (by decide +kernel)

private def tree276 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart276 : Certified chart276 :=
  inspect_sound chart276 tree276 .x initial (by decide +kernel)

private def tree286 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart286 : Certified chart286 :=
  inspect_sound chart286 tree286 .x initial (by decide +kernel)

private def tree296 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L L) L) L) L) L) L) L) L) L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart296 : Certified chart296 :=
  inspect_sound chart296 tree296 .x initial (by decide +kernel)

private def tree297 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L L)) (B L (B L L))) (B L L)) (B L L)) (B (B (B (B L L)
   (B L L)) L) L)) L) L) L) L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart297 : Certified chart297 :=
  inspect_sound chart297 tree297 .x initial (by decide +kernel)

private def tree304 : Trace :=
  (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B (B L (B L L)) (B (B L (B L (B L L))) (B L L))) (B L (B
   (B (B (B (B L L) L) L) L) L))) (B L L)) (B (B (B (B (B L (B (B L (B L L)) (B (B L L) L))) (B L L)) (B (B (B L (B L
   L)) (B (B (B L L) L) L)) (B L L))) L) (B L L))) L) (B L L)) (B (B (B (B (B (B (B (B (B (B (B L L) L) (B (B L L) L))
   L) L) L) L) L) L) L) L)) L) L) L) L) L) L) L) L) L) L) L) L) L) L)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart304 : Certified chart304 :=
  inspect_sound chart304 tree304 .x initial (by decide +kernel)

private def tree309 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart309 : Certified chart309 :=
  inspect_sound chart309 tree309 .x initial (by decide +kernel)

private def tree318 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart318 : Certified chart318 :=
  inspect_sound chart318 tree318 .x initial (by decide +kernel)

private def tree338 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart338 : Certified chart338 :=
  inspect_sound chart338 tree338 .x initial (by decide +kernel)

private def tree347 : Trace :=
  L

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certifiedChart347 : Certified chart347 :=
  inspect_sound chart347 tree347 .x initial (by decide +kernel)

end Conjectures.CubePath

namespace Conjectures.CubePath

noncomputable def rawG (a b c d : Point) : ℝ :=
  let q:=b-a; let r:=c-b; let k:=d-c
  ‖q‖^2*‖r‖^2*‖k‖^2 + 2*inner ℝ q r*inner ℝ q k*inner ℝ r k -
    ‖q‖^2*(inner ℝ r k)^2 - ‖r‖^2*(inner ℝ q k)^2 - ‖k‖^2*(inner ℝ q r)^2
noncomputable def rawTip (a b c d : Point) (s t u : ℝ) :=
  d+(s*t*u) • (b-a)+(t*u) • (b-c)+u • (d-c)
noncomputable def rawCost (a b c d : Point) (s t u : ℝ) :=
  let q:=b-a; let r:=c-b; let k:=d-c
  (1+s)*‖q‖+(1+t)*‖r-s • q‖+(1+u)*‖k-t • (r-s • q)‖

def AllOrders (cases : Array Configuration) (ids : OrderCodes) : Prop :=
    ∀ a b c d, prefixCheck cases ids a b c d=true

lemma raw_bound (cases : Array Configuration) (ids : OrderCodes) (certs : Covered cases)
    (table : AllOrders cases ids) (a b c d e f g h : Point)
    (cover : ({a,b,c,d} ∪ {e,f,g,h} : Finset Point)=Finset.univ.image boolCorner)
    (unit : rawG a b c d=1)
    (s t u S T U : ℝ) (hs : 0≤ s) (ht : 0≤ t) (hu : 0≤ u) (hS : 0≤ S) (hT : 0≤ T) (hU : 0≤ U)
    (same : rawTip a b c d s t u=rawTip e f g h S T U) :
    (11.105:ℝ)≤ rawCost a b c d s t u+rawCost e f g h S T U := by
  classical
  have find (x : Point) (hx : x ∈ ({a,b,c,d} ∪ {e,f,g,h} : Finset Point)) :
      ∃ i : Fin 8, epoint (vertex i)=x := by
    rw [cover] at hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hx
    exact all_vertices v
  obtain ⟨aa,rfl⟩ := find a (by simp)
  obtain ⟨bb,rfl⟩ := find b (by simp)
  obtain ⟨cc,rfl⟩ := find c (by simp)
  obtain ⟨dd,rfl⟩ := find d (by simp)
  obtain ⟨ee,rfl⟩ := find e (by simp)
  obtain ⟨ff,rfl⟩ := find f (by simp)
  obtain ⟨gg,rfl⟩ := find g (by simp)
  obtain ⟨hh,rfl⟩ := find h (by simp)
  let l := [aa,bb,cc,dd,ee,ff,gg,hh]
  let v := quad aa bb cc dd
  let w := quad ee ff gg hh
  have hdet : detGram v.rows=1 := by
    have de := gram_determinant v
    change rawG _ _ _ _=(detGram v.rows:ℝ) at de
    exact_mod_cast de.symm.trans unit
  have hv : firstQuad l=v := rfl
  have hw : nextQuad l=w := rfl
  have valid := from_prefixes cases ids certs table aa bb cc dd ee ff gg hh
    (covered_order aa bb cc dd ee ff gg hh cover) hdet
  have et := congrArg unpack same
  change unpack (epoint v.d+(s*t*u) • edge1 v+(t*u) • (epoint v.b-epoint v.c)+u • edge3 v)=
    unpack (epoint w.d+(S*T*U) • edge1 w+(T*U) • (epoint w.b-epoint w.c)+U • edge3 w) at et
  rw [actual_tip,actual_tip] at et
  have result := valid s t u S T U hs ht hu hS hT hU et
  rw [←edge_cost,←edge_cost] at result
  change (threshold:ℝ)≤ rawCost _ _ _ _ s t u + rawCost _ _ _ _ S T U at result
  rw [show (threshold:ℝ)=(11.105:ℝ) by norm_num [threshold]] at result
  exact result

theorem full_from_certificates (cases : Array Configuration) (ids : OrderCodes)
    (certs : Covered cases) (table : AllOrders cases ids) : Conjectures.CubePathPriorStatement.Claim := by
  apply Conjectures.CubePathPrior.main
  all_goals
    dsimp only [Conjectures.CubePathPrior.H1,Conjectures.CubePathPrior.H2]
    intro a b c d e f g h cover unit _ s t u S T U hs ht hu hS hT hU eq
    exact raw_bound cases ids certs table a b c d e f g h cover unit s t u S T U hs ht hu hS hT hU eq

end Conjectures.CubePath

namespace Conjectures.CubePath


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem everyChart : Covered charts := by
  intro i hi
  change i<368 at hi
  interval_cases i
  · exact certifiedChart000
  · exact certifiedChart001
  · exact certifiedChart002
  · exact certifiedChart003
  · exact certifiedChart004
  · exact certifiedChart005
  · exact certifiedChart006
  · exact certifiedChart007
  · exact certifiedChart008
  · exact certifiedChart009
  · exact certifiedChart010
  · exact certifiedChart011
  · exact certifiedChart012
  · exact certifiedChart013
  · exact certifiedChart014
  · exact certifiedChart015
  · exact certifiedChart016
  · exact certifiedChart017
  · exact certifiedChart018
  · exact certifiedChart019
  · exact certifiedChart020
  · exact certifiedChart021
  · exact certifiedChart022
  · exact certifiedChart023
  · exact certifiedChart024
  · exact certifiedChart025
  · exact certifiedChart026
  · exact certifiedChart027
  · exact certifiedChart028
  · exact certifiedChart029
  · exact certifiedChart030
  · exact certifiedChart031
  · exact certifiedChart032
  · exact certifiedChart033
  · exact certifiedChart034
  · exact certifiedChart035
  · exact certifiedChart036
  · exact certifiedChart037
  · exact certifiedChart038
  · exact certifiedChart039
  · exact certifiedChart040
  · exact certifiedChart041
  · exact certifiedChart042
  · exact certifiedChart043
  · exact certifiedChart044
  · exact certifiedChart045
  · exact certifiedChart046
  · exact certifiedChart047
  · exact certifiedChart048
  · exact certifiedChart049
  · exact certifiedChart050
  · exact certifiedChart051
  · exact certifiedChart052
  · exact certifiedChart053
  · exact certifiedChart054
  · exact certifiedChart055
  · exact certifiedChart056
  · exact certifiedChart057
  · exact certifiedChart058
  · exact certifiedChart059
  · exact certifiedChart060
  · exact certifiedChart061
  · exact certifiedChart062
  · exact certifiedChart063
  · exact certifiedChart064
  · exact certifiedChart065
  · exact certifiedChart066
  · exact certifiedChart067
  · exact certifiedChart068
  · exact certifiedChart069
  · exact certifiedChart070
  · exact certifiedChart071
  · exact certifiedChart072
  · exact certifiedChart073
  · exact certifiedChart074
  · exact certifiedChart075
  · exact certifiedChart076
  · exact certifiedChart077
  · exact certifiedChart078
  · exact certifiedChart079
  · exact certifiedChart080
  · exact certifiedChart081
  · exact certifiedChart082
  · exact certifiedChart083
  · exact certifiedChart084
  · exact certifiedChart085
  · exact certifiedChart086
  · exact certifiedChart087
  · exact certifiedChart088
  · exact certifiedChart089
  · exact certifiedChart090
  · exact certifiedChart091
  · exact certifiedChart092
  · exact certifiedChart093
  · exact certifiedChart094
  · exact certifiedChart095
  · exact certifiedChart096
  · exact certifiedChart097
  · exact certifiedChart098
  · exact certifiedChart099
  · exact certifiedChart100
  · exact certifiedChart101
  · exact certifiedChart102
  · exact certifiedChart103
  · exact certifiedChart104
  · exact certifiedChart105
  · exact certifiedChart106
  · exact certifiedChart107
  · exact certifiedChart108
  · exact certifiedChart109
  · exact certifiedChart110
  · exact certifiedChart111
  · exact certifiedChart112
  · exact certifiedChart113
  · exact certifiedChart114
  · exact certifiedChart115
  · exact certifiedChart116
  · exact certifiedChart117
  · exact certifiedChart118
  · exact certifiedChart119
  · exact certifiedChart120
  · exact certifiedChart121
  · exact certifiedChart122
  · exact certifiedChart123
  · exact certifiedChart124
  · exact certifiedChart125
  · exact certifiedChart126
  · exact certifiedChart127
  · exact certifiedChart128
  · exact certifiedChart129
  · exact certifiedChart130
  · exact certifiedChart131
  · exact certifiedChart132
  · exact certifiedChart133
  · exact certifiedChart134
  · exact certifiedChart135
  · exact certifiedChart136
  · exact certifiedChart137
  · exact certifiedChart138
  · exact certifiedChart139
  · exact certifiedChart140
  · exact certifiedChart141
  · exact certifiedChart142
  · exact certifiedChart143
  · exact certifiedChart144
  · exact certifiedChart145
  · exact certifiedChart146
  · exact certifiedChart147
  · exact certifiedChart148
  · exact certifiedChart149
  · exact certifiedChart150
  · exact certifiedChart151
  · exact certifiedChart152
  · exact certifiedChart153
  · exact certifiedChart154
  · exact certifiedChart155
  · exact certifiedChart156
  · exact certifiedChart157
  · exact certifiedChart158
  · exact certifiedChart159
  · exact certifiedChart160
  · exact certifiedChart161
  · exact certifiedChart162
  · exact certifiedChart163
  · exact certifiedChart164
  · exact certifiedChart165
  · exact certifiedChart166
  · exact certifiedChart167
  · exact certifiedChart168
  · exact certifiedChart169
  · exact certifiedChart170
  · exact certifiedChart171
  · exact certifiedChart172
  · exact certifiedChart173
  · exact certifiedChart174
  · exact certifiedChart175
  · exact certifiedChart176
  · exact certifiedChart177
  · exact certifiedChart178
  · exact certifiedChart179
  · exact certifiedChart180
  · exact certifiedChart181
  · exact certifiedChart182
  · exact certifiedChart183
  · exact certifiedChart184
  · exact certifiedChart185
  · exact certifiedChart186
  · exact certifiedChart187
  · exact certifiedChart188
  · exact certifiedChart189
  · exact certifiedChart190
  · exact certifiedChart191
  · exact certifiedChart192
  · exact certifiedChart193
  · exact certifiedChart194
  · exact certifiedChart195
  · exact certifiedChart196
  · exact certifiedChart197
  · exact certifiedChart198
  · exact certifiedChart199
  · exact certifiedChart200
  · exact certifiedChart201
  · exact certifiedChart202
  · exact certifiedChart203
  · exact certifiedChart204
  · exact certifiedChart205
  · exact certifiedChart206
  · exact certifiedChart207
  · exact certifiedChart208
  · exact certifiedChart209
  · exact certifiedChart210
  · exact certifiedChart211
  · exact certifiedChart212
  · exact certifiedChart213
  · exact certifiedChart214
  · exact certifiedChart215
  · exact certifiedChart216
  · exact certifiedChart217
  · exact certifiedChart218
  · exact certifiedChart219
  · exact certifiedChart220
  · exact certifiedChart221
  · exact certifiedChart222
  · exact certifiedChart223
  · exact certifiedChart224
  · exact certifiedChart225
  · exact certifiedChart226
  · exact certifiedChart227
  · exact certifiedChart228
  · exact certifiedChart229
  · exact certifiedChart230
  · exact certifiedChart231
  · exact certifiedChart232
  · exact certifiedChart233
  · exact certifiedChart234
  · exact certifiedChart235
  · exact certifiedChart236
  · exact certifiedChart237
  · exact certifiedChart238
  · exact certifiedChart239
  · exact certifiedChart240
  · exact certifiedChart241
  · exact certifiedChart242
  · exact certifiedChart243
  · exact certifiedChart244
  · exact certifiedChart245
  · exact certifiedChart246
  · exact certifiedChart247
  · exact certifiedChart248
  · exact certifiedChart249
  · exact certifiedChart250
  · exact certifiedChart251
  · exact certifiedChart252
  · exact certifiedChart253
  · exact certifiedChart254
  · exact certifiedChart255
  · exact certifiedChart256
  · exact certifiedChart257
  · exact certifiedChart258
  · exact certifiedChart259
  · exact certifiedChart260
  · exact certifiedChart261
  · exact certifiedChart262
  · exact certifiedChart263
  · exact certifiedChart264
  · exact certifiedChart265
  · exact certifiedChart266
  · exact certifiedChart267
  · exact certifiedChart268
  · exact certifiedChart269
  · exact certifiedChart270
  · exact certifiedChart271
  · exact certifiedChart272
  · exact certifiedChart273
  · exact certifiedChart274
  · exact certifiedChart275
  · exact certifiedChart276
  · exact certifiedChart277
  · exact certifiedChart278
  · exact certifiedChart279
  · exact certifiedChart280
  · exact certifiedChart281
  · exact certifiedChart282
  · exact certifiedChart283
  · exact certifiedChart284
  · exact certifiedChart285
  · exact certifiedChart286
  · exact certifiedChart287
  · exact certifiedChart288
  · exact certifiedChart289
  · exact certifiedChart290
  · exact certifiedChart291
  · exact certifiedChart292
  · exact certifiedChart293
  · exact certifiedChart294
  · exact certifiedChart295
  · exact certifiedChart296
  · exact certifiedChart297
  · exact certifiedChart298
  · exact certifiedChart299
  · exact certifiedChart300
  · exact certifiedChart301
  · exact certifiedChart302
  · exact certifiedChart303
  · exact certifiedChart304
  · exact certifiedChart305
  · exact certifiedChart306
  · exact certifiedChart307
  · exact certifiedChart308
  · exact certifiedChart309
  · exact certifiedChart310
  · exact certifiedChart311
  · exact certifiedChart312
  · exact certifiedChart313
  · exact certifiedChart314
  · exact certifiedChart315
  · exact certifiedChart316
  · exact certifiedChart317
  · exact certifiedChart318
  · exact certifiedChart319
  · exact certifiedChart320
  · exact certifiedChart321
  · exact certifiedChart322
  · exact certifiedChart323
  · exact certifiedChart324
  · exact certifiedChart325
  · exact certifiedChart326
  · exact certifiedChart327
  · exact certifiedChart328
  · exact certifiedChart329
  · exact certifiedChart330
  · exact certifiedChart331
  · exact certifiedChart332
  · exact certifiedChart333
  · exact certifiedChart334
  · exact certifiedChart335
  · exact certifiedChart336
  · exact certifiedChart337
  · exact certifiedChart338
  · exact certifiedChart339
  · exact certifiedChart340
  · exact certifiedChart341
  · exact certifiedChart342
  · exact certifiedChart343
  · exact certifiedChart344
  · exact certifiedChart345
  · exact certifiedChart346
  · exact certifiedChart347
  · exact certifiedChart348
  · exact certifiedChart349
  · exact certifiedChart350
  · exact certifiedChart351
  · exact certifiedChart352
  · exact certifiedChart353
  · exact certifiedChart354
  · exact certifiedChart355
  · exact certifiedChart356
  · exact certifiedChart357
  · exact certifiedChart358
  · exact certifiedChart359
  · exact certifiedChart360
  · exact certifiedChart361
  · exact certifiedChart362
  · exact certifiedChart363
  · exact certifiedChart364
  · exact certifiedChart365
  · exact certifiedChart366
  · exact certifiedChart367

/-- Every six-link polygonal chain visiting the eight unit cube vertices has length at least 11.105. -/
theorem six_link_length : Conjectures.CubePathPriorStatement.Claim :=
  full_from_certificates charts chartCodes everyChart checkedPrefixes


end Conjectures.CubePath

theorem OMA.solution : type_of% @OMA.S_mo_472583.main := Conjectures.CubePath.six_link_length
