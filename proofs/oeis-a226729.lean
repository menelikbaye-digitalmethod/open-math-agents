import OMAStatements.S_oeis_a226729
import Mathlib.Data.List.TakeWhile
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.List.OfFn

/-! # Words of bounded upward jumps and their unique tree decomposition

A nonempty word at level k starts at k, stays at least k, and may rise by
at most one at a step. Split it at its next occurrence of k. The intervening
word starts at k+1 if nonempty and the suffix again starts at k.
-/
namespace Conjectures.Rascoe
open Finset

def jumps (p : ℕ) : List ℕ → Prop
  | [] => True
  | h::t => h ≤ p+1 ∧ jumps h t

def good (k : ℕ) (w : List ℕ) : Prop :=
  (∀ a ∈ w, k ≤ a) ∧ (∀ a ∈ w.head?, a=k) ∧ jumps k w

@[simp] theorem good_nil (k : ℕ) : good k [] := by simp [good,jumps]

theorem good_cons_iff (k h : ℕ) (t : List ℕ) :
    good k (h::t) ↔ h=k ∧ (∀ a ∈ t, k ≤ a) ∧ jumps k t := by
  simp [good,jumps];aesop

theorem jumps_left {p : ℕ} {w z : List ℕ} (h : jumps p (w++z)) : jumps p w := by
  induction w generalizing p with
  | nil => trivial
  | cons a t ih => exact ⟨h.1,ih h.2⟩

theorem jumps_append {p k : ℕ} {w z : List ℕ} (hp : k ≤ p+1)
    (lo : ∀ a ∈ w, k ≤ a) (jw : jumps p w) (gz : good k z) : jumps p (w++z) := by
  induction w generalizing p with
  | nil =>
    cases z with
    | nil => trivial
    | cons a z =>
      obtain ⟨rfl,_,tail⟩ := (good_cons_iff ..).mp gz
      exact ⟨hp,tail⟩
  | cons a w ih =>
    have ha := lo a (by simp)
    exact ⟨jw.1,ih (by omega) (fun x hx => lo _ (by simp [hx])) jw.2⟩

theorem graft_good {k : ℕ} {w z : List ℕ} (hw : good (k+1) w) (hz : good k z) :
    good k (k::(w++z)) := by
  apply (good_cons_iff ..).mpr
  refine ⟨rfl,fun a ha => ?_,?_⟩
  · rcases List.mem_append.mp ha with h|h
    · exact (Nat.le_succ k).trans (hw.1 _ h)
    · exact hz.1 _ h
  · apply jumps_append (Nat.le_succ _) (fun a ha => (Nat.le_succ k).trans (hw.1 a ha)) _ hz
    cases w with
    | nil => trivial
    | cons a t =>
      obtain ⟨rfl,_,tail⟩ := (good_cons_iff ..).mp hw
      exact ⟨le_rfl,tail⟩

inductive Forest where
  | nil
  | node (children siblings : Forest)
  deriving DecidableEq, Repr

def Forest.word (k : ℕ) : Forest → List ℕ
  | .nil => []
  | .node c s => k::(c.word (k+1) ++ s.word k)

theorem Forest.word_good (f : Forest) (k : ℕ) : good k (f.word k) := by
  induction f generalizing k with
  | nil => exact good_nil _
  | node c s hc hs => exact graft_good (hc _) (hs _)

theorem Forest.split_unique {k : ℕ} {u v x y : List ℕ} (hu : good (k+1) u)
    (hv : good k v) (hx : good (k+1) x) (hy : good k y) (eqn : u++v=x++y) :
    u=x ∧ v=y := by
  have cut (l r : List ℕ) (hl : good (k+1) l) (hr : good k r) :
      (l++r).takeWhile (fun a => decide (k<a))=l := by
    have all : ∀ a∈l, decide (k<a)=true := fun a ha => decide_eq_true (hl.1 a ha)
    rw [List.takeWhile_append_of_pos all]
    cases r with
    | nil => simp
    | cons a r =>
      obtain ⟨rfl,_,_⟩ := (good_cons_iff ..).mp hr
      simp
  have same : u=x := (cut u v hu hv).symm.trans ((congrArg _ eqn).trans (cut x y hx hy))
  exact ⟨same,List.append_cancel_left (same ▸ eqn)⟩

theorem Forest.word_injective (k : ℕ) : Function.Injective (Forest.word k) := by
  intro f
  induction f generalizing k with
  | nil =>
    intro g h;cases g <;> simp_all [word]
  | node c s hc hs =>
    intro g h;cases g with
    | nil => simp [word] at h
    | node a b =>
      have hh := List.cons.inj h
      obtain ⟨eqc,eqs⟩ := split_unique (c.word_good _) (s.word_good _) (a.word_good _) (b.word_good _) hh.2
      rw [hc _ eqc,hs _ eqs]

theorem good_decompose {k : ℕ} {t : List ℕ} (lo : ∀ a ∈ t, k ≤ a) (j : jumps k t) :
    ∃ u z : List ℕ, t=u++z ∧ good (k+1) u ∧ good k z := by
  let test := fun a : ℕ => decide (k<a)
  let u := t.takeWhile test
  let z := t.dropWhile test
  have eqn : t=u++z := (List.takeWhile_append_dropWhile ..).symm
  have all : ∀ a∈u, k+1 ≤ a := by
    intro a ha
    have hh : test a = true := List.mem_takeWhile_imp (p:=test) (l:=t) ha
    exact of_decide_eq_true hh
  have pre : jumps k u := jumps_left (eqn ▸ j : jumps k (u++z))
  have suffix (l r : List ℕ) (p : ℕ) (h : jumps p (l++r)) : ∃ a, jumps a r := by
    induction l generalizing p with
    | nil => exact ⟨p,h⟩
    | cons a l ih => exact ih _ h.2
  refine ⟨u,z,eqn,?_,?_⟩
  · generalize hu : u = w at all pre ⊢
    cases w with
    | nil => exact good_nil _
    | cons a w =>
      have e : a=k+1 := Nat.le_antisymm pre.1 (all _ (by simp))
      apply (good_cons_iff ..).mpr;exact ⟨e,fun x hx => all _ (by simp [hx]),e ▸ pre.2⟩
  · have low (a : ℕ) (ha : a ∈ z) := lo a (eqn ▸ List.mem_append_right u ha)
    obtain ⟨p,jz⟩ := suffix u z k (eqn ▸ j)
    have zero_head := List.head?_dropWhile_not test t
    cases he : z with
    | nil => exact good_nil _
    | cons a z' =>
      rw [show t.dropWhile test=z from rfl,he] at zero_head
      have non : ¬ k<a := by simpa [test] using zero_head
      have e : a=k := Nat.le_antisymm (by omega) (low a (by simp [he]))
      rw [he] at jz
      exact (good_cons_iff ..).mpr ⟨e,fun x hx => low _ (by simp [he,hx]),e ▸ jz.2⟩

theorem good_has_forest (k : ℕ) (w : List ℕ) (h : good k w) : ∃ f : Forest, f.word k=w := by
  match w with
  | [] => exact ⟨.nil,rfl⟩
  | a::t =>
    obtain ⟨ea,lo,j⟩ := (good_cons_iff ..).mp h
    subst a
    obtain ⟨u,z,e,hu,hz⟩ := good_decompose lo j
    obtain ⟨c,hc⟩ := good_has_forest (k+1) u hu
    obtain ⟨s,hs⟩ := good_has_forest k z hz
    exact ⟨.node c s,by simp [Forest.word,hc,hs,e]⟩
termination_by w.length
decreasing_by all_goals simp only [e,List.length_cons,List.length_append];omega

end Conjectures.Rascoe

/-! # Counting labeled forests by their total weight

The generating function for a sequence of trees is the reciprocal of
one minus the generating function for a single tree. Coefficients count
the actual finite set of level words by the unique decomposition.
-/
namespace Conjectures.Rascoe
open Finset PowerSeries
open scoped PowerSeries
noncomputable section

def Forest.cost (b : ℕ → ℕ) (k : ℕ) : Forest → ℕ
  | .nil => 0
  | .node c s => b k+1+c.cost b (k+1)+s.cost b k

theorem Forest.cost_word (f : Forest) (b : ℕ → ℕ) (k : ℕ) :
    f.cost b k = ((f.word k).map fun a => b a+1).sum := by
  induction f generalizing k with
  | nil => rfl
  | node c s hc hs => simp [cost,word,hc,hs,Nat.add_assoc]

def join (p : Forest × Forest) : Forest := .node p.1 p.2

theorem join_inj : Function.Injective join := by rintro ⟨a,b⟩ ⟨c,d⟩ h;cases h;rfl

def bounded : ℕ → Finset Forest
  | 0 => {.nil}
  | n+1 => insert .nil (((bounded n) ×ˢ (bounded n)).image join)

theorem in_bounded (f : Forest) (b : ℕ → ℕ) (k n : ℕ) (h : f.cost b k ≤ n) : f∈bounded n := by
  induction n generalizing f k with
  | zero =>
    cases f with
    | nil => simp [bounded]
    | node c s => simp [Forest.cost] at h
  | succ n ih =>
    cases f with
    | nil => simp [bounded]
    | node c s =>
      rw [bounded]; apply mem_insert_of_mem
      apply mem_image.mpr; refine ⟨(c,s),mem_product.mpr ⟨ih c (k+1) ?_,ih s k ?_⟩,rfl⟩ <;>
        simp only [Forest.cost] at h <;> omega

def slice (b : ℕ → ℕ) (k n : ℕ) := (bounded n).filter (fun f => f.cost b k=n)

@[simp] theorem mem_slice {b : ℕ → ℕ} {k n : ℕ} {f : Forest} : f∈slice b k n ↔ f.cost b k=n := by
  simp only [slice,mem_filter];exact ⟨And.right,fun h => ⟨in_bounded f b k n h.le,h⟩⟩

theorem slice_zero (b : ℕ → ℕ) (k : ℕ) : slice b k 0 = {.nil} := by
  ext f;cases f <;> simp [Forest.cost]

def joined (b : ℕ → ℕ) (k : ℕ) (ij : ℕ × ℕ) : Finset Forest :=
  ((slice b (k+1) ij.1) ×ˢ (slice b k ij.2)).image join

@[simp] theorem mem_joined {b : ℕ → ℕ} {k : ℕ} {ij : ℕ × ℕ} {c s : Forest} :
    .node c s ∈ joined b k ij ↔ c.cost b (k+1)=ij.1 ∧ s.cost b k=ij.2 := by
  simp [joined,join]

theorem slice_shift (b : ℕ → ℕ) (k n : ℕ) :
    slice b k (b k+1+n)=(antidiagonal n).biUnion (joined b k) := by
  ext f
  cases f with
  | nil => simp [Forest.cost,joined,join];omega
  | node c s =>
    simp only [mem_slice, Forest.cost,mem_biUnion,HasAntidiagonal.mem_antidiagonal,mem_joined]
    constructor
    · intro h
      exact ⟨(c.cost b (k+1), s.cost b k),by dsimp;omega,rfl,rfl⟩
    · rintro ⟨⟨i,j⟩,h,hi,hj⟩;dsimp at *;omega

theorem count_shift (b : ℕ → ℕ) (k n : ℕ) :
    (slice b k (b k+1+n)).card =
    ∑ ij∈antidiagonal n,(slice b (k+1) ij.1).card*(slice b k ij.2).card := by
  rw [slice_shift,card_biUnion]
  · apply sum_congr rfl;intro ij h;rw [joined,card_image_of_injective _ join_inj,card_product]
  · intro i hi j hj hne;apply Finset.disjoint_left.mpr
    intro f hfi hfj
    cases f with
    | nil => simpa [joined,join] using hfi
    | node c s =>
      obtain ⟨h₁,h₂⟩ := mem_joined.mp hfi;obtain ⟨h₃,h₄⟩ := mem_joined.mp hfj
      exact hne (Prod.ext (h₁.symm.trans h₃) (h₂.symm.trans h₄))

theorem slice_low {b : ℕ → ℕ} {k n : ℕ} (hn : 0 < n) (h : n < b k+1) : slice b k n=∅ := by
  ext f;cases f <;> simp [Forest.cost] <;> omega

def F (b : ℕ → ℕ) (k : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun n => (slice b k n).card

theorem series_eq (b : ℕ → ℕ) (k : ℕ) :
    F b k = 1 + X^(b k+1)*(F b (k+1)*F b k) := by
  ext n
  rw [map_add,coeff_X_pow_mul']
  by_cases h : b k+1 ≤ n
  · rw [if_pos h,coeff_one,if_neg (by omega),zero_add,coeff_mul]
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
    simpa [F,count_shift] using (show ((slice b k (b k+1+s)).card : ℚ) =
      ∑ ij ∈ antidiagonal s,((slice b (k+1) ij.1).card : ℚ)*(slice b k ij.2).card by
        exact_mod_cast count_shift b k s)
  · rw [if_neg h,add_zero]
    by_cases hn : n=0
    · subst n;simp [F,slice_zero]
    · simp [F,slice_low (Nat.pos_of_ne_zero hn) (Nat.lt_of_not_ge h),coeff_one,hn]

def stepSeries (e : ℕ) (A : ℚ⟦X⟧) : ℚ⟦X⟧ := (1-X^(e+1)*A)⁻¹

theorem F_fraction (b : ℕ → ℕ) (k : ℕ) : F b k = stepSeries (b k) (F b (k+1)) := by
  symm;unfold stepSeries
  apply (inv_eq_iff_mul_eq_one (ψ:=1-X^(b k+1)*F b (k+1)) (by simp)).mpr
  have h:=series_eq b k
  linear_combination h

def wordSlice (b : ℕ → ℕ) (k n : ℕ) : Finset (List ℕ) := (slice b k n).image (Forest.word k)

theorem mem_wordSlice {b : ℕ → ℕ} {k n : ℕ} {w : List ℕ} :
    w∈wordSlice b k n ↔ good k w ∧ (w.map fun a => b a+1).sum=n := by
  constructor
  · intro h;obtain ⟨f,hf,rfl⟩ := mem_image.mp h
    exact ⟨f.word_good _,f.cost_word b k ▸ mem_slice.mp hf⟩
  · rintro ⟨hw,hn⟩;obtain ⟨f,rfl⟩ := good_has_forest k w hw
    exact mem_image.mpr ⟨f,mem_slice.mpr ((f.cost_word _ _).trans hn),rfl⟩

theorem word_coefficient (b : ℕ → ℕ) (k n : ℕ) :
    coeff n (F b k) = ((wordSlice b k n).card : ℚ) := by
  simp [F,wordSlice,card_image_of_injective _ (Forest.word_injective _)]

end
end Conjectures.Rascoe

/-! # Truncations of the continued fraction

One new level improves coefficient agreement by at least one power of X.
This gives the coefficients of the original finite truncations without
assuming an unspecified value for an infinite continued fraction.
-/
namespace Conjectures.Rascoe
open PowerSeries Finset
open scoped PowerSeries
noncomputable section

def finiteCF (b : ℕ → ℕ) (k : ℕ) : ℕ → ℚ⟦X⟧
  | 0 => 1
  | n+1 => stepSeries (b k) (finiteCF b (k+1) n)

theorem step_mul (e : ℕ) (f : ℚ⟦X⟧) : (1-X^(e+1)*f)*stepSeries e f=1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

theorem step_difference (e : ℕ) (f g : ℚ⟦X⟧) : stepSeries e f - stepSeries e g =
    X^(e+1)*(f-g)*(stepSeries e f*stepSeries e g) := by
  have hf:=step_mul e f
  have hg:=step_mul e g
  linear_combination stepSeries e g*hf - stepSeries e f*hg

theorem truncation (b : ℕ → ℕ) (n k : ℕ) :
    (X : ℚ⟦X⟧)^n ∣ F b k-finiteCF b k n := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    obtain ⟨u,hu⟩ := ih (k+1)
    rw [F_fraction b k,finiteCF,step_difference,hu]
    refine ⟨X^(b k)*u*(stepSeries (b k) (F b (k+1)) * stepSeries (b k) (finiteCF b (k+1) n)),?_⟩
    simp only [pow_succ];ring

theorem finite_count (b : ℕ → ℕ) (k n d : ℕ) (h : n<d) :
    coeff n (finiteCF b k d)=((wordSlice b k n).card : ℚ) := by
  have v:=X_pow_dvd_iff.mp (truncation b d k) n h
  rw [map_sub,sub_eq_zero] at v
  exact v.symm.trans (word_coefficient ..)

def oddPair (i : ℕ) := 2*(i/2)

export OMA.S_oeis_a226729 (Wd a)

theorem paired_trunc (d k : ℕ) : (Wd d k)⁻¹=finiteCF oddPair (2*k) (2*d) := by
  induction d generalizing k with
  | zero => simp [Wd,finiteCF]
  | succ d ih =>
    rw [show 2*(d+1)=2*d+1+1 by omega,finiteCF,finiteCF,Wd,ih]
    simp only [stepSeries,oddPair]
    rw [show 2*k/2=k by omega, show (2*k+1)/2=k by omega, show 2*k+1+1=2*(k+1) by omega]

theorem composition_count (n : ℕ) : a n = ((wordSlice oddPair 0 n).card : ℚ) := by
  rw [a,paired_trunc];exact finite_count _ _ _ _ (by omega)

end
end Conjectures.Rascoe

/-! # Pairing two consecutive continued-fraction levels

In a nonempty forest inspect the first root and its first child. The two
possibilities with only one residual forest give the two horizontal
colors. Two residual forests give an up-step, an excursion and a return.
-/
namespace Conjectures.Rascoe
noncomputable section

inductive Mot where
  | point
  | flat (color : Bool) (tail : Mot)
  | arch (inside tail : Mot)
  deriving DecidableEq, Repr

def Mot.pair : Mot → Forest × Forest
  | .point => (.nil,.nil)
  | .flat false t => (.nil,join t.pair)
  | .flat true t => (.node .nil t.pair.1,t.pair.2)
  | .arch s t => (.node (join s.pair) t.pair.1,t.pair.2)

def Forest.size : Forest → ℕ
  | .nil => 0
  | .node x y => x.size+y.size+1

def unpack : Forest → Forest → Mot
  | .nil, .nil => .point
  | .nil, .node a b => .flat false (unpack a b)
  | .node .nil a, b => .flat true (unpack a b)
  | .node (.node a b) c, d => .arch (unpack a b) (unpack c d)
termination_by a b => a.size+b.size
decreasing_by all_goals simp [Forest.size] <;> omega

theorem pair_unpack (a b : Forest) : (unpack a b).pair=(a,b) := by
  induction a,b using unpack.induct with
  | case1 => rw [unpack,Mot.pair]
  | case2 a b ih => rw [unpack,Mot.pair,ih];rfl
  | case3 a b ih => rw [unpack,Mot.pair,ih]
  | case4 a b c d ih jt => rw [unpack,Mot.pair,ih,jt];rfl

theorem unpack_pair (m : Mot) : unpack m.pair.1 m.pair.2=m := by
  induction m with
  | point => rw [Mot.pair,unpack]
  | flat c t ih => cases c <;> simp [Mot.pair,join,unpack,ih]
  | arch s t hs ht => simp [Mot.pair,join,unpack,hs,ht]

def Mot.cost (h : ℕ) : Mot → ℕ
  | .point => 2*h+1
  | .flat _ t => 2*h+1+t.cost h
  | .arch u t => 2*h+1+u.cost (h+1)+t.cost h

theorem Mot.cost_pair (m : Mot) (h : ℕ) : (join m.pair).cost oddPair (2*h)=m.cost h := by
  induction m generalizing h with
  | point => simp [join,pair,Forest.cost,cost,oddPair]
  | flat color t ih =>
    have hh:=ih h
    cases color <;> simp [join,pair,Forest.cost,cost,oddPair] at * <;> omega
  | arch s t hs ht =>
    have h₁:=hs (h+1);have h₂:=ht h
    simp [join,pair,Forest.cost,cost,oddPair,show 2*h+1+1=2*(h+1) by omega] at *
    omega

abbrev Flag := Bool × Bool

def delta (a : Flag) : ℤ := (if a.1 then 1 else 0) - (if a.2 then 1 else 0)

def bal (w : List Flag) : ℤ := (w.map delta).sum

@[simp] theorem bal_nil : bal []=0 := rfl
@[simp] theorem bal_cons (a : Flag) (w : List Flag) : bal (a::w)=delta a+bal w := rfl
@[simp] theorem bal_append (u v : List Flag) : bal (u++v)=bal u+bal v := by simp [bal]

def safe (z : ℤ) : List Flag → Prop
  | [] => 0 ≤ z
  | a::w => 0 ≤ z ∧ safe (z+delta a) w

def excursion (w : List Flag) := safe 0 w ∧ bal w=0

theorem safe_start {z : ℤ} {w : List Flag} (h : safe z w) : 0≤z := by cases w <;> simp_all [safe]

theorem safe_append (z : ℤ) (u v : List Flag) :
    safe z (u++v) ↔ safe z u ∧ safe (z+bal u) v := by
  induction u generalizing z with
  | nil => simp [safe];exact fun h => safe_start h
  | cons a u ih => simp [safe,ih,Int.add_assoc,and_assoc]

theorem safe_mono {z t : ℤ} (hz : z≤t) (w : List Flag) (hw : safe z w) : safe t w := by
  induction w generalizing z t with
  | nil => exact hw.trans hz
  | cons a w ih => exact ⟨hw.1.trans hz,ih (by omega : z+delta a≤t+delta a) hw.2⟩

def Mot.steps : Mot → List Flag
  | .point => []
  | .flat c t => (c,c)::t.steps
  | .arch u t => (true,false)::(u.steps++(false,true)::t.steps)

theorem Mot.exc (m : Mot) : excursion m.steps := by
  induction m with
  | point => exact ⟨le_rfl,rfl⟩
  | flat c t ih => simpa [steps,excursion,safe,delta] using ih
  | arch u t hu ht =>
    obtain ⟨h₁,e₁⟩:=hu;obtain ⟨h₂,e₂⟩:=ht
    simp [steps,excursion,safe,delta,safe_append,e₁,e₂,h₂,safe_mono (by decide : (0:ℤ)≤1) _ h₁]

def scan (z : ℤ) : List Flag → ℕ
  | [] => 0
  | a::w => if 0≤z+delta a then 1+scan (z+delta a) w else 0

theorem scan_stop (z : ℤ) (w t : List Flag) (hs : safe z w) (he : z+bal w=0) :
    scan z (w++(false,true)::t)=w.length := by
  induction w generalizing z with
  | nil => simp [bal] at he;subst z;simp [scan,delta]
  | cons a w ih =>
    simp only [List.cons_append,scan,List.length_cons,if_pos (safe_start hs.2)]
    rw [ih _ hs.2 (by simpa [bal_cons,add_assoc] using he),Nat.add_comm]

theorem split_exc {u v x y : List Flag} (hu : excursion u) (hx : excursion x)
    (eqn : u++(false,true)::v=x++(false,true)::y) : u=x ∧ v=y := by
  have size : u.length=x.length :=
    (scan_stop 0 u v hu.1 (by simp [hu.2])).symm.trans
      ((congrArg (scan 0) eqn).trans (scan_stop 0 x y hx.1 (by simp [hx.2])))
  have first := congrArg (List.take u.length) eqn
  have ux : u=x := by simpa [size] using first
  subst x;exact ⟨rfl,(List.cons.inj (List.append_cancel_left eqn)).2⟩

theorem Mot.steps_injective : Function.Injective Mot.steps := by
  intro m
  induction m with
  | point =>
    intro n h;cases n <;> simp_all [steps]
  | flat c t ih =>
    intro n h;cases n with
    | point => simp [steps] at h
    | flat c' t' => simp only [steps,List.cons.injEq,Prod.mk.injEq,and_self] at h
                    obtain ⟨rfl,ht⟩:=h;rw [ih ht]
    | arch => cases c <;> simp [steps] at h
  | arch u t hu ht =>
    intro n h;cases n with
    | point => simp [steps] at h
    | flat c t' => cases c <;> simp [steps] at h
    | arch a b =>
      obtain ⟨h₁,h₂⟩:=split_exc u.exc a.exc (List.cons.inj h).2
      rw [hu h₁,ht h₂]

theorem first_down (z : ℤ) (w : List Flag) (hz : 0≤z) (he : z+bal w<0) :
    ∃ u t, w=u++(false,true)::t ∧ safe z u ∧ z+bal u=0 := by
  induction w generalizing z with
  | nil => simp at he;omega
  | cons a w ih =>
    by_cases hh : 0≤z+delta a
    · obtain ⟨u,t,eqn,hs,e⟩:=ih (z+delta a) hh (by simpa [add_assoc] using he)
      exact ⟨a::u,t,by simp [eqn],⟨hz,hs⟩,by simpa [add_assoc] using e⟩
    · have flag : a=(false,true) := by
        rcases a with ⟨l,r⟩;cases l <;> cases r <;> norm_num [delta] at hh ⊢ <;> omega
      subst a
      have z0 : z=0 := by norm_num [delta] at hh;omega
      exact ⟨[],w,rfl,hz,by simp [z0]⟩

theorem excursion_of_steps (w : List Flag) (hw : excursion w) : ∃ m : Mot,m.steps=w := by
  match w with
  | [] => exact ⟨.point,rfl⟩
  | (b,c)::t =>
    obtain ⟨hs,he⟩:=hw
    cases b <;> cases c
    · obtain ⟨m,hm⟩:=excursion_of_steps t (by simpa [excursion,safe,delta] using And.intro hs he)
      exact ⟨.flat false m,by simp [Mot.steps,hm]⟩
    · have h:=safe_start hs.2;norm_num [delta] at h
    · have e : bal t = -1 := by simp [delta] at he;omega
      obtain ⟨u,v,et,hu,hb⟩:=first_down 0 t le_rfl (by omega)
      have hx : excursion u:=⟨hu,by omega⟩
      have safeTail := (safe_append 1 u ((false,true)::v)).mp (by simpa [et,delta] using hs.2)
      have hy : excursion v := by
        constructor
        · simpa [safe,delta,hx.2] using safeTail.2.2
        · rw [et,bal_append,hx.2,bal_cons] at e;simp [delta] at e;omega
      obtain ⟨a,ha⟩:=excursion_of_steps u hx
      obtain ⟨b,hb⟩:=excursion_of_steps v hy
      exact ⟨.arch a b,by simp [Mot.steps,ha,hb,et]⟩
    · obtain ⟨m,hm⟩:=excursion_of_steps t (by simpa [excursion,safe,delta] using And.intro hs he)
      exact ⟨.flat true m,by simp [Mot.steps,hm]⟩
termination_by w.length
decreasing_by all_goals simp_all [List.length_append] <;> omega

end
end Conjectures.Rascoe

/-! # Dyck paths in run coordinates

A nonempty Dyck path begins with an ascent and ends with a descent.
Its successive positive up- and down-run lengths determine it uniquely.
The lowest vertex of each down-run is its endpoint.
-/
namespace Conjectures.Rascoe
noncomputable section

abbrev Runs := List (ℕ × ℕ)

def sign (b : Bool) : ℤ := if b then 1 else -1

def height (w : List Bool) : ℤ := (w.map sign).sum

@[simp] theorem height_nil : height []=0 := rfl
@[simp] theorem height_cons (b : Bool) (w : List Bool) : height (b::w)=sign b+height w := rfl
@[simp] theorem height_append (w t : List Bool) : height (w++t)=height w+height t := by simp [height]

def valid (z : ℤ) : List Bool → Prop
  | [] => 0≤z
  | b::w => 0≤z ∧ valid (z+sign b) w

theorem valid_start {z : ℤ} {w : List Bool} (hw : valid z w) : 0≤z := by cases w <;> simp_all [valid]

theorem valid_prefix (z : ℤ) (w : List Bool) :
    valid z w ↔ ∀ i : ℕ, 0 ≤ z+height (w.take i) := by
  induction w generalizing z with
  | nil => simp [valid]
  | cons b w ih =>
    rw [valid,ih];constructor
    · rintro ⟨hz,h⟩ i;cases i with
      | zero => simpa using hz
      | succ i => simpa [add_assoc] using h i
    · intro h;exact ⟨by simpa using h 0, fun i => by simpa [add_assoc] using h (i+1)⟩

def peaks (z : ℤ) : List Bool → ℤ
  | [] => 0
  | b::w => (if b=true ∧ w.head?=some false then z+1 else 0) + peaks (z+sign b) w

def rep (b : Bool) (n : ℕ) := List.replicate n b

def bits : Runs → List Bool
  | [] => []
  | (u,d)::r => rep true (u+1) ++ rep false (d+1) ++ bits r

def total (s : List ℕ) : ℕ := (s.map (·+1)).sum

def endHt (r : Runs) : ℤ := (total (r.map Prod.fst):ℤ) - (total (r.map Prod.snd):ℤ)

@[simp] theorem total_nil : total []=0 := rfl
@[simp] theorem total_cons (a : ℕ) (l : List ℕ) : total (a::l) = (a+1)+total l := rfl
@[simp] theorem endHt_nil : endHt []=0 := by simp [endHt]
@[simp] theorem endHt_cons (u d : ℕ) (r : Runs) : endHt ((u,d)::r)=(u:ℤ)-d+endHt r := by
  simp [endHt];ring

theorem height_rep (b : Bool) (n : ℕ) : height (rep b n)=n*sign b := by
  induction n with
  | zero => simp [rep]
  | succ n ih => simp [rep,List.replicate_succ,height_cons] at *;push_cast;linear_combination ih

theorem bits_height (r : Runs) : height (bits r)=endHt r := by
  induction r with
  | nil => rfl
  | cons p r ih => rcases p with ⟨u,d⟩;simp [bits,height_rep,sign,ih];ring

theorem bits_length (r : Runs) : (bits r).length=total (r.map Prod.fst)+total (r.map Prod.snd) := by
  induction r with
  | nil => rfl
  | cons p r ih => rcases p with ⟨u,d⟩;simp [bits,rep,ih];omega

def runSafe (z : ℤ) : Runs → Prop
  | [] => 0≤z
  | (u,d)::r => 0≤z ∧ runSafe (z+u-d) r

theorem run_prefix (z : ℤ) (r : Runs) : runSafe z r ↔ ∀ i : ℕ, 0≤z+endHt (r.take i) := by
  induction r generalizing z with
  | nil => simp [runSafe]
  | cons p r ih =>
    obtain ⟨u,d⟩:=p;rw [runSafe,ih]
    constructor
    · rintro ⟨hz,h⟩ i;cases i with
      | zero => simpa using hz
      | succ i => simpa [add_sub_assoc,add_assoc] using h i
    · intro h
      exact ⟨by simpa using h 0,fun i => by simpa [add_sub_assoc,add_assoc] using h (i+1)⟩

theorem valid_ups (z : ℤ) (n : ℕ) (w : List Bool) :
    valid z (rep true n++w) ↔ 0≤z ∧ valid (z+n) w := by
  induction n generalizing z with
  | zero => simp [rep];exact fun h => valid_start h
  | succ n ih =>
    change (0≤z ∧ valid (z+1) (rep true n++w)) ↔ _
    rw [ih]
    have e : z+1+n=z+(n+1:ℕ) := by push_cast;ring
    rw [e];constructor
    · rintro ⟨hz,_,hw⟩;exact ⟨hz,hw⟩
    · rintro ⟨hz,hw⟩;exact ⟨hz,by omega,hw⟩

theorem valid_downs (z : ℤ) (n : ℕ) (w : List Bool) :
    valid z (rep false n++w) ↔ valid (z-n) w := by
  induction n generalizing z with
  | zero => simp [rep]
  | succ n ih =>
    change (0≤z ∧ valid (z+sign false) (rep false n++w)) ↔ _
    rw [ih];simp [sign,show z+-1-n=z-(n+1) by ring]
    exact fun h => by have := valid_start h;omega

theorem bits_valid (r : Runs) (z : ℤ) : valid z (bits r) ↔ runSafe z r := by
  induction r generalizing z with
  | nil => rfl
  | cons p r ih =>
    obtain ⟨u,d⟩:=p
    simp only [bits,List.append_assoc,valid_ups,valid_downs,ih,runSafe]
    push_cast;ring_nf

def peakRuns (z : ℤ) : Runs → ℤ
  | [] => 0
  | (u,d)::r => (z+u+1) + peakRuns (z+u-d) r

theorem peaks_downs (z : ℤ) (n : ℕ) (w : List Bool) :
    peaks z (rep false n++w)=peaks (z-n) w := by
  induction n generalizing z with
  | zero => simp [rep]
  | succ n ih =>
    change 0+peaks (z-1) (rep false n++w)=_
    rw [zero_add,ih];congr 1;push_cast;ring

theorem peaks_ups (z : ℤ) (n : ℕ) (w : List Bool) :
    peaks z (rep true (n+1)++false::w)=(z+(n+1))+peaks (z+(n+1)) (false::w) := by
  induction n generalizing z with
  | zero => simp [rep,peaks,sign]
  | succ n ih =>
    change (if true=true ∧ (rep true (n+1)++false::w).head?=some false then _ else _)+ _=_
    have hh : (rep true (n+1)++false::w).head?=some true := by simp [rep,List.replicate_succ]
    have hn : ¬ (true=true ∧ (rep true (n+1)++false::w).head?=some false) := by simp [hh]
    rw [if_neg hn,zero_add]
    change peaks (z+1) (rep true (n+1)++false::w)=_
    rw [ih];push_cast;ring_nf

theorem bits_peaks (r : Runs) (z : ℤ) : peaks z (bits r)=peakRuns z r := by
  induction r generalizing z with
  | nil => rfl
  | cons p r ih =>
    obtain ⟨u,d⟩:=p
    rw [bits,List.append_assoc]
    change peaks z (rep true (u+1)++false::(rep false d++bits r))=_
    rw [peaks_ups]
    change _ + peaks _ (rep false (d+1)++bits r)=_
    rw [peaks_downs,ih,peakRuns];push_cast;ring_nf

def lead (b : Bool) (w : List Bool) := (w.takeWhile (· == b)).length

theorem lead_rep (b : Bool) (n : ℕ) (w : List Bool) (h : w.head?≠some b) :
    lead b (rep b n++w)=n := by
  unfold lead rep
  rw [List.takeWhile_append_of_pos (by simp_all)]
  cases w <;> simp_all

theorem bits_head (r : Runs) : (bits r).head? ≠ some false := by
  cases r with
  | nil => simp [bits]
  | cons p r => rcases p with ⟨u,d⟩;simp [bits,rep,List.replicate_succ]

theorem bits_injective : Function.Injective bits := by
  intro r
  induction r with
  | nil => intro s h;cases s with
           | nil => rfl
           | cons p s => rcases p with ⟨u,d⟩;simp [bits,rep,List.replicate_succ] at h
  | cons p r ih =>
    obtain ⟨u,d⟩:=p
    intro s h;cases s with
    | nil => simp [bits,rep,List.replicate_succ] at h
    | cons q s =>
      obtain ⟨v,e⟩:=q
      simp only [bits,List.append_assoc] at h
      have hu := congrArg (lead true) h
      rw [lead_rep _ _ _ (by simp [rep,List.replicate_succ]),lead_rep _ _ _ (by simp [rep,List.replicate_succ])] at hu
      have uv : u=v:=by omega
      subst v;have ht:=List.append_cancel_left h
      have hd:=congrArg (lead false) ht
      rw [lead_rep _ _ _ (bits_head r),lead_rep _ _ _ (bits_head s)] at hd
      have de : d=e:=by omega
      subst e;rw [ih (List.append_cancel_left ht)]

theorem initial_run (b : Bool) (w : List Bool) :
    ∃ n r, w=rep b n++r ∧ r.head?≠some b := by
  induction w with
  | nil => exact ⟨0,[],rfl,by simp⟩
  | cons a w ih =>
    by_cases e : a=b
    · subst a;obtain ⟨n,r,h,hr⟩:=ih
      exact ⟨n+1,r,by simp [rep,List.replicate_succ,h],hr⟩
    · exact ⟨0,a::w,rfl,by simpa using e⟩

theorem has_runs (w : List Bool) (first : w.head?≠some false) (last : w.getLast?≠some true) :
    ∃ r : Runs, bits r=w := by
  match w with
  | [] => exact ⟨[],rfl⟩
  | b::t =>
    have e : b=true := by cases b <;> simp_all
    subst b
    obtain ⟨u,v,et,hv⟩:=initial_run true t
    have en : true::t=rep true (u+1)++v := by simp [et,rep,List.replicate_succ]
    cases ev : v with
    | nil =>
      rw [en,ev] at last;simp [rep,List.replicate_succ'] at last
    | cons c v' =>
      have cf : c=false := by cases c <;> simp_all
      subst c
      obtain ⟨d,s,ev',hs⟩:=initial_run false v'
      have eqn : true::t=rep true (u+1)++rep false (d+1)++s := by
        rw [en,ev,ev'];simp [rep,List.replicate_succ,List.append_assoc]
      have ends : s.getLast?≠some true := by
        intro q
        have ne : s≠[] := by intro es;simp [es] at q
        apply last;rw [eqn,List.getLast?_append_of_ne_nil _ ne];exact q
      obtain ⟨r,hr⟩:=has_runs s hs ends
      exact ⟨(u,d)::r,by simpa [bits,hr] using eqn.symm⟩
termination_by w.length
decreasing_by
  have hl:=congrArg List.length eqn
  simp [rep] at hl;simp only [List.length_cons];omega

theorem dyck_has_runs (w : List Bool) (hs : valid 0 w) (he : height w=0) :
    ∃ r : Runs, bits r=w := by
  apply has_runs
  · cases w with
    | nil => simp
    | cons b t => cases b with
      | false => have hn:=valid_start hs.2;norm_num [sign] at hn
      | true => simp
  · intro h
    obtain ⟨l,eqn⟩ := List.getLast?_eq_some_iff.mp h
    have hp := (valid_prefix 0 w).mp hs l.length
    rw [eqn] at hp he
    simp [sign] at hp he;omega

end
end Conjectures.Rascoe

/-! # Encoding ascent and descent run endpoints

A lane marks the last position of each run. At time t the number of
marks seen is the number of complete runs of that lane. Comparing the
two lane prefixes is equivalent to comparing every pair of endpoints.
-/
namespace Conjectures.Rascoe
noncomputable section

def lane : List ℕ → List Bool
  | [] => []
  | n::l => rep false n++true::lane l

@[simp] theorem lane_len (l : List ℕ) : (lane l).length=total l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [lane,rep,ih,List.count_replicate];omega

@[simp] theorem lane_count (l : List ℕ) : (lane l).count true=l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [lane,rep,ih,List.count_replicate]

def parse (a : ℕ) : List Bool → List ℕ
  | [] => []
  | false::w => parse (a+1) w
  | true::w => a::parse 0 w

theorem parse_rep (a n : ℕ) (w : List Bool) : parse a (rep false n++w)=parse (a+n) w := by
  induction n generalizing a with
  | zero => simp [rep]
  | succ n ih => change parse (a+1) (rep false n++w)=_;rw [ih];congr 1;omega

theorem parse_lane (l : List ℕ) : parse 0 (lane l)=l := by
  induction l with
  | nil => rfl
  | cons n l ih => simp [lane,parse_rep,parse,ih]

theorem lane_inj : Function.Injective lane := by
  intro a b h;simpa only [parse_lane] using congrArg (parse 0) h

theorem lane_parse (a : ℕ) (w : List Bool) : lane (parse a (w++[true]))=rep false a++w++[true] := by
  induction w generalizing a with
  | nil => simp [parse,lane]
  | cons b w ih =>
    cases b with
    | false =>
      simp only [List.cons_append,parse,ih]
      simp [rep,List.replicate_succ',List.append_assoc]
    | true => simp [parse,lane,ih,rep,List.append_assoc]

theorem lane_ends (l : List ℕ) (h : l≠[]) : (lane l).getLast?=some true := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases e : l=[]
    · simp [e,lane]
    · have endh:=ih e
      have ne : lane l≠[] := by intro q;simp [q] at endh
      simp [lane,endh,List.getLast?_cons_of_ne_nil ne]

theorem lane_peel (l : List ℕ) (h : l≠[]) : (lane l).dropLast++[true]=lane l := by
  obtain ⟨v,ev⟩:=List.getLast?_eq_some_iff.mp (lane_ends l h)
  simp [ev]

theorem taken_endpoint (l : List ℕ) (i t : ℕ) (hi : i≤l.length) :
    i ≤ ((lane l).take t).count true ↔ total (l.take i) ≤ t := by
  induction l generalizing i t with
  | nil => simp_all
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i =>
      have hl : i≤l.length := by simpa using hi
      by_cases ht : t ≤ a
      · have eqn : (lane (a::l)).take t=rep false t := by
          simp [lane,rep,List.take_append,List.take_replicate,min_eq_left ht,Nat.sub_eq_zero_of_le ht]
        simp [eqn,rep,List.count_replicate];omega
      · have hle : a+1≤t := by omega
        obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le hle
        have eqn : (lane (a::l)).take (a+1+s)=rep false a++true::(lane l).take s := by
          simp [lane,rep,List.take_append,List.take_replicate,min_eq_right (by omega : a≤a+1+s),
            show a+1+s-a=s+1 by omega]
        have prior:=ih i s hl
        simp [eqn,rep,List.count_replicate] at *;omega

theorem marks_iff (u d : List ℕ) (len : u.length=d.length) :
    (∀ t : ℕ, ((lane u).take t).count true ≤ ((lane d).take t).count true) ↔
    ∀ j : ℕ, total (d.take j) ≤ total (u.take j) := by
  constructor
  · intro h j
    let i:=min j u.length
    have hi : i≤u.length:=Nat.min_le_right .. 
    have eu : u.take j=u.take i := by simp [i]
    have ed : d.take j=d.take i := by simp [i,len]
    rw [eu,ed]
    apply (taken_endpoint d i _ (len ▸ hi)).mp
    exact ((taken_endpoint u i _ hi).mpr le_rfl).trans (h _)
  · intro h t
    let i:=((lane u).take t).count true
    have hi : i≤u.length := by
      rw [←lane_count];exact (List.take_sublist ..).count_le true
    apply (taken_endpoint d i t (len ▸ hi)).mpr
    exact (h i).trans ((taken_endpoint u i t hi).mp le_rfl)

end
end Conjectures.Rascoe

/-! # The peak-endpoint bijection

Pair the descent-run and ascent-run endpoint indicators at each position.
Both lanes end with a mark. Removing that last pair produces a two-colored
Motzkin excursion. Prefix dominance is exactly the Dyck path condition.
-/
namespace Conjectures.Rascoe
noncomputable section

def Match (r : Runs) (w : List Flag) : Prop :=
  lane (r.map Prod.snd) = (w.map Prod.fst)++[true] ∧
  lane (r.map Prod.fst) = (w.map Prod.snd)++[true]

theorem pair_ext {α β : Type*} {a b : List (α × β)}
    (h : a.map Prod.fst=b.map Prod.fst) (j : a.map Prod.snd=b.map Prod.snd) : a=b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      obtain ⟨h₁,h₂⟩:=List.cons.inj h;obtain ⟨j₁,j₂⟩:=List.cons.inj j
      rw [Prod.ext h₁ j₁,ih h₂ j₂]

theorem Match.unique_runs {r s : Runs} {w : List Flag} (h : Match r w) (j : Match s w) : r=s :=
  pair_ext (lane_inj (h.2.trans j.2.symm)) (lane_inj (h.1.trans j.1.symm))

theorem Match.unique_word {r : Runs} {w v : List Flag} (h : Match r w) (j : Match r v) : w=v :=
  pair_ext (List.append_cancel_right (h.1.symm.trans j.1)) (List.append_cancel_right (h.2.symm.trans j.2))

theorem Match.lengths {r : Runs} {w : List Flag} (h : Match r w) :
    total (r.map Prod.fst)=w.length+1 ∧ total (r.map Prod.snd)=w.length+1 := by
  constructor
  · simpa using congrArg List.length h.2
  · simpa using congrArg List.length h.1

theorem match_of_runs (r : Runs) (hr : r≠[]) (he : endHt r=0) : ∃ w, Match r w := by
  let a:=lane (r.map Prod.fst)
  let b:=lane (r.map Prod.snd)
  have e : a.length=b.length := by
    simp only [a,b,lane_len]
    unfold endHt at he;omega
  let u:=a.dropLast
  let d:=b.dropLast
  have l : u.length=d.length := by simp [u,d,e]
  refine ⟨d.zip u,?_,?_⟩
  · rw [List.map_fst_zip l.symm.le];exact (lane_peel _ (by simpa using hr)).symm
  · rw [List.map_snd_zip l.le];exact (lane_peel _ (by simpa using hr)).symm

theorem bal_count (w : List Flag) :
    bal w=((w.map Prod.fst).count true:ℤ)-((w.map Prod.snd).count true:ℤ) := by
  induction w with
  | nil => simp
  | cons p w ih =>
    rcases p with ⟨a,b⟩;cases a <;> cases b <;> simp [delta,ih] <;> ring

theorem Match.balanced {r : Runs} {w : List Flag} (h : Match r w) : bal w=0 := by
  have e₁:=congrArg (List.count true) h.1
  have e₂:=congrArg (List.count true) h.2
  simp at e₁ e₂;rw [bal_count];omega

theorem match_for_word (w : List Flag) (he : bal w=0) : ∃ r : Runs, Match r w := by
  let a:=parse 0 (w.map Prod.snd++[true])
  let b:=parse 0 (w.map Prod.fst++[true])
  have ha : lane a=w.map Prod.snd++[true] := by simpa [a,rep] using lane_parse 0 (w.map Prod.snd)
  have hb : lane b=w.map Prod.fst++[true] := by simpa [b,rep] using lane_parse 0 (w.map Prod.fst)
  have e₁:=congrArg (List.count true) ha
  have e₂:=congrArg (List.count true) hb
  simp at e₁ e₂;rw [bal_count] at he
  have eqn : a.length=b.length:=by omega
  exact ⟨a.zip b, by simpa [List.map_snd_zip eqn.symm.le] using hb,
    by simpa [List.map_fst_zip eqn.le] using ha⟩

theorem safe_prefix (z : ℤ) (w : List Flag) :
    safe z w ↔ ∀ i : ℕ, 0 ≤ z+bal (w.take i) := by
  induction w generalizing z with
  | nil => simp [safe]
  | cons b w ih =>
    rw [safe,ih];constructor
    · rintro ⟨hz,h⟩ i;cases i with
      | zero => simpa using hz
      | succ i => simpa [add_assoc] using h i
    · intro h;exact ⟨by simpa using h 0, fun i => by simpa [add_assoc] using h (i+1)⟩

theorem Match.safe_iff {r : Runs} {w : List Flag} (h : Match r w) :
    runSafe 0 r ↔ safe 0 w := by
  let u:=r.map Prod.fst
  let d:=r.map Prod.snd
  let all:=w++[(true,true)]
  have a : lane u=all.map Prod.snd := by simpa [u,all] using h.2
  have b : lane d=all.map Prod.fst := by simpa [d,all] using h.1
  have full : safe 0 all ↔ safe 0 w := by simp [all,safe_append,safe,h.balanced,delta]
  rw [←full,run_prefix,safe_prefix]
  have main:=marks_iff u d (by simp [u,d])
  simp only [a,b,← List.map_take] at main
  simp only [zero_add,bal_count,sub_nonneg,Int.ofNat_le] 
  simpa [u,d,endHt,List.map_take] using main.symm

end
end Conjectures.Rascoe

/-! # Preservation of the peak-height statistic

Each completed down-run contributes one to all subsequent Motzkin heights.
Each completed up-run subtracts one. Summing those contributions gives the
sum of the Dyck peak heights minus its semilength.
-/
namespace Conjectures.Rascoe
noncomputable section

def moment (z : ℤ) : List Bool → ℤ
  | [] => 0
  | b::w => z+moment (z+(if b then 1 else 0)) w

def profile (z : ℤ) : List Flag → ℤ
  | [] => 0
  | a::w => z+profile (z+delta a) w

theorem profile_lanes (u d : ℤ) (w : List Flag) :
    profile (d-u) w=moment d (w.map Prod.fst)-moment u (w.map Prod.snd) := by
  induction w generalizing u d with
  | nil => simp [profile,moment]
  | cons p w ih =>
    rcases p with ⟨l,r⟩
    change d-u+profile (d-u+delta (l,r)) w = d+moment _ _-(u+moment _ _)
    rw [show d-u+delta (l,r)=(d+(if l then 1 else 0))-(u+(if r then 1 else 0)) by unfold delta;ring,ih];ring

theorem profile_append (z : ℤ) (w t : List Flag) :
    profile z (w++t)=profile z w+profile (z+bal w) t := by
  induction w generalizing z with
  | nil => simp [profile]
  | cons p w ih => simp [profile,ih,add_assoc]

theorem moment_false_rep (z : ℤ) (n : ℕ) (t : List Bool) :
    moment z (rep false n++t)=n*z+moment z t := by
  induction n with
  | zero => simp [rep]
  | succ n ih => change z+moment (z+0) (rep false n++t)=_
                 rw [add_zero,ih];push_cast;ring

def runMoment (j : ℤ) : List ℕ → ℤ
  | [] => 0
  | a::l => (a+1:ℕ)*j + runMoment (j+1) l

theorem moment_lane (j : ℤ) (l : List ℕ) : moment j (lane l)=runMoment j l := by
  induction l generalizing j with
  | nil => rfl
  | cons a l ih => simp [lane,moment_false_rep,moment,runMoment,ih];ring

theorem peak_moments (r : Runs) (z j : ℤ) : peakRuns z r =
    total (r.map Prod.fst) + (runMoment j (r.map Prod.snd)-runMoment j (r.map Prod.fst)) +
    (r.length:ℤ)*z + (r.length+j-1)*endHt r := by
  induction r generalizing z j with
  | nil => simp [peakRuns,runMoment]
  | cons p r ih =>
    obtain ⟨u,d⟩:=p
    simp only [peakRuns,List.map_cons,Prod.fst,Prod.snd,total_cons,runMoment,List.length_cons,
      endHt_cons,ih (z+u-d) (j+1)]
    push_cast;ring

theorem Mot.cost_profile (m : Mot) (h : ℕ) :
    (m.cost h:ℤ) = (m.steps.length+1:ℕ)+2*(profile h m.steps+h) := by
  induction m generalizing h with
  | point => simp [Mot.cost,Mot.steps,profile];ring
  | flat c m ih => simp [Mot.cost,Mot.steps,profile,delta,ih];ring
  | arch u t hu ht =>
    simp [Mot.cost,Mot.steps,profile,profile_append,delta,u.exc.2,hu (h+1),ht h];ring

theorem Match.peak_cost {r : Runs} {m : Mot} (h : Match r m.steps) :
    (m.cost 0:ℤ) = 2*peaks 0 (bits r) - total (r.map Prod.fst) := by
  let all:=m.steps++[(true,true)]
  have a : all.map Prod.snd=lane (r.map Prod.fst) := by simpa [all] using h.2.symm
  have b : all.map Prod.fst=lane (r.map Prod.snd) := by simpa [all] using h.1.symm
  have area:=profile_lanes 0 0 all
  rw [a,b,moment_lane,moment_lane] at area
  have he : endHt r=0 := by simp [endHt,h.lengths.1,h.lengths.2]
  simp [all,profile_append,profile,h.balanced] at area
  have pp:=peak_moments r 0 0
  rw [bits_peaks,he] at *
  have cost:=m.cost_profile 0
  have len:=h.lengths.1
  push_cast at *
  linarith

end
end Conjectures.Rascoe

/-! # The original indexed Boolean definition of a Dyck path

The step function, partial heights, peak-height statistic and finite count
are those in the proposed LeftToSolve statement. The comparisons below
connect their finite-index definitions to the run decomposition.
-/
namespace Conjectures.Rascoe
open Finset
noncomputable section

export OMA.S_oeis_a226729 (step ht IsDyck peakSum T)

def readStep (w : List Bool) (i : ℕ) : ℤ := ((w[i]?).map sign).getD 0

theorem readStep_eq {m : ℕ} (w : Fin m → Bool) (i : ℕ) : readStep (List.ofFn w) i=step w i := by
  by_cases h : i < m
  · simp [readStep,step,h,List.getElem?_eq_getElem (show i < (List.ofFn w).length by simpa),sign]
  · simp [readStep,step,h,List.getElem?_eq_none (show (List.ofFn w).length ≤ i by simpa using Nat.le_of_not_gt h)]

theorem height_next (w : List Bool) (i : ℕ) :
    height (w.take (i+1))=height (w.take i)+readStep w i := by
  by_cases h : i < w.length
  · rw [List.take_succ_eq_append_getElem h,height_append,readStep,List.getElem?_eq_getElem h]
    simp
  · have le := Nat.le_of_not_gt h
    simp [List.take_of_length_le le,List.take_of_length_le (by omega : w.length ≤ i+1),
      readStep,List.getElem?_eq_none le]

theorem ht_eq {m : ℕ} (w : Fin m → Bool) (i : ℕ) : ht w i = height ((List.ofFn w).take i) := by
  induction i with
  | zero => simp [ht]
  | succ i ih => rw [ht,sum_range_succ,← ht,ih,height_next,readStep_eq]

theorem isDyck_iff {m : ℕ} (w : Fin m → Bool) :
    IsDyck w ↔ valid 0 (List.ofFn w) ∧ height (List.ofFn w)=0 := by
  simp only [IsDyck,ht_eq,mem_range,valid_prefix,zero_add,List.take_of_length_le (show (List.ofFn w).length ≤ m by simp)]
  constructor
  · rintro ⟨h,e⟩;refine ⟨fun i => ?_,e⟩
    by_cases hi : i < m+1
    · exact h i hi
    · rw [List.take_of_length_le (by simp;omega),e]
  · rintro ⟨h,e⟩;exact ⟨fun i _=>h i,e⟩

theorem peaks_sum_list (w : List Bool) (z : ℤ) :
    peaks z w = ∑ j∈range w.length,
      if readStep w j=1 ∧ readStep w (j+1)= -1 then z+height (w.take (j+1)) else 0 := by
  induction w generalizing z with
  | nil => simp [peaks]
  | cons b w ih =>
    rw [List.length_cons,sum_range_succ',peaks,ih]
    have head (b : Bool) (w : List Bool) : (readStep (b::w) 0=1 ∧ readStep (b::w) 1= -1) ↔ b=true ∧ w.head?=some false := by
      cases b <;> cases w with
      | nil => decide
      | cons a w => cases a <;> simp [readStep,sign]
    simp only [head b w]
    have rest (j : ℕ) : readStep (b::w) (j+1)=readStep w j := rfl
    simp only [rest,List.take_succ_cons,height_cons]
    rw [add_comm]
    congr 1
    · apply sum_congr rfl;intro i hi
      split_ifs <;> ring
    · split_ifs with h
      · rw [h.1];simp [sign]
      · rfl

theorem peakSum_eq {m : ℕ} (w : Fin m → Bool) : peakSum w=peaks 0 (List.ofFn w) := by
  simp only [peaks_sum_list,List.length_ofFn,readStep_eq,zero_add,← ht_eq,peakSum]

theorem total_length_le (l : List ℕ) : l.length ≤ total l := by
  induction l with
  | nil => simp
  | cons a l ih => simp;omega

theorem peak_upper (r : Runs) (z : ℤ) :
    peakRuns z r ≤ (r.length:ℤ)*(z+total (r.map Prod.fst)-r.length+1) := by
  induction r generalizing z with
  | nil => simp [peakRuns]
  | cons p r ih =>
    obtain ⟨u,d⟩:=p
    have hr:=ih (z+u-d)
    have hle : (r.length:ℤ) ≤ total (r.map Prod.fst) := by
      exact_mod_cast (by simpa only [List.length_map] using total_length_le (r.map Prod.fst) :
        r.length ≤ total (r.map Prod.fst))
    simp only [peakRuns,List.map_cons,Prod.fst,total_cons,List.length_cons]
    push_cast;nlinarith [mul_nonneg (Int.natCast_nonneg r.length) (Int.natCast_nonneg d)]

theorem peak_square (r : Runs) :
    4*peaks 0 (bits r) ≤ ((total (r.map Prod.fst):ℤ)+1)^2 := by
  have h:=peak_upper r 0
  rw [bits_peaks];nlinarith [sq_nonneg ((total (r.map Prod.fst):ℤ)+1-2*r.length)]

theorem peaks_at_least (r : Runs) (z : ℤ) (hz : runSafe z r) :
    total (r.map Prod.fst) ≤ peakRuns z r := by
  induction r generalizing z with
  | nil => simp [peakRuns]
  | cons p r ih =>
    obtain ⟨u,d⟩:=p
    have h:=ih _ hz.2
    have pos:=hz.1
    simp [peakRuns];omega

end
end Conjectures.Rascoe

/-! # The weight-preserving bijection with ordinary Dyck paths

Each forest produces a unique physical up/down word. Every Dyck word is
obtained exactly once. Its weight is twice the peak-height sum minus
the semilength; the extremal peak bound recovers Rascoe's cutoff.
-/
namespace Conjectures.Rascoe
open Finset
noncomputable section

def chosenRuns (m : Mot) : Runs := (match_for_word m.steps m.exc.2).choose

theorem runs_match (m : Mot) : Match (chosenRuns m) m.steps :=
  (match_for_word m.steps m.exc.2).choose_spec

def runsOf : Forest → Runs
  | .nil => []
  | .node c s => chosenRuns (unpack c s)

def diagram (f : Forest) := bits (runsOf f)

theorem chosen_nonempty (m : Mot) : chosenRuns m≠[] := by
  intro h
  have e:=(runs_match m).lengths.1
  simp [h] at e

theorem chosen_injective : Function.Injective chosenRuns := by
  intro a b e
  have h : Match (chosenRuns b) a.steps := e ▸ runs_match a
  exact Mot.steps_injective (h.unique_word (runs_match b))

theorem diagram_injective : Function.Injective diagram := by
  intro f g h
  have eqn := bits_injective h
  cases f with
  | nil =>
    cases g with
    | nil => rfl
    | node c s => exact False.elim (chosen_nonempty (unpack c s) eqn.symm)
  | node c s =>
    cases g with
    | nil => exact False.elim (chosen_nonempty (unpack c s) eqn)
    | node a b =>
      have e : unpack c s=unpack a b:=chosen_injective eqn
      have hh := congrArg Mot.pair e
      rw [pair_unpack,pair_unpack] at hh
      cases hh;rfl

theorem diagram_dyck (f : Forest) : valid 0 (diagram f) ∧ height (diagram f)=0 := by
  cases f with
  | nil => exact ⟨le_rfl,rfl⟩
  | node c s =>
    let m:=unpack c s
    have h:=runs_match m
    change valid 0 (bits (chosenRuns m)) ∧ height (bits (chosenRuns m))=0
    rw [bits_valid,bits_height]
    exact ⟨h.safe_iff.mpr m.exc.1,by simp [endHt,h.lengths.1,h.lengths.2]⟩

theorem diagram_surj (w : List Bool) (hs : valid 0 w) (he : height w=0) :
    ∃ f : Forest, diagram f=w := by
  obtain ⟨r,rfl⟩:=dyck_has_runs w hs he
  by_cases hr : r=[]
  · subst r;exact ⟨.nil,rfl⟩
  rw [bits_height] at he
  obtain ⟨v,hv⟩:=match_of_runs r hr he
  obtain ⟨m,hm⟩:=excursion_of_steps v ⟨hv.safe_iff.mp ((bits_valid ..).mp hs),hv.balanced⟩
  have eqr := (runs_match m).unique_runs (hm ▸ hv : Match r m.steps)
  exact ⟨join m.pair,by
    change bits (chosenRuns (unpack m.pair.1 m.pair.2))=bits r
    rw [unpack_pair,eqr]⟩

def semilength (f : Forest) := total ((runsOf f).map Prod.fst)

theorem diagram_length (f : Forest) : (diagram f).length=2*semilength f := by
  have h:=(diagram_dyck f).2;change height (bits (runsOf f))=0 at h
  rw [bits_height,endHt] at h
  rw [diagram,bits_length,semilength];omega

theorem diagram_weight (f : Forest) :
    (f.cost oddPair 0:ℤ)=2*peaks 0 (diagram f)-semilength f := by
  cases f with
  | nil => simp [Forest.cost,diagram,runsOf,bits,peaks,semilength]
  | node c s =>
    let m:=unpack c s
    have e : join m.pair=.node c s := by rw [show m.pair=(c,s) from pair_unpack c s];rfl
    have co:=m.cost_pair 0
    rw [e] at co
    exact (congrArg (fun n : ℕ => (n:ℤ)) co).trans (runs_match m).peak_cost

theorem diagram_lower (f : Forest) : (semilength f:ℤ) ≤ peaks 0 (diagram f) := by
  have h:=(bits_valid (runsOf f) 0).mp (diagram_dyck f).1
  exact (bits_peaks (runsOf f) 0) ▸ peaks_at_least _ _ h

theorem diagram_upper (f : Forest) : 4*peaks 0 (diagram f) ≤ ((semilength f:ℤ)+1)^2 :=
  peak_square _

open Classical in
def paths (m k : ℕ) : Finset (List Bool) :=
  ((Finset.univ : Finset (Fin (2*m) → Bool)).filter (fun w => IsDyck w ∧ peakSum w=k)).image List.ofFn

theorem path_card (m k : ℕ) : (paths m k).card=T m k := by
  rw [paths,card_image_of_injective _ List.ofFn_injective];rfl

theorem mem_paths {m k : ℕ} {w : List Bool} : w ∈ paths m k ↔
    w.length=2*m ∧ valid 0 w ∧ height w=0 ∧ peaks 0 w=k := by
  classical
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩:=mem_image.mp h
    obtain ⟨hd,hp⟩:=(mem_filter.mp hv).2
    obtain ⟨hs,he⟩:=(isDyck_iff v).mp hd
    exact ⟨List.length_ofFn,hs,he,peakSum_eq v ▸ hp⟩
  · rintro ⟨len,hs,he,hp⟩
    let v : Fin (2*m) → Bool := fun i => w[i.val]'(by simpa only [len] using i.isLt)
    have ex : List.ofFn v=w := by
      apply List.ext_getElem
      · simp [len]
      · intro i hi hj;simp [v]
    refine mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,(isDyck_iff v).mpr ?_,?_⟩,ex⟩
    · simpa [ex] using And.intro hs he
    · simpa [peakSum_eq,ex] using hp

end
end Conjectures.Rascoe

/-! # A226729 · Compositions, a continued fraction, and sums of Dyck peak heights

Rascoe's continued fraction counts words of positive odd parts in two colors.
A level may rise by at most one and carries weight 1, 1, 3, 3, 5, 5, ...
Pairing levels gives a two-colored Motzkin excursion. Pairing the endpoints
of the up-runs and down-runs of an ordinary Dyck path gives the same excursion.
The common weight equals twice the sum of the peak heights minus the
semilength. Maximizing the peak sum over the number of peaks gives the
square-root cutoff in the original formula.

Source: https://oeis.org/A226729
-/
namespace Conjectures.Rascoe
open Finset PowerSeries
open scoped PowerSeries
noncomputable section

def cutoff (n : ℕ) : ℕ := ⌊((n:ℝ)-Real.sqrt (2*(n:ℝ)-1))/2⌋.toNat

theorem cutoff_iff (n i : ℕ) : i ≤ cutoff n ↔ 2*i ≤ n ∧ 2*n ≤ (n-2*i)^2+1 := by
  let q:ℝ:=Real.sqrt (2*(n:ℝ)-1)
  have qn : 0 ≤ q:=Real.sqrt_nonneg _
  have qle : q ≤ n:=Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_nonneg ((n:ℝ)-1)]⟩
  have non : 0 ≤ ((n:ℝ)-q)/2:=by linarith
  have flo : (cutoff n:ℤ)=⌊((n:ℝ)-q)/2⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr non)
  have char : i ≤ cutoff n ↔ (i:ℝ) ≤ ((n:ℝ)-q)/2 := by
    rw [← Int.ofNat_le,flo,Int.le_floor];norm_cast
  rw [char]
  constructor
  · intro hi
    have a : (2:ℝ)*i ≤ n:=by linarith
    have b : 2*i ≤ n:=by exact_mod_cast a
    have sq := (Real.sqrt_le_iff.mp (show q ≤ (n:ℝ)-2*i by linarith)).2
    refine ⟨b,?_⟩
    exact_mod_cast (show (2:ℝ)*n ≤ ((n-2*i:ℕ):ℝ)^2+1 by rw [Nat.cast_sub b];push_cast;linarith)
  · rintro ⟨a,b⟩
    have hp : (2:ℝ)*i ≤ n := by exact_mod_cast a
    have qs : q ≤ (n:ℝ)-2*i := by
      apply Real.sqrt_le_iff.mpr;refine ⟨by linarith,?_⟩
      have br : (2:ℝ)*n ≤ ((n-2*i:ℕ):ℝ)^2+1:=by exact_mod_cast b
      rw [Nat.cast_sub a] at br;push_cast at br;linarith
    linarith

theorem diagram_union (n : ℕ) : (slice oddPair 0 n).image diagram =
    (range (cutoff n+1)).biUnion (fun i => paths (n-2*i) (n-i)) := by
  ext w
  rw [mem_image,mem_biUnion]
  constructor
  · rintro ⟨f,hf,rfl⟩
    have co:=diagram_weight f
    rw [mem_slice.mp hf] at co
    let m:=semilength f
    let i:ℕ:=(peaks 0 (diagram f)-(m:ℤ)).toNat
    have ei : (i:ℤ)=peaks 0 (diagram f)-m:=Int.toNat_of_nonneg (sub_nonneg.mpr (diagram_lower f))
    have eqn : n=m+2*i := by
      exact_mod_cast (show (n:ℤ)=m+2*i by dsimp [m] at *;omega)
    have sub : n-2*i=m:=by omega
    have bound : 2*n ≤ m^2+1 := by
      exact_mod_cast (show 2*(n:ℤ) ≤ (m:ℤ)^2+1 by dsimp [m];nlinarith [diagram_upper f])
    refine ⟨i,mem_range.mpr (Nat.lt_succ_iff.mpr ((cutoff_iff n i).mpr ⟨by omega,sub ▸ bound⟩)),?_⟩
    rw [sub,mem_paths]
    obtain ⟨hs,he⟩:=diagram_dyck f
    exact ⟨diagram_length f,hs,he,by omega⟩
  · rintro ⟨i,hi,hw⟩
    obtain ⟨len,hs,he,hp⟩:=mem_paths.mp hw
    obtain ⟨f,rfl⟩:=diagram_surj w hs he
    have hle := ((cutoff_iff n i).mp (Nat.lt_succ_iff.mp (mem_range.mp hi))).1
    have m:=diagram_length f
    have co:=diagram_weight f
    exact ⟨f,mem_slice.mpr (by omega),rfl⟩

theorem rascoe_triangle (n : ℕ) :
    a n=∑ i∈range (cutoff n+1),(T (n-2*i) (n-i):ℚ) := by
  have hc := congrArg Finset.card (diagram_union n)
  rw [card_image_of_injective _ diagram_injective,card_biUnion] at hc
  · simp only [path_card] at hc
    rw [composition_count,wordSlice,card_image_of_injective _ (Forest.word_injective _)]
    exact_mod_cast hc
  · intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro w wi wj
    have il:=((cutoff_iff n i).mp (Nat.lt_succ_iff.mp (mem_range.mp hi))).1
    have jl:=((cutoff_iff n j).mp (Nat.lt_succ_iff.mp (mem_range.mp hj))).1
    have a:=(mem_paths.mp wi).1;have b:=(mem_paths.mp wj).1
    apply hne;omega

/-- A level encodes its odd part and its color. Only the second color can
move up to a strictly larger part, which then has the first color. -/
theorem colored_rule (i j : ℕ) : j ≤ i + 1 ↔ oddPair j + 1 ≤ oddPair i + 1 ∨
    i % 2 = 1 ∧ j % 2 = 0 ∧ oddPair j + 1 = oddPair i + 1 + 2 := by unfold oddPair; omega

end
end Conjectures.Rascoe

theorem OMA.solution : type_of% @OMA.S_oeis_a226729.main := Conjectures.Rascoe.rascoe_triangle
