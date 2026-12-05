import FormalConjectures.Wikipedia.UnionClosed
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Yu's bound for union-closed families

The independent and dependent bit couplings are those of Sawin and Yu. We track
the logarithm of the number of sets extending each observed prefix. At the scalar
step we average a threshold against the size-biased law of the absence probability.
This gives a two-variable inequality. Away from the endpoints, entropy concavity
and its tangent bound reduce each rectangle to four rational corner tests.

* Lei Yu, *Dimension-Free Bounds for the Union-Closed Sets Conjecture*, Entropy 25 (2023), 767.
* Stijn Cambie, *Better bounds for the union-closed sets conjecture using the entropy approach*.
-/

namespace OMA.UnionClosedYu

open Real
open Finset hiding Icc
open Set (Icc)
noncomputable section


def depOr (p q : ℝ) : ℝ := max (max p q) (min (p+q) (1/2))

/-- Required entropy gain at a single coordinate, for every coupling with these marginals. -/
def scalarBound (c α K : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (w p : I → ℝ) (d : I → I → ℝ),
    (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
    (∀ i, p i ∈ Set.Icc 0 1) →
    (∀ i j, 0 ≤ d i j) → (∀ i, ∑ j, d i j = w i) →
    (∀ j, ∑ i, d i j = w j) → (∑ i, w i * p i) < c →
    K * (∑ i, w i * Real.binEntropy (p i)) ≤
      (1-α) * (∑ i, ∑ j, w i * w j * Real.binEntropy (p i + p j - p i * p j)) +
      α * (∑ i, ∑ j, d i j * Real.binEntropy (depOr (p i) (p j)))

private def coin (p : ℝ) : Bool → ℝ | false => 1-p | true => p

private def joint (p q u : ℝ) : Bool → Bool → ℝ
  | false, false => 1-u
  | false, true => u-p
  | true, false => u-q
  | true, true => p+q-u

private lemma joint_row (p q u : ℝ) (i : Bool) :
    ∑ j, joint p q u i j = coin p i := by
  cases i <;> simp [joint, coin]

private lemma joint_col (p q u : ℝ) (j : Bool) :
    ∑ i, joint p q u i j = coin q j := by
  cases j <;> simp [joint, coin]

private lemma joint_dep_pos {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) (a b : Bool) :
    0 ≤ joint p q (depOr p q) a b := by
  cases a <;> cases b <;> simp only [joint, depOr, max_def, min_def] <;>
    split_ifs <;> linarith [hp.1,hp.2,hq.1,hq.2]

private lemma entropy_tangent {p t : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (ht₀ : 0<t) (ht₁ : t<1) :
    Real.binEntropy p ≤ p * (-log t) + (1-p)*(-log (1-t)) := by
  have aux {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) : u*log v-u*log u ≤ v-u := by
    rcases hu.eq_or_lt with e|e
    · simp [← e, hv.le]
    have hs := log_le_sub_one_of_pos (div_pos hv e)
    rw [log_div hv.ne' e.ne'] at hs
    have q := mul_le_mul_of_nonneg_left hs e.le
    have he : u*(v/u-1)=v-u := by field_simp
    nlinarith [he]
  have a := aux h₀ ht₀
  have b := aux (sub_nonneg.mpr h₁) (sub_pos.mpr ht₁)
  simp only [binEntropy, log_inv]
  linarith

private lemma cross {s t u : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : u ∈ Set.Icc 0 1)
    (hz : s=0 → 1-u=0) (ho : t=0 → u=0) :
    Real.binEntropy u + (1-u)*log s + u*log t ≤ log (s+t) := by
  rcases hs.eq_or_lt with e | hs
  · have h := hz e.symm
    simp [← e, show u=1 by linarith]
  rcases ht.eq_or_lt with e | ht
  · simp [← e, ho e.symm]
  have H := add_pos hs ht
  have E := entropy_tangent hu.1 hu.2 (div_pos ht H) ((div_lt_one H).mpr (lt_add_of_pos_left _ hs))
  rw [show 1-t/(s+t)=s/(s+t) by field_simp; ring, log_div hs.ne' H.ne', log_div ht.ne' H.ne'] at E
  linarith

section
variable {Ω I : Type*} [Fintype Ω] [DecidableEq I]

variable (f : Ω → I) (g : Ω → Bool) (i : I)

/-- Number of sets having the given prefix. -/
private def cell : ℝ := (univ.filter fun x => f x = i).card

private lemma cell_repr : cell f i = ∑ x, if f x = i then (1 : ℝ) else 0 := by
  simp [cell]

private lemma cell_nneg : 0 ≤ cell f i := by unfold cell; positivity

private lemma cell_exists : 0 < cell f i ↔ ∃ x, f x = i := by simp [cell, card_pos, Finset.Nonempty]

private def refineMap (x : Ω) := (f x, g x)

private lemma cell_split :
    cell (refineMap f g) (i,false) + cell (refineMap f g) (i,true) = cell f i := by
  simp only [cell_repr, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : f x = i <;> cases e : g x <;> simp [refineMap, h, e]

private lemma cell_total [Fintype I] :
    ∑ i, cell f i = Fintype.card Ω := by
  simp only [cell_repr, sum_comm (s := univ (α := I))]
  simp

private lemma cell_true [Fintype I] :
    ∑ i, cell (refineMap f g) (i,true) = cell g true := by
  simp only [cell_repr, sum_comm (s := univ (α := I))]
  refine sum_congr rfl fun x _ => ?_
  cases e : g x <;> simp [refineMap, e]

private def bias := cell (refineMap f g) (i,true) / cell f i

private lemma bias_mem : bias f g i ∈ Set.Icc 0 1 := by
  refine ⟨div_nonneg (cell_nneg _ _) (cell_nneg _ _), div_le_one_of_le₀ ?_ (cell_nneg _ _)⟩
  linarith [cell_split f g i, cell_nneg (refineMap f g) (i,false)]

private lemma bias_mass (a : Bool) :
    cell f i * coin (bias f g i) a = cell (refineMap f g) (i,a) := by
  have h0 := cell_nneg (refineMap f g) (i,false)
  have h1 := cell_nneg (refineMap f g) (i,true)
  have h := cell_split f g i
  by_cases he : cell f i = 0
  · cases a <;> simp only [he, zero_mul] <;> linarith
  · cases a <;> simp only [coin, bias] <;> field_simp
    linarith

private def lifted (w : I → I → ℝ) (p : I → ℝ) (u : I → I → ℝ)
    (i j : I × Bool) := w i.1 j.1 * joint (p i.1) (p j.1) (u i.1 j.1) i.2 j.2

private def indepOr (p q : ℝ) := p+q-p*q

private lemma joint_indep (p q : ℝ) (a b : Bool) :
    joint p q (indepOr p q) a b = coin p a * coin q b := by
  cases a <;> cases b <;> simp [indepOr, joint, coin] <;> ring

private lemma coin_nonneg {p : ℝ} (hp : p ∈ Set.Icc 0 1) (a : Bool) : 0 ≤ coin p a := by
  cases a <;> simp [coin, hp.1, hp.2]

private def paired [Fintype I] (w t : I → I → ℝ) := ∑ i, ∑ j, w i j * t i j

private def nextJoin (v : I → I → I) (i j : I × Bool) := (v i.1 j.1, i.2 || j.2)

omit [DecidableEq I] in
private lemma lifted_sum [Fintype I] (w : I → I → ℝ) (p : I → ℝ) (u : I → I → ℝ)
    (v : I → I → I) (L : I × Bool → ℝ) :
    paired (lifted w p u) (fun i j => L (nextJoin v i j)) =
    paired w (fun i j => (1-u i j) * L (v i j,false) + u i j * L (v i j,true)) := by
  simp only [paired, Fintype.sum_prod_type, lifted, nextJoin]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := univ (α := Bool))]
  refine sum_congr rfl fun j _ => ?_
  simp [joint, mul_add]
  ring

private def mass :=
  cell f i / Fintype.card Ω

private lemma mass_next (a : Bool) :
    mass f i * coin (bias f g i) a = mass (refineMap f g) (i,a) := by
  simp only [mass, div_mul_eq_mul_div, bias_mass]

private def score [Fintype I] (v : I → I → I) (w : I → I → ℝ) :=
  paired w fun i j => log (cell f (v i j))

private lemma paired_step [Fintype I]
    (hN : (0:ℝ) < Fintype.card Ω) (op : Ω → Ω → Ω) (f : Ω → I) (v : I → I → I)
    (hv : ∀ x y, f (op x y) = v (f x) (f y)) (g : Ω → Bool)
    (hg : ∀ x y, g (op x y) = (g x || g y))
    (w u : I → I → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hrow : ∀ i, ∑ j, w i j = mass f i) (hcol : ∀ j, ∑ i, w i j = mass f j)
    (hu : ∀ i j a b, 0 ≤ joint (bias f g i) (bias f g j) (u i j) a b) :
    paired w (fun i j => Real.binEntropy (u i j)) +
      score (refineMap f g) (nextJoin v) (lifted w (bias f g) u) ≤ score f v w := by
  unfold score
  rw [lifted_sum w (bias f g) u v (fun k => log (cell (refineMap f g) k))]
  simp only [paired, ← sum_add_distrib, ← mul_add]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rcases (hw i j).eq_or_lt with e | hw'
  · simp [← e]
  apply mul_le_mul_of_nonneg_left _ hw'.le
  rw [← cell_split f g (v i j)]
  set p := bias f g i
  set q := bias f g j
  set r := u i j
  have src {k : I} {v : I → ℝ} (h : (∑ l, v l) = mass f k)
      (hv : ∀ l, 0 ≤ v l) {l} (hp : 0 < v l) : 0 < cell f k :=
    (div_pos_iff_of_pos_right hN).mp ((hp.trans_le (single_le_sum (fun l _ => hv l) (mem_univ l))).trans_eq h)
  have hJ := hu i j
  have hmem {a b : Bool} (h : 0 < joint p q r a b) :
      0 < cell (refineMap f g) (v i j,a || b) := by
    have rpos := (h.trans_le (single_le_sum (fun k _ => hJ a k) (mem_univ b))).trans_eq (joint_row ..)
    have cpos := (h.trans_le (single_le_sum (fun k _ => hJ k b) (mem_univ a))).trans_eq (joint_col ..)
    obtain ⟨x,hx⟩ := (cell_exists _ _).mp
      ((bias_mass f g i a) ▸ mul_pos (src (hrow i) (hw i) hw') rpos)
    obtain ⟨y,hy⟩ := (cell_exists _ _).mp
      ((bias_mass f g j b) ▸ mul_pos (src (hcol j) (hw · j) hw') cpos)
    exact (cell_exists _ _).mpr ⟨op x y, by simpa [nextJoin,refineMap,hv,hg] using congrArg₂ (nextJoin v) hx hy⟩
  have he (a b : Bool) (hz : cell (refineMap f g) (v i j,a || b) = 0) :
      joint p q r a b = 0 := le_antisymm (le_of_not_gt fun h => (hmem h).ne' hz) (hJ a b)
  have hz (h : cell (refineMap f g) (v i j,false) = 0) : 1-r = 0 := he false false h
  have ho (h : cell (refineMap f g) (v i j,true) = 0) : r = 0 := by
    linarith only [show p+q-r=0 from he true true h, show r-p=0 from he false true h,
      show r-q=0 from he true false h]
  have hr : r ∈ Set.Icc 0 1 := ⟨by linarith [show 0 ≤ r-p from hJ false true, (bias_mem f g i).1],
    by linarith [show 0 ≤ 1-r from hJ false false]⟩
  linarith [cross (cell_nneg _ _) (cell_nneg _ _) hr hz ho]

private def single [Fintype I] :=
  ∑ i, mass f i * log (cell f i)

private lemma single_step [Fintype I] :
    (∑ i, mass f i * Real.binEntropy (bias f g i)) + single (refineMap f g) = single f := by
  simp only [single, mass, Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib,
    div_mul_eq_mul_div, ← add_div]
  refine sum_congr rfl fun i _ => congrArg (· / (Fintype.card Ω : ℝ)) ?_
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have T := negMulLog_mul (cell f i) (coin (bias f g i) true)
  have F := negMulLog_mul (cell f i) (coin (bias f g i) false)
  rw [bias_mass] at T F
  simp only [negMulLog_eq_neg, coin] at *
  linarith

private def iid (w : I → ℝ) (i j : I) := w i * w j

/-- Weighted log extension counts for the two unions, less the input contribution. -/
private def potential [Fintype I]
    (α K : ℝ) (f : Ω → I) (v : I → I → I) (w : I → I → ℝ) :=
  (1-α)*score f v (iid (mass f)) + α*score f v w - K*single f

private lemma mass_nonneg :
    0 ≤ mass f i := div_nonneg (cell_nneg _ _) (Nat.cast_nonneg _)

end

section
variable {c α K : ℝ} (ha : α ∈ Set.Icc 0 1) (hK : 1 < K) (hscalar : scalarBound c α K)
variable {Ω : Type*} [Fintype Ω] (hN : 1 < Fintype.card Ω) (op : Ω → Ω → Ω) (L : List (Ω → Bool))
variable (sep : ∀ x y, (∀ g ∈ L, g x = g y) → x = y)
variable (hOp : ∀ g ∈ L, ∀ x y, g (op x y) = (g x || g y))
variable (rare : ∀ g ∈ L, ((univ.filter fun x => g x = true).card : ℝ) / Fintype.card Ω < c)

include ha hscalar hN hOp rare in
private lemma potential_nonneg :
    ∀ {I : Type} [Fintype I] [DecidableEq I] (f : Ω → I) (v : I → I → I)
    (_ : ∀ x y, f (op x y) = v (f x) (f y))
    (_ : ∀ x y, f x = f y → (∀ g ∈ L, g x = g y) → x=y)
    (w : I → I → ℝ) (_ : ∀ i j, 0 ≤ w i j)
    (_ : ∀ i, ∑ j, w i j = mass f i) (_ : ∀ j, ∑ i, w i j = mass f j),
    0 ≤ potential α K f v w := by
  classical
  induction L with
  | nil =>
    intro I _ _ f v _ sep w hw _ _
    have hf : Function.Injective f := fun x y h => sep x y h (by simp)
    have hz (i : I) : log (cell f i) = 0 := by
      have hn : (univ.filter fun x => f x = i).card ≤ 1 :=
        card_le_one.mpr fun x hx y hy => hf ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
      unfold cell
      interval_cases h : (univ.filter fun x => f x = i).card <;> simp
    simp [potential, score, paired, single, hz]
  | cons g L ih =>
    intro I _ _ f v hv sep w hw hrow hcol
    let F := refineMap f g
    let p := bias f g
    let u := fun i j => depOr (p i) (p j)
    let t := fun i j => indepOr (p i) (p j)
    let W := lifted w p u
    have hg := hOp g List.mem_cons_self
    have hN' := Nat.cast_pos (α:=ℝ) |>.mpr (zero_lt_one.trans hN)
    have hm : ∑ i, mass f i = 1 := by
      simp only [mass, ← sum_div, cell_total, div_self hN'.ne']
    have hi i j a b : 0 ≤ joint (p i) (p j) (t i j) a b :=
      joint_indep .. ▸ mul_nonneg (coin_nonneg (bias_mem f g i) a) (coin_nonneg (bias_mem f g j) b)
    have hu (i j) := joint_dep_pos (bias_mem f g i) (bias_mem f g j)
    have hind : lifted (iid (mass f)) p t = iid (mass F) := by
      funext i j
      obtain ⟨i,a⟩ := i
      obtain ⟨j,b⟩ := j
      simp only [lifted, t, joint_indep, iid, F, ← mass_next, p]
      ring
    have hindStep := paired_step hN' op f v hv g hg (iid (mass f)) t
      (fun i j => mul_nonneg (mass_nonneg f i) (mass_nonneg f j)) (by simp [iid, ←mul_sum, hm]) (by simp [iid, ←sum_mul, hm]) hi
    rw [hind] at hindStep
    have hdepStep := paired_step hN' op f v hv g hg w u hw hrow hcol hu
    have hr : ∑ i, mass f i * p i < c := by
      simp_rw [show ∀ i, mass f i * p i = mass F (i,true) from fun i => mass_next f g i true]
      simp only [mass, F, ← sum_div, cell_true]
      exact rare g List.mem_cons_self
    have hsc := hscalar (mass f) p w (mass_nonneg f) hm (bias_mem f g) hw hrow hcol hr
    have hnext : 0 ≤ potential α K F (nextJoin v) W := by
      apply ih (fun l hl => hOp l (List.mem_cons_of_mem _ hl))
        (fun l hl => rare l (List.mem_cons_of_mem _ hl))
      · intro x y
        simp [F, refineMap, nextJoin, hv, hg]
      · intro x y hxy hl
        obtain ⟨h1,h2⟩ := Prod.mk.inj hxy
        exact sep x y h1 (fun l h => (List.mem_cons.mp h).elim (fun e => e ▸ h2) (hl l))
      · intro i j
        exact mul_nonneg (hw _ _) (hu _ _ _ _)
      all_goals
        intro k
        simp only [W, lifted, Fintype.sum_prod_type, ← mul_sum, joint_row, joint_col, ← sum_mul, hrow, hcol]
        exact mass_next _ _ _ _
    have hsing := single_step f g
    unfold potential at hnext ⊢
    have h1 := mul_le_mul_of_nonneg_left hindStep (sub_nonneg.mpr ha.2)
    have h2 := mul_le_mul_of_nonneg_left hdepStep ha.1
    simp only [F, t, u, p, W, indepOr, paired, iid] at hsc h1 h2 hnext ⊢
    linarith only [hsc,h1,h2,hnext,congrArg (K*·) hsing]

include ha hK hscalar hN sep hOp rare in
theorem family_of_scalar : False := by
  have h0 := Nat.cast_pos (α:=ℝ) |>.mpr (zero_lt_one.trans hN)
  have h := potential_nonneg ha hscalar hN op L hOp rare (fun _ => ()) (fun _ _ => ())
    (by simp) (fun x y _ h => sep x y h) (fun _ _ => 1) (by simp)
    (by simp [mass,cell,h0.ne']) (by simp [mass,cell,h0.ne'])
  simp [potential,score,paired,single,iid,mass,cell,h0.ne'] at h
  have hlog := log_pos (by exact_mod_cast hN : (1:ℝ) < Fintype.card Ω)
  nlinarith [mul_pos (sub_pos.mpr hK) hlog]

end

def peak (x : ℝ) := Real.binEntropy (min x (max (1/2) (2*x-1)))
/-- Pointwise certificate in the two absence probabilities. -/
def pairBound (x y : ℝ) : Prop :=
  1.000001*0.61766*(y*Real.binEntropy x+x*Real.binEntropy y)+0.035*x*y*(peak x+peak y) ≤
    2*(1-0.035)*0.61766^2*Real.binEntropy (x*y)+2*0.035*0.61766*(x+y)*min (peak x) (peak y)

private lemma midH {x y : ℝ} (X : x∈Set.Icc 0 1) (Y : y∈Set.Icc 0 1) :
    Real.binEntropy x+Real.binEntropy y ≤ 2*Real.binEntropy ((x+y)/2) := by
  have e := strictConcave_binEntropy.concaveOn.2 X Y (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, show (1/2:ℝ)*x+1/2*y=(x+y)/2 by ring] at e
  linarith

private lemma peak_bounds {x : ℝ} (X : x∈Set.Icc 0 1) : 0 ≤ peak x ∧ peak x ≤ 2*Real.binEntropy x := by
  let u := min x (max (1/2) (2*x-1))
  have hh : (0:ℝ) ≤ 2⁻¹ := by norm_num
  have A : u∈Set.Icc 0 1 := by grind
  have B : 2*x-u ∈ Set.Icc 0 1 := by grind
  have e := midH A B
  rw [show (u+(2*x-u))/2=x by ring] at e
  exact ⟨binEntropy_nonneg A.1 A.2,by change Real.binEntropy u ≤ _; linarith [binEntropy_nonneg B.1 B.2]⟩

private lemma hlog {x : ℝ} (X : 0<x) (Y : x≤1) :
    x*(-log x+1-x) ≤ Real.binEntropy x ∧ Real.binEntropy x ≤ x*(-log x+1) := by
  rcases Y.eq_or_lt with rfl|Y
  · simp
  have A := one_sub_inv_le_log_of_pos (sub_pos.mpr Y)
  field_simp [sub_pos.mpr Y] at A
  simp only [binEntropy,log_inv]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (sub_pos.mpr Y)) (sub_nonneg.mpr Y.le)]

private lemma omit_min {x y : ℝ} (X : x∈Set.Icc 0 1) (Y : y∈Set.Icc 0 1) :
    0 ≤ (x+y)*min (peak x) (peak y) := mul_nonneg (add_nonneg X.1 Y.1) (le_min (peak_bounds X).1 (peak_bounds Y).1)

private lemma log_dyad {u : ℝ} (U : 0<u) (n : ℕ) (N : u≤1/2^n) : log u ≤ -(n:ℝ)*log 2 := by
  simpa [one_div,log_inv,log_pow] using log_le_log U N

theorem pair_small {x y : ℝ} (X : x∈Set.Icc 0 1) (Y : y∈Set.Icc 0 1) (S : x≤1/256) : pairBound x y := by
  have Z : x*y≤1/256 := (mul_le_of_le_one_right X.1 Y.2).trans S
  rcases (mul_nonneg X.1 Y.1).eq_or_lt with z|z
  · rcases mul_eq_zero.mp z.symm with rfl|rfl
    · simp [pairBound,show peak 0=0 by norm_num [peak],min_eq_left (peak_bounds Y).1]
    · simp [pairBound,show peak 0=0 by norm_num [peak],min_eq_right (peak_bounds X).1]
  have xp := pos_of_mul_pos_left z Y.1
  have yp := pos_of_mul_pos_right z X.1
  have L : log (x*y) ≤ -8*log 2 := by simpa using log_dyad z 8 (by norm_num; exact Z)
  have R := (hlog z (by linarith)).1
  rw [log_mul xp.ne' yp.ne'] at L R
  have e : 1.000001*0.61766*(-log x+1+(-log y+1))+0.035*(log 2+log 2) ≤
      2*(1-0.035)*0.61766^2*(-(log x+log y)+1-x*y) := by linarith only [L,Z,log_two_gt_d9,log_two_lt_d9]
  have cap (u : ℝ) : peak u ≤ log 2 := binEntropy_le_log_two
  unfold pairBound
  nlinarith only [omit_min X Y,R,mul_le_mul_of_nonneg_left e z.le,
    mul_le_mul_of_nonneg_left (add_le_add (cap x) (cap y)) z.le,
    mul_le_mul_of_nonneg_left (hlog xp X.2).2 Y.1,mul_le_mul_of_nonneg_left (hlog yp Y.2).2 X.1]

theorem pair_corner {x y : ℝ} (X : x∈Icc (1-1/2^20) 1) (Y : y∈Icc (1-1/2^20) 1) : pairBound x y := by
  let w := ((1-x)+(1-y))/2
  let z := 1-x*y
  have get {v : ℝ} (U : v∈Icc (1-1/2^20) 1) : v∈Set.Icc 0 1 := ⟨by linarith [U.1],U.2⟩
  have Px := get X
  have Py := get Y
  have W : w≤1/2^20 := by dsimp [w]; linarith [X.1,Y.1]
  have A : 1.999*w≤z := by dsimp [z,w]; nlinarith [mul_nonneg (sub_nonneg.mpr X.2) (sub_nonneg.mpr Y.1),X.2,Y.2]
  have B : z≤2*w := by dsimp [z,w]; nlinarith [mul_nonneg (sub_nonneg.mpr X.2) (sub_nonneg.mpr Y.2)]
  by_cases e : 0<w
  · have E : 0<z := by linarith
    have P : 0 ≤ -log z+1-z := by linarith [log_nonpos E.le (by linarith : z≤1)]
    have J : log z ≤ log 2+log w := by simpa [log_mul,e.ne'] using log_le_log E B
    have V : log w ≤ -20*log 2 := by simpa using log_dyad e 20 W
    have F : 0.94*2*(-log w+1) ≤ 1.999*(-log z+1-z) := by
      linarith only [V,J,B,W,log_two_gt_d9,log_two_lt_d9]
    have T := midH (x:=1-x) (y:=1-y) (by grind) (by grind)
    simp only [binEntropy_one_sub] at T
    change _ ≤ 2*Real.binEntropy w at T
    have R := (hlog E (by linarith)).1
    change _ ≤ Real.binEntropy (1-x*y) at R
    rw [binEntropy_one_sub] at R
    have H : 0.94*(Real.binEntropy x+Real.binEntropy y) ≤ Real.binEntropy (x*y) := by
      nlinarith only [T,R,(hlog e (by linarith)).2,mul_le_mul_of_nonneg_left F e.le,mul_le_mul_of_nonneg_right A P]
    have X' := binEntropy_nonneg Px.1 Px.2
    have Y' := binEntropy_nonneg Py.1 Py.2
    have M := mul_le_of_le_one_left (add_nonneg (peak_bounds Px).1 (peak_bounds Py).1) (mul_le_one₀ Px.2 Py.1 Py.2)
    unfold pairBound
    nlinarith only [omit_min Px Py,H,M,(peak_bounds Px).2,(peak_bounds Py).2,X',Y',
      mul_le_of_le_one_left X' Py.2,mul_le_of_le_one_left Y' Px.2]
  · obtain ⟨rfl,rfl⟩ : x=1 ∧ y=1 := by dsimp [w] at e; constructor <;> linarith [X.2,Y.2]
    norm_num [pairBound,peak]

/-- The entropy of the OR of the optimal coupling dominates the smaller
of the two diagonal entropies. Here the diagonal parameters are absence probabilities. -/
private lemma dep_min {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    min (peak (1-p)) (peak (1-q)) ≤ Real.binEntropy (depOr p q) := by
  wlog hpq : p ≤ q generalizing p q
  · rw [min_comm, show depOr p q = depOr q p by simp [depOr, max_comm p q, add_comm p q]]
    exact this hq hp (le_of_not_ge hpq)
  rw [← binEntropy_one_sub (depOr p q), min_comm]
  unfold peak depOr
  apply strictConcave_binEntropy.concaveOn.min_le_of_mem_Icc <;>
    obtain ⟨hp₀,hp₁⟩ := hp <;> obtain ⟨hq₀,hq₁⟩ := hq <;>
    constructor <;> simp only [max_eq_right hpq, min_def, max_def] <;> split_ifs <;> linarith

section
variable {I : Type} [Fintype I]
private def avg (w f : I → ℝ) : ℝ := ∑ i, w i * f i

private lemma avg_le {w f g : I → ℝ} (hw : ∀ i, 0 ≤ w i) (h : ∀ i, f i ≤ g i) :
    avg w f ≤ avg w g := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

private lemma avg_add (w f g : I → ℝ) :
    avg w (fun i => f i + g i) = avg w f + avg w g := by simp [avg, mul_add, sum_add_distrib]

private lemma avg_mul (w f : I → ℝ) (a : ℝ) :
    avg w (fun i => a * f i) = a * avg w f := by
  simp [avg, mul_sum, mul_left_comm]

private lemma avg_swap (w : I → ℝ) (f : I → I → ℝ) :
    avg w (fun i => avg w (f i)) = avg w (fun i => avg w (fun j => f j i)) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  simp [mul_left_comm]

private lemma avg_right (w f : I → ℝ) (a : ℝ) :
    avg w (fun i => f i * a) = avg w f * a := by simp [avg, sum_mul, mul_assoc]

private lemma coupled_cap {w : I → ℝ} {d : I → I → ℝ} (p : I → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (hd : ∀ i j, 0 ≤ d i j)
    (hrow : ∀ i, ∑ j, d i j = w i) (hcol : ∀ j, ∑ i, d i j = w j)
    (hs : ∑ i, w i = 1) (k : ℝ) :
    2 * avg w (fun i => min k (peak (1-p i))) ≤
      (∑ i, ∑ j, d i j * Real.binEntropy (depOr (p i) (p j))) + k := by
  let f i := min k (peak (1-p i))
  have h i j : f i + f j ≤ Real.binEntropy (depOr (p i) (p j)) + k := by
    have h := dep_min (hp i) (hp j)
    dsimp [f]
    grind
  have h₁ := sum_le_sum (s := (univ : Finset I)) fun i _ =>
    sum_le_sum (s := (univ : Finset I)) fun j _ => mul_le_mul_of_nonneg_left (h i j) (hd i j)
  have col : (∑ i, ∑ j, d i j * f j) = avg w f := by
    rw [sum_comm]
    simp [avg, ← sum_mul, hcol]
  simp only [mul_add, sum_add_distrib] at h₁
  rw [col] at h₁
  simp_rw [← sum_mul, hrow] at h₁
  rw [hs, one_mul] at h₁
  change 2 * avg w f ≤ _
  linarith [show (∑ i, w i * f i) = avg w f from rfl]

/-- Average the threshold in the coupled estimate against the size-biased
absence probability. This reduces the entire optimization to two real variables. -/
theorem scalar_of_pair (cert : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, pairBound x y) : scalarBound 0.38234 0.035 1.000001 := by
  intro I _ w p d hw hs hp hd hrow hcol hc
  let x i := 1-p i
  have hx i : x i ∈ Set.Icc 0 1 := ⟨sub_nonneg.mpr (hp i).2, sub_le_self _ (hp i).1⟩
  let m := avg w x
  let h i := Real.binEntropy (x i)
  let l i := peak (x i)
  let J := avg w (fun i => avg w (fun j => Real.binEntropy (x i*x j)))
  let T := avg w (fun i => x i * avg w (fun j => min (l i) (l j)))
  let D := ∑ i, ∑ j, d i j * Real.binEntropy (depOr (p i) (p j))
  have hm : 0.61766 ≤ m := by
    dsimp [m, avg, x]
    simp only [mul_sub, mul_one, sum_sub_distrib, hs]
    linarith
  have hJ : 0 ≤ J := by
    dsimp [J, avg]
    exact sum_nonneg fun i _ => mul_nonneg (hw i) (sum_nonneg fun j _ => mul_nonneg (hw j)
      (binEntropy_nonneg (mul_nonneg (hx i).1 (hx j).1) (mul_le_one₀ (hx i).2 (hx j).1 (hx j).2)))
  have hL : 0 ≤ avg w (fun i => x i * l i) :=
    sum_nonneg fun i _ => mul_nonneg (hw i) (mul_nonneg (hx i).1 ((peak_bounds (hx i)).1))
  have coupled : 2*T ≤ m*D + avg w (fun i => x i*l i) := by
    have hc' i := mul_le_mul_of_nonneg_left (coupled_cap p hp hd hrow hcol hs (l i)) (hx i).1
    have hb := avg_le hw hc'
    change avg w (fun i => x i * (2 * avg w (fun j => min (l i) (l j)))) ≤
      avg w (fun i => x i * (D + l i)) at hb
    simp_rw [mul_add (x _) D, avg_add, mul_comm (x _) D, avg_mul] at hb
    dsimp [T, m]
    simpa only [mul_left_comm _ (2:ℝ), avg_mul, mul_comm D] using hb
  let f i j := 1.000001*0.61766*(h i*x j) + 0.035*((x i*l i)*x j)
  let g i j := (1-0.035)*0.61766^2*Real.binEntropy (x i*x j) +
    (2*0.035*0.61766)*(x i*min (l i) (l j))
  have point i j : f i j + f j i ≤ g i j + g j i := by
    have e := cert (x i) (hx i) (x j) (hx j)
    unfold pairBound at e
    dsimp [f,g,h,l]
    rw [mul_comm (x j) (x i), min_comm (peak (x j)) (peak (x i))]
    linarith only [e]
  have pair := avg_le hw fun i => avg_le hw (point i)
  simp only [avg_add, ← avg_swap w f, ← avg_swap w g] at pair
  have gain : avg w (fun i => avg w (f i)) ≤ avg w (fun i => avg w (g i)) := by linarith
  simp only [f,g,avg_add,avg_mul,avg_right] at gain
  change 1.000001*0.61766*(avg w h*m) + 0.035*(avg w (fun i => x i*l i)*m) ≤
    (1-0.035)*0.61766^2*J + (2*0.035*0.61766)*T at gain
  change _ ≤ _ + _ * D
  have he' i j : Real.binEntropy (p i+p j-p i*p j) = Real.binEntropy (x i*x j) := by
    rw [← binEntropy_one_sub (p i+p j-p i*p j)]
    congr 1; dsimp [x]; ring
  simp_rw [show ∀ i, Real.binEntropy (p i) = h i from fun _ => (binEntropy_one_sub _).symm, he']
  rw [show (∑ i, ∑ j, w i*w j*Real.binEntropy (x i*x j)) = J by simp only [J,avg,mul_sum,mul_assoc]]
  change 1.000001 * avg w h ≤ _
  by_contra! H
  nlinarith only [gain, coupled, mul_pos (show 0 < 0.61766*m by linarith)
    (sub_pos.mpr H), mul_nonneg (sub_nonneg.mpr hm) hL, mul_nonneg (sub_nonneg.mpr hm) hJ]
end
/-- Transfer the bit-vector formulation to a finite family on an arbitrary type. -/
theorem family_of_pair (cert : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, pairBound x y) :
    type_of% @UnionClosed.union_closed.variants.yu := by
  intro n _ A _ hn hc
  classical
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact ⟨Classical.arbitrary n, by simp⟩
  have hpos := card_pos.mpr hA
  by_cases hsmall : #A = 1
  · obtain ⟨s, rfl⟩ := card_eq_one.mp hsmall
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr fun e => hn (e ▸ rfl)
    exact ⟨i, by norm_num [Finset.filter_singleton, hi]⟩
  let bit (i : n) (s : A) : Bool := decide (i ∈ s.val)
  let U := A.biUnion id
  let op (s t : A) : A := ⟨s.val ∪ t.val, hc _ s.prop _ t.prop⟩
  by_contra! rare
  apply family_of_scalar (by norm_num : (0.035 : ℝ) ∈ Set.Icc 0 1) (by norm_num)
    (scalar_of_pair cert) (Ω := A) (by simpa using (show 1 < #A by omega)) op (U.toList.map bit)
  · intro s t hab
    apply Subtype.ext
    ext i
    by_cases hi : i ∈ U
    · have hh := hab (bit i) (List.mem_map.mpr ⟨i, mem_toList.mpr hi, rfl⟩)
      simpa [bit] using hh
    · have missing (v : A) : i ∉ v.val := fun h => hi (mem_biUnion.mpr ⟨v.val,v.prop,h⟩)
      simp [missing]
  · intro g hg s t
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
    simp [bit, op]
  · intro g hg
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
    have eq : (univ.filter (fun s : A => bit i s = true)).card = #{s ∈ A | i ∈ s} := by
      rw [← card_map (Function.Embedding.subtype _)]
      congr 1
      ext s
      simp [bit, and_comm]
    rw [eq, Fintype.card_coe, div_lt_iff₀ (by exact_mod_cast hpos)]
    have h := (Rat.cast_lt (K := ℝ)).mpr (rare i)
    simpa only [Rat.cast_mul, Rat.cast_ofScientific, Rat.cast_natCast] using h

/- Rational logarithm enclosures via the first eight terms of the atanh series. -/
private def oddLog (t : ℚ) := 2 * ∑ i ∈ range 8, t ^ (2*i+1) / (2*i+1)
private def nearLog (p : ℚ) := oddLog ((p-1)/(p+1))
private lemma nearLog_bounds {p : ℚ} (hp : 1 ≤ p) (hp' : p ≤ 2) :
    (nearLog p : ℝ) ≤ log p ∧ log p ≤ (nearLog p : ℝ) + 0.00000002 := by
  have h : (1:ℝ) ≤ p := by exact_mod_cast hp
  have h' : (p:ℝ) ≤ 2 := by exact_mod_cast hp'
  let t : ℝ := (p-1)/(p+1)
  have hd : 0 < (p:ℝ)+1 := by linarith
  have t₀ : 0 ≤ t := div_nonneg (by linarith) hd.le
  have t₁ : t ≤ 1/3 := (div_le_iff₀ hd).2 (by linarith)
  have eqn : (1+t)/(1-t) = p := by dsimp [t]; field_simp; ring
  have hsum : (nearLog p : ℝ) = 2 * ∑ i ∈ range 8, t^(2*i+1) / (2*i+1) := by
    simp [nearLog, oddLog, t]
  have s₁ := sum_range_le_log_div t₀ (show t<1 by linarith) 8
  have s₂ := log_div_le_sum_range_add t₀ (show t<1 by linarith) 8
  rw [eqn] at s₁ s₂
  have te : t^(2*8+1)/(1-t^2) ≤ (1/3:ℝ)^17 / (1-(1/3:ℝ)^2) := by
    gcongr
  rw [hsum]
  constructor <;> linarith
/-- An enclosure for -log p, constructed by dyadic range reduction. -/
private def logBracket (p : ℚ) (k : ℕ) : ℚ × ℚ :=
  let s := (⌊nearLog (2^k*p)*1000000000000⌋:ℚ)/1000000000000
  (k * 0.6931471803 - s - 0.000000020001, k * 0.6931471808 - s)
private lemma logBracket_spec {p : ℚ} {k : ℕ} (hp : 1 ≤ 2^k*p) (hp' : 2^k*p ≤ 2) :
    ((logBracket p k).1 : ℝ) ≤ - log p ∧ -log p ≤ ((logBracket p k).2 : ℝ) := by
  have p₀ : (0:ℚ) < p := pos_of_mul_pos_right (by linarith : (0:ℚ)<2^k*p) (by positivity)
  have pr : (0:ℝ)<p := by exact_mod_cast p₀
  have s := nearLog_bounds hp hp'
  push_cast at s
  rw [log_mul (by positivity) pr.ne', log_pow] at s
  simp only [logBracket, Rat.cast_div, Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofScientific]
  let q := nearLog (2^k*p)*1000000000000
  have rr := (Rat.cast_le (K:=ℝ)).mpr (Int.floor_le q)
  have rr' := (Rat.cast_lt (K:=ℝ)).mpr (Int.lt_floor_add_one q)
  dsimp [q] at rr rr'
  push_cast at rr rr'
  constructor <;> nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr log_two_gt_d9.le),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr log_two_lt_d9.le)]

private def logShift (p : ℚ) : ℕ :=
  let k := p.den.log2 - p.num.natAbs.log2
  if 1 ≤ 2^k*p then k else k+1
private def negLogB (p : ℚ) : ℚ × ℚ :=
  let k := logShift p
  if 1 ≤ 2^k*p ∧ 2^k*p ≤ 2 then logBracket p k else (-p, 1/p)
private lemma negLogB_spec {p : ℚ} (hp : 0 ≤ p) :
    ((negLogB p).1 : ℝ) ≤ -log p ∧ -log p ≤ ((negLogB p).2 : ℝ) := by
  unfold negLogB
  dsimp only
  split
  next h => exact logBracket_spec h.1 h.2
  next =>
    have hp' : (0:ℝ)≤p := by exact_mod_cast hp
    rcases hp'.eq_or_lt with e|e
    · simp [←e]
    · simp only [Rat.cast_neg, Rat.cast_div, Rat.cast_one]
      constructor
      · linarith [log_le_sub_one_of_pos e]
      · simpa using (show log (1/(p:ℝ)) ≤ 1/p by linarith [log_le_sub_one_of_pos (one_div_pos.mpr e)])
/-- Cross entropy with the law of a Bernoulli trial of parameter t. -/
def crossUp (p t : ℚ) := p*(negLogB t).2 + (1-p)*(negLogB (1-t)).2
def entLo (p : ℚ) := p*(negLogB p).1 + (1-p)*(negLogB (1-p)).1

private lemma entLo_spec {p : ℚ} (h₀ : 0≤p) (h₁ : p≤1) : (entLo p : ℝ) ≤ Real.binEntropy p := by
  simp only [entLo, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, binEntropy, log_inv]
  have h := (negLogB_spec (sub_nonneg.mpr h₁)).1
  push_cast at h
  gcongr
  · exact (negLogB_spec h₀).1
  · exact_mod_cast sub_nonneg.mpr h₁

private lemma crossUp_spec {p t : ℚ} (h₀ : 0≤p) (h₁ : p≤1) (ht₀ : 0≤t) (ht₁ : t≤1) :
    (p:ℝ)*(-log t)+(1-p)*(-log (1-(t:ℝ))) ≤ (crossUp p t : ℝ) := by
  have a := (negLogB_spec ht₀).2
  have b := (negLogB_spec (sub_nonneg.mpr ht₁)).2
  push_cast at b
  simp only [crossUp, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_one]
  gcongr
  · exact_mod_cast sub_nonneg.mpr h₁

/-- Both sides of the diagonal entropy peak fold onto the increasing branch. -/
private def peakBand (l r : ℚ) : ℚ × ℚ :=
  let a := min (1/2) (min l (2*(1-r)))
  let b := min (1/2) (min r (2*(1-l)))
  (entLo a, crossUp b b)

private lemma peakBand_spec {l r : ℚ} {x : ℝ} (hl : 0<l) (hlr : l<r) (hr : r≤1)
    (hx : x ∈ Set.Icc (l:ℝ) r) :
    ((peakBand l r).1 : ℝ) ≤ peak x ∧ peak x ≤ ((peakBand l r).2 : ℝ) := by
  let a := min (1/2 : ℚ) (min l (2*(1-r)))
  let b := min (1/2 : ℚ) (min r (2*(1-l)))
  let u := min (1/2 : ℝ) (min x (2*(1-x)))
  have X : x≤1 := hx.2.trans (by exact_mod_cast hr)
  have fold : peak x = Real.binEntropy u := by
    unfold peak u
    simp only [min_def, max_def]
    split_ifs <;> first
    | rfl
    | exact congrArg Real.binEntropy (by linarith)
    | exact (binEntropy_one_sub _).symm.trans (congrArg Real.binEntropy (by linarith))
  have A : 0≤a := le_min (by norm_num) (le_min hl.le (by linarith))
  have B : 0≤b := le_min (by norm_num) (le_min (hl.trans hlr).le (by linarith))
  have H : (a:ℝ) ≤ u ∧ u ≤ (b:ℝ) := by
    dsimp [a,b,u]; push_cast; constructor <;> gcongr <;> linarith [hx.1,hx.2]
  have I {v : ℚ} (hv : 0≤v) (hv' : v≤1/2) : (v:ℝ) ∈ Set.Icc 0 2⁻¹ :=
    ⟨by exact_mod_cast hv, by simpa using (Rat.cast_le (K:=ℝ)).2 hv'⟩
  have ia := I A (min_le_left ..)
  have ib := I B (min_le_left ..)
  have iu : u ∈ Set.Icc 0 2⁻¹ := ⟨ia.1.trans H.1, H.2.trans ib.2⟩
  have m := binEntropy_strictMonoOn.monotoneOn
  rw [fold]
  have b₁ : b≤1 := (min_le_left ..).trans (by norm_num)
  refine ⟨(entLo_spec A ((min_le_left ..).trans (by norm_num))).trans (m ia iu H.1),
    (m iu ib H.2).trans ?_⟩
  simpa only [peakBand, binEntropy, log_inv] using crossUp_spec B b₁ B b₁

private def ep {R : Type*} (l r : R) (i : Bool) := if i then r else l

/-- The entropy inequality with constant lower and upper bounds on the coupled terms. -/
private def gap {R : Type*} [Field R] (lo hi x y Hx Hy Hxy : R) :=
  2*(1-0.035)*0.61766^2*Hxy + 2*0.035*0.61766*(x+y)*lo -
    1.000001*0.61766*(y*Hx+x*Hy) - 0.035*x*y*hi

private def flatBox (l r b t : ℚ) : Bool := decide (
  (0 < l ∧ l < r ∧ r ≤ 1 ∧ 0 < b ∧ b < t ∧ t ≤ 1) ∧ ∀ i j : Bool,
  let x := ep l r i
  let y := ep b t j
  0 ≤ gap (min (peakBand l r).1 (peakBand b t).1) ((peakBand l r).2+(peakBand b t).2)
    x y (crossUp x ((l+r)/2)) (crossUp y ((b+t)/2)) (entLo (x*y)))

private def blend (u : ℝ) (f : Bool → ℝ) := (1-u)*f false + u*f true

private lemma blend_at {x l r : ℝ} (hx : x ∈ Icc l r) :
    ∃ u ∈ Icc (0:ℝ) 1, blend u (ep l r) = x := by
  rw [← segment_eq_Icc (hx.1.trans hx.2), segment_eq_image_lineMap] at hx
  simpa [AffineMap.lineMap_apply_ring, blend, ep] using hx

private lemma ep_mem {l r : ℚ} (hl : 0 < l) (hlr : l < r) (hr : r ≤ 1) (i : Bool) :
    ep l r i ∈ Set.Icc 0 1 := by cases i <;> simp [ep] <;> constructor <;> linarith

private lemma blend_le {u : ℝ} (hu : u ∈ Set.Icc 0 1) {f g : Bool → ℝ} (h : ∀ i, f i ≤ g i) :
    blend u f ≤ blend u g :=
  add_le_add (mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr hu.2)) (mul_le_mul_of_nonneg_left (h _) hu.1)

private lemma blend_ent {u : ℝ} (hu : u ∈ Set.Icc 0 1) {s : Bool → ℝ} (hs : ∀ i, s i ∈ Set.Icc 0 1) :
    blend u (fun i => Real.binEntropy (s i)) ≤ Real.binEntropy (blend u s) := by
  simpa [blend,smul_eq_mul] using strictConcave_binEntropy.concaveOn.2 (hs false) (hs true)
    (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)

private lemma blend_upper {s : Bool → ℚ} {u x : ℝ} (hu : u ∈ Set.Icc 0 1) (hx : x ∈ Set.Icc 0 1)
    (hs : ∀ i, s i ∈ Set.Icc 0 1) (e : blend u (fun i => (s i:ℝ)) = x)
    {c : ℚ} (hc : 0<c) (hc' : c<1) :
    Real.binEntropy x ≤ blend u (fun i => (crossUp (s i) c:ℝ)) := by
  refine (entropy_tangent hx.1 hx.2 (by exact_mod_cast hc : (0:ℝ)<c) (by exact_mod_cast hc')).trans ?_
  refine le_trans ?_ (blend_le hu fun i => crossUp_spec (hs i).1 (hs i).2 hc.le hc'.le)
  rw [← e]; simp [blend]; ring_nf; rfl

private lemma flatBox_sound {l r b t : ℚ} {x y : ℝ} (hc : flatBox l r b t = true)
    (hx : x ∈ Icc (l:ℝ) r) (hy : y ∈ Icc (b:ℝ) t) : pairBound x y := by
  obtain ⟨⟨hl,hlr,hr,hb,hbt,ht⟩,hc⟩ := of_decide_eq_true hc
  obtain ⟨u,hu,X⟩ := blend_at hx
  obtain ⟨v,hv,Y⟩ := blend_at hy
  let a := ep l r
  let b' := ep b t
  have ha (i) := ep_mem hl hlr hr i
  have hb' (i) := ep_mem hb hbt ht i
  have X' : blend u (fun i => (a i : ℝ)) = x := by simpa [a,blend,ep] using X
  have Y' : blend v (fun j => (b' j : ℝ)) = y := by simpa [b',blend,ep] using Y
  have x₀ : x ∈ Set.Icc 0 1 := ⟨(by exact_mod_cast hl.le : (0:ℝ)≤l).trans hx.1, hx.2.trans (by exact_mod_cast hr)⟩
  have y₀ : y ∈ Set.Icc 0 1 := ⟨(by exact_mod_cast hb.le : (0:ℝ)≤b).trans hy.1, hy.2.trans (by exact_mod_cast ht)⟩
  let f (i : Bool) := (crossUp (a i) ((l+r)/2) : ℝ)
  let g (j : Bool) := (crossUp (b' j) ((b+t)/2) : ℝ)
  let z (i j : Bool) := (entLo (a i*b' j) : ℝ)
  have A : Real.binEntropy x ≤ blend u f := blend_upper hu x₀ ha X' (by linarith) (by linarith)
  have B : Real.binEntropy y ≤ blend v g := blend_upper hv y₀ hb' Y' (by linarith) (by linarith)
  have J {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) : p*q ∈ Set.Icc 0 1 :=
    ⟨mul_nonneg hp.1 hq.1, mul_le_one₀ hp.2 hq.1 hq.2⟩
  have ar i : (a i:ℝ) ∈ Set.Icc 0 1 := ⟨by exact_mod_cast (ha i).1, by exact_mod_cast (ha i).2⟩
  have br j : (b' j:ℝ) ∈ Set.Icc 0 1 := ⟨by exact_mod_cast (hb' j).1, by exact_mod_cast (hb' j).2⟩
  have C : blend u (fun i => blend v (z i)) ≤ Real.binEntropy (x*y) := by
    have inner i : blend v (z i) ≤ Real.binEntropy ((a i:ℝ)*y) := by
      have p j := J (ar i) (br j)
      refine (blend_le hv fun j => ?_).trans (blend_ent hv p) |>.trans_eq ?_
      · have Q : a i*b' j ∈ Set.Icc 0 1 := ⟨by exact_mod_cast (p j).1, by exact_mod_cast (p j).2⟩
        simpa only [Rat.cast_mul] using entLo_spec Q.1 Q.2
      · rw [←Y']; congr 1; dsimp [blend]; ring
    refine ((blend_le hu inner).trans (blend_ent hu fun i => J (ar i) y₀)).trans_eq ?_
    rw [←X']; congr 1; dsimp [blend]; ring
  let lo := min (peakBand l r).1 (peakBand b t).1
  let hi := (peakBand l r).2 + (peakBand b t).2
  have D i j : 0 ≤ gap (lo:ℝ) hi (a i) (b' j) (f i) (g j) (z i j) := by
    simpa only [gap, Rat.cast_zero, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_one, Rat.cast_ofNat, Rat.cast_ofScientific, hi, lo, f, g, z, a, b'] using
      (Rat.cast_le (K := ℝ)).2 (hc i j)
  have E : 0 ≤ gap (lo:ℝ) hi x y (blend u f) (blend v g) (blend u fun i => blend v (z i)) := by
    have d := blend_le hu fun i => blend_le hv (D i)
    rw [← X', ← Y']
    dsimp [blend,gap] at d ⊢
    linarith only [d]
  have P := peakBand_spec hl hlr hr hx
  have Q := peakBand_spec hb hbt ht hy
  have lo' : (lo : ℝ) ≤ min (peak x) (peak y) := by simpa [lo] using min_le_min P.1 Q.1
  have hi' : peak x + peak y ≤ (hi : ℝ) := by simpa [hi] using add_le_add P.2 Q.2
  unfold gap at E
  unfold pairBound
  linarith only [E, C, mul_le_mul_of_nonneg_left A y₀.1, mul_le_mul_of_nonneg_left B x₀.1,
    mul_le_mul_of_nonneg_left lo' (add_nonneg x₀.1 y₀.1), mul_le_mul_of_nonneg_left hi' (mul_nonneg x₀.1 y₀.1)]

private def Tile (l r b t : ℚ) := ∀ {x y : ℝ}, x ∈ Icc (l:ℝ) r → y ∈ Icc (b:ℝ) t →
  x ≤ y → pairBound x y

private lemma tile_cert {l r b t : ℚ}
    (h : (decide (t < l ∨ (1-1/2^20 ≤ l ∧ r ≤ 1 ∧ 1-1/2^20 ≤ b ∧ t ≤ 1)) || flatBox l r b t) = true) :
    Tile l r b t := by
  intro x y X Y hxy
  simp only [Bool.or_eq_true] at h
  rcases h with e | e
  · rcases of_decide_eq_true e with e | ⟨a,r',c,t'⟩
    · exact False.elim (((Rat.cast_lt (K:=ℝ)).mpr e).not_ge (X.1.trans (hxy.trans Y.2)))
    · exact pair_corner ⟨(by simpa using (Rat.cast_le (K:=ℝ)).2 a : (1-1/2^20:ℝ)≤l).trans X.1,X.2.trans (by exact_mod_cast r')⟩
        ⟨(by simpa using (Rat.cast_le (K:=ℝ)).2 c : (1-1/2^20:ℝ)≤b).trans Y.1,Y.2.trans (by exact_mod_cast t')⟩
  · exact flatBox_sound e X Y

private lemma quarter {l r b t : ℚ}
    (ll : Tile l ((l+r)/2) b ((b+t)/2)) (lr : Tile l ((l+r)/2) ((b+t)/2) t)
    (rl : Tile ((l+r)/2) r b ((b+t)/2)) (rr : Tile ((l+r)/2) r ((b+t)/2) t) : Tile l r b t := by
  intro x y X Y
  rcases le_total x (((l+r)/2:ℚ):ℝ) with h|h <;> rcases le_total y (((b+t)/2:ℚ):ℝ) with k|k
  · exact ll ⟨X.1,h⟩ ⟨Y.1,k⟩
  · exact lr ⟨X.1,h⟩ ⟨k,Y.2⟩
  · exact rl ⟨h,X.2⟩ ⟨Y.1,k⟩
  · exact rr ⟨h,X.2⟩ ⟨k,Y.2⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4000 in
private lemma tiling : Tile (1/256) 1 (1/256) 1 := by
  -- Bisect both axes. The exact corner tests close every branch within 22 subdivisions.
  iterate 23
    all_goals first | exact tile_cert (by decide +kernel) | apply quarter

private lemma pair_swap {x y : ℝ} (h : pairBound x y) : pairBound y x := by
  simpa only [pairBound, mul_comm, mul_left_comm, mul_assoc, add_comm, min_comm] using h

private theorem pair_all (x : ℝ) (hx : x ∈ Set.Icc 0 1) (y : ℝ) (hy : y ∈ Set.Icc 0 1) : pairBound x y := by
  wlog h : x ≤ y generalizing x y
  · exact pair_swap (this y hy x hx (le_of_not_ge h))
  by_cases k : x ≤ 1/256
  · exact pair_small hx hy k
  apply tiling (x:=x) (y:=y) _ _ h <;> push_cast <;> constructor <;> linarith [hx.2,hy.2]

end
end OMA.UnionClosedYu

theorem OMA.solution : type_of% @UnionClosed.union_closed.variants.yu := by
  exact OMA.UnionClosedYu.family_of_pair OMA.UnionClosedYu.pair_all
