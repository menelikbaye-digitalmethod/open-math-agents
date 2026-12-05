import OMAStatements.S_oeis_a284386
import Mathlib.Data.List.Infix
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! # Finite prefixes of Kimberling's fixed word -/

namespace Conjectures.KimberlingWord
export OMA.S_oeis_a284386 (tile morph iter prefixCount occurs s r printedR)
end Conjectures.KimberlingWord

namespace Conjectures.KimberlingWord
open List



theorem image_length (l : List Bool) : (morph l).length = l.length + 3*l.count true := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [morph,tile,List.count_cons] at * <;> omega

theorem image_ones (l : List Bool) : (morph l).count true = l.length + 2*l.count true := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [morph,tile,List.count_cons] at * <;> omega

theorem image_zeros (l : List Bool) : (morph l).count false = l.count true := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [morph,tile,List.count_cons] at * <;> omega

theorem increasing (t : ℕ) : iter t <+: iter (t+1) := by
  induction t with
  | zero => exact ⟨[true,false,true],rfl⟩
  | succ t ih => exact ih.flatMap tile

theorem nested {s t : ℕ} (h : s≤t) : iter s <+: iter t := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (increasing _)

theorem many_ones (t : ℕ) : t+1 ≤ (iter t).count true := by
  induction t with
  | zero => decide
  | succ t ih => rw [iter,image_ones]; omega

theorem long_enough (t : ℕ) : t+1 ≤ (iter t).length :=
  (many_ones t).trans List.count_le_length

theorem count_stable {n t : ℕ} (h : n ≤ t) (b : Bool) :
    ((iter t).take n).count b = prefixCount b n := by
  obtain ⟨z,e⟩:=nested h
  rw [← e,List.take_append_of_le_length (by have := long_enough n; omega)]
  rfl

def fragment (l : List Bool) : Prop :=
  l = [] ∨ l = [true] ∨ l = [true,true] ∨ l = [true,true,false]

theorem cut (l : List Bool) (k : ℕ) :
    ∃ a r, a <+: l ∧ fragment r ∧ (morph l).take k = morph a ++ r := by
  induction l generalizing k with
  | nil => exact ⟨[],[],List.prefix_refl _,Or.inl rfl,by simp [morph]⟩
  | cons b l ih =>
    by_cases hk : (tile b).length ≤ k
    · obtain ⟨a,r,pa,fr,eq⟩:=ih (k-(tile b).length)
      refine ⟨b::a,r,?_,fr,?_⟩
      · obtain ⟨z,ez⟩:=pa
        exact ⟨z,by simp [ez]⟩
      · change ((tile b) ++ morph l).take k = (tile b ++ morph a) ++ r
        rw [List.take_append,List.take_of_length_le hk,eq,List.append_assoc]
    · refine ⟨[],(tile b).take k,⟨b::l,rfl⟩,?_,?_⟩
      · have bound : k < (tile b).length := by omega
        cases b
        · change k < 1 at bound
          have : k = 0 := by omega
          simp [this,fragment]
        · change k < 4 at bound
          interval_cases k <;> simp [fragment,tile]
      · change ((tile b) ++ morph l).take k = [] ++ (tile b).take k
        rw [List.take_append_of_le_length (by omega),List.nil_append]

theorem split_at_rank (b : Bool) (l : List Bool) (j : ℕ) (h : j < l.count b) :
    ∃ a z, l = a ++ b :: z ∧ a.count b = j := by
  induction l generalizing j with
  | nil => simp at h
  | cons c l ih =>
    by_cases eq : c = b
    · subst c
      by_cases hz : j=0
      · subst j; exact ⟨[],l,rfl,rfl⟩
      · have hj : j-1<l.count b := by simp [List.count_cons] at h;omega
        obtain ⟨a,z,h₁,h₂⟩:=ih (j-1) hj
        exact ⟨b::a,z,by simp [h₁],by simp [List.count_cons,h₂];omega⟩
    · have hj : j<l.count b := by simpa [List.count_cons,eq,Ne.symm eq] using h
      obtain ⟨a,z,h₁,h₂⟩:=ih j hj
      exact ⟨c::a,z,by simp [h₁],by simp [List.count_cons,eq,Ne.symm eq,h₂]⟩

theorem exists_occurs (b : Bool) {j : ℕ} (h : 1≤j) : ∃ p, occurs b j p := by
  have rich : j-1 < (iter (j+1)).count b := by
    cases b
    · rw [iter,image_zeros]; have := many_ones j; omega
    · have := many_ones (j+1);omega
  obtain ⟨a,z,h₁,h₂⟩:=split_at_rank b _ _ rich
  exact ⟨a.length+1,j+1,a,z,h₁,by omega,rfl⟩

end Conjectures.KimberlingWord

/-! # Matching occurrences under the substitution -/

namespace Conjectures.KimberlingWord
open List

theorem same_split (b : Bool) (a c : List Bool) {u v : List Bool}
    (e : a ++ b::u = c ++ b::v) (h : a.count b = c.count b) : a = c := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => rfl
    | cons d c =>
      have bd : b = d := (List.cons.inj e).1
      subst d
      simp at h
  | cons d a ih =>
    cases c with
    | nil =>
      have db : d=b := (List.cons.inj e).1
      subst d
      simp at h
    | cons k c =>
      obtain ⟨rfl,tail⟩:=List.cons.inj e
      simp only [List.count_cons] at h
      exact congrArg (List.cons d) (ih c tail (by omega))

theorem occurs_unique (b : Bool) {j p q : ℕ} (hp : occurs b j p) (hq : occurs b j q) : p=q := by
  obtain ⟨t,a,u,e,h,len⟩:=hp
  obtain ⟨s,c,v,f,g,len'⟩:=hq
  obtain ⟨z,hz⟩:=nested (Nat.le_max_left t s)
  obtain ⟨y,hy⟩:=nested (Nat.le_max_right t s)
  have eq := hz.trans hy.symm
  rw [e,f] at eq
  simp only [List.append_assoc,List.cons_append] at eq
  have := same_split b a c eq (by omega)
  subst c
  omega

theorem match_positions {j v : ℕ} (h : occurs true j v) :
    occurs false j (v+3*j-1) := by
  obtain ⟨t,a,z,e,one,len⟩:=h
  refine ⟨t+1,morph a ++ [true,true],true :: morph z,?_,?_,?_⟩
  · rw [iter,e]
    simp [morph,tile,List.append_assoc]
  · simp [image_zeros,one]
  · simp [image_length]; omega

end Conjectures.KimberlingWord

/-! # A contracting discrepancy for every prefix -/

namespace Conjectures.KimberlingWord
open List
noncomputable section


def err (a : List Bool) : ℝ := a.length - s*a.count true

theorem slope : (5:ℝ)/4<s ∧ s<4/3 ∧ s^2+s=3 := by
  have a:=Real.sq_sqrt (show (0:ℝ)≤13 by norm_num)
  have b:=Real.sqrt_nonneg (13:ℝ)
  unfold s
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem err_append (a b : List Bool) : err (a++b) = err a + err b := by
  simp [err];ring

theorem err_image (a : List Bool) : err (morph a) = (1-s)*err a := by
  rw [err,err,image_length,image_ones]
  push_cast
  have h := congrArg (fun t : ℝ => (a.count true : ℝ)*t) slope.2.2
  nlinarith

theorem contracted {x : ℝ} (h : -1<x ∧ x<1) :
    -(1:ℝ)/3 < (1-s)*x ∧ (1-s)*x < 1/3 := by
  have hn : 1-s<0 := by linarith [slope.1]
  constructor
  · linarith [mul_lt_mul_of_neg_left h.2 hn,slope.2.1]
  · linarith [mul_lt_mul_of_neg_left h.1 hn,slope.2.1]

theorem prefix_err (t : ℕ) (p : List Bool) (hp : p <+: iter t) :
    -1 < err p ∧ err p < 1 := by
  induction t generalizing p with
  | zero =>
    have h : p = [] ∨ p = [true] := by
      have eq:=List.prefix_iff_eq_take.mp hp
      cases h : p.length with
      | zero => exact Or.inl (by simpa using h)
      | succ k => exact Or.inr (by simpa [h,iter] using eq)
    rcases h with rfl|rfl <;> norm_num [err] <;> constructor <;> linarith [slope.1,slope.2.1]
  | succ t ih =>
    obtain ⟨a,b,pa,fr,eq⟩:=cut (iter t) p.length
    have ep : p=morph a++b := (List.prefix_iff_eq_take.mp hp).trans eq
    rw [ep,err_append,err_image]
    have h:=contracted (ih a pa)
    unfold err at h
    rcases fr with rfl|rfl|rfl|rfl <;> norm_num [err] at ⊢ <;>
      constructor <;> linarith [slope.1,slope.2.1]

theorem one_bound {j v : ℕ} (hv : occurs true j v) : -1 < j*s-v ∧ j*s-v < 1 := by
  obtain ⟨t,a,z,e,h,len⟩:=hv
  have hp : a++[true] <+: iter t := ⟨z,by simp [e]⟩
  have q:=prefix_err t _ hp
  rw [← h,← len]
  simp [err] at q
  push_cast
  constructor <;> linarith

end
end Conjectures.KimberlingWord

/-! # A284386. Counterexamples and the occurrence-position estimates

The literal prefix-count bounds fail at lengths one and three. For the
occurrence positions referenced by the author's code, both estimates
hold at every positive rank after correcting the larger slope.
-/

namespace Conjectures.KimberlingWord
noncomputable section



theorem slopes_add : r=s+3 := by unfold r s;ring

theorem complementary : 1/r+1/s=1 := by
  have hs : 0<s := by linarith [slope.1]
  rw [slopes_add]
  field_simp [hs.ne',show s+3≠0 by linarith]
  nlinarith [slope.2.2]

theorem printed_counterexamples :
    2 ≤ printedR-prefixCount false 1 ∧
    1 ≤ 3*s-prefixCount true 3 ∧ 1/printedR+1/s≠1 := by
  have h₁ : prefixCount false 1 = 0 := by decide
  have h₃ : prefixCount true 3 = 2 := by decide
  rw [h₁,h₃]
  constructor
  · unfold printedR
    push_cast
    linarith [Real.sqrt_nonneg (3:ℝ)]
  constructor
  · push_cast;linarith [slope.1]
  · intro eq
    have invs : (printedR)⁻¹=r⁻¹ := by simpa only [one_div] using
      (add_right_cancel (eq.trans complementary.symm))
    have e := inv_injective invs
    unfold printedR r at e
    have hh : Real.sqrt 3=Real.sqrt 13 := by linarith
    have a:=Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
    rw [hh,Real.sq_sqrt (by norm_num)] at a
    norm_num at a

theorem unique_occurrence (b : Bool) (j : ℕ) (hj : 1≤j) : ∃! p, occurs b j p := by
  obtain ⟨p,hp⟩:=exists_occurs b hj
  exact ⟨p,hp,fun _ h => occurs_unique b h hp⟩

theorem estimates (j u v : ℕ) (hu : occurs false j u) (hv : occurs true j v) :
    0 < j*r-u ∧ j*r-u < 2 ∧ -1 < j*s-v ∧ j*s-v < 1 := by
  have hit:=match_positions hv
  have hu' := occurs_unique false hu hit
  obtain ⟨t,a,z,_,h,len⟩:=hv
  have natEq : u+1=v+3*j := by omega
  have eq : (u:ℝ)+1=(v:ℝ)+3*j := by exact_mod_cast natEq
  have bounds:=one_bound (show occurs true j v from ⟨t,a,z,by assumption,h,len⟩)
  rw [slopes_add]
  constructor
  · nlinarith [bounds.1]
  exact ⟨by nlinarith [bounds.2],bounds⟩

end
end Conjectures.KimberlingWord

open Conjectures.KimberlingWord in
theorem OMA.solution : type_of% @OMA.S_oeis_a284386.main :=
  ⟨printed_counterexamples,complementary,unique_occurrence,estimates⟩
