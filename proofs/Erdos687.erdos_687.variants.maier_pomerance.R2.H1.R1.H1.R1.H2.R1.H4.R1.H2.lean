import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1
import Mathlib

/-! # Uniform Euler weighted mass of small factors -/

-- Credit: @carterleffen

/- The finite coupling follows the Jacobsthal formalization at openai/math, revision adc7f124. The explicit Euler product bound is from the repository proof of the Mertens variant of Erdős 1141. -/
namespace OAI

namespace Erdos970

section

namespace EulerPrimeLaw

noncomputable def q10 (p : ℝ) : ℝ := 1 / (p - 1) ^ 2
noncomputable def q9 (p : ℝ) (j : ℕ) : ℝ := (1 - 1 / p) * (1 / p) ^ j
noncomputable def q6 (p : ℝ) (b : Bool) : ℝ :=
  if b then q10 p else 1 - q10 p
noncomputable def q23 (p : ℝ) : ℕ → ℝ
  | 0 => (p - 2) / (p - 1)
  | j + 1 => (1 / p) ^ (j + 1)

abbrev q28 := Bool × ℕ
noncomputable def q7 (p : ℝ) (s : q28) : ℝ :=
  q6 p s.1 * q9 p s.2
def q2 (s : q28) : ℕ := s.2
def q4 (s : q28) : ℕ := s.2 + if s.1 then 1 else 0

variable {p : ℝ} (hp : 2 ≤ p)
include hp

lemma q51 : 0 ≤ 1 / p := by positivity
lemma q32 : 1 / p < 1 := (div_lt_one (by linarith)).2 (by linarith)
omit hp in
lemma q62 : 0 ≤ q10 p := by
  unfold q10
  positivity
lemma q63 : q10 p ≤ 1 := by
  have h : 1 ≤ (p - 1) ^ 2 := by nlinarith
  exact (div_le_one (by positivity : 0 < (p - 1) ^ 2)).2 h

lemma q33 (j : ℕ) : 0 ≤ q9 p j :=
  mul_nonneg (sub_nonneg.mpr (q32 hp).le)
    (pow_nonneg (q51 hp) j)
lemma q34 (b : Bool) : 0 ≤ q6 p b := by
  cases b <;> simp only [q6, Bool.false_eq_true, ↓reduceIte]
  · exact sub_nonneg.mpr (q63 hp)
  · exact q62 (p := p)
lemma q16 (s : q28) : 0 ≤ q7 p s :=
  mul_nonneg (q34 hp s.1) (q33 hp s.2)
theorem q24 : HasSum (q9 p) 1 := by
  have h := (hasSum_geometric_of_lt_one (q51 hp)
    (q32 hp)).mul_left (1 - 1 / p)
  change HasSum (fun j : ℕ => (1 - 1 / p) * (1 / p) ^ j) 1
  convert! h using 1
  exact (mul_inv_cancel₀ (ne_of_gt (sub_pos.mpr (q32 hp)))).symm

omit hp in
lemma q45 : HasSum (q6 p) 1 := by
  convert hasSum_fintype (q6 p) using 1
  simp [q6]

lemma q36 : Summable (q7 p) :=
  (q45 (p := p)).summable.mul_of_nonneg
    (q24 hp).summable (q34 hp) (q33 hp)

theorem q40 : HasSum (q7 p) 1 := by
  apply (q36 hp).hasSum_iff.mpr
  rw [(q36 hp).tsum_prod]
  simp only [q7, tsum_mul_left, (q24 hp).tsum_eq, mul_one]
  exact (q45 (p := p)).tsum_eq

lemma q46 (A : q28 → Prop) [DecidablePred A] :
    Summable (fun s => if A s then q7 p s else 0) := by
  apply (q36 hp).of_nonneg_of_le
  · intro s; split_ifs <;> simp_all only [le_refl, q16 hp]
  · intro s; split_ifs <;> simp_all only [le_refl, q16 hp]

theorem q73 (j : ℕ) :
    (∑' s : q28, if q2 s = j then q7 p s else 0) =
      q9 p j := by
  rw [(q46 hp (fun s => q2 s = j)).tsum_prod]
  simp only [q2, q7, tsum_ite_eq, tsum_fintype, Fintype.sum_bool,
    q6, Bool.false_eq_true, ↓reduceIte]
  ring

lemma q96 : q6 p false * q9 p 0 = q23 p 0 := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  simp only [q6, Bool.false_eq_true, ↓reduceIte, q10,
    q9, pow_zero, mul_one, q23]
  field_simp
  ring

lemma q97 (j : ℕ) :
    q6 p false * q9 p (j + 1) +
      q6 p true * q9 p j = q23 p (j + 1) := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  simp only [q6, Bool.false_eq_true, ↓reduceIte, q10,
    q9, q23, pow_succ]
  field_simp
  ring

theorem q74 (j : ℕ) :
    (∑' s : q28, if q4 s = j then q7 p s else 0) = q23 p j := by
  rw [(q46 hp (fun s => q4 s = j)).tsum_prod]
  simp only [tsum_fintype, Fintype.sum_bool, q4, q7, Bool.false_eq_true, ↓reduceIte,
    Nat.add_zero]
  cases j with
  | zero =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        tsum_zero, zero_add, tsum_ite_eq]
      exact q96 hp
  | succ j =>
      simp only [Nat.add_left_inj, tsum_ite_eq]
      simpa only [add_comm] using q97 hp j

omit hp in

lemma q47 (s : q28) :
    q7 p s * ((q4 s - q2 s : ℕ) : ℝ) * Real.log p =
      (q6 p s.1 * (if s.1 then Real.log p else 0)) * q9 p s.2 := by
  rcases s with ⟨b, j⟩
  cases b <;> simp [q7, q4, q2, mul_comm, mul_assoc]

lemma q48 : Summable (fun s : q28 =>
    q7 p s * ((q4 s - q2 s : ℕ) : ℝ) * Real.log p) := by
  have hb : ∀ b : Bool, 0 ≤ q6 p b * (if b then Real.log p else 0) := by
    intro b
    apply mul_nonneg (q34 hp b)
    split_ifs
    · exact Real.log_nonneg (by linarith)
    · rfl
  have h := (hasSum_fintype (fun b : Bool =>
    q6 p b * (if b then Real.log p else 0))).summable.mul_of_nonneg
      (q24 hp).summable hb (q33 hp)
  exact h.congr (fun s => (q47 s).symm)

theorem q84 :
    (∑' s : q28, q7 p s *
      ((q4 s - q2 s : ℕ) : ℝ) * Real.log p) =
        Real.log p / (p - 1) ^ 2 := by
  rw [(q48 hp).tsum_prod]
  simp only [q47, tsum_mul_left, (q24 hp).tsum_eq,
    mul_one, tsum_fintype, Fintype.sum_bool, q6, Bool.false_eq_true,
    ↓reduceIte, mul_zero, add_zero, q10]
  ring

omit hp in

theorem q55 (s : q28) : q2 s ≤ q4 s := by
  exact Nat.le_add_right _ _

end EulerPrimeLaw

end

end Erdos970

end OAI

namespace OAI

namespace Erdos970

section

namespace EulerPrimeLaw

theorem q88 {p : ℝ} (hp : 2 ≤ p) :
    Real.log p / (p - 1) ^ 2 ≤ 8 * p ^ (-3 / 2 : ℝ) := by
  have hp0 : 0 < p := by linarith
  have hlog : Real.log p ≤ 2 * p ^ (1 / 2 : ℝ) := by
    convert Real.log_le_rpow_div hp0.le (by norm_num : (0 : ℝ) < 1 / 2) using 1
    ring
  have hden : p ^ 2 / 4 ≤ (p - 1) ^ 2 := by nlinarith [sq_nonneg (p - 2)]
  calc
    Real.log p / (p - 1) ^ 2 ≤ (2 * p ^ (1 / 2 : ℝ)) / (p - 1) ^ 2 :=
      div_le_div_of_nonneg_right hlog (sq_nonneg _)
    _ ≤ (2 * p ^ (1 / 2 : ℝ)) / (p ^ 2 / 4) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = 8 * p ^ (-3 / 2 : ℝ) := by
      rw [show (-3 / 2 : ℝ) = 1 / 2 - 2 by norm_num, Real.rpow_sub hp0, Real.rpow_two]
      ring

noncomputable def q14 (n : ℕ) : ℝ := Real.log (n : ℝ) / ((n : ℝ) - 1) ^ 2

lemma q41 (n : ℕ) : 0 ≤ q14 n := by
  cases n with
  | zero => simp [q14]
  | succ n =>
      apply div_nonneg _ (sq_nonneg _)
      exact Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))

lemma q85 (n : ℕ) : q14 n ≤ 8 * (n : ℝ) ^ (-3 / 2 : ℝ) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> norm_num [q14]
  · exact q88 (by exact_mod_cast h)

theorem q65 : Summable q14 := by
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (-3 / 2 : ℝ)) := by
    apply Real.summable_nat_rpow.mpr
    norm_num
  exact (hs.mul_left 8).of_nonneg_of_le q41 q85

noncomputable def uniformMomentBound : ℝ := 1 + ∑' n : ℕ, q14 n

theorem q81 (E : Finset ℕ) :
    (∑ p ∈ E, Real.log (p : ℝ) / ((p : ℝ) - 1) ^ 2) ≤ uniformMomentBound := by
  have h := q65.sum_le_tsum E (fun n _ => q41 n)
  change (∑ p ∈ E, q14 p) ≤ 1 + ∑' n : ℕ, q14 n
  linarith

end EulerPrimeLaw

end

end Erdos970

end OAI

namespace OAI

namespace Erdos970


namespace EulerWeightedLower
open Erdos970.EulerPrimeLaw
open scoped Classical

private lemma q95 {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    {a b : ℝ} (hf : HasSum f a) (hg : HasSum g b)
    (hfn : ∀ x, 0 ≤ f x) (hgn : ∀ y, 0 ≤ g y) :
    HasSum (fun s : α × β => f s.1 * g s.2) (a * b) :=
  HasSum.mul hf hg (Summable.mul_of_nonneg hf.summable hg.summable hfn hgn)

theorem q89 {α : Type*} {n : ℕ} (w : Fin n → α → ℝ)
    (a : Fin n → ℝ) (hw : ∀ i x, 0 ≤ w i x) (hs : ∀ i, HasSum (w i) (a i)) :
    HasSum (fun s : Fin n → α => ∏ i, w i (s i)) (∏ i, a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht : HasSum (fun s : Fin n → α => ∏ i : Fin n, w i.succ (s i))
        (∏ i : Fin n, a i.succ) :=
      ih (fun i => w i.succ) (fun i => a i.succ)
      (fun i => hw i.succ) (fun i => hs i.succ)
    have hn : ∀ s : Fin n → α, 0 ≤ ∏ i, w i.succ (s i) := by
      intro s; exact Finset.prod_nonneg (fun i _ => hw i.succ (s i))
    have hprod : HasSum (fun s : α × (Fin n → α) =>
        w 0 s.1 * ∏ i : Fin n, w i.succ (s.2 i)) (a 0 * ∏ i : Fin n, a i.succ) :=
      q95 (f := w 0)
        (g := fun s : Fin n → α => ∏ i : Fin n, w i.succ (s i))
        (a := a 0) (b := ∏ i : Fin n, a i.succ) (hs 0) ht (hw 0) hn
    apply (Fin.consEquiv (fun _ : Fin (n+1) => α)).hasSum_iff.mp
    simpa only [Function.comp_def, Fin.consEquiv_apply, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ] using hprod

theorem q19 {ι α : Type*} [Fintype ι]
    (w : ι → α → ℝ) (a : ι → ℝ) (hw : ∀ i x, 0 ≤ w i x)
    (hs : ∀ i, HasSum (w i) (a i)) :
    HasSum (fun s : ι → α => ∏ i, w i (s i)) (∏ i, a i) := by
  let e := (Fintype.equivFin ι).symm
  have h := q89 (fun i => w (e i)) (fun i => a (e i))
    (fun i => hw (e i)) (fun i => hs (e i))
  rw [e.prod_comp a] at h
  apply (Equiv.piCongrLeft (fun _ : ι => α) e).hasSum_iff.mp
  apply h.congr_fun
  intro s
  dsimp only [Function.comp_def]
  rw [← e.prod_comp]
  congr 1
  funext i
  simp [Equiv.piCongrLeft]

theorem q66 {ι α : Type*} [Fintype ι]
    (w : ι → α → ℝ) (hw : ∀ i x, 0 ≤ w i x)
    (hs : ∀ i, HasSum (w i) 1) (j : ι) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) {b : ℝ} (hb : HasSum (fun x => w j x * f x) b) :
    HasSum (fun s : ι → α => (∏ i, w i (s i)) * f (s j)) b := by
  classical
  have h := q19
    (fun i x => w i x * if i = j then f x else 1)
    (fun i => if i = j then b else 1)
    (by intro i x; exact mul_nonneg (hw i x) (by split_ifs; exact hf x; norm_num))
    (by intro i; by_cases hij : i = j
        · subst i; simpa only [ite_true] using hb
        · simpa only [if_neg hij, mul_one] using hs i)
  simpa only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ,
    ite_true] using h

end EulerWeightedLower



namespace EulerWeightedLower
open Erdos970.EulerPrimeLaw
open scoped Classical

abbrev q11 (E : Finset ℕ) := E → q28
noncomputable def q22 (E : Finset ℕ) (s : q11 E) : ℝ :=
  ∏ p : E, q7 (p : ℝ) (s p)
noncomputable def q31 (E : Finset ℕ) (s : q11 E) : ℝ :=
  ∑ p : E, ((q4 (s p) - q2 (s p) : ℕ) : ℝ) * Real.log (p : ℝ)
noncomputable def q3 (E : Finset ℕ) (A : q11 E → Prop) : ℝ :=
  ∑' s : q11 E, if A s then q22 E s else 0

variable (E : Finset ℕ) (hE : ∀ p ∈ E, 2 ≤ p)
include hE

lemma q18 (s : q11 E) : 0 ≤ q22 E s := by
  apply Finset.prod_nonneg
  intro p _
  exact q16 (by exact_mod_cast hE p p.property) (s p)

theorem q90 : HasSum (q22 E) 1 := by
  have h := q19 (fun p : E => q7 (p : ℝ)) (fun _ => (1 : ℝ))
    (fun p => q16 (by exact_mod_cast hE p p.property))
    (fun p => q40 (by exact_mod_cast hE p p.property))
  change HasSum (fun s : E → q28 => ∏ p : E, q7 (p : ℝ) (s p)) 1
  simpa only [Finset.prod_const_one] using h

lemma q5 (A : q11 E → Prop) :
    Summable (fun s => if A s then q22 E s else 0) := by
  apply (q90 E hE).summable.of_nonneg_of_le
  · intro s; split_ifs <;> simp_all only [le_refl, q18 E hE]
  · intro s; split_ifs <;> simp_all only [le_refl, q18 E hE]

lemma q98 (s : q11 E) : 0 ≤ q31 E s := by
  apply Finset.sum_nonneg
  intro p _
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (hE p p.property).trans' (by omega : 1 ≤ 2)))

theorem q43 :
    HasSum (fun s => q22 E s * q31 E s)
      (∑ p ∈ E, Real.log (p : ℝ) / ((p : ℝ) - 1)^2) := by
  have hlocal (p : E) : HasSum (fun s : q11 E => q22 E s *
      (((q4 (s p) - q2 (s p) : ℕ) : ℝ) * Real.log (p : ℝ)))
      (Real.log (p : ℝ) / ((p : ℝ)-1)^2) := by
    apply q66 (fun q : E => q7 (q : ℝ))
      (fun q => q16 (by exact_mod_cast hE q q.property))
      (fun q => q40 (by exact_mod_cast hE q q.property)) p
      (fun s => (((q4 s - q2 s : ℕ) : ℝ) * Real.log (p : ℝ)))
    · intro s
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (hE p p.property).trans' (by omega : 1 ≤ 2)))
    · have hp : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hE p p.property
      rw [← q84 hp]
      simpa only [mul_assoc] using (q48 hp).hasSum
  have h := hasSum_sum (s := Finset.univ) (fun p _ => hlocal p)
  have he : (∑ p : E, Real.log (p : ℝ) / ((p : ℝ)-1)^2) =
      ∑ p ∈ E, Real.log (p : ℝ) / ((p : ℝ)-1)^2 := by
    exact Finset.sum_attach E (fun p : ℕ => Real.log (p : ℝ) / ((p : ℝ)-1)^2)
  rw [he] at h
  convert h using 1
  funext s
  exact Finset.mul_sum _ _ _

theorem q75 :
    (∑' s : q11 E, q22 E s * q31 E s) ≤ uniformMomentBound := by
  rw [(q43 E hE).tsum_eq]
  exact q81 E

theorem q101 {t : ℝ} (ht : 0 < t) :
    q3 E (fun s => t < q31 E s) ≤ uniformMomentBound / t := by
  apply (le_div_iff₀ ht).mpr
  rw [q3, ← tsum_mul_right]
  apply le_trans _ (q75 E hE)
  apply Summable.tsum_le_tsum
  · intro s
    by_cases h : t < q31 E s
    · simp only [if_pos h]
      exact mul_le_mul_of_nonneg_left h.le (q18 E hE s)
    · simp only [if_neg h, zero_mul]
      exact mul_nonneg (q18 E hE s) (q98 E hE s)
  · exact (q5 E hE _).mul_right t
  · exact (q43 E hE).summable

end EulerWeightedLower



namespace EulerWeightedLower
open scoped Classical

theorem q71 {ι α : Type*} [Fintype ι] (P : ι → Prop)
    (w : ι → α → ℝ) (hw : ∀ i x, 0 ≤ w i x) (hs : ∀ i, HasSum (w i) 1)
    (A : ({i // P i} → α) → Prop) :
    (∑' s : ι → α, if A (fun i => s i) then ∏ i, w i (s i) else 0) =
      ∑' s : {i // P i} → α, if A s then ∏ i : {i // P i}, w i (s i) else 0 := by
  classical
  let e := Equiv.piEquivPiSubtypeProd P (fun _ => α)
  have hsub := q19 (fun i : {i // P i} => w i) (fun _ => (1 : ℝ))
    (fun i => hw i) (fun i => hs i)
  have hcomp := q19 (fun i : {i // ¬P i} => w i) (fun _ => (1 : ℝ))
    (fun i => hw i) (fun i => hs i)
  simp only [Finset.prod_const_one] at hsub hcomp
  have hn (s : {i // P i} → α) : 0 ≤ ∏ i : {i // P i}, w i (s i) :=
    Finset.prod_nonneg (fun i _ => hw i.val (s i))
  have hc (s : {i // ¬P i} → α) : 0 ≤ ∏ i : {i // ¬P i}, w i (s i) :=
    Finset.prod_nonneg (fun i _ => hw i.val (s i))
  have hA : Summable (fun s : {i // P i} → α => if A s then ∏ i : {i // P i}, w i (s i) else 0) := by
    apply hsub.summable.of_nonneg_of_le
    · intro s; split_ifs; exact hn s; rfl
    · intro s; split_ifs; rfl; exact hn s
  have hprod := hA.mul_of_nonneg hcomp.summable
    (by intro s; dsimp only [Pi.zero_apply]; split_ifs; exact hn s; rfl) hc
  calc
    _ = ∑' z : ({i // P i} → α) × ({i // ¬P i} → α),
        (if A z.1 then ∏ i : {i // P i}, w i (z.1 i) else 0) * ∏ i : {i // ¬P i}, w i (z.2 i) := by
      rw [← e.symm.tsum_eq]
      apply tsum_congr
      intro z
      have hsplit := Fintype.prod_subtype_mul_prod_subtype P (fun i => w i (e.symm z i))
      rw [← hsplit]
      have hl (i : {i // P i}) : e.symm z i = z.1 i := by
        simp [e, Equiv.piEquivPiSubtypeProd, i.property]
      have hr (i : {i // ¬P i}) : e.symm z i = z.2 i := by
        simp [e, Equiv.piEquivPiSubtypeProd, i.property]
      simp only [hl, hr]
      by_cases hh : A z.1 <;> simp only [hh, ite_true, ite_false, zero_mul]
    _ = _ := by
      rw [hprod.tsum_prod]
      simp only [tsum_mul_left, hcomp.tsum_eq, mul_one]

end EulerWeightedLower


end Erdos970

end OAI

namespace OAI

namespace Erdos970


namespace EulerWeightedLower
open Erdos970.EulerPrimeLaw
open scoped Classical

def q1 (E : Finset ℕ) (k : E → ℕ) : ℕ := ∏ p : E, (p : ℕ) ^ k p

variable (E : Finset ℕ) (hE : ∀ p ∈ E, Nat.Prime p)
include hE

lemma q37 (k : E → ℕ) : 0 < q1 E k := by
  exact Finset.prod_pos (fun p _ => pow_pos (hE p p.property).pos _)

theorem q60 (k : E → ℕ) (q : E) :
    (q1 E k).factorization q = k q := by
  classical
  rw [q1, Nat.factorization_prod (S := Finset.univ) (g := fun p : E => (p : ℕ) ^ k p) (fun p _ => pow_ne_zero _ (hE p p.property).ne_zero)]
  simp only [Finsupp.finsetSum_apply]
  have h (p : E) : ((p : ℕ) ^ k p).factorization q = if p = q then k p else 0 := by
    rw [(hE p p.property).factorization_pow]
    simp only [Finsupp.single_apply, Subtype.val_inj]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem q49 (k : E → ℕ) {q : ℕ} (hq : q ∉ E) :
    (q1 E k).factorization q = 0 := by
  rw [q1, Nat.factorization_prod (S := Finset.univ)
    (g := fun p : E => (p : ℕ) ^ k p) (fun p _ => pow_ne_zero _ (hE p p.property).ne_zero)]
  simp only [Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro p _
  rw [(hE p p.property).factorization_pow]
  apply Finsupp.single_eq_of_ne
  intro hpq
  exact hq (hpq ▸ p.property)

theorem q76 (k : E → ℕ) : (q1 E k).primeFactors ⊆ E := by
  intro q hq
  by_contra hn
  have hh : q ∈ (q1 E k).factorization.support := by
    simpa only [Nat.support_factorization] using hq
  exact Finsupp.mem_support_iff.mp hh (q49 E hE k hn)

omit hE in

theorem q13 {d : ℕ} (hd : d ≠ 0)
    (hs : d.primeFactors ⊆ E) :
    q1 E (fun p => d.factorization p) = d := by
  rw [q1]
  change (∏ p ∈ E.attach, (p : ℕ) ^ d.factorization p) = d
  rw [Finset.prod_attach E (fun p : ℕ => p ^ d.factorization p)]
  calc
    _ = d.factorization.prod (· ^ ·) := by
      symm
      apply Finset.prod_subset
      · simpa only [Nat.support_factorization] using hs
      · intro p _ hp
        have hz : d.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
        simp only [hz, pow_zero]
    _ = d := Nat.prod_factorization_pow_eq_self hd

end EulerWeightedLower


end Erdos970

end OAI

namespace OAI

namespace Erdos970


namespace EulerWeightedLower
open Erdos970.EulerPrimeLaw
open scoped Classical

noncomputable def q8 (E : Finset ℕ) (s : q11 E) : ℕ :=
  q1 E (fun p => q2 (s p))
noncomputable def q20 (E : Finset ℕ) (s : q11 E) : ℕ :=
  q1 E (fun p => q4 (s p))

variable (E : Finset ℕ) (hE : ∀ p ∈ E, Nat.Prime p)
include hE

lemma q50 (k : E → ℕ) :
    Real.log (q1 E k : ℝ) = ∑ p : E, (k p : ℝ) * Real.log (p : ℝ) := by
  rw [q1, Nat.cast_prod]
  rw [Real.log_prod]
  · simp only [Nat.cast_pow, Real.log_pow]
  · intro p _; exact_mod_cast pow_ne_zero (k p) (hE p p.property).ne_zero

theorem q59 (s : q11 E) :
    Real.log (q20 E s : ℝ) = Real.log (q8 E s : ℝ) + q31 E s := by
  rw [q20, q8, q50 E hE, q50 E hE]
  unfold q31
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [Nat.cast_sub (q55 (s p))]
  ring

theorem q67 {P : ℝ} (hP : 1 < P) (s : q11 E)
    (hl : (q8 E s : ℝ) ≤ P ^ (94 / 100 : ℝ))
    (hz : q31 E s ≤ (1 / 100 : ℝ) * Real.log P) :
    (q20 E s : ℝ) ≤ P ^ (95 / 100 : ℝ) := by
  have hu : 0 < (q20 E s : ℝ) := by
    exact_mod_cast q37 E hE (fun p => q4 (s p))
  have hl0 : 0 < (q8 E s : ℝ) := by
    exact_mod_cast q37 E hE (fun p => q2 (s p))
  apply (Real.log_le_log_iff hu (Real.rpow_pos_of_pos (by linarith) _)).mp
  rw [q59 E hE]
  have hh := Real.log_le_log hl0 hl
  rw [Real.log_rpow (by linarith : 0 < P)] at hh ⊢
  linarith

theorem q61 {P : ℝ} (hP : 1 < P) :
    q3 E (fun s => (q8 E s : ℝ) ≤ P ^ (94 / 100 : ℝ)) -
        100 * uniformMomentBound / Real.log P ≤
      q3 E (fun s => (q20 E s : ℝ) ≤ P ^ (95 / 100 : ℝ)) := by
  have htwo : ∀ p ∈ E, 2 ≤ p := fun p hp => (hE p hp).two_le
  let L : q11 E → Prop := fun s => (q8 E s : ℝ) ≤ P ^ (94 / 100 : ℝ)
  let U : q11 E → Prop := fun s => (q20 E s : ℝ) ≤ P ^ (95 / 100 : ℝ)
  let B : q11 E → Prop := fun s => (1 / 100 : ℝ) * Real.log P < q31 E s
  have hi : q3 E L ≤ q3 E U + q3 E B := by
    rw [q3, q3, q3, ← Summable.tsum_add
      (q5 E htwo U) (q5 E htwo B)]
    apply Summable.tsum_le_tsum _ (q5 E htwo L)
      ((q5 E htwo U).add (q5 E htwo B))
    intro s
    have hw := q18 E htwo s
    by_cases hl : L s
    · by_cases hz : B s
      · simp only [if_pos hl, if_pos hz]; split_ifs <;> linarith
      · have hu : U s := q67 E hE hP s hl (le_of_not_gt hz)
        simp only [if_pos hl, if_pos hu, if_neg hz, add_zero, le_refl]
    · simp only [if_neg hl]; split_ifs <;> linarith
  have ht := q101 E htwo (show 0 < (1 / 100 : ℝ) * Real.log P by
    exact mul_pos (by norm_num) (Real.log_pos hP))
  have he : uniformMomentBound / ((1 / 100 : ℝ) * Real.log P) =
      100 * uniformMomentBound / Real.log P := by ring
  rw [he] at ht
  change q3 E L - _ ≤ q3 E U
  change q3 E B ≤ _ at ht
  linarith

end EulerWeightedLower


end Erdos970

end OAI

namespace OAI

namespace Erdos970


namespace EulerWeightedLower
open Erdos970.EulerPrimeLaw
open scoped Classical

lemma q72 {ι : Type*} [Fintype ι] (A : ι → Prop)
    (w : ι → ℝ) :
    (∏ i, if A i then w i else 0) = if ∀ i, A i then ∏ i, w i else 0 := by
  classical
  by_cases h : ∀ i, A i
  · simp [h]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem q56 (E : Finset ℕ) (hE : ∀ p ∈ E, 2 ≤ p)
    (A : E → q28 → Prop) (a : E → ℝ)
    (ha : ∀ p, (∑' s : q28, if A p s then q7 (p : ℝ) s else 0) = a p) :
    q3 E (fun s => ∀ p, A p (s p)) = ∏ p, a p := by
  have h := q19 (fun p s => if A p s then q7 (p : ℝ) s else 0)
    a (by intro p s; split_ifs; exact q16 (by exact_mod_cast hE p p.property) s; rfl)
    (by intro p; rw [← ha p]; exact (q46 (by exact_mod_cast hE p p.property) (A p)).hasSum)
  rw [← h.tsum_eq]
  apply tsum_congr
  intro s
  have he := (q72 (fun p => A p (s p)) (fun p => q7 (p : ℝ) (s p))).symm
  by_cases hh : ∀ p, A p (s p)
  · rw [if_pos hh] at he
    rw [if_pos hh]
    exact he
  · rw [if_neg hh] at he
    rw [if_neg hh]
    exact he

theorem q79 (E : Finset ℕ) (hE : ∀ p ∈ E, 2 ≤ p) (k : E → ℕ) :
    q3 E (fun s => ∀ p, q4 (s p) = k p) =
      ∏ p : E, q23 (p : ℝ) (k p) := by
  exact q56 E hE (fun p s => q4 s = k p)
    (fun p => q23 (p : ℝ) (k p))
    (by
      intro p
      have hp := q74 (p := (p : ℝ)) (by exact_mod_cast hE p p.property) (k p)
      convert hp using 1
      apply tsum_congr
      intro s
      by_cases hh : q4 s = k p <;> simp only [hh, ite_true, ite_false])

theorem q80 (E : Finset ℕ) (hE : ∀ p ∈ E, 2 ≤ p) (k : E → ℕ) :
    q3 E (fun s => ∀ p, q2 (s p) = k p) =
      ∏ p : E, q9 (p : ℝ) (k p) := by
  exact q56 E hE (fun p s => q2 s = k p)
    (fun p => q9 (p : ℝ) (k p))
    (by
      intro p
      have hp := q73 (p := (p : ℝ)) (by exact_mod_cast hE p p.property) (k p)
      convert hp using 1
      apply tsum_congr
      intro s
      by_cases hh : q2 s = k p <;> simp only [hh, ite_true, ite_false])

end EulerWeightedLower


end Erdos970

end OAI

namespace OAI

namespace Erdos970



namespace EulerWeightedLower
open Erdos970.EulerPrimeLaw
open scoped Classical

noncomputable def q39 (E : Finset ℕ) (d : ℕ) : ℝ :=
  ∏ p ∈ E with ¬p ∣ d, (1 - 1 / ((p : ℝ) - 1))
noncomputable def q12 (E : Finset ℕ) : ℝ :=
  ∏ p ∈ E, (1 - 1 / (p : ℝ))

lemma q30 (E : Finset ℕ) {A B : q11 E → Prop}
    (h : ∀ s, A s ↔ B s) : q3 E A = q3 E B := by
  apply tsum_congr
  intro s
  simp only [h s]

lemma q86 {p : ℝ} (hp : 2 ≤ p) (j : ℕ) :
    q23 p j = (if j = 0 then (1 - 1 / (p - 1)) else 1) / p ^ j := by
  cases j with
  | zero =>
    simp only [q23, ite_true, pow_zero, div_one]
    have hp1 : p - 1 ≠ 0 := by linarith
    field_simp
    ring
  | succ j => simp [q23]

variable (E : Finset ℕ) (hE : ∀ p ∈ E, Nat.Prime p)
include hE

theorem q44 {d : ℕ} (hd : d ≠ 0) (hs : d.primeFactors ⊆ E)
    (k : E → ℕ) :
    q1 E k = d ↔ ∀ p, k p = d.factorization p := by
  constructor
  · intro hh p
    rw [← hh, q60 E hE]
  · intro hh
    rw [show k = (fun p : E => d.factorization p) from funext hh]
    exact q13 E hd hs

theorem q91 {d : ℕ} (hd : d ≠ 0) (hs : d.primeFactors ⊆ E) :
    q3 E (fun s => q20 E s = d) = q39 E d / (d : ℝ) := by
  calc
    _ = q3 E (fun s => ∀ p, q4 (s p) = d.factorization p) :=
      q30 E (fun s => q44 E hE hd hs (fun p => q4 (s p)))
    _ = ∏ p : E, q23 (p : ℝ) (d.factorization p) :=
      q79 E (fun p hp => (hE p hp).two_le) _
    _ = (∏ p : E, if d.factorization p = 0 then (1-1/((p : ℝ)-1)) else 1) /
        (∏ p : E, (p : ℝ) ^ d.factorization p) := by
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p _
      exact q86 (by exact_mod_cast (hE p p.property).two_le) _
    _ = q39 E d / (d : ℝ) := by
      congr 1
      · unfold q39
        rw [Finset.prod_filter]
        have he : (∏ p : E, if d.factorization p = 0 then (1-1/((p : ℝ)-1)) else 1) =
            ∏ p ∈ E, if d.factorization p = 0 then (1-1/((p : ℝ)-1)) else 1 :=
          Finset.prod_attach E (fun p : ℕ => if d.factorization p = 0 then (1-1/((p : ℝ)-1)) else 1)
        rw [he]
        apply Finset.prod_congr rfl
        intro p hp
        simp only [Nat.factorization_eq_zero_iff, hd, hE p hp, not_true_eq_false,
          or_false, false_or]
      · have hh := congrArg (fun n : ℕ => (n : ℝ)) (q13 E hd hs)
        simpa only [q1, Nat.cast_prod, Nat.cast_pow] using hh

theorem q92 {d : ℕ} (hd : d ≠ 0) (hs : d.primeFactors ⊆ E) :
    q3 E (fun s => q8 E s = d) = q12 E / (d : ℝ) := by
  calc
    _ = q3 E (fun s => ∀ p, q2 (s p) = d.factorization p) :=
      q30 E (fun s => q44 E hE hd hs (fun p => q2 (s p)))
    _ = ∏ p : E, q9 (p : ℝ) (d.factorization p) :=
      q80 E (fun p hp => (hE p hp).two_le) _
    _ = (∏ p : E, (1 - 1 / (p : ℝ))) / (∏ p : E, (p : ℝ) ^ d.factorization p) := by
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p _
      simp [q9, div_eq_mul_inv]
    _ = q12 E / (d : ℝ) := by
      congr 1
      · exact Finset.prod_attach E (fun p : ℕ => 1 - 1 / (p : ℝ))
      · have hh := congrArg (fun n : ℕ => (n : ℝ)) (q13 E hd hs)
        simpa only [q1, Nat.cast_prod, Nat.cast_pow] using hh

end EulerWeightedLower



namespace EulerWeightedLower
open Erdos970.EulerPrimeLaw
open scoped Classical

def q21 (E : Finset ℕ) (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun d => d.primeFactors ⊆ E)
noncomputable def q25 (E : Finset ℕ) (N : ℕ) : ℝ :=
  ∑ d ∈ q21 E N, q39 E d / (d : ℝ)
noncomputable def q17 (E : Finset ℕ) (N : ℕ) : ℝ :=
  q12 E * ∑ d ∈ q21 E N, 1 / (d : ℝ)

theorem q42 (E : Finset ℕ) (hE : ∀ p ∈ E, 2 ≤ p)
    (f : q11 E → ℕ) (D : Finset ℕ) :
    q3 E (fun s => f s ∈ D) = ∑ d ∈ D, q3 E (fun s => f s = d) := by
  unfold q3
  rw [← Summable.tsum_finsetSum (fun d _ => q5 E hE (fun s => f s = d))]
  apply tsum_congr
  intro s
  have he := Finset.sum_ite_eq D (f s) (fun _ : ℕ => q22 E s)
  convert he.symm using 1
  all_goals first
    | (apply Finset.sum_congr rfl; intro d _; split_ifs <;> rfl)
    | (split_ifs <;> rfl)

theorem q38 (E : Finset ℕ) (hE : ∀ p ∈ E, Nat.Prime p)
    (k : E → ℕ) (N : ℕ) :
    q1 E k ∈ q21 E N ↔ q1 E k ≤ N := by
  simp only [q21, Finset.mem_filter, Finset.mem_Icc]
  have hp := q37 E hE k
  have hs := q76 E hE k
  exact ⟨fun h => h.1.2, fun h => ⟨⟨hp, h⟩, hs⟩⟩

theorem q68 (E : Finset ℕ) (hE : ∀ p ∈ E, Nat.Prime p) (N : ℕ) :
    q25 E N = q3 E (fun s => q20 E s ≤ N) := by
  unfold q25
  simp only [q20]
  rw [← q30 E (fun s => q38 E hE (fun p => q4 (s p)) N)]
  rw [q42 E (fun p hp => (hE p hp).two_le)]
  apply Finset.sum_congr rfl
  intro d hd
  obtain ⟨hI, hs⟩ := Finset.mem_filter.mp hd
  exact (q91 E hE (by have := (Finset.mem_Icc.mp hI).1; omega) hs).symm

theorem q27 (E : Finset ℕ) (hE : ∀ p ∈ E, Nat.Prime p) (N : ℕ) :
    q17 E N = q3 E (fun s => q8 E s ≤ N) := by
  simp only [q8]
  rw [← q30 E (fun s => q38 E hE (fun p => q2 (s p)) N)]
  rw [q42 E (fun p hp => (hE p hp).two_le)]
  unfold q17
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  obtain ⟨hI, hs⟩ := Finset.mem_filter.mp hd
  have hm := q92 E hE (d := d) (by have := (Finset.mem_Icc.mp hI).1; omega) hs
  calc
    _ = q12 E / (d : ℝ) := by ring
    _ = _ := hm.symm

theorem q53 (E : Finset ℕ) (hE : ∀ p ∈ E, Nat.Prime p)
    {P : ℝ} (hP : 1 < P) :
    q17 E ⌊P ^ (94 / 100 : ℝ)⌋₊ - 100 * uniformMomentBound / Real.log P ≤
      q25 E ⌊P ^ (95 / 100 : ℝ)⌋₊ := by
  rw [q27 E hE, q68 E hE]
  have he (f : q11 E → ℕ) (a : ℝ) :
      q3 E (fun s => f s ≤ ⌊P ^ a⌋₊) = q3 E (fun s => (f s : ℝ) ≤ P ^ a) := by
    apply q30 E
    intro s
    exact Nat.le_floor_iff (Real.rpow_nonneg (by linarith) _)
  rw [he, he]
  exact q61 E hE hP

end EulerWeightedLower



namespace EulerWeightedLower
open Erdos970.EulerPrimeLaw
open scoped Classical

theorem q77 {ι κ α : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (w : κ → α → ℝ) (A : (κ → α) → Prop) :
    (∑' s : ι → α, if A ((Equiv.piCongrLeft (fun _ : κ => α) e) s)
      then ∏ i, w (e i) (s i) else 0) =
    ∑' s : κ → α, if A s then ∏ i, w i (s i) else 0 := by
  rw [← (Equiv.piCongrLeft (fun _ : κ => α) e).tsum_eq]
  apply tsum_congr
  intro s
  split_ifs
  · rw [← e.prod_comp]
    apply Finset.prod_congr rfl
    intro i _
    simp [Equiv.piCongrLeft]
  · rfl

def q26 {E F : Finset ℕ} (hEF : E ⊆ F) (s : q11 F) : q11 E :=
  fun p => s ⟨p, hEF p.property⟩

def q93 {E F : Finset ℕ} (hEF : E ⊆ F) :
    {p : F // (p : ℕ) ∈ E} ≃ E where
  toFun p := ⟨p.val, p.property⟩
  invFun p := ⟨⟨p, hEF p.property⟩, p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem q94 {E F : Finset ℕ} (hEF : E ⊆ F)
    (hF : ∀ p ∈ F, 2 ≤ p) (A : q11 E → Prop) :
    q3 F (fun s => A (q26 hEF s)) = q3 E A := by
  let e := q93 hEF
  let ep := Equiv.piCongrLeft (fun _ : E => q28) e
  have h := q71 (fun p : F => (p : ℕ) ∈ E)
    (fun p : F => q7 (p : ℝ))
    (fun p => q16 (by exact_mod_cast hF p p.property))
    (fun p => q40 (by exact_mod_cast hF p p.property))
    (fun s => A (ep s))
  have hr := q77 e (fun p : E => q7 (p : ℝ)) A
  calc
    _ = ∑' s : F → q28, if A (ep (fun p => s p)) then ∏ p : F, q7 (p : ℝ) (s p) else 0 := by
      apply tsum_congr
      intro s
      have hh : ep (fun p => s p) = q26 hEF s := by
        funext p
        rfl
      simp only [hh, q22]
    _ = _ := h
    _ = _ := by
      convert hr using 1
      all_goals
        apply tsum_congr
        intro s
        split_ifs
        · apply Finset.prod_congr
          · ext i; simp only [Finset.mem_univ]
          · intro i _; rfl
        · rfl

theorem q70 {E F : Finset ℕ} (hEF : E ⊆ F)
    (hF : ∀ p ∈ F, Nat.Prime p) (s : q11 F) :
    q8 E (q26 hEF s) ≤ q8 F s := by
  let f : ℕ → ℕ := fun p => if hp : p ∈ F then p ^ q2 (s ⟨p, hp⟩) else 1
  have he : q8 E (q26 hEF s) = ∏ p ∈ E, f p := by
    rw [q8, q1, ← Finset.prod_attach E f]
    apply Finset.prod_congr rfl
    intro p _
    simp only [f, dif_pos (hEF p.property), q26]
  have hf : q8 F s = ∏ p ∈ F, f p := by
    rw [q8, q1, ← Finset.prod_attach F f]
    apply Finset.prod_congr rfl
    intro p _
    simp only [f, dif_pos p.property]
  rw [he, hf]
  apply Finset.prod_le_prod_of_subset_of_one_le hEF
  · intro p _; exact Nat.zero_le _
  · intro p hp _
    simp only [f, dif_pos hp]
    exact one_le_pow₀ (hF p hp).pos

theorem q69 {E F : Finset ℕ} (hEF : E ⊆ F)
    (hF : ∀ p ∈ F, Nat.Prime p) (N : ℕ) :
    q17 F N ≤ q17 E N := by
  rw [q27 F hF,
    q27 E (fun p hp => hF p (hEF hp))]
  rw [← q94 hEF (fun p hp => (hF p hp).two_le)]
  apply Summable.tsum_le_tsum
  · intro s
    have hn := q18 F (fun p hp => (hF p hp).two_le) s
    by_cases h : q8 F s ≤ N
    · have hh := (q70 hEF hF s).trans h
      simp only [if_pos h, if_pos hh, le_refl]
    · simp only [if_neg h]; split_ifs <;> linarith
  · exact q5 F (fun p hp => (hF p hp).two_le) _
  · exact q5 F (fun p hp => (hF p hp).two_le) _

end EulerWeightedLower



namespace EulerWeightedLower
open Erdos970.EulerPrimeLaw _root_.Filter
open scoped Topology
open scoped Classical

noncomputable def q15 (P : ℝ) : Finset ℕ :=
  (Finset.Ioc 0 ⌊P⌋₊).filter Nat.Prime

lemma q87 {P : ℝ} {p : ℕ} (hp : p ∈ q15 P) : Nat.Prime p :=
  (Finset.mem_filter.mp hp).2

lemma q78 (E : Finset ℕ) (hE : ∀ p ∈ E, Nat.Prime p) :
    0 ≤ q12 E := by
  apply Finset.prod_nonneg
  intro p hp
  exact sub_nonneg.mpr (q32 (by exact_mod_cast (hE p hp).two_le)).le

theorem q54 {P : ℝ} {N : ℕ} (hN : N ≤ ⌊P⌋₊) :
    q21 (q15 P) N = Finset.Icc 1 N := by
  apply Finset.filter_eq_self.mpr
  intro d hd p hp
  have hd0 : 0 < d := (Finset.mem_Icc.mp hd).1
  have hpd : p ≤ d := Nat.le_of_dvd hd0 (Nat.dvd_of_mem_primeFactors hp)
  have hpr := Nat.prime_of_mem_primeFactors hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpr.pos, hpd.trans ((Finset.mem_Icc.mp hd).2.trans hN)⟩, hpr⟩

lemma q99 (N : ℕ) :
    (harmonic N : ℝ) = ∑ d ∈ Finset.Icc 1 N, 1 / (d : ℝ) := by
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]

theorem q57 {P : ℝ} {N : ℕ} (hN : N ≤ ⌊P⌋₊) :
    q17 (q15 P) N = q12 (q15 P) * (harmonic N : ℝ) := by
  rw [q17, q54 hN, q99]

noncomputable def q35 (P : ℝ) : ℝ :=
  (94 / 100 : ℝ) * Real.log P * q12 (q15 P) -
    100 * uniformMomentBound / Real.log P

theorem q58 {P : ℝ} (hP : 1 < P)
    (E : Finset ℕ) (hE : E ⊆ q15 P) :
    q35 P ≤ q25 E ⌊P ^ (95 / 100 : ℝ)⌋₊ := by
  have hpr : ∀ p ∈ q15 P, Nat.Prime p := fun p hp => q87 hp
  have hEs : ∀ p ∈ E, Nat.Prime p := fun p hp => hpr p (hE hp)
  have hpow : P ^ (94 / 100 : ℝ) ≤ P := Real.rpow_le_self_of_one_le hP.le (by norm_num)
  have hfloor := Nat.floor_mono hpow
  have hm := q69 hE hpr ⌊P ^ (94 / 100 : ℝ)⌋₊
  rw [q57 hfloor] at hm
  have hh := log_le_harmonic_floor (P ^ (94 / 100 : ℝ)) (Real.rpow_nonneg (by linarith) _)
  rw [Real.log_rpow (by linarith : 0 < P)] at hh
  have hl := mul_le_mul_of_nonneg_left hh (q78 _ hpr)
  have hc := q53 E hEs hP
  unfold q35
  nlinarith

end EulerWeightedLower
end Erdos970
end OAI

namespace OMA_M3
open Real Finset

noncomputable def Sm (n : ℕ) : ℝ := ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p / p
noncomputable def Lm (n : ℕ) : ℝ := ∑ p ∈ (range (n + 1)).filter Nat.Prime, -Real.log (1 - 1 / (p:ℝ))
noncomputable def Qm (n : ℕ) : ℝ := ∏ p ∈ (range (n + 1)).filter Nat.Prime, (1 - 1 / (p:ℝ))
noncomputable def cM : ℝ := 2 * Real.log 2 - 1 + 1 / 12
noncomputable def Hm (n : ℕ) : ℝ :=
  Lm n - Real.log (Real.log n) + (Real.log n + cM - Sm n) / Real.log n + 1 / n

lemma q82 (n : ℕ) : (range (n + 2)).filter Nat.Prime =
    if (n+1).Prime then insert (n+1) ((range (n+1)).filter Nat.Prime)
    else (range (n+1)).filter Nat.Prime := by
  rw [Finset.range_add_one, Finset.filter_insert]

lemma q64 (n : ℕ) : n + 1 ∉ (range (n+1)).filter Nat.Prime := by simp

lemma q108 (n : ℕ) : Sm (n+1) = Sm n +
    (if (n+1).Prime then Real.log ((n:ℝ)+1) / ((n:ℝ)+1) else 0) := by
  unfold Sm
  rw [q82]
  split_ifs
  · rw [sum_insert (q64 n)]; push_cast; ring
  · simp

lemma q109 (n : ℕ) : Lm (n+1) = Lm n +
    (if (n+1).Prime then -Real.log (1 - 1 / ((n:ℝ)+1)) else 0) := by
  unfold Lm
  rw [q82]
  split_ifs
  · rw [sum_insert (q64 n)]; push_cast; ring
  · simp

lemma q100 (n : ℕ) : Qm n = Real.exp (- Lm n) := by
  unfold Qm Lm
  rw [← sum_neg_distrib, Real.exp_sum]
  apply prod_congr rfl
  intro p hp
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
  have : 0 < 1 - 1 / (p:ℝ) := by
    have : 1 / (p:ℝ) < 1 := by rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  rw [neg_neg, Real.exp_log this]

lemma q104 (t : ℕ) (ht : 1 ≤ t) :
    Real.log (t.factorial) ≤ ((t:ℝ)+1) * Real.log t - t + 1 := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    have htp : (0:ℝ) < t := by exact_mod_cast ht
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have h1 := Real.one_sub_inv_le_log_of_pos (x := ((t:ℝ)+1)/t) (by positivity)
    rw [Real.log_div (by positivity) (by positivity), inv_div] at h1
    have h2 : 1 - (t:ℝ) / (t+1) = 1 / (t+1) := by field_simp; ring
    rw [h2] at h1
    have h3 : 1 ≤ ((t:ℝ)+1) * (Real.log (t+1) - Real.log t) := by
      rw [div_le_iff₀ (by positivity)] at h1; linarith
    push_cast
    nlinarith

lemma q102 (t : ℕ) :
    ∑ p ∈ (range (t+1)).filter Nat.Prime, ((t / p : ℕ) : ℝ) * Real.log p
      ≤ Real.log (t.factorial) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := (range (t+1)).filter Nat.Prime) ?_ ?_)
  · apply sum_le_sum
    intro p hp
    have hpp := (mem_filter.mp hp).2
    have hpt : p ≤ t := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)
    apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg p)
    rw [Nat.factorization_factorial hpp (Nat.lt_succ_of_le (Nat.log_le_self p t))]
    have h1 : 1 ∈ Ico 1 (t+1) := by
      simp only [mem_Ico]; have := hpp.two_le; omega
    have := Finset.single_le_sum (f := fun i => t / p ^ i) (fun _ _ => Nat.zero_le _) h1
    simp only [pow_one] at this
    exact_mod_cast this
  · intro p hp
    have hpp := (mem_filter.mp hp).2
    have hpt : p ≤ t := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)
    rw [Nat.support_factorization, Nat.mem_primeFactors]
    exact ⟨hpp, Nat.dvd_factorial hpp.pos hpt, Nat.factorial_ne_zero t⟩
  · intro p _ _
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)

lemma q106 (t : ℕ) :
    ∑ p ∈ (range (t+1)).filter Nat.Prime, Real.log p ≤ 2 * Real.log 2 * t := by
  have h := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg t)
  rw [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_range] at h
  have : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  rw [this] at h
  linarith

lemma q110 (t : ℝ) (ht : 64 ≤ t) : Real.log t + 1 ≤ t / 12 := by
  have h64 : Real.log 64 = 6 * Real.log 2 := by
    rw [show (64:ℝ) = 2^6 by norm_num, Real.log_pow]; norm_num
  have h1 := Real.log_le_sub_one_of_pos (x := t / 64) (by positivity)
  rw [Real.log_div (by positivity) (by norm_num), h64] at h1
  have := Real.log_two_lt_d9
  linarith

lemma q103 (t : ℕ) (ht : 64 ≤ t) : Sm t ≤ Real.log t + cM := by
  have htr : (64:ℝ) ≤ t := by exact_mod_cast ht
  have h1 : (t:ℝ) * Sm t ≤ ∑ p ∈ (range (t+1)).filter Nat.Prime,
      (((t / p : ℕ) : ℝ) * Real.log p + Real.log p) := by
    unfold Sm
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have hpp := (mem_filter.mp hp).2
    have hp2 : (0:ℝ) < p := by exact_mod_cast hpp.pos
    have hlt := Nat.lt_mul_div_succ t hpp.pos
    have hle : (t:ℝ) ≤ p * (((t / p : ℕ) : ℝ) + 1) := by exact_mod_cast hlt.le
    have : (t:ℝ) / p ≤ ((t / p : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hp2]; linarith
    have hl := Real.log_natCast_nonneg p
    calc (t:ℝ) * (Real.log p / p) = ((t:ℝ) / p) * Real.log p := by ring
      _ ≤ (((t / p : ℕ) : ℝ) + 1) * Real.log p := mul_le_mul_of_nonneg_right this hl
      _ = _ := by ring
  rw [sum_add_distrib] at h1
  have h2 := q102 t
  have h3 := q106 t
  have h4 := q104 t (by omega)
  have h5 := q110 t htr
  have htp : (0:ℝ) < t := by linarith
  have key : (t:ℝ) * Sm t ≤ t * (Real.log t + cM) := by
    unfold cM; nlinarith
  exact le_of_mul_le_mul_left key htp

lemma q107 (a b u : ℝ) (ha : 0 < a) (hab : a < b) (hu : -a ≤ u) :
    u / b - Real.log b ≤ u / a - Real.log a := by
  have hb : 0 < b := by linarith
  have h1 := Real.one_sub_inv_le_log_of_pos (x := b / a) (by positivity)
  rw [Real.log_div hb.ne' ha.ne', inv_div] at h1
  have e1 : u / b - u / a = -(u * (b - a)) / (a * b) := by field_simp; ring
  have e2 : 1 - a / b = (b - a) / b := by field_simp
  have h2 : -(u * (b - a)) / (a * b) ≤ (b - a) / b := by
    rw [div_le_div_iff₀ (by positivity) hb]
    have : 0 < b - a := by linarith
    have : -u * (b - a) ≤ a * (b - a) := mul_le_mul_of_nonneg_right (by linarith) this.le
    nlinarith
  linarith

lemma q111 (m : ℕ) (hm : 64 ≤ m) : Hm (m+1) ≤ Hm m := by
  have hS := q103 m hm
  have hmr : (64:ℝ) ≤ m := by exact_mod_cast hm
  have ha : 0 < Real.log m := Real.log_pos (by linarith)
  have hab : Real.log m < Real.log ((m:ℝ)+1) := Real.log_lt_log (by linarith) (by linarith)
  have hb : 0 < Real.log ((m:ℝ)+1) := by linarith
  have K := q107 _ _ (cM - Sm m) ha hab (by linarith)
  have hD : -Real.log (1 - 1 / ((m:ℝ)+1)) ≤ 1 / m := by
    have e : 1 - 1 / ((m:ℝ)+1) = ((m:ℝ)+1)⁻¹ * m := by field_simp; ring
    have := Real.log_le_sub_one_of_pos (x := ((m:ℝ)+1) / m) (by positivity)
    rw [e, Real.log_mul (by positivity) (by positivity), Real.log_inv]
    rw [Real.log_div (by positivity) (by positivity)] at this
    have e2 : ((m:ℝ)+1) / m - 1 = 1 / m := by field_simp; ring
    linarith
  have hinv : 1 / ((m:ℝ)+1) ≤ 1 / m := one_div_le_one_div_of_le (by linarith) (by linarith)
  have hinv0 : 0 ≤ 1 / ((m:ℝ)+1) := by positivity
  have ea : (Real.log m + cM - Sm m) / Real.log m = 1 + (cM - Sm m) / Real.log m := by
    field_simp; ring
  unfold Hm
  rw [q109, q108]
  push_cast
  rw [ea]
  split_ifs
  · have eb : (Real.log ((m:ℝ)+1) + cM - (Sm m + Real.log ((m:ℝ)+1) / ((m:ℝ)+1)))
        / Real.log ((m:ℝ)+1) = 1 + (cM - Sm m) / Real.log ((m:ℝ)+1) - 1 / ((m:ℝ)+1) := by
      field_simp; ring
    rw [eb]; linarith
  · have eb : (Real.log ((m:ℝ)+1) + cM - (Sm m + 0))
        / Real.log ((m:ℝ)+1) = 1 + (cM - Sm m) / Real.log ((m:ℝ)+1) := by
      field_simp; ring
    rw [eb]; linarith

lemma q112 (n : ℕ) (hn : 64 ≤ n) : Hm n ≤ Hm 64 := by
  induction n, hn using Nat.le_induction with
  | base => exact le_refl _
  | succ n hn ih => exact le_trans (q111 n hn) ih

lemma q29 (p q m : ℕ) (hq : 0 < q) (h : 2 ^ m ≤ p ^ q) :
    (m:ℝ) / q * Real.log 2 ≤ Real.log p := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hp : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · subst h0; rw [zero_pow hq.ne'] at h; have := Nat.one_le_two_pow (n := m); omega
    · exact h0
  have : (m:ℝ) * Real.log 2 ≤ q * Real.log p := by
    rw [← Real.log_pow, ← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast h
  rw [div_mul_eq_mul_div, div_le_iff₀ hq']
  linarith

lemma q105 : (Finset.range 65).filter Nat.Prime =
    {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61} := by decide

lemma q113 : Qm 64 = 770527199232000/5855632691117327 := by
  unfold Qm
  rw [q105]
  norm_num [prod_insert]

lemma q114 : (419/100 : ℝ) * Real.log 2 ≤ Sm 64 := by
  unfold Sm
  rw [q105]
  norm_num [sum_insert]
  have h3 := q29 3 2 3 (by norm_num) (by norm_num)
  have h5 := q29 5 4 9 (by norm_num) (by norm_num)
  have h7 := q29 7 4 11 (by norm_num) (by norm_num)
  have h11 := q29 11 3 10 (by norm_num) (by norm_num)
  have h13 := q29 13 3 11 (by norm_num) (by norm_num)
  have h17 := q29 17 1 4 (by norm_num) (by norm_num)
  have h19 := q29 19 1 4 (by norm_num) (by norm_num)
  have h23 := q29 23 2 9 (by norm_num) (by norm_num)
  have h29 := q29 29 4 19 (by norm_num) (by norm_num)
  have h31 := q29 31 4 19 (by norm_num) (by norm_num)
  have h37 := q29 37 1 5 (by norm_num) (by norm_num)
  have h41 := q29 41 3 16 (by norm_num) (by norm_num)
  have h43 := q29 43 3 16 (by norm_num) (by norm_num)
  have h47 := q29 47 2 11 (by norm_num) (by norm_num)
  have h53 := q29 53 3 17 (by norm_num) (by norm_num)
  have h59 := q29 59 4 23 (by norm_num) (by norm_num)
  have h61 := q29 61 4 23 (by norm_num) (by norm_num)
  norm_num at h3 h5 h7 h11 h13 h17 h19 h23 h29 h31 h37 h41 h43 h47 h53 h59 h61
  have := Real.log_two_gt_d9
  linarith

lemma q115 : Hm 64 ≤ Real.log 3 := by
  have hL : Lm 64 = -Real.log (Qm 64) := by
    rw [q100, Real.log_exp]; ring
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hℓ : Real.log 64 = 6 * Real.log 2 := by
    rw [show (64:ℝ) = 2^6 by norm_num, Real.log_pow]; norm_num
  have hℓpos : 0 < Real.log 64 := by rw [hℓ]; linarith
  have hS := q114
  have hX : (Real.log 64 + cM - Sm 64) / Real.log 64 ≤ 0.44 - 1/64 := by
    rw [div_le_iff₀ hℓpos]; unfold cM; rw [hℓ]; linarith
  have hE : Real.exp 0.44 ≤ 3 * Real.log 64 * (770527199232000/5855632691117327) := by
    have e : Real.exp (0.44:ℝ) = Real.exp 0.055 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
    have h1 : Real.exp 0.055 ≤ 1 / (1 - 0.055) :=
      Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
    have h2 : Real.exp 0.055 ^ 8 ≤ (1 / (1 - 0.055)) ^ 8 :=
      pow_le_pow_left₀ (Real.exp_pos _).le h1 8
    rw [e, hℓ]
    norm_num at h2 ⊢
    linarith
  have hlog : (0.44:ℝ) ≤ Real.log 3 + Real.log (Real.log 64)
      + Real.log (770527199232000/5855632691117327) := by
    have := Real.log_le_log (Real.exp_pos _) hE
    rw [Real.log_exp, Real.log_mul (by positivity) (by norm_num),
      Real.log_mul (by norm_num) hℓpos.ne'] at this
    exact this
  unfold Hm
  rw [hL, q113]
  simp only [Nat.cast_ofNat]
  linarith

lemma big (n : ℕ) (hn : 64 ≤ n) : 1 / (3 * Real.log n) ≤ Qm n := by
  have hH := le_trans (q112 n hn) q115
  have hS := q103 n hn
  have hnr : (64:ℝ) ≤ n := by exact_mod_cast hn
  have hlogpos : 0 < Real.log n := Real.log_pos (by linarith)
  have hnn : 0 ≤ (Real.log n + cM - Sm n) / Real.log n := div_nonneg (by linarith) hlogpos.le
  have h1n : 0 ≤ 1 / (n:ℝ) := by positivity
  have hL : Lm n ≤ Real.log 3 + Real.log (Real.log n) := by unfold Hm at hH; linarith
  rw [q100]
  have e : 1 / (3 * Real.log n) = Real.exp (-(Real.log 3 + Real.log (Real.log n))) := by
    rw [Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log hlogpos]
    rw [one_div]
  rw [e]
  exact Real.exp_le_exp.mpr (by linarith)

end OMA_M3

open Finset Filter Real
open OAI.Erdos970.EulerWeightedLower
private lemma q52 (m : ℕ) : q15 (m:ℝ) = Nat.primesLE m := by
  ext p
  simp only [q15, mem_filter, mem_Ioc, Nat.floor_natCast, Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩⟩

private lemma q83 (m : ℕ) :
    q12 (Nat.primesLE m) = OMA_M3.Qm m := by
  have hp : Nat.primesLE m = (range (m+1)).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primesLE,mem_filter,mem_range,Nat.lt_succ_iff]
  rw [hp]
  rfl

theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (300000*(OAI.Erdos970.EulerPrimeLaw.uniformMomentBound+1)))
  refine ⟨max 64 N, by omega, ?_⟩
  intro m hm hmN E hE
  have h64 : 64 ≤ m := (le_max_left _ _).trans hmN
  have hlarge : 300000*(OAI.Erdos970.EulerPrimeLaw.uniformMomentBound+1) ≤ log (m:ℝ) :=
    hN m ((le_max_right _ _).trans hmN)
  have hP : 1<(m:ℝ) := by exact_mod_cast hm.one_lt
  have hlog := Real.log_pos hP
  have hsub : E ⊆ q15 (m:ℝ) := by
    rw [q52]
    intro p hp
    have H := mem_filter.mp (hE hp)
    exact Nat.mem_primesLE.mpr ⟨(mem_range.mp H.1).le,H.2⟩
  have h := q58 hP E hsub
  rw [q35,q52,q83] at h
  have hmert := OMA_M3.big m h64
  have hmul := (div_le_iff₀ (show 0<3*log (m:ℝ) by positivity)).mp hmert
  have herr : 100*OAI.Erdos970.EulerPrimeLaw.uniformMomentBound / log (m:ℝ) ≤ 1/3000 :=
    (div_le_iff₀ hlog).mpr (by linarith)
  simp only [q25,q21,q39,one_div] at h
  have hprod : (∏ p ∈ Nat.primesLE m, (1 - (p:ℝ)⁻¹)) = OMA_M3.Qm m := by
    simpa only [q12,one_div] using q83 m
  rw [hprod]
  simp only [one_div] at *
  nlinarith
