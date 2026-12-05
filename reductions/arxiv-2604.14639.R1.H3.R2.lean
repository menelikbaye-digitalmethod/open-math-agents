import OMAReductions.R_arxiv_2604_14639_R1
import Mathlib

/-!
# Peak location of the generalized Glasby-Paseman sequence: reduction to one base inequality

Target: step H3 of arxiv-2604.14639.R1 (Byun-Poznanovic, arXiv:2604.14639, Conjecture 1.1(c)).
Write t i = C(m,i) a^i, N r = sum over i <= r of (t i)^l, D r = sum over i <= r of (C(r,i) a^i)^l,
x r = N r / D r, and c = (a*m+a+2)/(2*a+1) (integer division).

Proved in this file, for every l >= 1 and a >= 1:
* `D_step` and `tail_D_lower`: the two-sided bound
    ((1+a)(r+1)/(r+2))^l * D r <= D (r+1) <= (1+a)^l * D r.
  Upper: Pascal and convexity of y^l. Lower: C(r+1,i) = C(r,i)(r+1)/(r+1-i) and
  C(r+1,i+1) = C(r,i)(r+1)/(i+1), averaged with weights 1/(1+a) and a/(1+a); the average is
  bounded termwise by Jensen and Cauchy-Schwarz.
* `ascent`: x r < x (r+1) whenever (r+1)(a+1) <= a(m-r); this covers every r <= c-2.
* `descent_tail`: the inequality P(r): (r+2)^l * N (r+1) < ((1+a)(r+1))^l * N r implies
  x (r+1) < x r, and P(r) implies P(r+1) as soon as a*m <= (2a+1)(r+1). So P at one index
  gives strict descent from that index on.

This sharpens reduction R1 of the same step (PR 51497), whose H1 asked for descent on a whole range of r.

What remains:
* `H1`: the base case P(c+1), an inequality between two partial sums of ONE row of
  binomials, in natural numbers. Easier than the target: one index instead of a global
  maximum, no denominator sums, and each instance is a finite integer check. With
  U r = 1 + t(r+1)^l / N r and q r = (t(r+2)/t(r+1))^l it reads U (c+1) < ((1+a)(c+2)/(c+3))^l,
  where U (r+1) = 1 + q r * (1 - 1/U r) is a one-dimensional recursion.
* `H2`: among the three terms x (c-1), x c, x (c+1) one is strictly largest. By the proved
  unimodality (step H1 of arxiv-2604.14639.R1) this is the absence of a tie between
  neighbours in the window.

Tested exactly (integer arithmetic). H1: no failure for a<=12, l<=12, m<=80; a<=60, l<=4,
m<=120; a<=4, l<=80, m<=60; a<=3, l<=3, m<=600; the tightest case is a = l = 1, where the
ratio of the two sides is about 1 - 1.55/m. H2: no failure for a<=12, l<=12, m<=60;
a<=40, l<=6, m<=80; a<=4, l<=60, m<=60. The source tested the target for a<=10, l<=20, m<=100.
-/

namespace OMA.R_arxiv_2604_14639_R1_H3_R2

open OMA.S_arxiv_2604_14639

def H1 : Prop := ∀ l a m : ℕ, 0 < l → 0 < a → 2 ≤ m →
  ((a * m + a + 2) / (2 * a + 1) + 3) ^ l *
      ∑ i ∈ Finset.range ((a * m + a + 2) / (2 * a + 1) + 3), (m.choose i * a ^ i) ^ l <
    ((1 + a) * ((a * m + a + 2) / (2 * a + 1) + 2)) ^ l *
      ∑ i ∈ Finset.range ((a * m + a + 2) / (2 * a + 1) + 2), (m.choose i * a ^ i) ^ l

def H2 : Prop := ∀ l a m : ℕ, 0 < l → 0 < a → 2 ≤ m →
  ∃ r : ℕ, (a * m + a + 2) / (2 * a + 1) ≤ r + 1 ∧ r ≤ (a * m + a + 2) / (2 * a + 1) + 1 ∧
    ∀ s : ℕ, (a * m + a + 2) / (2 * a + 1) ≤ s + 1 → s ≤ (a * m + a + 2) / (2 * a + 1) + 1 →
      s ≠ r → x m l a s < x m l a r

lemma pt_bound (A f h : ℝ) (l : ℕ) (hA : 0 < A) (hf : 0 ≤ f) (hh : 0 ≤ h) :
    (f + A * h) ^ l ≤ (1 + A) ^ l / (1 + A) * f ^ l + A * (1 + A) ^ l / (1 + A) * h ^ l := by
  have h1 : (0:ℝ) < 1 + A := by linarith
  have hc := (convexOn_pow l).2 (show (1 + A) * f ∈ Set.Ici (0:ℝ) from by
      simp only [Set.mem_Ici]; positivity)
    (show (1 + A) * h ∈ Set.Ici (0:ℝ) from by simp only [Set.mem_Ici]; positivity)
    (show (0:ℝ) ≤ 1 / (1 + A) by positivity) (show (0:ℝ) ≤ A / (1 + A) by positivity)
    (show 1 / (1 + A) + A / (1 + A) = 1 by field_simp)
  simp only [smul_eq_mul] at hc
  have e1 : 1 / (1 + A) * ((1 + A) * f) + A / (1 + A) * ((1 + A) * h) = f + A * h := by
    field_simp
  rw [e1, mul_pow, mul_pow] at hc
  calc (f + A * h) ^ l ≤ _ := hc
    _ = _ := by field_simp

lemma D_shift (A : ℝ) (l r : ℕ) (hl : 0 < l) :
    ∑ i ∈ Finset.range (r + 1), ((r.choose (i + 1) : ℝ) * A ^ (i + 1)) ^ l + 1 =
      ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * A ^ i) ^ l := by
  have := Finset.sum_range_succ' (fun i => ((r.choose i : ℝ) * A ^ i) ^ l) (r + 1)
  rw [Finset.sum_range_succ, Nat.choose_succ_self] at this
  simp only [Nat.cast_zero, zero_mul, zero_pow hl.ne', add_zero, Nat.choose_zero_right,
    Nat.cast_one, pow_zero, one_mul, one_pow] at this
  linarith

lemma D_step (A : ℝ) (hA : 0 < A) (l r : ℕ) (hl : 0 < l) :
    ∑ i ∈ Finset.range (r + 2), (((r + 1).choose i : ℝ) * A ^ i) ^ l ≤
      (1 + A) ^ l * ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * A ^ i) ^ l := by
  have h1 : (0:ℝ) < 1 + A := by linarith
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, one_pow]
  have key : ∀ i ∈ Finset.range (r + 1), (((r + 1).choose (i + 1) : ℝ) * A ^ (i + 1)) ^ l ≤
      (1 + A) ^ l / (1 + A) * ((r.choose (i + 1) : ℝ) * A ^ (i + 1)) ^ l +
        A * (1 + A) ^ l / (1 + A) * ((r.choose i : ℝ) * A ^ i) ^ l := by
    intro i _
    have e : ((r + 1).choose (i + 1) : ℝ) * A ^ (i + 1) =
        (r.choose (i + 1) : ℝ) * A ^ (i + 1) + A * ((r.choose i : ℝ) * A ^ i) := by
      rw [Nat.choose_succ_succ', Nat.cast_add, pow_succ]; ring
    rw [e]
    exact pt_bound A _ _ l hA (by positivity) (by positivity)
  have hs := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  have hsh := D_shift A l r hl
  have hc1 : 1 ≤ (1 + A) ^ l / (1 + A) := by
    rw [le_div_iff₀ h1, one_mul]
    calc 1 + A = (1 + A) ^ 1 := (pow_one _).symm
      _ ≤ (1 + A) ^ l := pow_le_pow_right₀ (by linarith) hl
  have hsum : (1 + A) ^ l / (1 + A) + A * (1 + A) ^ l / (1 + A) = (1 + A) ^ l := by
    field_simp
  set S := ∑ i ∈ Finset.range (r + 1), ((r.choose (i + 1) : ℝ) * A ^ (i + 1)) ^ l
  set D := ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * A ^ i) ^ l
  have hS : S = D - 1 := by linarith
  rw [hS] at hs
  rw [← hsum]
  nlinarith

lemma t_step (a m r : ℕ) (ha : 0 < a) (h : (r + 1) * (a + 1) + a * r ≤ a * m) :
    (1 + (a:ℝ)) * ((m.choose r : ℝ) * (a:ℝ) ^ r) ≤ (m.choose (r + 1) : ℝ) * (a:ℝ) ^ (r + 1) := by
  have hrm : r < m := by
    by_contra hc
    rw [not_lt] at hc
    have : a * m ≤ a * r := Nat.mul_le_mul_left a hc
    nlinarith
  have hch := Nat.choose_succ_right_eq m r
  have hch' : (m.choose (r + 1) : ℝ) * ((r:ℝ) + 1) = (m.choose r : ℝ) * ((m:ℝ) - r) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) hch
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hrm.le] at this
    exact this
  have hR : ((r:ℝ) + 1) * ((a:ℝ) + 1) + (a:ℝ) * r ≤ (a:ℝ) * m := by exact_mod_cast h
  have hA : (0:ℝ) < a := by exact_mod_cast ha
  have hC : (0:ℝ) ≤ (m.choose r : ℝ) := by positivity
  have hpow : (0:ℝ) < (a:ℝ) ^ r := by positivity
  rw [pow_succ]
  have hk : (1 + (a:ℝ)) * (m.choose r : ℝ) ≤ (m.choose (r + 1) : ℝ) * a := by
    have hr1 : (0:ℝ) < (r:ℝ) + 1 := by positivity
    have : (1 + (a:ℝ)) * (m.choose r : ℝ) * ((r:ℝ) + 1) ≤
        (m.choose (r + 1) : ℝ) * a * ((r:ℝ) + 1) := by
      have e : (m.choose (r + 1) : ℝ) * a * ((r:ℝ) + 1) = (m.choose r : ℝ) * ((m:ℝ) - r) * a := by
        rw [← hch']; ring
      rw [e]
      have : ((r:ℝ) + 1) * (1 + (a:ℝ)) ≤ ((m:ℝ) - r) * a := by nlinarith
      nlinarith
    exact le_of_mul_le_mul_right this hr1
  nlinarith

lemma N_bound (a m l : ℕ) (hl : 0 < l) (ha : 0 < a) : ∀ r : ℕ,
    (r + 1) * (a + 1) + a * r ≤ a * m →
    (∑ i ∈ Finset.range (r + 1), ((m.choose i : ℝ) * (a:ℝ) ^ i) ^ l) * ((1 + (a:ℝ)) ^ l - 1) <
      ((m.choose (r + 1) : ℝ) * (a:ℝ) ^ (r + 1)) ^ l := by
  have hA : (0:ℝ) < a := by exact_mod_cast ha
  intro r
  induction r with
  | zero =>
    intro h
    have ht := t_step a m 0 ha (by simpa using h)
    simp only [Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul,
      one_pow, mul_one, zero_add] at ht ⊢
    have : (1 + (a:ℝ)) ^ l ≤ ((m.choose 1 : ℝ) * (a:ℝ) ^ 1) ^ l :=
      pow_le_pow_left₀ (by positivity) ht l
    linarith
  | succ r ih =>
    intro h
    have h' : (r + 1) * (a + 1) + a * r ≤ a * m := by nlinarith
    have hI := ih h'
    have ht := t_step a m (r + 1) ha h
    rw [Finset.sum_range_succ]
    set t1 := (m.choose (r + 1) : ℝ) * (a:ℝ) ^ (r + 1)
    have ht1 : 0 ≤ t1 := by positivity
    have hp : ((1 + (a:ℝ)) * t1) ^ l ≤ ((m.choose (r + 1 + 1) : ℝ) * (a:ℝ) ^ (r + 1 + 1)) ^ l :=
      pow_le_pow_left₀ (by positivity) ht l
    rw [mul_pow] at hp
    nlinarith

theorem ascent (l a m r : ℕ) (hl : 0 < l) (ha : 0 < a)
    (h : (r + 1) * (a + 1) + a * r ≤ a * m) :
    x m l (a : ℝ) r < x m l (a : ℝ) (r + 1) := by
  have hA : (0:ℝ) < a := by exact_mod_cast ha
  have Dpos : ∀ s : ℕ, 0 < ∑ i ∈ Finset.range (s + 1), ((s.choose i : ℝ) * (a:ℝ) ^ i) ^ l := by
    intro s
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, one_pow]
    have : 0 ≤ ∑ i ∈ Finset.range s, ((s.choose (i + 1) : ℝ) * (a:ℝ) ^ (i + 1)) ^ l :=
      Finset.sum_nonneg (fun i _ => by positivity)
    linarith
  unfold x
  rw [div_lt_div_iff₀ (Dpos r) (Dpos (r + 1))]
  have hD := D_step (a:ℝ) hA l r hl
  have hN := N_bound a m l hl ha r h
  rw [Finset.sum_range_succ (fun i => ((m.choose i : ℝ) * (a:ℝ) ^ i) ^ l) (r + 1)]
  set N := ∑ i ∈ Finset.range (r + 1), ((m.choose i : ℝ) * (a:ℝ) ^ i) ^ l
  set D := ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * (a:ℝ) ^ i) ^ l
  set D' := ∑ i ∈ Finset.range (r + 1 + 1), (((r + 1).choose i : ℝ) * (a:ℝ) ^ i) ^ l
  set T := ((m.choose (r + 1) : ℝ) * (a:ℝ) ^ (r + 1)) ^ l
  have hN0 : 0 ≤ N := Finset.sum_nonneg (fun i _ => by positivity)
  have hDp := Dpos r
  have e1 : 0 ≤ N * ((1 + (a:ℝ)) ^ l * D - D') := mul_nonneg hN0 (by linarith)
  have e2 : 0 < (T - N * ((1 + (a:ℝ)) ^ l - 1)) * D := mul_pos (by linarith) hDp
  nlinarith

lemma tail_pt_bound (A f h : ℝ) (l : ℕ) (hA : 0 < A) (hf : 0 ≤ f) (hh : 0 ≤ h) :
    (f + A * h) ^ l ≤ (1 + A) ^ l / (1 + A) * f ^ l + A * (1 + A) ^ l / (1 + A) * h ^ l := by
  have h1 : (0:ℝ) < 1 + A := by linarith
  have hc := (convexOn_pow l).2 (show (1 + A) * f ∈ Set.Ici (0:ℝ) from by
      simp only [Set.mem_Ici]; positivity)
    (show (1 + A) * h ∈ Set.Ici (0:ℝ) from by simp only [Set.mem_Ici]; positivity)
    (show (0:ℝ) ≤ 1 / (1 + A) by positivity) (show (0:ℝ) ≤ A / (1 + A) by positivity)
    (show 1 / (1 + A) + A / (1 + A) = 1 by field_simp)
  simp only [smul_eq_mul] at hc
  have e1 : 1 / (1 + A) * ((1 + A) * f) + A / (1 + A) * ((1 + A) * h) = f + A * h := by
    field_simp
  rw [e1, mul_pow, mul_pow] at hc
  calc (f + A * h) ^ l ≤ _ := hc
    _ = _ := by field_simp

lemma tail_pt (A c p q : ℝ) (l : ℕ) (hA : 0 < A) (hc : 0 ≤ c) (hp : 0 < p) (hq : 0 < q) :
    (1 + A) ^ (l + 1) * c ^ l ≤ (p + q) ^ l * ((c / p) ^ l + A * (A * c / q) ^ l) := by
  have h1 : (0:ℝ) < 1 + A := by linarith
  have hpq : 0 < p + q := by linarith
  have key : (1 + A) ^ 2 * c / (p + q) ≤ c / p + A * (A * c / q) := by
    rw [div_le_iff₀ hpq]
    have e : (c / p + A * (A * c / q)) * (p + q) = c + A ^ 2 * c + c * (q / p) + A ^ 2 * c * (p / q) := by
      field_simp; ring
    rw [e]
    have hqp : (q / p) * (p / q) = 1 := by field_simp
    have hx : 0 < q / p := by positivity
    have hy : 0 < p / q := by positivity
    have : 2 * A ≤ q / p + A ^ 2 * (p / q) := by
      nlinarith [sq_nonneg (q / p - A), sq_nonneg (A * (p / q) - 1), mul_pos hx hy]
    nlinarith [mul_le_mul_of_nonneg_left this hc]
  have hJ := tail_pt_bound A (c / p) (A * c / q) l hA (by positivity) (by positivity)
  have hk := pow_le_pow_left₀ (by positivity) key l
  have hc2 : ((1 + A) ^ 2 * c / (p + q)) ^ l ≤
      (1 + A) ^ l / (1 + A) * ((c / p) ^ l + A * (A * c / q) ^ l) := by
    calc _ ≤ _ := hk
      _ ≤ _ := hJ
      _ = _ := by ring
  rw [div_pow, mul_pow, ← pow_mul, div_le_iff₀ (by positivity)] at hc2
  have hpos : 0 < (1 + A) ^ l := by positivity
  have h3 : (1 + A) ^ l * ((1 + A) ^ (l + 1) * c ^ l) ≤
      (1 + A) ^ l * ((p + q) ^ l * ((c / p) ^ l + A * (A * c / q) ^ l)) := by
    have e1 : (1 + A) ^ l * ((1 + A) ^ (l + 1) * c ^ l) = (1 + A) * ((1 + A) ^ (2 * l) * c ^ l) := by
      rw [show 2 * l = l + l by ring, pow_add, pow_succ]; ring
    have e2 : (1 + A) ^ l * ((p + q) ^ l * ((c / p) ^ l + A * (A * c / q) ^ l)) =
        (1 + A) * ((1 + A) ^ l / (1 + A) * ((c / p) ^ l + A * (A * c / q) ^ l) * (p + q) ^ l) := by
      field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hc2 h1.le
  exact le_of_mul_le_mul_left h3 hpos

theorem tail_D_lower (A : ℝ) (hA : 0 < A) (l r : ℕ) :
    ((1 + A) * ((r : ℝ) + 1)) ^ l * ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * A ^ i) ^ l
      ≤ ((r : ℝ) + 2) ^ l * ∑ i ∈ Finset.range (r + 2), (((r + 1).choose i : ℝ) * A ^ i) ^ l := by
  have h1 : (0:ℝ) < 1 + A := by linarith
  have key : ∀ i ∈ Finset.range (r + 1),
      (1 + A) ^ (l + 1) * (((r : ℝ) + 1) ^ l * ((r.choose i : ℝ) * A ^ i) ^ l) ≤
        ((r : ℝ) + 2) ^ l * ((((r + 1).choose i : ℝ) * A ^ i) ^ l +
          A * (((r + 1).choose (i + 1) : ℝ) * A ^ (i + 1)) ^ l) := by
    intro i hi
    have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hp : (0:ℝ) < (r : ℝ) + 1 - i := by
      have : (i : ℝ) ≤ r := by exact_mod_cast hir
      linarith
    have hq : (0:ℝ) < (i : ℝ) + 1 := by positivity
    have n1 := Nat.choose_mul_succ_eq r i
    have n1' : (r.choose i : ℝ) * ((r : ℝ) + 1) = ((r + 1).choose i : ℝ) * ((r : ℝ) + 1 - i) := by
      have := congrArg (fun n : ℕ => (n : ℝ)) n1
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub (show i ≤ r + 1 by omega)] at this
      exact this
    have n2 := Nat.choose_succ_right_eq (r + 1) i
    have n2' : ((r + 1).choose (i + 1) : ℝ) * ((i : ℝ) + 1) = ((r + 1).choose i : ℝ) * ((r : ℝ) + 1 - i) := by
      have := congrArg (fun n : ℕ => (n : ℝ)) n2
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub (show i ≤ r + 1 by omega)] at this
      exact this
    set c := ((r : ℝ) + 1) * ((r.choose i : ℝ) * A ^ i) with hcdef
    have eu : ((r + 1).choose i : ℝ) * A ^ i = c / ((r : ℝ) + 1 - i) := by
      rw [eq_div_iff hp.ne', hcdef]
      linear_combination (A ^ i) * n1'.symm
    have ev : ((r + 1).choose (i + 1) : ℝ) * A ^ (i + 1) = A * c / ((i : ℝ) + 1) := by
      rw [eq_div_iff hq.ne', hcdef, pow_succ]
      linear_combination (A * A ^ i) * (n2'.trans n1'.symm)
    rw [eu, ev]
    have := tail_pt A c ((r : ℝ) + 1 - i) ((i : ℝ) + 1) l hA (by positivity) hp hq
    rw [show (r : ℝ) + 1 - i + (i + 1) = r + 2 by ring] at this
    calc _ = (1 + A) ^ (l + 1) * c ^ l := by simp only [hcdef, mul_pow]
      _ ≤ _ := this
  have hs0 := Finset.sum_le_sum key
  have hs : (1 + A) ^ (l + 1) * (((r : ℝ) + 1) ^ l *
        ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * A ^ i) ^ l) ≤
      ((r : ℝ) + 2) ^ l * (∑ i ∈ Finset.range (r + 1), (((r + 1).choose i : ℝ) * A ^ i) ^ l +
        A * ∑ i ∈ Finset.range (r + 1), (((r + 1).choose (i + 1) : ℝ) * A ^ (i + 1)) ^ l) := by
    simpa only [Finset.mul_sum, Finset.sum_add_distrib, mul_add] using hs0
  set S := ∑ i ∈ Finset.range (r + 2), (((r + 1).choose i : ℝ) * A ^ i) ^ l with hS
  have hS1 : ∑ i ∈ Finset.range (r + 1), (((r + 1).choose i : ℝ) * A ^ i) ^ l ≤ S := by
    rw [hS, Finset.sum_range_succ _ (r + 1)]
    have : (0:ℝ) ≤ (((r + 1).choose (r + 1) : ℝ) * A ^ (r + 1)) ^ l := by positivity
    linarith
  have hS2 : ∑ i ∈ Finset.range (r + 1), (((r + 1).choose (i + 1) : ℝ) * A ^ (i + 1)) ^ l ≤ S := by
    rw [hS, Finset.sum_range_succ' _ (r + 1)]
    have : (0:ℝ) ≤ (((r + 1).choose 0 : ℝ) * A ^ 0) ^ l := by positivity
    linarith
  set D := ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * A ^ i) ^ l
  have hr2 : (0:ℝ) ≤ ((r : ℝ) + 2) ^ l := by positivity
  have h4 : (1 + A) * (((1 + A) * ((r : ℝ) + 1)) ^ l * D) ≤ (1 + A) * (((r : ℝ) + 2) ^ l * S) := by
    have e : (1 + A) * (((1 + A) * ((r : ℝ) + 1)) ^ l * D) = (1 + A) ^ (l + 1) * (((r : ℝ) + 1) ^ l * D) := by
      rw [mul_pow, pow_succ]; ring
    rw [e]
    calc _ ≤ _ := hs
      _ ≤ ((r : ℝ) + 2) ^ l * (S + A * S) := by
        apply mul_le_mul_of_nonneg_left _ hr2
        nlinarith
      _ = _ := by ring
  exact le_of_mul_le_mul_left h4 h1

lemma tail_t_step (a m r : ℕ) (ha : 0 < a) (h : a * m ≤ (2 * a + 1) * (r + 1)) :
    (((r : ℝ) + 2) * ((m.choose (r + 2) : ℝ) * (a : ℝ) ^ (r + 2))) ≤
      (1 + (a : ℝ)) * ((r : ℝ) + 1) * ((m.choose (r + 1) : ℝ) * (a : ℝ) ^ (r + 1)) := by
  have hn : (m - (r + 1)) * a ≤ (1 + a) * (r + 1) := by
    rw [Nat.mul_comm, Nat.mul_sub]
    apply Nat.sub_le_iff_le_add.mpr
    nlinarith
  have hn' : ((m - (r + 1) : ℕ) : ℝ) * (a : ℝ) ≤ (1 + (a : ℝ)) * ((r : ℝ) + 1) := by
    exact_mod_cast hn
  have hch := Nat.choose_succ_right_eq m (r + 1)
  have hch' : (m.choose (r + 2) : ℝ) * ((r : ℝ) + 2) = (m.choose (r + 1) : ℝ) * ((m - (r + 1) : ℕ) : ℝ) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) hch
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at this
    rw [show (r : ℝ) + 2 = (r : ℝ) + 1 + 1 by ring]
    exact this
  have hC : (0:ℝ) ≤ (m.choose (r + 1) : ℝ) := by positivity
  have hP : (0:ℝ) ≤ (a : ℝ) ^ (r + 1) := by positivity
  calc ((r : ℝ) + 2) * ((m.choose (r + 2) : ℝ) * (a : ℝ) ^ (r + 2))
      = (m.choose (r + 1) : ℝ) * (a : ℝ) ^ (r + 1) * (((m - (r + 1) : ℕ) : ℝ) * (a : ℝ)) := by
        rw [pow_succ]; linear_combination ((a : ℝ) ^ (r + 1) * (a : ℝ)) * hch'
    _ ≤ (m.choose (r + 1) : ℝ) * (a : ℝ) ^ (r + 1) * ((1 + (a : ℝ)) * ((r : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hn' (mul_nonneg hC hP)
    _ = _ := by ring

lemma tail_P_step (l a m r : ℕ) (ha : 0 < a) (h : a * m ≤ (2 * a + 1) * (r + 1))
    (hP : ((r : ℝ) + 2) ^ l * ∑ i ∈ Finset.range (r + 2), ((m.choose i : ℝ) * (a : ℝ) ^ i) ^ l
      < ((1 + (a : ℝ)) * ((r : ℝ) + 1)) ^ l * ∑ i ∈ Finset.range (r + 1), ((m.choose i : ℝ) * (a : ℝ) ^ i) ^ l) :
    (((r + 1 : ℕ) : ℝ) + 2) ^ l * ∑ i ∈ Finset.range (r + 1 + 2), ((m.choose i : ℝ) * (a : ℝ) ^ i) ^ l
      < ((1 + (a : ℝ)) * (((r + 1 : ℕ) : ℝ) + 1)) ^ l *
        ∑ i ∈ Finset.range (r + 1 + 1), ((m.choose i : ℝ) * (a : ℝ) ^ i) ^ l := by
  have hA : (0:ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  set A : ℝ := (a : ℝ)
  push_cast
  rw [show r + 1 + 2 = r + 2 + 1 by ring, Finset.sum_range_succ _ (r + 2)]
  rw [show r + 2 = r + 1 + 1 by ring, Finset.sum_range_succ _ (r + 1)] at hP
  rw [show r + 1 + 1 = r + 2 by ring]
  set N := ∑ i ∈ Finset.range (r + 1), ((m.choose i : ℝ) * A ^ i) ^ l
  set N1 := ∑ i ∈ Finset.range (r + 2), ((m.choose i : ℝ) * A ^ i) ^ l with hN1
  have hN1e : N1 = N + ((m.choose (r + 1) : ℝ) * A ^ (r + 1)) ^ l := by
    rw [hN1, Finset.sum_range_succ]
  set T := ((m.choose (r + 1) : ℝ) * A ^ (r + 1)) ^ l
  set T2 := ((m.choose (r + 2) : ℝ) * A ^ (r + 2)) ^ l
  set α := ((r : ℝ) + 2) ^ l
  set β := ((1 + A) * ((r : ℝ) + 1)) ^ l
  set α' := ((r : ℝ) + 1 + 2) ^ l
  set β' := ((1 + A) * ((r : ℝ) + 1 + 1)) ^ l
  have hT : α * T2 ≤ β * T := by
    have := pow_le_pow_left₀ (by positivity) (tail_t_step a m r ha h) l
    rw [mul_pow ((r : ℝ) + 2), mul_pow ((1 + A) * ((r : ℝ) + 1))] at this
    exact this
  have hα : 0 < α := by positivity
  have hα' : 0 < α' := by positivity
  have hmono : β * α' ≤ β' * α := by
    rw [← mul_pow, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have : (0:ℝ) ≤ 1 + A := by linarith
    nlinarith
  have k1 : β * T < (β - α) * N1 := by rw [hN1e]; nlinarith
  have k2 : α * T2 < (β - α) * N1 := lt_of_le_of_lt hT k1
  have hN1nn : 0 ≤ N1 := by positivity
  have k3 : α' * (α * T2) < α' * ((β - α) * N1) := mul_lt_mul_of_pos_left k2 hα'
  have k4 : α * (α' * (N1 + T2)) < α * (β' * N1) := by
    nlinarith [mul_le_mul_of_nonneg_right hmono hN1nn]
  exact lt_of_mul_lt_mul_left k4 hα.le

theorem tail_D_pos (A : ℝ) (hA : 0 < A) (l r : ℕ) :
    0 < ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * A ^ i) ^ l := by
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, one_pow]
  positivity

theorem descent_tail (l a m r0 : ℕ) (hl : 0 < l) (ha : 0 < a)
    (hr0 : a * m ≤ (2 * a + 1) * (r0 + 1))
    (hbase : (r0 + 2) ^ l * ∑ i ∈ Finset.range (r0 + 2), (m.choose i * a ^ i) ^ l
              < ((1 + a) * (r0 + 1)) ^ l * ∑ i ∈ Finset.range (r0 + 1), (m.choose i * a ^ i) ^ l) :
    ∀ r : ℕ, r0 ≤ r → x m l (a : ℝ) (r + 1) < x m l (a : ℝ) r := by
  have hA : (0:ℝ) < a := by exact_mod_cast ha
  have hPall : ∀ k : ℕ, (((r0 + k : ℕ) : ℝ) + 2) ^ l *
      ∑ i ∈ Finset.range (r0 + k + 2), ((m.choose i : ℝ) * (a : ℝ) ^ i) ^ l
      < ((1 + (a : ℝ)) * (((r0 + k : ℕ) : ℝ) + 1)) ^ l *
        ∑ i ∈ Finset.range (r0 + k + 1), ((m.choose i : ℝ) * (a : ℝ) ^ i) ^ l := by
    intro k
    induction k with
    | zero => simpa using (by exact_mod_cast hbase : ((r0 : ℝ) + 2) ^ l *
          ∑ i ∈ Finset.range (r0 + 2), ((m.choose i : ℝ) * (a : ℝ) ^ i) ^ l
          < ((1 + (a : ℝ)) * ((r0 : ℝ) + 1)) ^ l *
            ∑ i ∈ Finset.range (r0 + 1), ((m.choose i : ℝ) * (a : ℝ) ^ i) ^ l)
    | succ k ih =>
      have hh : a * m ≤ (2 * a + 1) * (r0 + k + 1) := by nlinarith
      exact tail_P_step l a m (r0 + k) ha hh ih
  intro r hr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  have hP := hPall k
  set r := r0 + k
  unfold x
  have hL := tail_D_lower (a : ℝ) hA l r
  have hD := tail_D_pos (a : ℝ) hA l r
  have hD' := tail_D_pos (a : ℝ) hA l (r + 1)
  rw [div_lt_div_iff₀ hD' hD]
  set N := ∑ i ∈ Finset.range (r + 1), ((m.choose i : ℝ) * (a : ℝ) ^ i) ^ l
  set N1 := ∑ i ∈ Finset.range (r + 2), ((m.choose i : ℝ) * (a : ℝ) ^ i) ^ l
  set D := ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * (a : ℝ) ^ i) ^ l
  set D' := ∑ i ∈ Finset.range (r + 2), (((r + 1).choose i : ℝ) * (a : ℝ) ^ i) ^ l
  set α := ((r : ℝ) + 2) ^ l
  set β := ((1 + (a : ℝ)) * ((r : ℝ) + 1)) ^ l
  have hα : 0 < α := by positivity
  have hN : 0 ≤ N := by positivity
  have k1 : α * (N1 * D) < α * (N * D') := by
    nlinarith [mul_lt_mul_of_pos_right hP hD, mul_le_mul_of_nonneg_left hL hN]
  exact lt_of_mul_lt_mul_left k1 hα.le

theorem main : H1 → H2 → OMA.R_arxiv_2604_14639_R1.H3 := by
  intro h1 h2 l a m hl ha hm
  have hb := h1 l a m hl ha hm
  obtain ⟨r, hr1, hr2, hr3⟩ := h2 l a m hl ha hm
  obtain ⟨c, hc⟩ : ∃ c, c = (a * m + a + 2) / (2 * a + 1) := ⟨_, rfl⟩
  rw [← hc] at hr1 hr2 hr3 hb
  have hcm : c + 1 ≤ m := by
    have : c < m := by
      rw [hc, Nat.div_lt_iff_lt_mul (by omega)]
      nlinarith
    omega
  have hc2 : c * (2 * a + 1) ≤ a * m + a + 2 := by
    rw [hc]; exact Nat.div_mul_le_self _ _
  have hc3 : a * m + a + 2 < (c + 1) * (2 * a + 1) := by
    have h := Nat.lt_mul_div_succ (a * m + a + 2) (show 0 < 2 * a + 1 by omega)
    rw [← hc] at h
    linarith [mul_comm (c + 1) (2 * a + 1)]
  have hdesc := descent_tail l a m (c + 1) hl ha (by nlinarith) hb
  have up : ∀ k s : ℕ, s + k + 1 ≤ c → x m l a s < x m l a (s + k) ∨ k = 0 := by
    intro k
    induction k with
    | zero => intro s _; right; rfl
    | succ k ih =>
      intro s hs
      left
      have hstep : x m l (a : ℝ) (s + k) < x m l (a : ℝ) (s + k + 1) := by
        apply ascent l a m (s + k) hl ha
        nlinarith
      rcases ih s (by omega) with h | h
      · exact lt_trans h hstep
      · subst h; simpa using hstep
  have down : ∀ k s : ℕ, c + 1 ≤ s → x m l a (s + k) < x m l a s ∨ k = 0 := by
    intro k
    induction k with
    | zero => intro s _; right; rfl
    | succ k ih =>
      intro s hs
      left
      have hstep : x m l (a : ℝ) (s + k + 1) < x m l (a : ℝ) (s + k) :=
        hdesc (s + k) (by omega)
      rcases ih s hs with h | h
      · exact lt_trans hstep h
      · subst h; simpa using hstep
  have wmax : ∀ s : ℕ, c ≤ s + 1 → s ≤ c + 1 → x m l a s ≤ x m l a r := by
    intro s hs1 hs2
    by_cases hsr : s = r
    · rw [hsr]
    · exact (hr3 s hs1 hs2 hsr).le
  refine ⟨r, by omega, ?_, by omega, by omega⟩
  intro s hsm hsr
  by_cases hlow : s + 2 ≤ c
  · have h := up (c - 1 - s) s (by omega)
    rcases h with h | h
    · have e : s + (c - 1 - s) = c - 1 := by omega
      rw [e] at h
      exact lt_of_lt_of_le h (wmax (c - 1) (by omega) (by omega))
    · omega
  · by_cases hhigh : c + 2 ≤ s
    · have h := down (s - (c + 1)) (c + 1) le_rfl
      rcases h with h | h
      · have e : c + 1 + (s - (c + 1)) = s := by omega
        rw [e] at h
        exact lt_of_lt_of_le h (wmax (c + 1) (by omega) (by omega))
      · omega
    · exact hr3 s (by omega) (by omega) hsr

end OMA.R_arxiv_2604_14639_R1_H3_R2
