import OMAReductions.R_arxiv_2604_14639_R1
import Mathlib

/-!
# Bounded-exponent adjacent comparisons for the generalized Glasby–Paseman mode

The new reduction removes every exponent at least `m^3(m+1)` by comparing the dominant
terms of the four sums and bounding the normalized sums. Pascal's identity also removes
large weights, and the earlier modular obstruction removes even weights.

The remaining steps are the two adjacent comparisons in the established three-index window.
They concern only odd weights in the bounded regime, where the third candidate is no higher
and the modular necessary condition for ties is satisfied. The left step also discards the provable ascent condition.

Attribution for transcribed proof dependencies
* Zhihong Li, Zenodo 24098383, Apache-2.0, in the `arxiv-2604.14639.R1.H1` port
  originally merged in #44702, with the merged short-proof revision at `2aae7a478d92`.
* wispiANt, merged R2 #51987 (`10d7eabc5d7a`), merged R2.H1 (`659e58410208`),
  and modular obstruction #57991 (`c737a26a5a91`). These supply localization and even weights.
The platform imports the parent reduction for a one-file submission. The cited dependency proofs
are quoted and adapted below as internal lemmas. The bounded-exponent argument, large-weight
argument and split are the new contribution.
-/

-- uses note #667881

open scoped BigOperators Polynomial

namespace OMA.R_arxiv_2604_14639_R1_H3_R1

open OMA.S_arxiv_2604_14639

-- Localization inequalities from wispiANt, #51987.
private lemma pt_bound (A f h : ℝ) (l : ℕ) (hA : 0 < A) (hf : 0 ≤ f) (hh : 0 ≤ h) :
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

private lemma D_shift (A : ℝ) (l r : ℕ) (hl : 0 < l) :
    ∑ i ∈ Finset.range (r + 1), ((r.choose (i + 1) : ℝ) * A ^ (i + 1)) ^ l + 1 =
      ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * A ^ i) ^ l := by
  have := Finset.sum_range_succ' (fun i => ((r.choose i : ℝ) * A ^ i) ^ l) (r + 1)
  rw [Finset.sum_range_succ, Nat.choose_succ_self] at this
  simp only [Nat.cast_zero, zero_mul, zero_pow hl.ne', add_zero, Nat.choose_zero_right,
    Nat.cast_one, pow_zero, one_mul, one_pow] at this
  linarith

private lemma D_step (A : ℝ) (hA : 0 < A) (l r : ℕ) (hl : 0 < l) :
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

private lemma t_step (a m r : ℕ) (ha : 0 < a) (h : (r + 1) * (a + 1) + a * r ≤ a * m) :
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

private lemma N_bound (a m l : ℕ) (hl : 0 < l) (ha : 0 < a) : ∀ r : ℕ,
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

private theorem ascent (l a m r : ℕ) (hl : 0 < l) (ha : 0 < a)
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

private lemma tail_pt_bound (A f h : ℝ) (l : ℕ) (hA : 0 < A) (hf : 0 ≤ f) (hh : 0 ≤ h) :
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

private lemma tail_pt (A c p q : ℝ) (l : ℕ) (hA : 0 < A) (hc : 0 ≤ c) (hp : 0 < p) (hq : 0 < q) :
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

private theorem tail_D_lower (A : ℝ) (hA : 0 < A) (l r : ℕ) :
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

private lemma tail_t_step (a m r : ℕ) (ha : 0 < a) (h : a * m ≤ (2 * a + 1) * (r + 1)) :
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

private lemma tail_P_step (l a m r : ℕ) (ha : 0 < a) (h : a * m ≤ (2 * a + 1) * (r + 1))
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

private theorem tail_D_pos (A : ℝ) (hA : 0 < A) (l r : ℕ) :
    0 < ∑ i ∈ Finset.range (r + 1), ((r.choose i : ℝ) * A ^ i) ^ l := by
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, one_pow]
  positivity

private theorem descent_tail (l a m r0 : ℕ) (hl : 0 < l) (ha : 0 < a)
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


-- The necessary congruence and the even-weight case, wispiANt, #57991.
private theorem row_one (a n l r : ℕ) :
    ∃ A : ℕ, ∑ i ∈ Finset.range (r + 1), (n.choose i * a ^ i) ^ l = 1 + a ^ l * A := by
  refine ⟨∑ i ∈ Finset.range r, (n.choose (i + 1) * a ^ i) ^ l, ?_⟩
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.choose_zero_right, pow_zero, mul_one, one_pow]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

/-- A full row sum is `1 + a^l n^l` plus a multiple of `a^l * a^l`. -/
private theorem row_two (a n l r : ℕ) :
    ∃ K : ℕ, ∑ i ∈ Finset.range (r + 2), (n.choose i * a ^ i) ^ l =
      1 + a ^ l * n ^ l + a ^ l * a ^ l * K := by
  refine ⟨∑ i ∈ Finset.range r, (n.choose (i + 2) * a ^ i) ^ l, ?_⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.choose_zero_right, pow_zero, mul_one, one_pow, zero_add, Nat.choose_one_right,
    pow_one]
  have e : ∑ i ∈ Finset.range r, (n.choose (i + 1 + 1) * a ^ (i + 1 + 1)) ^ l =
      ∑ i ∈ Finset.range r, a ^ l * a ^ l * (n.choose (i + 2) * a ^ i) ^ l := by
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ, pow_succ]
    ring
  rw [e]
  ring

/-- A tie between consecutive terms forces `a^l ∣ (r+1)^l - r^l` (here `r = r' + 1 ≥ 1`). -/
private theorem tie_dvd (a m l r' : ℕ) (ha : 0 < a)
    (htie : (∑ i ∈ Finset.range (r' + 2), (m.choose i * a ^ i) ^ l) *
        (∑ i ∈ Finset.range (r' + 3), ((r' + 2).choose i * a ^ i) ^ l) =
      (∑ i ∈ Finset.range (r' + 3), (m.choose i * a ^ i) ^ l) *
        (∑ i ∈ Finset.range (r' + 2), ((r' + 1).choose i * a ^ i) ^ l)) :
    (a : ℤ) ^ l ∣ ((r' : ℤ) + 2) ^ l - ((r' : ℤ) + 1) ^ l := by
  obtain ⟨A, hA⟩ := row_one a m l (r' + 1)
  obtain ⟨K2, hK2⟩ := row_two a (r' + 2) l (r' + 1)
  obtain ⟨K1, hK1⟩ := row_two a (r' + 1) l r'
  have hN : ∑ i ∈ Finset.range (r' + 3), (m.choose i * a ^ i) ^ l =
      (∑ i ∈ Finset.range (r' + 2), (m.choose i * a ^ i) ^ l) +
        a ^ l * a ^ l * (m.choose (r' + 2) * a ^ r') ^ l := by
    rw [Finset.sum_range_succ]
    congr 1
    rw [pow_succ, pow_succ]
    ring
  rw [hN, hA, hK2, hK1] at htie
  have hz : ((1 + (a : ℤ) ^ l * A) * (1 + (a : ℤ) ^ l * ((r' : ℤ) + 2) ^ l + (a : ℤ) ^ l * (a : ℤ) ^ l * K2) =
      (1 + (a : ℤ) ^ l * A + (a : ℤ) ^ l * (a : ℤ) ^ l * ((m.choose (r' + 2) : ℤ) * (a : ℤ) ^ r') ^ l) *
        (1 + (a : ℤ) ^ l * ((r' : ℤ) + 1) ^ l + (a : ℤ) ^ l * (a : ℤ) ^ l * K1)) := by
    exact_mod_cast htie
  have hapos : (a : ℤ) ^ l ≠ 0 := by positivity
  refine ⟨((m.choose (r' + 2) : ℤ) * (a : ℤ) ^ r') ^ l *
      (1 + (a : ℤ) ^ l * ((r' : ℤ) + 1) ^ l + (a : ℤ) ^ l * (a : ℤ) ^ l * K1) -
      ((K2 : ℤ) - K1) - A * (((r' : ℤ) + 2) ^ l - ((r' : ℤ) + 1) ^ l) -
      (a : ℤ) ^ l * A * ((K2 : ℤ) - K1), ?_⟩
  apply mul_left_cancel₀ hapos
  linear_combination hz

/-- A tie `x (r'+1) = x (r'+2)` forces `a^l ∣ (r'+2)^l - (r'+1)^l`. -/
private theorem tie_x_dvd (a m l r' : ℕ) (ha : 0 < a)
    (h : x m l (a : ℝ) (r' + 1) = x m l (a : ℝ) (r' + 2)) :
    (a : ℤ) ^ l ∣ ((r' : ℤ) + 2) ^ l - ((r' : ℤ) + 1) ^ l := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hD1 : (0 : ℝ) < ∑ i ∈ Finset.range (r' + 1 + 1), (((r' + 1).choose i : ℝ) * (a : ℝ) ^ i) ^ l := by
    apply Finset.sum_pos
    · intro i hi
      have : i ≤ r' + 1 := by
        have := Finset.mem_range.1 hi
        omega
      have hc : (0 : ℝ) < ((r' + 1).choose i : ℝ) := by exact_mod_cast Nat.choose_pos this
      positivity
    · exact Finset.nonempty_range_iff.2 (by omega)
  have hD2 : (0 : ℝ) < ∑ i ∈ Finset.range (r' + 2 + 1), (((r' + 2).choose i : ℝ) * (a : ℝ) ^ i) ^ l := by
    apply Finset.sum_pos
    · intro i hi
      have : i ≤ r' + 2 := by
        have := Finset.mem_range.1 hi
        omega
      have hc : (0 : ℝ) < ((r' + 2).choose i : ℝ) := by exact_mod_cast Nat.choose_pos this
      positivity
    · exact Finset.nonempty_range_iff.2 (by omega)
  unfold x at h
  rw [div_eq_div_iff hD1.ne' hD2.ne'] at h
  have hnat : (∑ i ∈ Finset.range (r' + 2), (m.choose i * a ^ i) ^ l) *
        (∑ i ∈ Finset.range (r' + 3), ((r' + 2).choose i * a ^ i) ^ l) =
      (∑ i ∈ Finset.range (r' + 3), (m.choose i * a ^ i) ^ l) *
        (∑ i ∈ Finset.range (r' + 2), ((r' + 1).choose i * a ^ i) ^ l) := by
    exact_mod_cast h
  exact tie_dvd a m l r' ha hnat

/-- For even `a` there is no tie between consecutive terms `x (r'+1)`, `x (r'+2)`. -/
private theorem no_tie_even (a m l r' : ℕ) (hl : 0 < l) (ha : 0 < a) (hev : Even a) :
    x m l (a : ℝ) (r' + 1) ≠ x m l (a : ℝ) (r' + 2) := by
  intro h
  have hd := tie_x_dvd a m l r' ha h
  have h2 : (2 : ℤ) ∣ (a : ℤ) ^ l := by
    have : (2 : ℤ) ∣ (a : ℤ) := by
      obtain ⟨b, hb⟩ := hev
      exact ⟨b, by rw [hb]; push_cast; ring⟩
    exact dvd_pow this (by omega)
  have h3 : (2 : ℤ) ∣ ((r' : ℤ) + 2) ^ l - ((r' : ℤ) + 1) ^ l := dvd_trans h2 hd
  have hl0 : l ≠ 0 := by omega
  have hev2 : Even (((r' : ℤ) + 2) ^ l - ((r' : ℤ) + 1) ^ l) := even_iff_two_dvd.2 h3
  rw [Int.even_sub, Int.even_pow' hl0, Int.even_pow' hl0] at hev2
  have e : ((r' : ℤ) + 2) = ((r' : ℤ) + 1) + 1 := by ring
  rw [e, Int.even_add_one] at hev2
  by_cases hc : Even ((r' : ℤ) + 1)
  · exact (hev2.2 hc) hc
  · exact hc (hev2.1 hc)


-- Unimodality by Zhihong Li, adapted from its merged Lean port.
set_option maxHeartbeats 20000000 in
private theorem merged_unimodality : OMA.R_arxiv_2604_14639_R1.H1 := by
  /-
  Ported from: Zhihong Li, Unimodality of Generalized Glasby-Paseman Sequences:
  A Lean-Verified Proof of Byun-Poznanovic Conjecture 1.1(a), version 1.0.0 (2026-11-04),
  Zenodo record 24098383, https://doi.org/10.5281/zenodo.24098383
  Author of the Lean source: Zhihong Li (Hainan University).
  The original Lean source is licensed under the Apache License, Version 2.0, and is used
  here under that licence (http://www.apache.org/licenses/LICENSE-2.0).
  Changes: the 20 modules of lean/OpenMath were concatenated in import order, each wrapped in
  its own section; import lines, comments and #print commands were removed; references to
  Finset.antidiagonal and Finset.mem_antidiagonal were renamed to their HasAntidiagonal
  forms and three convert steps were adjusted for the pinned Lean and Mathlib versions;
  the final theorem OMA.solution below restates byun_poznanovic_conjecture_a for the step H1.
  -/



  let term (m l : ℕ) (a : ℝ) (i : ℕ) : ℝ :=
    ((m.choose i : ℝ) * a ^ i) ^ l

  let numerator (m l : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
    ∑ i ∈ Finset.range (r + 1), term m l a i

  let denominator (l : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
    numerator r l a r

  let ratio (m l : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
    numerator m l a r / denominator l a r

  let UnimodalThrough (f : ℕ → ℝ) (m : ℕ) : Prop :=
    ∃ j : ℕ, j ≤ m ∧
      (∀ r : ℕ, r < j → f r ≤ f (r + 1)) ∧
      (∀ r : ℕ, j ≤ r → r < m → f (r + 1) ≤ f r)

  let ConjectureA : Prop :=
    ∀ m l : ℕ, 1 ≤ m → 1 ≤ l → ∀ a : ℝ, 0 < a →
      UnimodalThrough (ratio m l a) m

  have term_nonneg (m l : ℕ) (a : ℝ) (ha : 0 ≤ a) (i : ℕ) :
      0 ≤ term m l a i := by
    clear * - m l a ha i term
    unfold term
    positivity

  have term_zero (m l : ℕ) (a : ℝ) : term m l a 0 = 1 := by
    clear * - m l a term
    simp [term]

  have numerator_ge_one (m l : ℕ) (a : ℝ) (ha : 0 ≤ a) (r : ℕ) :
      1 ≤ numerator m l a r := by
    clear * - m l a ha r numerator term_nonneg term_zero
    have h := Finset.single_le_sum (fun i _ => term_nonneg m l a ha i)
      (by simp : 0 ∈ Finset.range (r + 1))
    simpa only [numerator, term_zero] using h

  have denominator_pos (l : ℕ) (a : ℝ) (ha : 0 ≤ a) (r : ℕ) :
      0 < denominator l a r :=
    lt_of_lt_of_le (by norm_num) (numerator_ge_one r l a ha r)






  let turanPoly (l n : ℕ) : ℝ[X] :=
    ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i ((n.choose i : ℝ) ^ l)





  have term_pos_of_le (m l : ℕ) (a : ℝ) (ha : 0 < a) {i : ℕ} (hi : i ≤ m) :
      0 < term m l a i := by
    clear * - m l a ha i hi term
    have hc : 0 < (m.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi
    unfold term
    positivity

  have numerator_succ (m l : ℕ) (a : ℝ) (r : ℕ) :
      numerator m l a (r + 1) = numerator m l a r + term m l a (r + 1) := by
    clear * - m l a r term numerator
    unfold numerator
    exact Finset.sum_range_succ _ _

  have denominator_one (a : ℝ) (r : ℕ) :
      denominator 1 a r = (1 + a) ^ r := by
    clear * - a r term numerator denominator
    simpa [denominator, numerator, term, add_comm, mul_comm] using
      (add_pow a 1 r).symm






  let highPairA (r i j : ℕ) : ℝ :=
    ((r + 1).choose i : ℝ) * (r - 1).choose j

  let highPairB (r i j : ℕ) : ℝ :=
    (r.choose i : ℝ) * r.choose j

  let highPairC (r i j : ℕ) : ℝ :=
    (r.choose i : ℝ) * (r - 1).choose j

  let binomialConvolutionAt (u v k i : ℕ) : ℝ :=
    if i ≤ k then (u.choose i : ℝ) * v.choose (k - i) else 0

  let highA (r k i : ℕ) : ℝ := binomialConvolutionAt (r + 1) (r - 1) k i
  let highB (r k i : ℕ) : ℝ := binomialConvolutionAt r r k i
  have highPairA_nonneg (r i j : ℕ) : 0 ≤ highPairA r i j := by
    clear * - r i j highPairA
    unfold highPairA
    positivity

  have highPairB_nonneg (r i j : ℕ) : 0 ≤ highPairB r i j := by
    clear * - r i j highPairB
    unfold highPairB
    positivity

  have highPairC_nonneg (r i j : ℕ) : 0 ≤ highPairC r i j := by
    clear * - r i j highPairC
    unfold highPairC
    positivity

  have binomialConvolutionAt_nonneg (u v k i : ℕ) :
      0 ≤ binomialConvolutionAt u v k i := by
    clear * - u v k i binomialConvolutionAt
    unfold binomialConvolutionAt
    split_ifs <;> positivity

  have high_choose_down (r j : ℕ) (hr : 1 ≤ r) :
      (r : ℝ) * ((r - 1).choose j : ℝ) =
        ((r : ℝ) - j) * (r.choose j : ℝ) := by
    clear * - r j hr
    by_cases hj : j ≤ r
    · have hnat : (r - 1).choose j * r = r.choose j * (r - j) := by
        simpa only [Nat.sub_add_cancel hr] using Nat.choose_mul_succ_eq (r - 1) j
      have hreal : ((r - 1).choose j : ℝ) * (r : ℝ) =
          (r.choose j : ℝ) * ((r : ℝ) - j) := by exact_mod_cast hnat
      nlinarith only [hreal]
    · have hjr : r < j := Nat.lt_of_not_ge hj
      have hprev : r - 1 < j := (Nat.sub_le r 1).trans_lt hjr
      simp [Nat.choose_eq_zero_of_lt hjr, Nat.choose_eq_zero_of_lt hprev]

  have highPairC_reflected_difference (r i j : ℕ) (hr : 1 ≤ r) :
      (r : ℝ) * (highPairC r i j - highPairC r j i) =
        ((i : ℝ) - j) * highPairB r i j := by
    clear * - r i j hr highPairB highPairC high_choose_down
    unfold highPairC highPairB
    calc
      _ = (r.choose i : ℝ) * ((r : ℝ) * ((r - 1).choose j : ℝ)) -
          (r.choose j : ℝ) * ((r : ℝ) * ((r - 1).choose i : ℝ)) := by ring
      _ = _ := by rw [high_choose_down r j hr, high_choose_down r i hr]; ring

  have highPairC_reflected_order (r i j : ℕ) (hr : 1 ≤ r) (hij : i ≤ j) :
      highPairC r i j ≤ highPairC r j i := by
    clear * - r i j hr hij highPairC highPairB_nonneg highPairC_reflected_difference
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    have hd := highPairC_reflected_difference r i j hr
    have hnonpos := mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hij') (highPairB_nonneg r i j)
    apply (mul_le_mul_iff_right₀ hr0).mp
    nlinarith only [hd, hnonpos]

  have highPairC_reflected_power_nonneg (r i j p : ℕ) (hr : 1 ≤ r) :
      0 ≤ ((i : ℝ) - j) * (highPairC r i j ^ p - highPairC r j i ^ p) := by
    clear * - r i j p hr highPairC highPairC_nonneg highPairC_reflected_order
    by_cases hij : i ≤ j
    · have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
      have hp := pow_le_pow_left₀ (highPairC_nonneg r i j)
        (highPairC_reflected_order r i j hr hij) p
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hij') (sub_nonpos.mpr hp)
    · have hji : j ≤ i := (Nat.lt_of_not_ge hij).le
      have hji' : (j : ℝ) ≤ i := by exact_mod_cast hji
      have hp := pow_le_pow_left₀ (highPairC_nonneg r j i)
        (highPairC_reflected_order r j i hr hji) p
      exact mul_nonneg (sub_nonneg.mpr hji') (sub_nonneg.mpr hp)

  have highPairC_weighted_mean (r k p : ℕ) (hr : 1 ≤ r) :
      (k : ℝ) / 2 * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2 ^ p) ≤
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, (q.1 : ℝ) * highPairC r q.1 q.2 ^ p := by
    clear * - r k p hr highPairC highPairC_reflected_power_nonneg
    have hswap :
        (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
          ((q.1 : ℝ) - q.2) * highPairC r q.2 q.1 ^ p) =
        -(∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
          ((q.1 : ℝ) - q.2) * highPairC r q.1 q.2 ^ p) := by
      calc
        _ = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
            ((q.2 : ℝ) - q.1) * highPairC r q.1 q.2 ^ p := by
          simpa only [Prod.fst_swap, Prod.snd_swap] using
            (Finset.Nat.sum_antidiagonal_swap (n := k)
              (f := fun q => ((q.2 : ℝ) - q.1) * highPairC r q.1 q.2 ^ p))
        _ = _ := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro q hq
          ring
    have hnonneg : 0 ≤ ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
        ((q.1 : ℝ) - q.2) * (highPairC r q.1 q.2 ^ p - highPairC r q.2 q.1 ^ p) := by
      exact Finset.sum_nonneg (fun q _ => highPairC_reflected_power_nonneg r q.1 q.2 p hr)
    simp_rw [mul_sub] at hnonneg
    rw [Finset.sum_sub_distrib, hswap] at hnonneg
    have hcenter : 0 ≤ ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
        ((q.1 : ℝ) - q.2) * highPairC r q.1 q.2 ^ p := by linarith
    have htotal : (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
        ((q.1 : ℝ) - q.2) * highPairC r q.1 q.2 ^ p) =
        2 * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, (q.1 : ℝ) * highPairC r q.1 q.2 ^ p) -
          (k : ℝ) * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2 ^ p) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro q hq
      have hq' : (q.1 : ℝ) + q.2 = k := by exact_mod_cast Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      rw [← hq']
      ring
    rw [htotal] at hcenter
    linarith

  have high_sum_range_eq_of_support (f : ℕ → ℝ) (n m : ℕ)
      (hn : ∀ i : ℕ, n ≤ i → f i = 0) (hm : ∀ i : ℕ, m ≤ i → f i = 0) :
      (∑ i ∈ Finset.range n, f i) = ∑ i ∈ Finset.range m, f i := by
    clear * - f n m hn hm
    rcases le_total n m with hnm | hmn
    · apply Finset.sum_subset (Finset.range_mono hnm)
      intro i hi hin
      exact hn i (Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hin))
    · symm
      apply Finset.sum_subset (Finset.range_mono hmn)
      intro i hi hin
      exact hm i (Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hin))

  have binomialConvolution_power_sum (u v k p : ℕ) (hp : 1 ≤ p) :
      (∑ i ∈ Finset.range (u + 1), binomialConvolutionAt u v k i ^ p) =
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, ((u.choose q.1 : ℝ) * v.choose q.2) ^ p := by
    clear * - u v k p hp binomialConvolutionAt high_sum_range_eq_of_support
    have hp0 : p ≠ 0 := by omega
    have hcut : (∑ i ∈ Finset.range (u + 1), binomialConvolutionAt u v k i ^ p) =
        ∑ i ∈ Finset.range (k + 1), binomialConvolutionAt u v k i ^ p := by
      apply high_sum_range_eq_of_support
      · intro i hi
        unfold binomialConvolutionAt
        split_ifs
        · simp [Nat.choose_eq_zero_of_lt (by omega : u < i), hp0]
        · simp [hp0]
      · intro i hi
        simp [binomialConvolutionAt, show ¬i ≤ k by omega, hp0]
    rw [hcut, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_congr rfl
    intro i hi
    simp [binomialConvolutionAt, show i ≤ k from Nat.le_of_lt_succ (Finset.mem_range.mp hi)]

  have highA_power_sum (r k p : ℕ) (hp : 1 ≤ p) :
      (∑ i ∈ Finset.range (r + 2), highA r k i ^ p) =
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.1 q.2 ^ p := by
    clear * - r k p hp highPairA highA binomialConvolution_power_sum
    simpa only [highA, highPairA, Nat.add_assoc] using
      binomialConvolution_power_sum (r + 1) (r - 1) k p hp

  have highB_power_sum (r k p : ℕ) (hp : 1 ≤ p) :
      (∑ i ∈ Finset.range (r + 1), highB r k i ^ p) =
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairB r q.1 q.2 ^ p :=
    binomialConvolution_power_sum r r k p hp







  let strongIncrementP (r l : ℕ) (a : ℝ) : ℝ :=
    ((r : ℝ) + 1) ^ l * (denominator l a (r + 1) - denominator l a r) *
        denominator l a (r - 1) -
      (r : ℝ) ^ l * (denominator l a r - denominator l a (r - 1)) * denominator l a r








  have actual_turanPoly_coeff (l n k : ℕ) (hl : 1 ≤ l) :
      (turanPoly l n).coeff k = (n.choose k : ℝ)^l := by
    clear * - l n k hl turanPoly
    classical
    by_cases hk : k < n+1
    · simp [turanPoly, Polynomial.coeff_monomial, hk]
    · have hnk : n < k := by omega
      simp [turanPoly, Polynomial.coeff_monomial, hk, Nat.choose_eq_zero_of_lt hnk,
        zero_pow (show l ≠ 0 by omega)]

  have actual_turanPoly_degree (l n : ℕ) (hl : 1 ≤ l) :
      (turanPoly l n).natDegree ≤ n := by
    clear * - l n hl turanPoly actual_turanPoly_coeff
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [actual_turanPoly_coeff l n k hl, Nat.choose_eq_zero_of_lt hk]
    simp [zero_pow (show l ≠ 0 by omega)]

  have actual_turanPoly_eval (l n : ℕ) (a : ℝ) :
      (turanPoly l n).eval (a^l) = denominator l a n := by
    clear * - l n a term numerator denominator turanPoly
    simp only [turanPoly, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
      denominator, numerator, term, mul_pow]
    apply Finset.sum_congr rfl
    intro i _
    rw [← pow_mul, ← pow_mul, Nat.mul_comm l i]

  let strongIncrementPolynomial (r l : ℕ) : ℝ[X] :=
    Polynomial.C (((r:ℝ)+1)^l) * (turanPoly l (r+1) * turanPoly l (r-1)) -
      Polynomial.C ((r:ℝ)^l) * (turanPoly l r * turanPoly l r) -
      Polynomial.C (((r:ℝ)+1)^l-(r:ℝ)^l) * (turanPoly l r * turanPoly l (r-1))

  have strongIncrementPolynomial_coeff (r l k : ℕ) (hl : 1 ≤ l) :
      (strongIncrementPolynomial r l).coeff k =
        ((r:ℝ)+1)^l * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.1 q.2 ^ l) -
        (r:ℝ)^l * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairB r q.1 q.2 ^ l) -
        (((r:ℝ)+1)^l-(r:ℝ)^l) * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2 ^ l) := by
    clear * - r l k hl highPairA highPairB highPairC actual_turanPoly_coeff strongIncrementPolynomial
    simp only [strongIncrementPolynomial, Polynomial.coeff_sub]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    simp only [Polynomial.coeff_mul, actual_turanPoly_coeff _ _ _ hl,
      highPairA, highPairB, highPairC, mul_pow]

  have strongIncrementPolynomial_degree (r l : ℕ) (hr : 1 ≤ r) (hl : 1 ≤ l) :
      (strongIncrementPolynomial r l).natDegree ≤ 2*r := by
    clear * - r l hr hl actual_turanPoly_degree strongIncrementPolynomial
    have h1 := actual_turanPoly_degree l (r+1) hl
    have h2 := actual_turanPoly_degree l (r-1) hl
    have h3 := actual_turanPoly_degree l r hl
    apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le
    · apply (Polynomial.natDegree_sub_le _ _).trans
      apply max_le
      · apply (Polynomial.natDegree_C_mul_le _ _).trans
        apply Polynomial.natDegree_mul_le.trans
        omega
      · apply (Polynomial.natDegree_C_mul_le _ _).trans
        apply Polynomial.natDegree_mul_le.trans
        omega
    · apply (Polynomial.natDegree_C_mul_le _ _).trans
      apply Polynomial.natDegree_mul_le.trans
      omega

  have strongIncrementPolynomial_eval (r l : ℕ) (a : ℝ) :
      (strongIncrementPolynomial r l).eval (a^l) = strongIncrementP r l a := by
    clear * - r l a strongIncrementP actual_turanPoly_eval strongIncrementPolynomial
    simp only [strongIncrementPolynomial, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, actual_turanPoly_eval, strongIncrementP]
    ring

  have strongIncrementP_one_nonneg (r : ℕ) (hr : 1 ≤ r) (a : ℝ) (ha : 0 ≤ a) :
      0 ≤ strongIncrementP r 1 a := by
    clear * - r hr a ha denominator denominator_pos denominator_one strongIncrementP
    have hprev : denominator 1 a r = (1+a) * denominator 1 a (r-1) := by
      simp only [denominator_one]
      rw [← pow_succ', Nat.sub_add_cancel hr]
    have hnext : denominator 1 a (r+1) = (1+a) * denominator 1 a r := by
      simp only [denominator_one, pow_succ']
    have hid : strongIncrementP r 1 a = a * denominator 1 a r * denominator 1 a (r-1) := by
      unfold strongIncrementP
      simp only [pow_one]
      rw [hnext, hprev]
      ring
    rw [hid]
    exact mul_nonneg (mul_nonneg ha (denominator_pos 1 a ha r).le)
      (denominator_pos 1 a ha (r-1)).le






  have young_one_core (k : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      0 ≤ x ^ (k + 1) + (k : ℝ) * y ^ (k + 1) -
        ((k : ℝ) + 1) * x * y ^ k := by
    clear * - k x y hx hy
    induction k with
    | zero => simp
    | succ k ih =>
      have h : 0 ≤ x * (x ^ (k + 1) + (k : ℝ) * y ^ (k + 1) -
          ((k : ℝ) + 1) * x * y ^ k) +
          ((k : ℝ) + 1) * (x - y) ^ 2 * y ^ k := by positivity
      convert h using 1
      simp only [Nat.cast_add, Nat.cast_one, pow_succ]
      ring

  have pow_tangent_one (p : ℕ) (hp : 1 ≤ p) (x y : ℝ)
      (hx : 0 ≤ x) (hy : 0 ≤ y) :
      (p : ℝ) * y ^ (p - 1) * (x - y) ≤ x ^ p - y ^ p := by
    clear * - p hp x y hx hy young_one_core
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = k + 1 := ⟨p - 1, by omega⟩
    have h := young_one_core k x y hx hy
    simp only [Nat.add_sub_cancel_right, Nat.cast_add, Nat.cast_one, pow_add] at h ⊢
    nlinarith only [h]

  have young_square_core (k : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      0 ≤ 2 * x ^ (k + 2) + (k : ℝ) * y ^ (k + 2) -
        ((k : ℝ) + 2) * x ^ 2 * y ^ k := by
    clear * - k x y hx hy
    induction k with
    | zero => simp
    | succ k ih =>
      have h : 0 ≤ x * (2 * x ^ (k + 2) + (k : ℝ) * y ^ (k + 2) -
          ((k : ℝ) + 2) * x ^ 2 * y ^ k) +
          (x - y) ^ 2 * y ^ k * (((k : ℝ) + 2) * x + ((k : ℝ) + 1) * y) := by positivity
      convert h using 1
      simp only [Nat.cast_add, Nat.cast_one, pow_succ]
      ring

  have pow_tangent_square (p : ℕ) (hp : 2 ≤ p) (x y : ℝ)
      (hx : 0 ≤ x) (hy : 0 ≤ y) :
      (p : ℝ) * y ^ (p - 2) * (x ^ 2 - y ^ 2) ≤ 2 * (x ^ p - y ^ p) := by
    clear * - p hp x y hx hy young_square_core
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = k + 2 := ⟨p - 2, by omega⟩
    have h := young_square_core k x y hx hy
    simp only [Nat.add_sub_cancel_right, Nat.cast_add, Nat.cast_ofNat, pow_add] at h ⊢
    nlinarith only [h]

  have young_fourth_core (k : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      0 ≤ 4 * x ^ (k + 4) + (k : ℝ) * y ^ (k + 4) -
        ((k : ℝ) + 4) * x ^ 4 * y ^ k := by
    clear * - k x y hx hy
    induction k with
    | zero => simp
    | succ k ih =>
      have h : 0 ≤ x * (4 * x ^ (k + 4) + (k : ℝ) * y ^ (k + 4) -
          ((k : ℝ) + 4) * x ^ 4 * y ^ k) +
          (x - y) ^ 2 * y ^ k *
            (((k : ℝ) + 4) * x ^ 3 + ((k : ℝ) + 3) * x ^ 2 * y +
              ((k : ℝ) + 2) * x * y ^ 2 + ((k : ℝ) + 1) * y ^ 3) := by positivity
      convert h using 1
      simp only [Nat.cast_add, Nat.cast_one, pow_succ]
      ring

  have pow_tangent_fourth (p : ℕ) (hp : 4 ≤ p) (x y : ℝ)
      (hx : 0 ≤ x) (hy : 0 ≤ y) :
      (p : ℝ) * y ^ (p - 4) * (x ^ 4 - y ^ 4) ≤ 4 * (x ^ p - y ^ p) := by
    clear * - p hp x y hx hy young_fourth_core
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = k + 4 := ⟨p - 4, by omega⟩
    have h := young_fourth_core k x y hx hy
    simp only [Nat.add_sub_cancel_right, Nat.cast_add, Nat.cast_ofNat, pow_add] at h ⊢
    nlinarith only [h]

  have four_power_sum_le_of_sq_prefix (p : ℕ) (hp : 2 ≤ p)
      (x1 x2 x3 x4 y1 y2 y3 y4 : ℝ)
      (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) (hx4 : 0 ≤ x4)
      (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) (hy3 : 0 ≤ y3) (hy4 : 0 ≤ y4)
      (hy12 : y2 ≤ y1) (hy23 : y3 ≤ y2) (hy34 : y4 ≤ y3)
      (h1 : y1 ^ 2 ≤ x1 ^ 2)
      (h2 : y1 ^ 2 + y2 ^ 2 ≤ x1 ^ 2 + x2 ^ 2)
      (h3 : y1 ^ 2 + y2 ^ 2 + y3 ^ 2 ≤ x1 ^ 2 + x2 ^ 2 + x3 ^ 2)
      (h4 : y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2 ≤
        x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) :
      y1 ^ p + y2 ^ p + y3 ^ p + y4 ^ p ≤ x1 ^ p + x2 ^ p + x3 ^ p + x4 ^ p := by
    clear * - p hp x1 x2 x3 x4 y1 y2 y3 y4 hx1 hx2 hx3 hx4 hy1 hy2 hy3 hy4 hy12 hy23 hy34 h1 h2 h3 h4 pow_tangent_square
    let w1 := (p : ℝ) * y1 ^ (p - 2)
    let w2 := (p : ℝ) * y2 ^ (p - 2)
    let w3 := (p : ℝ) * y3 ^ (p - 2)
    let w4 := (p : ℝ) * y4 ^ (p - 2)
    have hw12 : 0 ≤ w1 - w2 := sub_nonneg.mpr
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy2 hy12 _) (Nat.cast_nonneg p))
    have hw23 : 0 ≤ w2 - w3 := sub_nonneg.mpr
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy3 hy23 _) (Nat.cast_nonneg p))
    have hw34 : 0 ≤ w3 - w4 := sub_nonneg.mpr
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy4 hy34 _) (Nat.cast_nonneg p))
    have hw4 : 0 ≤ w4 := by dsimp [w4]; positivity
    have hs : 0 ≤ w1 * (x1 ^ 2 - y1 ^ 2) + w2 * (x2 ^ 2 - y2 ^ 2) +
        w3 * (x3 ^ 2 - y3 ^ 2) + w4 * (x4 ^ 2 - y4 ^ 2) := by
      have hpos := add_nonneg
        (add_nonneg
          (add_nonneg (mul_nonneg hw12 (sub_nonneg.mpr h1))
            (mul_nonneg hw23 (sub_nonneg.mpr h2)))
          (mul_nonneg hw34 (sub_nonneg.mpr h3)))
        (mul_nonneg hw4 (sub_nonneg.mpr h4))
      convert hpos using 1 <;> first | ring | rfl
      skip
    dsimp [w1, w2, w3, w4] at hs
    have ht1 := pow_tangent_square p hp x1 y1 hx1 hy1
    have ht2 := pow_tangent_square p hp x2 y2 hx2 hy2
    have ht3 := pow_tangent_square p hp x3 y3 hx3 hy3
    have ht4 := pow_tangent_square p hp x4 y4 hx4 hy4
    linarith

  have three_weighted_power_le_of_fourth_prefix (p : ℕ) (hp : 4 ≤ p)
      (a b c x1 x2 x3 y1 y2 y3 : ℝ)
      (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
      (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3)
      (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) (hy3 : 0 ≤ y3)
      (hy12 : y2 ≤ y1) (hy23 : y3 ≤ y2)
      (h1 : 0 ≤ a * (x1 ^ 4 - y1 ^ 4))
      (h2 : 0 ≤ a * (x1 ^ 4 - y1 ^ 4) + b * (x2 ^ 4 - y2 ^ 4))
      (h3 : 0 ≤ a * (x1 ^ 4 - y1 ^ 4) + b * (x2 ^ 4 - y2 ^ 4) + c * (x3 ^ 4 - y3 ^ 4)) :
      a * y1 ^ p + b * y2 ^ p + c * y3 ^ p ≤
        a * x1 ^ p + b * x2 ^ p + c * x3 ^ p := by
    clear * - p hp a b c x1 x2 x3 y1 y2 y3 ha hb hc hx1 hx2 hx3 hy1 hy2 hy3 hy12 hy23 h1 h2 h3 pow_tangent_fourth
    let w1 := (p : ℝ) * y1 ^ (p - 4)
    let w2 := (p : ℝ) * y2 ^ (p - 4)
    let w3 := (p : ℝ) * y3 ^ (p - 4)
    have hw12 : 0 ≤ w1 - w2 := sub_nonneg.mpr
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy2 hy12 _) (Nat.cast_nonneg p))
    have hw23 : 0 ≤ w2 - w3 := sub_nonneg.mpr
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy3 hy23 _) (Nat.cast_nonneg p))
    have hw3 : 0 ≤ w3 := by dsimp [w3]; positivity
    have hs : 0 ≤ w1 * (a * (x1 ^ 4 - y1 ^ 4)) + w2 * (b * (x2 ^ 4 - y2 ^ 4)) +
        w3 * (c * (x3 ^ 4 - y3 ^ 4)) := by
      have hpos := add_nonneg (add_nonneg (mul_nonneg hw12 h1) (mul_nonneg hw23 h2))
        (mul_nonneg hw3 h3)
      convert hpos using 1 <;> first | ring | rfl
      skip
    dsimp [w1, w2, w3] at hs
    have ht1 := mul_le_mul_of_nonneg_left (pow_tangent_fourth p hp x1 y1 hx1 hy1) ha
    have ht2 := mul_le_mul_of_nonneg_left (pow_tangent_fourth p hp x2 y2 hx2 hy2) hb
    have ht3 := mul_le_mul_of_nonneg_left (pow_tangent_fourth p hp x3 y3 hx3 hy3) hc
    nlinarith only [hs, ht1, ht2, ht3]






  let ringHigh (r u v : ℝ) : ℝ := (r + 1) ^ 2 * u / (r * (v + 1))

  let ringLow (r u v : ℝ) : ℝ := (r + 1) ^ 2 * v / (r * (u + 1))

  let pairRatio (u v : ℝ) : ℝ := u ^ 2 / (v + 1) ^ 2 + v ^ 2 / (u + 1) ^ 2

  have pairRatio_imbalance_lower (r w t : ℝ) (hr : 1 ≤ r)
      (hw : r / 2 ≤ w) (hwr : w ≤ r) (ht : 0 ≤ t) (htr : t ≤ r - w) :
      2 * (2 * r + 1) * t ^ 2 ≤
        (r + 1) ^ 4 * (pairRatio (w + t) (w - t) - 2 * w ^ 2 / (w + 1) ^ 2) := by
    clear * - r w t hr hw hwr ht htr pairRatio
    have hr0 : 0 ≤ r := by linarith
    have hw0 : 0 ≤ w := by linarith
    have htw : t ≤ w := by linarith
    let a : ℝ := w + 1
    let C : ℝ := 2 * w + 1
    let D : ℝ := a ^ 2 * (a ^ 2 - t ^ 2) ^ 2
    let N : ℝ := 2 * C * t ^ 2 * (a ^ 2 * (4 * w + 1) + t ^ 2)
    have ha : 0 < a := by dsimp [a]; linarith
    have hma : 0 < w - t + 1 := by linarith
    have hpa : 0 < w + t + 1 := by linarith
    have hat : 0 < a ^ 2 - t ^ 2 := by dsimp [a]; nlinarith
    have hD : 0 < D := by dsimp [D]; positivity
    have hDfactor : D = (w + 1) ^ 2 * (w - t + 1) ^ 2 * (w + t + 1) ^ 2 := by
      dsimp [D, a]
      ring
    have hid :
        pairRatio (w + t) (w - t) - 2 * w ^ 2 / (w + 1) ^ 2 = N / D := by
      rw [hDfactor]
      dsimp [pairRatio, N, a, C]
      field_simp [ne_of_gt (show 0 < w + 1 by linarith), ne_of_gt hma, ne_of_gt hpa]
      ring
    have hsq : (a ^ 2 - t ^ 2) ^ 2 ≤ a ^ 4 := by
      have h := pow_le_pow_left₀ hat.le
        (show a ^ 2 - t ^ 2 ≤ a ^ 2 by nlinarith [sq_nonneg t]) 2
      nlinarith only [h]
    have haA : a ≤ r + 1 := by dsimp [a]; linarith
    have hp4 : a ^ 4 ≤ (r + 1) ^ 4 := pow_le_pow_left₀ ha.le haA 4
    have hDbound : D ≤ (r + 1) ^ 4 * a ^ 2 := by
      calc
        D ≤ a ^ 2 * a ^ 4 := mul_le_mul_of_nonneg_left hsq (sq_nonneg a)
        _ ≤ a ^ 2 * (r + 1) ^ 4 := mul_le_mul_of_nonneg_left hp4 (sq_nonneg a)
        _ = _ := by ring
    have hcoef : 2 * r + 1 ≤ C * (4 * w + 1) := by
      dsimp [C]
      nlinarith
    have hm : (2 * r + 1) * D ≤
        (C * (4 * w + 1)) * ((r + 1) ^ 4 * a ^ 2) :=
      mul_le_mul hcoef hDbound hD.le (by dsimp [C]; positivity)
    have hND : 2 * (2 * r + 1) * t ^ 2 * D ≤ (r + 1) ^ 4 * N := by
      calc
        _ = (2 * t ^ 2) * ((2 * r + 1) * D) := by ring
        _ ≤ (2 * t ^ 2) *
            ((C * (4 * w + 1)) * ((r + 1) ^ 4 * a ^ 2)) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
        _ = (r + 1) ^ 4 * (2 * C * t ^ 2 * (a ^ 2 * (4 * w + 1))) := by ring
        _ ≤ (r + 1) ^ 4 * N := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (sq_nonneg t)) (by dsimp [C]; positivity)
    rw [hid, ← mul_div_assoc]
    exact (le_div_iff₀ hD).2 hND

  have balanced_low_polynomial_nonneg (r w : ℝ) (hr : 1 ≤ r)
      (hw : 2 * r / 3 ≤ w) (hwr : w ≤ r) :
      0 ≤ (r + 1) ^ 4 * w ^ 2 - r ^ 4 * (w + 1) ^ 2 -
        (2 * r + 1) * w ^ 2 * (w + 1) ^ 2 := by
    clear * - r w hr hw hwr
    let z : ℝ := w - 2 * r / 3
    let G : ℝ := (2 * r + 1) * w ^ 3 + (2 * r ^ 2 + 5 * r + 2) * w ^ 2 -
      (2 * r ^ 3 + r ^ 2) * w - r ^ 3
    have hr0 : 0 ≤ r := by linarith
    have hz : 0 ≤ z := by dsimp [z]; linarith
    have hGid : G =
        (2 * r + 1) * z ^ 3 + (6 * r ^ 2 + 7 * r + 2) * z ^ 2 +
        (10 * r ^ 3 / 3 + 7 * r ^ 2 + 8 * r / 3) * z +
        4 * r ^ 4 / 27 + 23 * r ^ 3 / 27 + 8 * r ^ 2 / 9 := by
      dsimp [G, z]
      ring
    have hG : 0 ≤ G := by rw [hGid]; positivity
    have h := mul_nonneg (sub_nonneg.mpr hwr) hG
    convert h using 1 <;> first | (dsimp only [G]; ring) | ring | rfl
    skip
    skip

  have low_ring_total_sq (r u v : ℝ) (hr : 1 ≤ r)
      (hv : 0 ≤ v) (hvu : v ≤ u) (hur : u ≤ r) (hlo : 4 * r / 3 ≤ u + v) :
      2 * r ^ 2 + ((r + 1) * u / r) ^ 2 + ((r + 1) * v / r) ^ 2 ≤
        ringHigh r u v ^ 2 + ringLow r u v ^ 2 + u ^ 2 + v ^ 2 := by
    clear * - r u v hr hv hvu hur hlo ringHigh ringLow pairRatio pairRatio_imbalance_lower balanced_low_polynomial_nonneg
    have hr0 : 0 < r := by linarith
    have hu0 : 0 ≤ u := le_trans hv hvu
    let w : ℝ := (u + v) / 2
    let t : ℝ := (u - v) / 2
    have hw : 2 * r / 3 ≤ w := by dsimp [w]; linarith
    have hwr : w ≤ r := by dsimp [w]; linarith
    have ht : 0 ≤ t := by dsimp [t]; linarith
    have htr : t ≤ r - w := by dsimp [t, w]; linarith
    have he1 : w + t = u := by dsimp [w, t]; ring
    have he2 : w - t = v := by dsimp [w, t]; ring
    have hw0 : 0 < w + 1 := by linarith
    have hi := pairRatio_imbalance_lower r w t hr (by linarith) hwr ht htr
    rw [he1, he2] at hi
    have hb := balanced_low_polynomial_nonneg r w hr hw hwr
    have hb' : 0 ≤ (r + 1) ^ 4 * (2 * w ^ 2 / (w + 1) ^ 2) -
        2 * r ^ 4 - 2 * (2 * r + 1) * w ^ 2 := by
      have hid :
          (r + 1) ^ 4 * (2 * w ^ 2 / (w + 1) ^ 2) -
              2 * r ^ 4 - 2 * (2 * r + 1) * w ^ 2 =
            2 * ((r + 1) ^ 4 * w ^ 2 - r ^ 4 * (w + 1) ^ 2 -
              (2 * r + 1) * w ^ 2 * (w + 1) ^ 2) / (w + 1) ^ 2 := by
        field_simp [ne_of_gt hw0]
      rw [hid]
      exact div_nonneg (by positivity) (sq_nonneg _)
    have huv : u ^ 2 + v ^ 2 = 2 * w ^ 2 + 2 * t ^ 2 := by
      dsimp [w, t]
      ring
    have hF : 0 ≤ (r + 1) ^ 4 * pairRatio u v - 2 * r ^ 4 -
        (2 * r + 1) * (u ^ 2 + v ^ 2) := by
      rw [huv]
      nlinarith only [hi, hb']
    have hgap :
        (ringHigh r u v ^ 2 + ringLow r u v ^ 2 + u ^ 2 + v ^ 2 -
          (2 * r ^ 2 + ((r + 1) * u / r) ^ 2 + ((r + 1) * v / r) ^ 2)) * r ^ 2 =
        (r + 1) ^ 4 * pairRatio u v - 2 * r ^ 4 -
          (2 * r + 1) * (u ^ 2 + v ^ 2) := by
      dsimp [ringHigh, ringLow, pairRatio]
      field_simp [ne_of_gt hr0, ne_of_gt (show 0 < u + 1 by linarith),
        ne_of_gt (show 0 < v + 1 by linarith)]
      ring
    rw [← hgap] at hF
    have h := (mul_nonneg_iff_of_pos_right (sq_pos_of_pos hr0)).mp hF
    exact sub_nonneg.mp h

  have low_ring_main_sum (r u v : ℝ) (hr : 1 ≤ r)
      (hv : 0 ≤ v) (hvu : v ≤ u) (_hur : u ≤ r) (hlo : r ≤ u + v) :
      2 * r ≤ ringHigh r u v + ringLow r u v := by
    clear * - r u v hr hv hvu _hur hlo ringHigh ringLow
    have hr0 : 0 < r := by linarith
    have hu0 : 0 ≤ u := le_trans hv hvu
    have hu1 : 0 < u + 1 := by linarith
    have hv1 : 0 < v + 1 := by linarith
    have huv1 : 0 < u + v + 2 := by linarith
    have hrat : 2 * (u + v) / (u + v + 2) ≤ u / (v + 1) + v / (u + 1) := by
      apply (div_le_iff₀ huv1).2
      have hid : (u / (v + 1) + v / (u + 1)) * (u + v + 2) - 2 * (u + v) =
          (u - v) ^ 2 * (u + v + 1) / ((u + 1) * (v + 1)) := by
        field_simp [ne_of_gt hu1, ne_of_gt hv1]
        ring
      have hn : 0 ≤ (u - v) ^ 2 * (u + v + 1) / ((u + 1) * (v + 1)) := by positivity
      rw [← hid] at hn
      linarith
    have hscale : 2 * r ≤ ((r + 1) ^ 2 / r) * (2 * (u + v) / (u + v + 2)) := by
      rw [div_mul_div_comm]
      apply (le_div_iff₀ (mul_pos hr0 huv1)).2
      nlinarith [mul_nonneg (show 0 ≤ 2 * r + 1 by linarith) (sub_nonneg.mpr hlo)]
    calc
      2 * r ≤ ((r + 1) ^ 2 / r) * (2 * (u + v) / (u + v + 2)) := hscale
      _ ≤ ((r + 1) ^ 2 / r) * (u / (v + 1) + v / (u + 1)) :=
        mul_le_mul_of_nonneg_left hrat (by positivity)
      _ = ringHigh r u v + ringLow r u v := by
        dsimp [ringHigh, ringLow]
        field_simp [ne_of_gt hr0, ne_of_gt hu1, ne_of_gt hv1]

  have low_ring_square_prefixes (r u v : ℝ) (hr : 1 ≤ r)
      (hv : 0 ≤ v) (hvu : v ≤ u) (hur : u ≤ r - 1) (hlo : 4 * r / 3 ≤ u + v) :
      r ^ 2 ≤ ringHigh r u v ^ 2 ∧
      r ^ 2 + r ^ 2 ≤ ringHigh r u v ^ 2 + ringLow r u v ^ 2 ∧
      r ^ 2 + r ^ 2 + ((r + 1) * u / r) ^ 2 ≤
        ringHigh r u v ^ 2 + ringLow r u v ^ 2 + u ^ 2 ∧
      r ^ 2 + r ^ 2 + ((r + 1) * u / r) ^ 2 + ((r + 1) * v / r) ^ 2 ≤
        ringHigh r u v ^ 2 + ringLow r u v ^ 2 + u ^ 2 + v ^ 2 := by
    clear * - r u v hr hv hvu hur hlo ringHigh ringLow low_ring_total_sq low_ring_main_sum
    have hr0 : 0 < r := by linarith
    have hu0 : 0 ≤ u := le_trans hv hvu
    have hsum := low_ring_main_sum r u v hr hv hvu (by linarith) (by linarith)
    have hXY : ringLow r u v ≤ ringHigh r u v := by
      dsimp [ringLow, ringHigh]
      apply (div_le_div_iff₀ (mul_pos hr0 (by linarith))
        (mul_pos hr0 (by linarith))).2
      have hbase : v * (v + 1) ≤ u * (u + 1) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hvu) (show 0 ≤ u + v + 1 by linarith)]
      have hm := mul_le_mul_of_nonneg_left hbase
        (show 0 ≤ (r + 1) ^ 2 * r by positivity)
      convert hm using 1 <;> ring
    have hX : r ≤ ringHigh r u v := by linarith
    have h1 : r ^ 2 ≤ ringHigh r u v ^ 2 :=
      pow_le_pow_left₀ hr0.le hX 2
    have h2 : r ^ 2 + r ^ 2 ≤ ringHigh r u v ^ 2 + ringLow r u v ^ 2 := by
      have hsq := pow_le_pow_left₀ (show 0 ≤ 2 * r by linarith) hsum 2
      nlinarith [sq_nonneg (ringHigh r u v - ringLow r u v)]
    have htotal := low_ring_total_sq r u v hr hv hvu (by linarith) hlo
    have hsmall : v ^ 2 ≤ ((r + 1) * v / r) ^ 2 := by
      apply pow_le_pow_left₀ hv _ 2
      apply (le_div_iff₀ hr0).2
      nlinarith
    refine ⟨h1, h2, ?_, ?_⟩
    · nlinarith only [htotal, hsmall]
    · nlinarith only [htotal]

  have low_ring_power_sum (p : ℕ) (hp : 2 ≤ p) (r u v : ℝ) (hr : 1 ≤ r)
      (hv : 0 ≤ v) (hvu : v ≤ u) (hur : u ≤ r - 1) (hlo : 4 * r / 3 ≤ u + v) :
      r ^ p + r ^ p + ((r + 1) * u / r) ^ p + ((r + 1) * v / r) ^ p ≤
        ringHigh r u v ^ p + ringLow r u v ^ p + u ^ p + v ^ p := by
    clear * - p hp r u v hr hv hvu hur hlo four_power_sum_le_of_sq_prefix ringHigh ringLow low_ring_square_prefixes
    have hr0 : 0 < r := by linarith
    have hu0 : 0 ≤ u := le_trans hv hvu
    obtain ⟨h1, h2, h3, h4⟩ := low_ring_square_prefixes r u v hr hv hvu hur hlo
    apply four_power_sum_le_of_sq_prefix p hp
      (ringHigh r u v) (ringLow r u v) u v
      r r ((r + 1) * u / r) ((r + 1) * v / r)
      (by dsimp [ringHigh]; positivity) (by dsimp [ringLow]; positivity) hu0 hv
      hr0.le hr0.le (by positivity) (by positivity) le_rfl ?_ ?_ h1 h2 h3 h4
    · apply (div_le_iff₀ hr0).2
      nlinarith [mul_nonneg (show 0 ≤ r + 1 by linarith)
        (show 0 ≤ r - 1 - u by linarith)]
    · exact (div_le_div_iff_of_pos_right hr0).2
        (mul_le_mul_of_nonneg_left hvu (by linarith))

  let boundaryRingHigh (r v : ℝ) : ℝ := (r + 1) ^ 2 / (v + 1)

  let boundaryRingMid (r v : ℝ) : ℝ := (r + 1) * v / r

  have boundary_ring_square_prefixes (r v : ℝ) (hr : 1 ≤ r)
      (hv : 0 ≤ v) (hvr : v ≤ r - 1) :
      (r + 1) ^ 2 ≤ boundaryRingHigh r v ^ 2 ∧
      (r + 1) ^ 2 + r ^ 2 ≤ boundaryRingHigh r v ^ 2 + r ^ 2 ∧
      (r + 1) ^ 2 + r ^ 2 + r ^ 2 ≤
        boundaryRingHigh r v ^ 2 + r ^ 2 + boundaryRingMid r v ^ 2 ∧
      (r + 1) ^ 2 + r ^ 2 + r ^ 2 + boundaryRingMid r v ^ 2 ≤
        boundaryRingHigh r v ^ 2 + r ^ 2 + boundaryRingMid r v ^ 2 + v ^ 2 := by
    clear * - r v hr hv hvr boundaryRingHigh boundaryRingMid
    have hr0 : 0 < r := by linarith
    have hv1 : 0 < v + 1 := by linarith
    have hX : r + 1 ≤ boundaryRingHigh r v := by
      dsimp [boundaryRingHigh]
      apply (le_div_iff₀ hv1).2
      nlinarith [mul_nonneg (show 0 ≤ r + 1 by linarith) (show 0 ≤ r - v by linarith)]
    have hY : v ≤ boundaryRingMid r v := by
      dsimp [boundaryRingMid]
      apply (le_div_iff₀ hr0).2
      nlinarith
    have hYsq : v ^ 2 ≤ boundaryRingMid r v ^ 2 := pow_le_pow_left₀ hv hY 2
    have hpow : (v + 1) ^ 2 ≤ (r + 1) ^ 2 :=
      pow_le_pow_left₀ hv1.le (by linarith) 2
    have hratio : 1 ≤ (r + 1) ^ 2 / (v + 1) ^ 2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hv1)).2
      simpa only [one_mul] using hpow
    have hbracket : 0 ≤ (r + 1) ^ 2 * (r + v + 2) / (v + 1) ^ 2 - (r + v) := by
      have h := mul_le_mul_of_nonneg_right hratio
        (show 0 ≤ r + v + 2 by linarith)
      rw [show (r + 1) ^ 2 * (r + v + 2) / (v + 1) ^ 2 =
        ((r + 1) ^ 2 / (v + 1) ^ 2) * (r + v + 2) by ring]
      nlinarith only [h]
    have htotal : (r + 1) ^ 2 + r ^ 2 ≤ boundaryRingHigh r v ^ 2 + v ^ 2 := by
      have h := mul_nonneg (show 0 ≤ r - v by linarith) hbracket
      have hid : boundaryRingHigh r v ^ 2 + v ^ 2 - (r + 1) ^ 2 - r ^ 2 =
          (r - v) * ((r + 1) ^ 2 * (r + v + 2) / (v + 1) ^ 2 - (r + v)) := by
        dsimp [boundaryRingHigh]
        field_simp [ne_of_gt hv1]
        ring
      rw [← hid] at h
      linarith only [h]
    have h1 : (r + 1) ^ 2 ≤ boundaryRingHigh r v ^ 2 :=
      pow_le_pow_left₀ (by linarith) hX 2
    refine ⟨h1, add_le_add h1 le_rfl, ?_, ?_⟩
    · nlinarith only [htotal, hYsq]
    · nlinarith only [htotal]

  have boundary_ring_power_sum (p : ℕ) (hp : 2 ≤ p) (r v : ℝ) (hr : 1 ≤ r)
      (hv : 0 ≤ v) (hvr : v ≤ r - 1) :
      (r + 1) ^ p + r ^ p + r ^ p + boundaryRingMid r v ^ p ≤
        boundaryRingHigh r v ^ p + r ^ p + boundaryRingMid r v ^ p + v ^ p := by
    clear * - p hp r v hr hv hvr four_power_sum_le_of_sq_prefix boundaryRingHigh boundaryRingMid boundary_ring_square_prefixes
    have hr0 : 0 < r := by linarith
    obtain ⟨h1, h2, h3, h4⟩ := boundary_ring_square_prefixes r v hr hv hvr
    apply four_power_sum_le_of_sq_prefix p hp
      (boundaryRingHigh r v) r (boundaryRingMid r v) v
      (r + 1) r r (boundaryRingMid r v)
      (by dsimp [boundaryRingHigh]; positivity) hr0.le
      (by dsimp [boundaryRingMid]; positivity) hv
      (by linarith) hr0.le hr0.le (by dsimp [boundaryRingMid]; positivity)
      (by linarith) le_rfl ?_ h1 h2 h3 h4
    dsimp [boundaryRingMid]
    apply (div_le_iff₀ hr0).2
    nlinarith [mul_nonneg (show 0 ≤ r + 1 by linarith) (show 0 ≤ r - 1 - v by linarith)]

  have ringHigh_boundary (r v : ℝ) (hr : 1 ≤ r) (hv : 0 ≤ v) :
      ringHigh r r v = boundaryRingHigh r v := by
    clear * - r v hr hv ringHigh boundaryRingHigh
    dsimp [ringHigh, boundaryRingHigh]
    field_simp [ne_of_gt (show 0 < r by linarith), ne_of_gt (show 0 < v + 1 by linarith)]

  have ringLow_boundary (r v : ℝ) (hr : 1 ≤ r) (_hv : 0 ≤ v) :
      ringLow r r v = boundaryRingMid r v := by
    clear * - r v hr _hv ringLow boundaryRingMid
    dsimp [ringLow, boundaryRingMid]
    field_simp [ne_of_gt (show 0 < r by linarith), ne_of_gt (show 0 < r + 1 by linarith)]







  have low_choose_up (r i : ℕ) :
      ((r : ℝ) + 1 - i) * ((r + 1).choose i : ℝ) =
        ((r : ℝ) + 1) * (r.choose i : ℝ) := by
    clear * - r i high_choose_down
    have h := high_choose_down (r + 1) i (by omega)
    simpa using h.symm

  have low_pairC_mul (r i j : ℕ) (hr : 1 ≤ r) :
      (r : ℝ) * highPairC r i j = ((r : ℝ) - j) * highPairB r i j := by
    clear * - r i j hr highPairB highPairC high_choose_down
    unfold highPairC highPairB
    calc
      _ = (r.choose i : ℝ) * ((r : ℝ) * ((r - 1).choose j : ℝ)) := by ring
      _ = _ := by rw [high_choose_down r j hr]; ring

  have low_pairA_mul (r i j : ℕ) :
      ((r : ℝ) + 1 - i) * highPairA r i j = ((r : ℝ) + 1) * highPairC r i j := by
    clear * - r i j highPairA highPairC low_choose_up
    unfold highPairA highPairC
    calc
      _ = (((r : ℝ) + 1 - i) * ((r + 1).choose i : ℝ)) *
          ((r - 1).choose j : ℝ) := by ring
      _ = _ := by rw [low_choose_up]; ring

  have low_pairC_eq (r i j : ℕ) (hr : 1 ≤ r) :
      highPairC r i j = ((r : ℝ) - j) * highPairB r i j / r := by
    clear * - r i j hr highPairB highPairC low_pairC_mul
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    apply (eq_div_iff hr0.ne').2
    calc
      _ = (r : ℝ) * highPairC r i j := by ring
      _ = _ := low_pairC_mul r i j hr

  have low_pairA_eq (r i j : ℕ) (hr : 1 ≤ r) (hi : i ≤ r) :
      highPairA r i j = ((r : ℝ) + 1) * ((r : ℝ) - j) * highPairB r i j /
        ((r : ℝ) * ((r : ℝ) + 1 - i)) := by
    clear * - r i j hr hi highPairA highPairB highPairC low_pairC_mul low_pairA_mul
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have hi' : (i : ℝ) ≤ r := by exact_mod_cast hi
    have hden : 0 < (r : ℝ) * ((r : ℝ) + 1 - i) :=
      mul_pos hr0 (by linarith)
    apply (eq_div_iff hden.ne').2
    calc
      _ = (r : ℝ) * (((r : ℝ) + 1 - i) * highPairA r i j) := by ring
      _ = (r : ℝ) * (((r : ℝ) + 1) * highPairC r i j) := by rw [low_pairA_mul]
      _ = ((r : ℝ) + 1) * ((r : ℝ) * highPairC r i j) := by ring
      _ = _ := by rw [low_pairC_mul r i j hr]; ring

  have low_pair_power_ordered (r i j p : ℕ) (hr : 1 ≤ r) (hp : 2 ≤ p)
      (hij : i ≤ j) (hlo : 3 * (i + j) ≤ 2 * r) :
      (r : ℝ) ^ p * (highPairB r i j ^ p + highPairB r j i ^ p) +
        (((r : ℝ) + 1) ^ p - (r : ℝ) ^ p) *
          (highPairC r i j ^ p + highPairC r j i ^ p) ≤
        ((r : ℝ) + 1) ^ p * (highPairA r i j ^ p + highPairA r j i ^ p) := by
    clear * - r i j p hr hp hij hlo highPairA highPairB highPairC highPairB_nonneg ringHigh ringLow low_ring_power_sum boundaryRingMid boundary_ring_power_sum ringHigh_boundary ringLow_boundary low_pairC_mul low_pairC_eq low_pairA_eq
    by_cases hk0 : i + j = 0
    · have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst i
      subst j
      simp only [highPairA, highPairB, highPairC, Nat.choose_zero_right, Nat.cast_one,
        one_mul, one_pow]
      nlinarith
    have hi : i ≤ r := by omega
    have hj : j ≤ r := by omega
    let R : ℝ := r
    let U : ℝ := R - i
    let V : ℝ := R - j
    let b : ℝ := highPairB r i j
    have hR : 1 ≤ R := by dsimp [R]; exact_mod_cast hr
    have hR0 : 0 < R := by linarith
    have hiR : (i : ℝ) ≤ R := by dsimp [R]; exact_mod_cast hi
    have hjR : (j : ℝ) ≤ R := by dsimp [R]; exact_mod_cast hj
    have hijR : (i : ℝ) ≤ j := by exact_mod_cast hij
    have hUV : 4 * R / 3 ≤ U + V := by
      have h : (3 : ℝ) * ((i : ℝ) + j) ≤ 2 * R := by dsimp [R]; exact_mod_cast hlo
      dsimp [U, V]
      linarith
    have hV : 0 ≤ V := by dsimp [V]; linarith
    have hVU : V ≤ U := by dsimp [U, V]; linarith
    have hUi : 0 < (r : ℝ) + 1 - i := by dsimp [R] at hiR; linarith
    have hVj : 0 < (r : ℝ) + 1 - j := by dsimp [R] at hjR; linarith
    have hswap : highPairB r j i = b := by dsimp [b, highPairB]; ring
    have hnorm :
        R ^ p + R ^ p + ((R + 1) * U / R) ^ p + ((R + 1) * V / R) ^ p ≤
          ringHigh R U V ^ p + ringLow R U V ^ p + U ^ p + V ^ p := by
      by_cases hi0 : i = 0
      · have hj1 : 1 ≤ j := by omega
        have hj1R : (1 : ℝ) ≤ j := by exact_mod_cast hj1
        have hU : U = R := by simp [U, hi0]
        have hVr : V ≤ R - 1 := by dsimp [V]; linarith
        have h := boundary_ring_power_sum p hp R V hR hV hVr
        have hcancel : (R + 1) * R / R = R + 1 := by field_simp [ne_of_gt hR0]
        rw [hU, ringHigh_boundary R V hR hV, ringLow_boundary R V hR hV, hcancel]
        convert h using 1 <;> dsimp [boundaryRingMid] <;> ring
      · have hi1 : 1 ≤ i := by omega
        have hi1R : (1 : ℝ) ≤ i := by exact_mod_cast hi1
        exact low_ring_power_sum p hp R U V hR hV hVU (by dsimp [U]; linarith) hUV
    have hA : (R + 1) * highPairA r i j = ringLow R U V * b := by
      rw [low_pairA_eq r i j hr hi]
      dsimp [ringLow, R, U, V, b]
      have hUiN : (1 : ℝ) + r - i ≠ 0 := by linarith
      field_simp [ne_of_gt (show (0 : ℝ) < r by exact_mod_cast (by omega : 0 < r)),
        ne_of_gt hUi, hUiN]
      ring_nf
      field_simp [hUiN]
      ring
    have hAr : (R + 1) * highPairA r j i = ringHigh R U V * b := by
      rw [low_pairA_eq r j i hr hj, hswap]
      dsimp [ringHigh, R, U, V, b]
      have hVjN : (1 : ℝ) + r - j ≠ 0 := by linarith
      field_simp [ne_of_gt (show (0 : ℝ) < r by exact_mod_cast (by omega : 0 < r)),
        ne_of_gt hVj, hVjN]
      ring_nf
      field_simp [hVjN]
      ring
    have hC : R * highPairC r i j = V * b := by
      simpa only [R, V, b] using low_pairC_mul r i j hr
    have hCr : R * highPairC r j i = U * b := by
      have h := low_pairC_mul r j i hr
      rw [hswap] at h
      exact h
    have hCa : (R + 1) * highPairC r i j = ((R + 1) * V / R) * b := by
      rw [low_pairC_eq r i j hr]
      dsimp [R, V, b]
      ring
    have hCar : (R + 1) * highPairC r j i = ((R + 1) * U / R) * b := by
      rw [low_pairC_eq r j i hr, hswap]
      dsimp [R, U, b]
      ring
    have hm := mul_le_mul_of_nonneg_right hnorm (pow_nonneg (highPairB_nonneg r i j) p)
    have hscaled :
        (R * highPairB r i j) ^ p + (R * highPairB r j i) ^ p +
          ((R + 1) * highPairC r i j) ^ p + ((R + 1) * highPairC r j i) ^ p ≤
        ((R + 1) * highPairA r i j) ^ p + ((R + 1) * highPairA r j i) ^ p +
          (R * highPairC r i j) ^ p + (R * highPairC r j i) ^ p := by
      rw [hswap, hCa, hCar, hA, hAr, hC, hCr]
      simp only [mul_pow] at hm ⊢
      nlinarith only [hm]
    simp only [mul_pow] at hscaled
    nlinarith only [hscaled]

  have low_pair_power (r i j p : ℕ) (hr : 1 ≤ r) (hp : 2 ≤ p)
      (hlo : 3 * (i + j) ≤ 2 * r) :
      (r : ℝ) ^ p * (highPairB r i j ^ p + highPairB r j i ^ p) +
        (((r : ℝ) + 1) ^ p - (r : ℝ) ^ p) *
          (highPairC r i j ^ p + highPairC r j i ^ p) ≤
        ((r : ℝ) + 1) ^ p * (highPairA r i j ^ p + highPairA r j i ^ p) := by
    clear * - r i j p hr hp hlo highPairA highPairB highPairC low_pair_power_ordered
    rcases le_total i j with hij | hji
    · exact low_pair_power_ordered r i j p hr hp hij hlo
    · have h := low_pair_power_ordered r j i p hr hp hji (by omega)
      convert h using 1 <;> ring

  have low_coefficient_power_sum (r k p : ℕ) (hr : 1 ≤ r) (hp : 2 ≤ p)
      (hk : 3 * k ≤ 2 * r) :
      (r : ℝ) ^ p * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairB r q.1 q.2 ^ p) +
        (((r : ℝ) + 1) ^ p - (r : ℝ) ^ p) *
          (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2 ^ p) ≤
        ((r : ℝ) + 1) ^ p * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.1 q.2 ^ p) := by
    clear * - r k p hr hp hk highPairA highPairB highPairC low_pair_power
    have hs := Finset.sum_le_sum (s := Finset.HasAntidiagonal.antidiagonal k) (fun q hq =>
      low_pair_power r q.1 q.2 p hr hp (by
        have hq' := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
        omega))
    have hAswap : (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.2 q.1 ^ p) =
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.1 q.2 ^ p := by
      simpa only [Prod.fst_swap, Prod.snd_swap] using
        (Finset.Nat.sum_antidiagonal_swap (n := k) (f := fun q => highPairA r q.1 q.2 ^ p))
    have hBswap : (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairB r q.2 q.1 ^ p) =
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairB r q.1 q.2 ^ p := by
      simpa only [Prod.fst_swap, Prod.snd_swap] using
        (Finset.Nat.sum_antidiagonal_swap (n := k) (f := fun q => highPairB r q.1 q.2 ^ p))
    have hCswap : (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.2 q.1 ^ p) =
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2 ^ p := by
      simpa only [Prod.fst_swap, Prod.snd_swap] using
        (Finset.Nat.sum_antidiagonal_swap (n := k) (f := fun q => highPairC r q.1 q.2 ^ p))
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,
      hAswap, hBswap, hCswap] at hs
    nlinarith only [hs]

  have low_coefficient_nonneg (r k p : ℕ) (hr : 1 ≤ r)
      (hlow : 3 * k ≤ 2 * r) (hp : 2 ≤ p) :
      (r : ℝ) ^ p * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairB r q.1 q.2 ^ p) +
        (((r : ℝ) + 1) ^ p - (r : ℝ) ^ p) *
          (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2 ^ p) ≤
        ((r : ℝ) + 1) ^ p * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.1 q.2 ^ p) :=
    low_coefficient_power_sum r k p hr hp hlow





  have two_weight_power_le (p : ℕ) (hp : 1 ≤ p)
      (w1 w2 α x y : ℝ) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2)
      (hx : 0 ≤ x) (hy : 0 ≤ y) (hα : 0 < α) (hsum : w1 + w2 = α) :
      (w1 * x + w2 * y) ^ p ≤
        α ^ (p - 1) * (w1 * x ^ p + w2 * y ^ p) := by
    clear * - p hp w1 w2 α x y hw1 hw2 hx hy hα hsum pow_tangent_one
    let z : ℝ := (w1 * x + w2 * y) / α
    have hz : 0 ≤ z :=
      div_nonneg (add_nonneg (mul_nonneg hw1 hx) (mul_nonneg hw2 hy)) hα.le
    have hmean : α * z = w1 * x + w2 * y := by
      dsimp [z]
      field_simp [hα.ne']
    have hbalance : w1 * (x - z) + w2 * (y - z) = 0 := by
      rw [← hsum] at hmean
      nlinarith
    have h1 := mul_le_mul_of_nonneg_left (pow_tangent_one p hp x z hx hz) hw1
    have h2 := mul_le_mul_of_nonneg_left (pow_tangent_one p hp y z hy hz) hw2
    have htangent :
        w1 * ((p : ℝ) * z ^ (p - 1) * (x - z)) +
          w2 * ((p : ℝ) * z ^ (p - 1) * (y - z)) = 0 := by
      calc
        _ = (p : ℝ) * z ^ (p - 1) *
            (w1 * (x - z) + w2 * (y - z)) := by ring
        _ = 0 := by rw [hbalance]; ring
    have hmoment : α * z ^ p ≤ w1 * x ^ p + w2 * y ^ p := by
      rw [← hsum]
      nlinarith only [h1, h2, htangent]
    have hexp : α ^ (p - 1) * α = α ^ p := by
      rw [← pow_succ, Nat.sub_add_cancel hp]
    calc
      (w1 * x + w2 * y) ^ p = (α * z) ^ p := by rw [hmean]
      _ = α ^ p * z ^ p := by rw [mul_pow]
      _ = α ^ (p - 1) * (α * z ^ p) := by rw [← mul_assoc, hexp]
      _ ≤ α ^ (p - 1) * (w1 * x ^ p + w2 * y ^ p) :=
        mul_le_mul_of_nonneg_left hmoment (pow_nonneg hα.le (p - 1))






  let highAlpha (r : ℕ) : ℝ := 1 - 1 / ((r : ℝ) + 1) ^ 2
  let highBeta (r : ℕ) : ℝ := (r : ℝ) / ((r : ℝ) + 1)
  let highT (r i : ℕ) : ℝ :=
    (r : ℝ) * ((r : ℝ) + 1 - i) / ((r : ℝ) + 1) ^ 2
  let highS (r i : ℕ) : ℝ :=
    (r : ℝ) * ((i : ℝ) + 1) / ((r : ℝ) + 1) ^ 2

  have highAlpha_pos (r : ℕ) (hr : 1 ≤ r) : 0 < highAlpha r := by
    clear * - r hr highAlpha
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have hn : (r : ℝ) + 1 ≠ 0 := by positivity
    have heq : highAlpha r = (r : ℝ) * ((r : ℝ) + 2) / ((r : ℝ) + 1) ^ 2 := by
      unfold highAlpha
      field_simp [hn]
      ring
    rw [heq]
    positivity

  have highAlpha_le_one (r : ℕ) : highAlpha r ≤ 1 := by
    clear * - r highAlpha
    unfold highAlpha
    have h : 0 ≤ 1 / ((r : ℝ) + 1) ^ 2 := by positivity
    linarith

  have highBeta_nonneg (r : ℕ) : 0 ≤ highBeta r := by
    clear * - r highBeta
    unfold highBeta
    positivity

  have highBeta_le_one (r : ℕ) : highBeta r ≤ 1 := by
    clear * - r highBeta
    unfold highBeta
    apply (div_le_one (by positivity)).2
    linarith

  have highT_nonneg (r i : ℕ) (hi : i ≤ r) : 0 ≤ highT r i := by
    clear * - r i hi highT
    have hi' : (i : ℝ) ≤ r := by exact_mod_cast hi
    unfold highT
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg r) (by linarith)) (sq_nonneg _)

  have highS_nonneg (r i : ℕ) : 0 ≤ highS r i := by
    clear * - r i highS
    unfold highS
    positivity

  have high_row_mass (r i : ℕ) : highT r i + highS r i = highAlpha r := by
    clear * - r i highAlpha highT highS
    have hn : (r : ℝ) + 1 ≠ 0 := by positivity
    unfold highT highS highAlpha
    field_simp [hn]
    ring

  have high_first_column (r : ℕ) : highT r 0 = highBeta r := by
    clear * - r highBeta highT
    have hn : (r : ℝ) + 1 ≠ 0 := by positivity
    unfold highT highBeta
    norm_num only [Nat.cast_zero, sub_zero]
    field_simp [hn]

  have high_last_column (r : ℕ) : highS r r = highBeta r := by
    clear * - r highBeta highS
    have hn : (r : ℝ) + 1 ≠ 0 := by positivity
    unfold highS highBeta
    field_simp [hn]

  have high_inner_column (r i : ℕ) : highT r (i + 1) + highS r i = highBeta r := by
    clear * - r i highBeta highT highS
    have hn : (r : ℝ) + 1 ≠ 0 := by positivity
    unfold highT highS highBeta
    push_cast
    field_simp [hn]
    ring

  have high_band_raw_identity (r k i : ℕ) (hr : 1 ≤ r) (hi : i ≤ r) :
      ((r : ℝ) + 1 - i) * highA r k i + ((i : ℝ) + 1) * highA r k (i + 1) =
        ((r : ℝ) + 1) * highB r k i := by
    clear * - r k i hr hi binomialConvolutionAt highA highB
    have hin : i ≤ r + 1 := hi.trans (Nat.le_succ r)
    have hup : ((r : ℝ) + 1 - i) * ((r + 1).choose i : ℝ) =
        ((r : ℝ) + 1) * (r.choose i : ℝ) := by
      have h : (r.choose i : ℝ) * ((r : ℝ) + 1) =
          ((r + 1).choose i : ℝ) * ((r : ℝ) + 1 - i) := by
        exact_mod_cast Nat.choose_mul_succ_eq r i
      nlinarith only [h]
    have hright : ((i : ℝ) + 1) * ((r + 1).choose (i + 1) : ℝ) =
        ((r : ℝ) + 1) * (r.choose i : ℝ) := by
      have h := congrArg (fun z : ℕ => (z : ℝ)) (Nat.add_one_mul_choose_eq r i)
      push_cast at h
      nlinarith only [h]
    by_cases hik : i ≤ k
    · by_cases hik1 : i + 1 ≤ k
      · have hidx : k - (i + 1) + 1 = k - i := by omega
        have hnat := Nat.choose_succ_succ' (r - 1) (k - (i + 1))
        rw [Nat.sub_add_cancel hr, hidx] at hnat
        have hpas : (r.choose (k - i) : ℝ) =
            ((r - 1).choose (k - i) : ℝ) + (r - 1).choose (k - (i + 1)) := by
          exact_mod_cast hnat.trans (Nat.add_comm _ _)
        simp only [highA, highB, binomialConvolutionAt, hik, hik1, ↓reduceIte]
        calc
          _ = (((r : ℝ) + 1 - i) * ((r + 1).choose i : ℝ)) *
                ((r - 1).choose (k - i) : ℝ) +
              (((i : ℝ) + 1) * ((r + 1).choose (i + 1) : ℝ)) *
                ((r - 1).choose (k - (i + 1)) : ℝ) := by ring
          _ = _ := by rw [hup, hright, hpas]; ring
      · have hki : k = i := by omega
        subst k
        simpa [highA, highB, binomialConvolutionAt] using hup
    · have hik1 : ¬i + 1 ≤ k := by omega
      simp [highA, highB, binomialConvolutionAt, hik, hik1]

  have high_band_identity (r k i : ℕ) (hr : 1 ≤ r) (hi : i ≤ r) :
      (r : ℝ) * highB r k i =
        highT r i * (((r : ℝ) + 1) * highA r k i) +
          highS r i * (((r : ℝ) + 1) * highA r k (i + 1)) := by
    clear * - r k i hr hi highA highB highT highS high_band_raw_identity
    have hn : (r : ℝ) + 1 ≠ 0 := by positivity
    have hraw := high_band_raw_identity r k i hr hi
    calc
      _ = (r : ℝ) / ((r : ℝ) + 1) * (((r : ℝ) + 1) * highB r k i) := by
        field_simp [hn]
      _ = (r : ℝ) / ((r : ℝ) + 1) *
          (((r : ℝ) + 1 - i) * highA r k i + ((i : ℝ) + 1) * highA r k (i + 1)) := by
        rw [hraw]
      _ = _ := by
        unfold highT highS
        field_simp [hn]

  have high_band_sum (r : ℕ) (f : ℕ → ℝ) :
      (∑ i ∈ Finset.range (r + 1), (highT r i * f i + highS r i * f (i + 1))) =
        highBeta r * (∑ i ∈ Finset.range (r + 2), f i) := by
    clear * - r f highBeta highT highS high_first_column high_last_column high_inner_column
    have hinner :
        (∑ i ∈ Finset.range r, highT r (i + 1) * f (i + 1)) +
          (∑ i ∈ Finset.range r, highS r i * f (i + 1)) =
        highBeta r * (∑ i ∈ Finset.range r, f (i + 1)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← add_mul, high_inner_column]
    calc
      _ =
          ((∑ i ∈ Finset.range r, highT r (i + 1) * f (i + 1)) +
            (∑ i ∈ Finset.range r, highS r i * f (i + 1))) +
          highT r 0 * f 0 + highS r r * f (r + 1) := by
        rw [Finset.sum_add_distrib,
          Finset.sum_range_succ' (fun i => highT r i * f i) r,
          Finset.sum_range_succ (fun i => highS r i * f (i + 1)) r]
        ring
      _ = highBeta r * (∑ i ∈ Finset.range r, f (i + 1)) +
          highBeta r * f 0 + highBeta r * f (r + 1) := by
        rw [hinner, high_first_column, high_last_column]
      _ = _ := by
        rw [Finset.sum_range_succ f (r + 1), Finset.sum_range_succ' f r]
        ring

  have high_array_contraction (r k p : ℕ) (hr : 1 ≤ r) (hp : 1 ≤ p) :
      (r : ℝ) ^ p * (∑ i ∈ Finset.range (r + 1), highB r k i ^ p) ≤
        highAlpha r ^ (p - 1) * highBeta r * ((r : ℝ) + 1) ^ p *
          (∑ i ∈ Finset.range (r + 2), highA r k i ^ p) := by
    clear * - r k p hr hp highA highB binomialConvolutionAt_nonneg two_weight_power_le highAlpha highBeta highT highS highAlpha_pos highT_nonneg highS_nonneg high_row_mass high_band_identity high_band_sum
    have hrow (i : ℕ) (hi : i ∈ Finset.range (r + 1)) :
        ((r : ℝ) * highB r k i) ^ p ≤ highAlpha r ^ (p - 1) *
          (highT r i * (((r : ℝ) + 1) * highA r k i) ^ p +
            highS r i * (((r : ℝ) + 1) * highA r k (i + 1)) ^ p) := by
      have hir : i ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [high_band_identity r k i hr hir]
      apply two_weight_power_le p hp
      · exact highT_nonneg r i hir
      · exact highS_nonneg r i
      · exact mul_nonneg (by positivity) (binomialConvolutionAt_nonneg _ _ _ _)
      · exact mul_nonneg (by positivity) (binomialConvolutionAt_nonneg _ _ _ _)
      · exact highAlpha_pos r hr
      · exact high_row_mass r i
    have hsum := Finset.sum_le_sum hrow
    have hleft : (∑ i ∈ Finset.range (r + 1), ((r : ℝ) * highB r k i) ^ p) =
        (r : ℝ) ^ p * (∑ i ∈ Finset.range (r + 1), highB r k i ^ p) := by
      simp only [mul_pow, ← Finset.mul_sum]
    have hright :
        (∑ i ∈ Finset.range (r + 1), highAlpha r ^ (p - 1) *
          (highT r i * (((r : ℝ) + 1) * highA r k i) ^ p +
            highS r i * (((r : ℝ) + 1) * highA r k (i + 1)) ^ p)) =
        highAlpha r ^ (p - 1) * highBeta r * ((r : ℝ) + 1) ^ p *
          (∑ i ∈ Finset.range (r + 2), highA r k i ^ p) := by
      rw [← Finset.mul_sum, high_band_sum r (fun i => (((r : ℝ) + 1) * highA r k i) ^ p)]
      simp only [mul_pow, ← Finset.mul_sum]
      ring
    rw [hleft, hright] at hsum
    exact hsum

  have high_binomial_contraction (r k p : ℕ) (hr : 1 ≤ r) (hp : 1 ≤ p) :
      (r : ℝ) ^ p * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairB r q.1 q.2 ^ p) ≤
        highAlpha r ^ (p - 1) * highBeta r * ((r : ℝ) + 1) ^ p *
          (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.1 q.2 ^ p) := by
    clear * - r k p hr hp highPairA highPairB highA_power_sum highB_power_sum highAlpha highBeta high_array_contraction
    have h := high_array_contraction r k p hr hp
    rw [highB_power_sum r k p hp, highA_power_sum r k p hp] at h
    exact h







  let highEta (r k : ℕ) : ℝ :=
    ((r : ℝ) + 1) / ((r : ℝ) + 1 - (k : ℝ) / 2)

  let highEtaSlope (r k : ℕ) : ℝ :=
    ((r : ℝ) + 1) / ((r : ℝ) + 1 - (k : ℝ) / 2) ^ 2

  have highEta_den_pos (r k : ℕ) (hk : k ≤ 2 * r) :
      0 < (r : ℝ) + 1 - (k : ℝ) / 2 := by
    clear * - r k hk
    have hk' : (k : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hk
    linarith

  have highEta_nonneg (r k : ℕ) (hk : k ≤ 2 * r) : 0 ≤ highEta r k :=
    (div_pos (by positivity) (highEta_den_pos r k hk)).le

  have highEtaSlope_nonneg (r k : ℕ) : 0 ≤ highEtaSlope r k := by
    clear * - r k highEtaSlope
    unfold highEtaSlope
    positivity

  have highEta_lower (r k : ℕ) (hk : k ≤ 2 * r) (hhigh : 2 * r ≤ 3 * k) :
      3 * ((r : ℝ) + 1) / (2 * ((r : ℝ) + 1) + 1) ≤ highEta r k := by
    clear * - r k hk hhigh highEta highEta_den_pos
    have hden := highEta_den_pos r k hk
    have hhigh' : 2 * (r : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast hhigh
    have hn : 0 ≤ (r : ℝ) + 1 := by positivity
    have hbase : 3 * ((r : ℝ) + 1 - (k : ℝ) / 2) ≤ 2 * ((r : ℝ) + 1) + 1 := by
      linarith
    have hm := mul_le_mul_of_nonneg_left hbase hn
    unfold highEta
    apply (div_le_div_iff₀ (by positivity) hden).2
    nlinarith only [hm]

  have highPairA_C_identity (r i j : ℕ) (hi : i ≤ r) :
      ((r : ℝ) + 1 - i) * highPairA r i j = ((r : ℝ) + 1) * highPairC r i j := by
    clear * - r i j hi highPairA highPairC
    have hin : i ≤ r + 1 := hi.trans (Nat.le_succ r)
    have hreal : (r.choose i : ℝ) * ((r : ℝ) + 1) =
        ((r + 1).choose i : ℝ) * ((r : ℝ) + 1 - i) := by
      exact_mod_cast Nat.choose_mul_succ_eq r i
    have hm := congrArg (fun z : ℝ => z * ((r - 1).choose j : ℝ)) hreal
    unfold highPairA highPairC
    nlinarith only [hm]

  have high_reciprocal_tangent (n t i : ℝ) (hn : 0 ≤ n) (hden : n - t ≠ 0) :
      (n - i) * (n / (n - t) + n / (n - t) ^ 2 * (i - t)) ≤ n := by
    clear * - n t i hn hden
    have hid : n - (n - i) * (n / (n - t) + n / (n - t) ^ 2 * (i - t)) =
        n * (i - t) ^ 2 / (n - t) ^ 2 := by
      field_simp [hden]
      ring
    have hpos : 0 ≤ n * (i - t) ^ 2 / (n - t) ^ 2 := by positivity
    rw [← hid] at hpos
    linarith

  have highPairA_C_tangent (r k i j : ℕ) (hk : k ≤ 2 * r) (hi : i ≤ r) :
      (highEta r k + highEtaSlope r k * ((i : ℝ) - (k : ℝ) / 2)) * highPairC r i j ≤
        highPairA r i j := by
    clear * - r k i j hk hi highPairA highPairC highPairC_nonneg highEta highEtaSlope highEta_den_pos highPairA_C_identity high_reciprocal_tangent
    have hden := highEta_den_pos r k hk
    have hni : 0 < (r : ℝ) + 1 - i := by
      have hi' : (i : ℝ) ≤ r := by exact_mod_cast hi
      linarith
    have hs := high_reciprocal_tangent ((r : ℝ) + 1) ((k : ℝ) / 2) i
      (by positivity) hden.ne'
    have hm := mul_le_mul_of_nonneg_right hs (highPairC_nonneg r i j)
    have heq := highPairA_C_identity r i j hi
    apply (mul_le_mul_iff_right₀ hni).mp
    unfold highEta highEtaSlope
    nlinarith only [hm, heq]

  have highPairA_C_weighted_tangent (r k i j p : ℕ) (hk : k ≤ 2 * r) (hp : 1 ≤ p) :
      (highEta r k + highEtaSlope r k * ((i : ℝ) - (k : ℝ) / 2)) * highPairC r i j ^ p ≤
        highPairA r i j * highPairC r i j ^ (p - 1) := by
    clear * - r k i j p hk hp highPairA highPairC highPairA_nonneg highPairC_nonneg highEta highEtaSlope highPairA_C_tangent
    have hp0 : p ≠ 0 := by omega
    by_cases hi : i ≤ r
    · have h := mul_le_mul_of_nonneg_right (highPairA_C_tangent r k i j hk hi)
        (pow_nonneg (highPairC_nonneg r i j) (p - 1))
      have hpow : highPairC r i j * highPairC r i j ^ (p - 1) = highPairC r i j ^ p := by
        rw [← pow_succ', Nat.sub_add_cancel hp]
      simpa only [mul_assoc, hpow] using h
    · have hc0 : highPairC r i j = 0 := by
        simp [highPairC, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hi)]
      rw [hc0, zero_pow hp0, mul_zero]
      exact mul_nonneg (highPairA_nonneg r i j) (pow_nonneg (by norm_num) _)

  have high_mixed_sum_ge_eta (r k p : ℕ) (hr : 1 ≤ r) (hk : k ≤ 2 * r) (hp : 1 ≤ p) :
      highEta r k * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2 ^ p) ≤
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.1 q.2 * highPairC r q.1 q.2 ^ (p - 1) := by
    clear * - r k p hr hk hp highPairA highPairC highPairC_weighted_mean highEta highEtaSlope highEtaSlope_nonneg highPairA_C_weighted_tangent
    have hpoint := Finset.sum_le_sum (s := Finset.HasAntidiagonal.antidiagonal k)
      (fun q _ => highPairA_C_weighted_tangent r k q.1 q.2 p hk hp)
    have hre :
        (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
          (highEta r k + highEtaSlope r k * ((q.1 : ℝ) - (k : ℝ) / 2)) *
            highPairC r q.1 q.2 ^ p) =
        highEta r k * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2 ^ p) +
          highEtaSlope r k *
            ((∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, (q.1 : ℝ) * highPairC r q.1 q.2 ^ p) -
              (k : ℝ) / 2 * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2 ^ p)) := by
      calc
        _ = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
            (highEta r k * highPairC r q.1 q.2 ^ p +
              highEtaSlope r k * ((q.1 : ℝ) * highPairC r q.1 q.2 ^ p -
                (k : ℝ) / 2 * highPairC r q.1 q.2 ^ p)) := by
          apply Finset.sum_congr rfl
          intro q hq
          ring
        _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hre] at hpoint
    have hnonneg := mul_nonneg (highEtaSlope_nonneg r k)
      (sub_nonneg.mpr (highPairC_weighted_mean r k p hr))
    linarith

  have high_power_sum_of_mixed {ι : Type} (s : Finset ι)
      (A C : ι → ℝ) (p : ℕ) (hp : 1 ≤ p) (η : ℝ) (hη : 0 ≤ η)
      (hA : ∀ i ∈ s, 0 ≤ A i) (hC : ∀ i ∈ s, 0 ≤ C i)
      (hmixed : η * (∑ i ∈ s, C i ^ p) ≤ ∑ i ∈ s, A i * C i ^ (p - 1)) :
      η ^ p * (∑ i ∈ s, C i ^ p) ≤ ∑ i ∈ s, A i ^ p := by
    clear * - ι s A C p hp η hη hA hC hmixed pow_tangent_one
    have ht (i : ι) (hi : i ∈ s) :
        (p : ℝ) * η ^ (p - 1) * (A i * C i ^ (p - 1) - η * C i ^ p) ≤
          A i ^ p - η ^ p * C i ^ p := by
      have h := pow_tangent_one p hp (A i) (η * C i) (hA i hi) (mul_nonneg hη (hC i hi))
      have hc : C i ^ p = C i ^ (p - 1) * C i := by
        rw [← pow_succ, Nat.sub_add_cancel hp]
      calc
        _ = (p : ℝ) * (η * C i) ^ (p - 1) * (A i - η * C i) := by
          rw [mul_pow, hc]
          ring
        _ ≤ _ := by simpa only [mul_pow] using h
    have hsum := Finset.sum_le_sum ht
    have hglobal :
        (p : ℝ) * η ^ (p - 1) *
            ((∑ i ∈ s, A i * C i ^ (p - 1)) - η * (∑ i ∈ s, C i ^ p)) ≤
          (∑ i ∈ s, A i ^ p) - η ^ p * (∑ i ∈ s, C i ^ p) := by
      simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum] using hsum
    have hnonneg := mul_nonneg
      (show 0 ≤ (p : ℝ) * η ^ (p - 1) by positivity) (sub_nonneg.mpr hmixed)
    linarith

  have high_eta_power_sum (r k p : ℕ) (hr : 1 ≤ r) (hk : k ≤ 2 * r) (hp : 1 ≤ p) :
      highEta r k ^ p * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2 ^ p) ≤
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.1 q.2 ^ p := by
    clear * - r k p hr hk hp highPairA highPairC highPairA_nonneg highPairC_nonneg highEta highEta_nonneg high_mixed_sum_ge_eta high_power_sum_of_mixed
    exact high_power_sum_of_mixed (Finset.HasAntidiagonal.antidiagonal k)
      (fun q => highPairA r q.1 q.2) (fun q => highPairC r q.1 q.2) p hp
      (highEta r k) (highEta_nonneg r k hk)
      (fun q _ => highPairA_nonneg r q.1 q.2)
      (fun q _ => highPairC_nonneg r q.1 q.2)
      (high_mixed_sum_ge_eta r k p hr hk hp)







  let highScalarA (n : ℝ) : ℝ := 3 * n / (2 * n + 1)
  let highScalarBeta (n : ℝ) : ℝ := (n - 1) / n
  let highScalarAlpha (n : ℝ) : ℝ := 1 - 1 / n ^ 2
  let highScalarGamma (n : ℝ) : ℝ := n / (n + 1)

  have scalar_fourth_extension (p : ℕ) (hp : 4 ≤ p)
      (A b g t : ℝ) (hA : 1 ≤ A) (hb : 0 ≤ b) (_hb1 : b ≤ 1)
      (hg : 0 ≤ g) (hg1 : g ≤ 1) (hbt : b ≤ t) (htA : t ≤ A)
      (hbase : 1 + g * t ^ 4 ≤ A ^ 4 + g * b ^ 4) :
      1 + g * t ^ p ≤ A ^ p + g * b ^ p := by
    clear * - p hp A b g t hA hb _hb1 hg hg1 hbt htA hbase three_weighted_power_le_of_fourth_prefix
    have hA0 : 0 ≤ A := by linarith
    have ht0 : 0 ≤ t := hb.trans hbt
    have hA4 : 0 ≤ A ^ 4 - 1 := by
      have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hA 4
      norm_num at h
      linarith
    have hng : 0 ≤ 1 - g := sub_nonneg.mpr hg1
    by_cases ht1 : t ≤ 1
    · have h1 : 0 ≤ g * (A ^ 4 - 1 ^ 4) := by simpa using mul_nonneg hg hA4
      have h2 : 0 ≤ g * (A ^ 4 - 1 ^ 4) + (1-g) * (A ^ 4 - 1 ^ 4) :=
        add_nonneg h1 (by simpa using mul_nonneg hng hA4)
      have h3 : 0 ≤ g * (A ^ 4 - 1 ^ 4) + (1-g) * (A ^ 4 - 1 ^ 4) +
          g * (b ^ 4 - t ^ 4) := by nlinarith only [hbase]
      have h := three_weighted_power_le_of_fourth_prefix p hp g (1-g) g
        A A b 1 1 t hg hng hg hA0 hA0 hb (by norm_num) (by norm_num) ht0
        le_rfl ht1 h1 h2 h3
      norm_num only [one_pow] at h
      nlinarith only [h]
    · have h1t : 1 ≤ t := le_of_lt (lt_of_not_ge ht1)
      have hAt4 : 0 ≤ A ^ 4 - t ^ 4 :=
        sub_nonneg.mpr (pow_le_pow_left₀ ht0 htA 4)
      have h1 : 0 ≤ g * (A ^ 4 - t ^ 4) := mul_nonneg hg hAt4
      have h2 : 0 ≤ g * (A ^ 4 - t ^ 4) + (1-g) * (A ^ 4 - 1 ^ 4) :=
        add_nonneg h1 (by simpa using mul_nonneg hng hA4)
      have h3 : 0 ≤ g * (A ^ 4 - t ^ 4) + (1-g) * (A ^ 4 - 1 ^ 4) +
          g * (b ^ 4 - 1 ^ 4) := by nlinarith only [hbase]
      have h := three_weighted_power_le_of_fourth_prefix p hp g (1-g) g
        A A b t 1 1 hg hng hg hA0 hA0 hb ht0 (by norm_num) (by norm_num)
        h1t le_rfl h1 h2 h3
      norm_num only [one_pow] at h
      nlinarith only [h]

  have high_scalar_power (n : ℝ) (hn : 2 ≤ n) (p : ℕ) (hp : 2 ≤ p) :
      1 - highScalarBeta n ^ p ≤
        (1 - highScalarBeta n * highScalarAlpha n ^ (p-1)) * highScalarA n ^ p := by
    clear * - n hn p hp highScalarA highScalarBeta highScalarAlpha highScalarGamma scalar_fourth_extension
    have hn0 : 0 < n := by linarith
    have hn1 : 0 < n+1 := by linarith
    have hn2 : 0 < 2*n+1 := by linarith
    have hnq : 0 < n^2 := sq_pos_of_pos hn0
    have hA : 1 ≤ highScalarA n := by
      dsimp [highScalarA]
      apply (le_div_iff₀ hn2).mpr
      linarith
    have hA0 : 0 ≤ highScalarA n := by linarith
    have hb : 0 ≤ highScalarBeta n := div_nonneg (by linarith) hn0.le
    have hb1 : highScalarBeta n ≤ 1 := by
      dsimp [highScalarBeta]
      apply (div_le_iff₀ hn0).mpr
      linarith
    have hg : 0 ≤ highScalarGamma n := div_nonneg hn0.le hn1.le
    have hg1 : highScalarGamma n ≤ 1 := by
      dsimp [highScalarGamma]
      apply (div_le_iff₀ hn1).mpr
      linarith
    have ha : 0 ≤ highScalarAlpha n := by
      dsimp [highScalarAlpha]
      have h : 1 / n^2 ≤ (1 : ℝ) := (div_le_iff₀ hnq).mpr (by nlinarith)
      linarith
    have ha1 : highScalarAlpha n ≤ 1 := by
      dsimp [highScalarAlpha]
      have h : 0 ≤ 1 / n^2 := div_nonneg (by norm_num) hnq.le
      linarith
    have htA : highScalarA n * highScalarAlpha n ≤ highScalarA n := by
      simpa using mul_le_mul_of_nonneg_left ha1 hA0
    have hbt : highScalarBeta n ≤ highScalarA n * highScalarAlpha n := by
      have hid : highScalarA n * highScalarAlpha n - highScalarBeta n =
          (n-1)*(n+2)/(n*(2*n+1)) := by
        dsimp [highScalarA, highScalarAlpha, highScalarBeta]
        field_simp [ne_of_gt hn0, ne_of_gt hn1, ne_of_gt hn2]
        ring
      have hnm1 : 0 ≤ n-1 := by linarith
      have hpos : 0 ≤ (n-1)*(n+2)/(n*(2*n+1)) := by positivity
      linarith
    have hbg : highScalarBeta n = highScalarGamma n * highScalarAlpha n := by
      dsimp [highScalarBeta, highScalarGamma, highScalarAlpha]
      field_simp [ne_of_gt hn0, ne_of_gt hn1]
      ring
    let z : ℝ := n-2
    have hz : 0 ≤ z := sub_nonneg.mpr hn
    have hbase2 : 0 ≤ highScalarA n ^ 2 + highScalarBeta n ^ 2 - 1 -
        highScalarGamma n * (highScalarA n * highScalarAlpha n)^2 := by
      have hid : highScalarA n ^ 2 + highScalarBeta n ^ 2 - 1 -
          highScalarGamma n * (highScalarA n * highScalarAlpha n)^2 =
          (z^3+11*z^2+25*z+15)/(n^2*(2*n+1)^2) := by
        dsimp [highScalarA, highScalarBeta, highScalarGamma, highScalarAlpha, z]
        field_simp [ne_of_gt hn0, ne_of_gt hn1, ne_of_gt hn2]
        ring
      rw [hid]
      positivity
    have hbase3 : 0 ≤ highScalarA n ^ 3 + highScalarBeta n ^ 3 - 1 -
        highScalarGamma n * (highScalarA n * highScalarAlpha n)^3 := by
      have hid : highScalarA n ^ 3 + highScalarBeta n ^ 3 - 1 -
          highScalarGamma n * (highScalarA n * highScalarAlpha n)^3 =
          (3*z^5+72*z^4+412*z^3+960*z^2+984*z+367)/(n^3*(2*n+1)^3) := by
        dsimp [highScalarA, highScalarBeta, highScalarGamma, highScalarAlpha, z]
        field_simp [ne_of_gt hn0, ne_of_gt hn1, ne_of_gt hn2]
        ring
      rw [hid]
      positivity
    have hbase4 : 1 + highScalarGamma n * (highScalarA n * highScalarAlpha n)^4 ≤
        highScalarA n ^ 4 + highScalarGamma n * highScalarBeta n ^ 4 := by
      have hid : highScalarA n ^ 4 + highScalarGamma n * highScalarBeta n ^ 4 - 1 -
          highScalarGamma n * (highScalarA n * highScalarAlpha n)^4 =
          (z^7+274*z^6+3212*z^5+15466*z^4+38507*z^3+52052*z^2+36240*z+10168)/
            (n^3*(n+1)*(2*n+1)^4) := by
        dsimp [highScalarA, highScalarBeta, highScalarGamma, highScalarAlpha, z]
        field_simp [ne_of_gt hn0, ne_of_gt hn1, ne_of_gt hn2]
        ring
      have hnonneg : 0 ≤
          (z^7+274*z^6+3212*z^5+15466*z^4+38507*z^3+52052*z^2+36240*z+10168)/
            (n^3*(n+1)*(2*n+1)^4) := by positivity
      linarith
    have hcore : 0 ≤ highScalarA n ^ p + highScalarBeta n ^ p - 1 -
        highScalarGamma n * (highScalarA n * highScalarAlpha n)^p := by
      by_cases hp2 : p=2
      · simpa [hp2] using hbase2
      by_cases hp3 : p=3
      · simpa [hp3] using hbase3
      have hp4 : 4 ≤ p := by omega
      have h := scalar_fourth_extension p hp4 (highScalarA n) (highScalarBeta n)
        (highScalarGamma n) (highScalarA n * highScalarAlpha n) hA hb hb1 hg hg1 hbt htA hbase4
      have hrest : 0 ≤ (1-highScalarGamma n)*highScalarBeta n^p :=
        mul_nonneg (sub_nonneg.mpr hg1) (pow_nonneg hb p)
      nlinarith only [h,hrest]
    have hexp : highScalarBeta n * highScalarAlpha n ^ (p-1) =
        highScalarGamma n * highScalarAlpha n ^ p := by
      rw [hbg, mul_assoc, ← pow_succ', Nat.sub_add_cancel (show 1 ≤ p by omega)]
    have hid : (1-highScalarBeta n * highScalarAlpha n^(p-1))*highScalarA n^p -
        (1-highScalarBeta n^p) = highScalarA n^p + highScalarBeta n^p - 1 -
          highScalarGamma n*(highScalarA n*highScalarAlpha n)^p := by
      rw [hexp, mul_pow]
      ring
    linarith







  have high_coefficient_nonneg (r k p : ℕ) (hr : 1 ≤ r) (hk : k ≤ 2 * r)
      (hhigh : 2 * r ≤ 3 * k) (hp : 2 ≤ p) :
      (r : ℝ) ^ p * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairB r q.1 q.2 ^ p) +
        (((r : ℝ) + 1) ^ p - (r : ℝ) ^ p) *
          (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2 ^ p) ≤
        ((r : ℝ) + 1) ^ p * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.1 q.2 ^ p) := by
    clear * - r k p hr hk hhigh hp highPairA highPairB highPairC highPairC_nonneg highAlpha highBeta highAlpha_pos highAlpha_le_one highBeta_nonneg highBeta_le_one high_binomial_contraction highEta highEta_lower high_eta_power_sum highScalarA highScalarBeta highScalarAlpha high_scalar_power
    let A : ℝ := ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairA r q.1 q.2 ^ p
    let B : ℝ := ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairB r q.1 q.2 ^ p
    let C : ℝ := ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, highPairC r q.1 q.2 ^ p
    let κ : ℝ := highBeta r * highAlpha r ^ (p - 1)
    have hp1 : 1 ≤ p := by omega
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hn : (2 : ℝ) ≤ (r : ℝ) + 1 := by linarith
    have hn0 : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
    have hn_ne : (r : ℝ) + 1 ≠ 0 := by positivity
    have hC : 0 ≤ C := Finset.sum_nonneg fun q _ =>
      pow_nonneg (highPairC_nonneg r q.1 q.2) p
    have hA0 : 0 ≤ highScalarA ((r : ℝ) + 1) := by
      unfold highScalarA
      positivity
    have hAeta : highScalarA ((r : ℝ) + 1) ≤ highEta r k :=
      highEta_lower r k hk hhigh
    have hnorm : highScalarA ((r : ℝ) + 1) ^ p * C ≤ A := by
      calc
        _ ≤ highEta r k ^ p * C :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA0 hAeta p) hC
        _ ≤ _ := high_eta_power_sum r k p hr hk hp1
    have hκ : κ ≤ 1 := by
      calc
        _ ≤ highBeta r * 1 := mul_le_mul_of_nonneg_left
          (pow_le_one₀ (highAlpha_pos r hr).le (highAlpha_le_one r)) (highBeta_nonneg r)
        _ ≤ 1 := by simpa using highBeta_le_one r
    have hb : highScalarBeta ((r : ℝ) + 1) = highBeta r := by
      dsimp [highScalarBeta, highBeta]
      congr 1
      ring
    have hα : highScalarAlpha ((r : ℝ) + 1) = highAlpha r := rfl
    have hscalar : 1 - highBeta r ^ p ≤
        (1 - κ) * highScalarA ((r : ℝ) + 1) ^ p := by
      have h := high_scalar_power ((r : ℝ) + 1) hn p hp
      rw [hb, hα] at h
      exact h
    have henergy : (1 - highBeta r ^ p) * C ≤ (1 - κ) * A := by
      calc
        _ ≤ ((1 - κ) * highScalarA ((r : ℝ) + 1) ^ p) * C :=
          mul_le_mul_of_nonneg_right hscalar hC
        _ = (1 - κ) * (highScalarA ((r : ℝ) + 1) ^ p * C) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (sub_nonneg.mpr hκ)
    have hβpow : ((r : ℝ) + 1) ^ p * highBeta r ^ p = (r : ℝ) ^ p := by
      rw [← mul_pow]
      congr 1
      dsimp [highBeta]
      field_simp [hn_ne]
    have hscaled : (((r : ℝ) + 1) ^ p - (r : ℝ) ^ p) * C ≤
        (1 - κ) * ((r : ℝ) + 1) ^ p * A := by
      calc
        _ = (((r : ℝ) + 1) ^ p - ((r : ℝ) + 1) ^ p * highBeta r ^ p) * C := by
          rw [hβpow]
        _ = ((r : ℝ) + 1) ^ p * ((1 - highBeta r ^ p) * C) := by ring
        _ ≤ ((r : ℝ) + 1) ^ p * ((1 - κ) * A) :=
          mul_le_mul_of_nonneg_left henergy (pow_nonneg hn0 p)
        _ = _ := by ring
    have hcon : (r : ℝ) ^ p * B ≤ κ * ((r : ℝ) + 1) ^ p * A := by
      calc
        _ ≤ highAlpha r ^ (p - 1) * highBeta r * ((r : ℝ) + 1) ^ p * A :=
          high_binomial_contraction r k p hr hp1
        _ = _ := by dsimp [κ]; ring
    change (r : ℝ) ^ p * B + (((r : ℝ) + 1) ^ p - (r : ℝ) ^ p) * C ≤
      ((r : ℝ) + 1) ^ p * A
    nlinarith only [hcon, hscaled]








  have strongIncrementPolynomial_coeff_nonneg (r l k : ℕ)
      (hr : 1 ≤ r) (hl : 2 ≤ l) :
      0 ≤ (strongIncrementPolynomial r l).coeff k := by
    clear * - r l k hr hl strongIncrementPolynomial strongIncrementPolynomial_coeff strongIncrementPolynomial_degree low_coefficient_nonneg high_coefficient_nonneg
    by_cases hk : k ≤ 2*r
    · rw [strongIncrementPolynomial_coeff r l k (by omega)]
      by_cases hlow : 3*k ≤ 2*r
      · have h := low_coefficient_nonneg r k l hr hlow hl
        linarith only [h]
      · have hhigh : 2*r ≤ 3*k := by omega
        have h := high_coefficient_nonneg r k l hr hk hhigh hl
        linarith only [h]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        ((strongIncrementPolynomial_degree r l hr (by omega)).trans_lt (by omega : 2*r < k))]

  have strongIncrementPolynomial_eval_nonneg (r l : ℕ) (hr : 1 ≤ r)
      (hl : 2 ≤ l) (x : ℝ) (hx : 0 ≤ x) :
      0 ≤ (strongIncrementPolynomial r l).eval x := by
    clear * - r l hr hl x hx strongIncrementPolynomial strongIncrementPolynomial_coeff_nonneg
    rw [Polynomial.eval_eq_sum_range]
    apply Finset.sum_nonneg
    intro k _
    exact mul_nonneg (strongIncrementPolynomial_coeff_nonneg r l k hr hl) (pow_nonneg hx k)

  have strongIncrementP_nonneg (r l : ℕ) (hr : 1 ≤ r) (hl : 1 ≤ l)
      (a : ℝ) (ha : 0 ≤ a) : 0 ≤ strongIncrementP r l a := by
    clear * - r l hr hl a ha strongIncrementP strongIncrementPolynomial_eval strongIncrementP_one_nonneg strongIncrementPolynomial_eval_nonneg
    by_cases hl1 : l=1
    · subst l
      exact strongIncrementP_one_nonneg r hr a ha
    · have hl2 : 2 ≤ l := by omega
      rw [← strongIncrementPolynomial_eval]
      exact strongIncrementPolynomial_eval_nonneg r l hr hl2 (a^l) (pow_nonneg ha l)







  have unimodal_of_no_recovery (f : ℕ → ℝ) (m : ℕ)
      (h : ∀ i j : ℕ, i < j → j < m → f (i + 1) < f i →
        f (j + 1) ≤ f j) : UnimodalThrough f m := by
    clear * - f m h UnimodalThrough
    classical
    by_cases hex : ∃ i : ℕ, i < m ∧ f (i + 1) < f i
    · let j := Nat.find hex
      have hj : j < m ∧ f (j + 1) < f j := Nat.find_spec hex
      refine ⟨j, hj.1.le, ?_, ?_⟩
      · intro r hr
        by_contra hle
        have hdrop : r < m ∧ f (r + 1) < f r :=
          ⟨hr.trans hj.1, lt_of_not_ge hle⟩
        have hmin : j ≤ r := Nat.find_min' hex hdrop
        exact (not_le_of_gt hr) hmin
      · intro r hjr hrm
        rcases hjr.eq_or_lt with he | he
        · subst r
          exact hj.2.le
        · exact h j r he hrm hj.2
    · refine ⟨m, le_rfl, ?_, ?_⟩
      · intro r hr
        by_contra hle
        exact hex ⟨r, hr, lt_of_not_ge hle⟩
      · intro r hr hrm
        omega












  let denominatorIncrement (l : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
    denominator l a (r + 1) - denominator l a r

  have term_row_mono (r l : ℕ) (a : ℝ) (ha : 0 ≤ a) (i : ℕ) :
      term r l a i ≤ term (r + 1) l a i := by
    clear * - r l a ha i term
    unfold term
    apply pow_le_pow_left₀ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg ha i)
    exact_mod_cast Nat.choose_le_succ r i

  have denominatorIncrement_pos (l : ℕ) (a : ℝ) (ha : 0 < a) (r : ℕ) :
      0 < denominatorIncrement l a r := by
    clear * - l a ha r term denominator term_pos_of_le denominatorIncrement term_row_mono
    apply sub_pos.mpr
    calc
      denominator l a r = ∑ i ∈ Finset.range (r + 1), term r l a i := rfl
      _ ≤ ∑ i ∈ Finset.range (r + 1), term (r + 1) l a i := by
        exact Finset.sum_le_sum (fun i _ => term_row_mono r l a ha.le i)
      _ < (∑ i ∈ Finset.range (r + 1), term (r + 1) l a i) +
          term (r + 1) l a (r + 1) :=
        lt_add_of_pos_right _ (term_pos_of_le (r + 1) l a ha le_rfl)
      _ = denominator l a (r + 1) := by
        symm
        exact Finset.sum_range_succ _ _








  let scaledPrefix (m l : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
    numerator m l a r / (((r : ℝ) + 1) ^ l * term m l a (r + 1))

  let scaledGrowth (l : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
    ((r : ℝ) + 1) ^ l * denominatorIncrement l a r / denominator l a r

  let crossingStatistic (m l : ℕ) (a : ℝ) (r : ℕ) : ℝ :=
    scaledPrefix m l a r * scaledGrowth l a r

  have term_adjacent_scaled (m l : ℕ) (a : ℝ) (i : ℕ) :
      ((i : ℝ) + 1) ^ l * term m l a (i + 1) =
        (a * ((m - i : ℕ) : ℝ)) ^ l * term m l a i := by
    clear * - m l a i term
    have hc : (m.choose (i + 1) : ℝ) * ((i : ℝ) + 1) =
        (m.choose i : ℝ) * ((m - i : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq m i
    unfold term
    rw [← mul_pow, ← mul_pow]
    congr 1
    calc
      ((i : ℝ) + 1) * ((m.choose (i + 1) : ℝ) * a ^ (i + 1)) =
          ((m.choose (i + 1) : ℝ) * ((i : ℝ) + 1)) * (a ^ i * a) := by
        rw [pow_succ]
        ring
      _ = (a * ((m - i : ℕ) : ℝ)) * ((m.choose i : ℝ) * a ^ i) := by
        rw [hc]
        ring

  have term_prefix_shift_bound (m l s : ℕ) (a : ℝ) (ha : 0 ≤ a)
      (i : ℕ) (hi : i < s) :
      (a * ((m - s : ℕ) : ℝ)) ^ l * term m l a i ≤
        (s : ℝ) ^ l * term m l a (i + 1) := by
    clear * - m l s a ha i hi term
    have hnat : m.choose i * (m - s) ≤ s * m.choose (i + 1) := by
      calc
        m.choose i * (m - s) ≤ m.choose i * (m - i) :=
          Nat.mul_le_mul_left _ (by omega)
        _ = m.choose (i + 1) * (i + 1) := (Nat.choose_succ_right_eq m i).symm
        _ ≤ s * m.choose (i + 1) := by
          simpa only [Nat.mul_comm] using
            (Nat.mul_le_mul_left (m.choose (i + 1)) (show i + 1 ≤ s by omega))
    have hc : (m.choose i : ℝ) * ((m - s : ℕ) : ℝ) ≤
        (s : ℝ) * (m.choose (i + 1) : ℝ) := by
      exact_mod_cast hnat
    have hbase :
        (a * ((m - s : ℕ) : ℝ)) * ((m.choose i : ℝ) * a ^ i) ≤
          (s : ℝ) * ((m.choose (i + 1) : ℝ) * a ^ (i + 1)) := by
      calc
        _ = ((m.choose i : ℝ) * ((m - s : ℕ) : ℝ)) * a ^ (i + 1) := by
          rw [pow_succ]
          ring
        _ ≤ ((s : ℝ) * (m.choose (i + 1) : ℝ)) * a ^ (i + 1) :=
          mul_le_mul_of_nonneg_right hc (pow_nonneg ha (i + 1))
        _ = _ := by ring
    have hpow := pow_le_pow_left₀ (by positivity) hbase l
    simpa only [mul_pow, term] using hpow

  have numerator_prefix_shift_bound (m l s : ℕ) (hs : 1 ≤ s)
      (a : ℝ) (ha : 0 ≤ a) :
      (a * ((m - s : ℕ) : ℝ)) ^ l * numerator m l a (s - 1) ≤
        (s : ℝ) ^ l * numerator m l a s := by
    clear * - m l s hs a ha term numerator term_zero term_prefix_shift_bound
    have hsum :
        (a * ((m - s : ℕ) : ℝ)) ^ l * numerator m l a (s - 1) ≤
          (s : ℝ) ^ l * ∑ i ∈ Finset.range s, term m l a (i + 1) := by
      unfold numerator
      rw [Nat.sub_add_cancel hs, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum (fun i hi =>
        term_prefix_shift_bound m l s a ha i (Finset.mem_range.mp hi))
    have hshift : (∑ i ∈ Finset.range s, term m l a (i + 1)) + 1 =
        numerator m l a s := by
      simpa only [numerator, term_zero] using
        (Finset.sum_range_succ' (fun i => term m l a i) s).symm
    exact hsum.trans (mul_le_mul_of_nonneg_left (by linarith [hshift]) (by positivity))

  have scaledPrefix_pos (m l : ℕ) (a : ℝ) (ha : 0 < a) (r : ℕ) (hr : r < m) :
      0 < scaledPrefix m l a r := by
    clear * - m l a ha r hr numerator numerator_ge_one term_pos_of_le scaledPrefix
    have hu := term_pos_of_le m l a ha (show r + 1 ≤ m by omega)
    have hN : 0 < numerator m l a r :=
      lt_of_lt_of_le (by norm_num) (numerator_ge_one m l a ha.le r)
    exact div_pos hN (mul_pos (by positivity) hu)

  have scaledPrefix_succ_le (m l : ℕ) (a : ℝ) (ha : 0 < a)
      (r : ℕ) (hr : r + 1 < m) :
      scaledPrefix m l a r ≤ scaledPrefix m l a (r + 1) := by
    clear * - m l a ha r hr term_pos_of_le scaledPrefix term_adjacent_scaled numerator_prefix_shift_bound
    have hu := term_pos_of_le m l a ha (show r + 1 ≤ m by omega)
    have hv := term_pos_of_le m l a ha (show r + 1 + 1 ≤ m by omega)
    have hprefix := numerator_prefix_shift_bound m l (r + 1) (by omega) a ha.le
    simp only [Nat.add_sub_cancel_right, Nat.cast_add, Nat.cast_one] at hprefix
    have hterm := term_adjacent_scaled m l a (r + 1)
    unfold scaledPrefix
    apply (div_le_div_iff₀ (mul_pos (by positivity) hu)
      (mul_pos (by positivity) hv)).2
    rw [hterm]
    have hmul := mul_le_mul_of_nonneg_right hprefix hu.le
    nlinarith only [hmul]

  have scaledGrowth_pos (l : ℕ) (a : ℝ) (ha : 0 < a) (r : ℕ) :
      0 < scaledGrowth l a r := by
    clear * - l a ha r denominator_pos denominatorIncrement_pos scaledGrowth
    exact div_pos (mul_pos (by positivity) (denominatorIncrement_pos l a ha r))
      (denominator_pos l a ha.le r)

  have scaledGrowth_succ_le (l : ℕ) (a : ℝ) (ha : 0 < a)
      (hP : ∀ r : ℕ, 1 ≤ r → 0 ≤ strongIncrementP r l a) (r : ℕ) :
      scaledGrowth l a r ≤ scaledGrowth l a (r + 1) := by
    clear * - l a ha hP r denominator_pos strongIncrementP denominatorIncrement scaledGrowth
    unfold scaledGrowth
    apply (div_le_div_iff₀ (denominator_pos l a ha.le r)
      (denominator_pos l a ha.le (r + 1))).2
    have hp := hP (r + 1) (by omega)
    unfold strongIncrementP at hp
    unfold denominatorIncrement
    simpa only [Nat.add_sub_cancel_right, Nat.cast_add, Nat.cast_one] using
      (sub_nonneg.mp hp)

  have crossingStatistic_succ_le (m l : ℕ) (a : ℝ) (ha : 0 < a)
      (hP : ∀ r : ℕ, 1 ≤ r → 0 ≤ strongIncrementP r l a)
      (r : ℕ) (hr : r + 1 < m) :
      crossingStatistic m l a r ≤ crossingStatistic m l a (r + 1) := by
    clear * - m l a ha hP r hr strongIncrementP crossingStatistic scaledPrefix_pos scaledPrefix_succ_le scaledGrowth_pos scaledGrowth_succ_le
    exact mul_le_mul (scaledPrefix_succ_le m l a ha r hr)
      (scaledGrowth_succ_le l a ha hP r) (scaledGrowth_pos l a ha r).le
      (scaledPrefix_pos m l a ha (r + 1) hr).le

  have crossingStatistic_eq (m l : ℕ) (a : ℝ) (ha : 0 < a)
      (r : ℕ) (hr : r < m) :
      crossingStatistic m l a r =
        numerator m l a r * denominatorIncrement l a r /
          (denominator l a r * term m l a (r + 1)) := by
    clear * - m l a ha r hr term numerator denominator denominator_pos term_pos_of_le denominatorIncrement scaledPrefix scaledGrowth crossingStatistic
    have hu := (term_pos_of_le m l a ha (show r + 1 ≤ m by omega)).ne'
    have hd := (denominator_pos l a ha.le r).ne'
    have hc : ((r : ℝ) + 1) ^ l ≠ 0 := by positivity
    unfold crossingStatistic scaledPrefix scaledGrowth
    field_simp [hu, hd, hc]

  have ratio_drop_iff_crossingStatistic (m l : ℕ) (a : ℝ) (ha : 0 < a)
      (r : ℕ) (hr : r < m) :
      ratio m l a (r + 1) < ratio m l a r ↔ 1 < crossingStatistic m l a r := by
    clear * - m l a ha r hr ratio denominator_pos term_pos_of_le numerator_succ denominatorIncrement crossingStatistic crossingStatistic_eq
    have hu := term_pos_of_le m l a ha (show r + 1 ≤ m by omega)
    have hd := denominator_pos l a ha.le r
    have he := denominator_pos l a ha.le (r + 1)
    rw [crossingStatistic_eq m l a ha r hr]
    simp only [ratio]
    rw [numerator_succ, div_lt_div_iff₀ he hd,
      lt_div_iff₀ (mul_pos hd hu)]
    unfold denominatorIncrement
    constructor <;> intro h <;> nlinarith

  have sufficient_interval_mono (g : ℕ → ℝ) (hi : ℕ)
      (hstep : ∀ r : ℕ, r < hi → g r ≤ g (r + 1))
      {i j : ℕ} (hij : i ≤ j) (hj : j ≤ hi) : g i ≤ g j := by
    clear * - g hi hstep i j hij hj
    revert hj
    induction j, hij using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ j hij ih =>
        intro hj
        exact (ih (by omega)).trans (hstep j (by omega))

  have ratio_unimodal_of_strongIncrementP (m l : ℕ) (a : ℝ) (ha : 0 < a)
      (hP : ∀ r : ℕ, 1 ≤ r → 0 ≤ strongIncrementP r l a) :
      UnimodalThrough (ratio m l a) m := by
    clear * - m l a ha hP ratio UnimodalThrough strongIncrementP unimodal_of_no_recovery crossingStatistic crossingStatistic_succ_le ratio_drop_iff_crossingStatistic sufficient_interval_mono
    apply unimodal_of_no_recovery (ratio m l a) m
    intro i j hij hjm hdrop
    have hi : i < m := hij.trans hjm
    have hKi : 1 < crossingStatistic m l a i :=
      (ratio_drop_iff_crossingStatistic m l a ha i hi).mp hdrop
    have hKij : crossingStatistic m l a i ≤ crossingStatistic m l a j :=
      sufficient_interval_mono (crossingStatistic m l a) (m - 1)
        (fun r hr => crossingStatistic_succ_le m l a ha hP r (by omega))
        hij.le (by omega)
    exact ((ratio_drop_iff_crossingStatistic m l a ha j hjm).mpr (hKi.trans_le hKij)).le

  have conjectureA_of_strongIncrementP
      (hP : ∀ l : ℕ, 1 ≤ l → ∀ a : ℝ, 0 < a → ∀ r : ℕ, 1 ≤ r →
        0 ≤ strongIncrementP r l a) : ConjectureA := by
    clear * - hP ConjectureA strongIncrementP ratio_unimodal_of_strongIncrementP
    intro m l _ hl a ha
    exact ratio_unimodal_of_strongIncrementP m l a ha (hP l hl a ha)







  have byun_poznanovic_conjecture_a : ConjectureA := by
    clear * - ConjectureA strongIncrementP_nonneg conjectureA_of_strongIncrementP
    apply conjectureA_of_strongIncrementP
    intro l hl a ha r hr
    exact strongIncrementP_nonneg r l hr hl a ha.le
  intro m l hm hl a ha
  obtain ⟨j, hj, h1, h2⟩ := byun_poznanovic_conjecture_a m l hm (by omega) a ha
  exact ⟨j, hj, h1, h2⟩

-- The merged base inequality for right-tail descent, wispiANt.
set_option maxHeartbeats 20000000 in
private theorem merged_descent_base :
    ∀ l a m : ℕ, 0 < l → 0 < a → 2 ≤ m →
  ((a * m + a + 2) / (2 * a + 1) + 3) ^ l *
      ∑ i ∈ Finset.range ((a * m + a + 2) / (2 * a + 1) + 3), (m.choose i * a ^ i) ^ l <
    ((1 + a) * ((a * m + a + 2) / (2 * a + 1) + 2)) ^ l *
      ∑ i ∈ Finset.range ((a * m + a + 2) / (2 * a + 1) + 2), (m.choose i * a ^ i) ^ l := by
  /-
  # The base inequality of arxiv-2604.14639.R1.H3.R2 (step H1), for every l, a, m

  With t i = C(m,i) a^i, N r = sum over i <= r of (t i)^l, c = (a*m+a+2)/(2*a+1), r = c+1 and
  g = (1+a)(r+1)/(r+2), the claim is N r * (g^l - 1) > (t (r+1))^l.

  Main regime. Put sig j = t j / t (j+1) = (j+1)/(a(m-j)) and eta j = sig j^l / (1 - sig j^l).
  * `eta_convex`: j -> eta j is midpoint convex while sig < 1 (sig is a convex Moebius function
    of j, x -> x^l is convex, w -> w/(1-w) is convex and increasing).
  * `inv_bound`: by induction on r, t(r+1)^l * eta r <= N r * (1 + eta (r+1) - eta r).
  * `cf_of_Ck`, `base_frac_k`: with X = t(r+1)/t r and Y = t(r+2)/t(r+1), if 1 < Y < X < g and
    X - Y < (Y^k - 1)(g - X), then the claim holds for every l >= k.
  * `c1_regime`, `c1_regime_small`: the case k = 1 is a polynomial inequality, proved for
    (a = 1, m >= 66), (a >= 2, m >= 17) and (a >= 9, 5 <= m <= 16).

  Small cases. m <= 3 is `base_triv` and m = 4 is `base_four`. The remaining 145 pairs
  (a = 1, 5 <= m <= 65) and (2 <= a <= 8, 5 <= m <= 16) are the generated lemmas `res_a_m`:
  either the same criterion with k <= 5, or `base_Bk` (t(r+1)^k + t r^k <= (g t r)^k with k <= 2),
  and the finitely many exponents l < k by direct evaluation.

  No case is cited from the literature: a = l = 1 (Glasby-Paseman) is covered by the same proof.
  -/


  let T (m l a i : ℕ) : ℝ := ((m.choose i : ℝ) * (a : ℝ) ^ i) ^ l

  let N (m l a r : ℕ) : ℝ := ∑ i ∈ Finset.range (r + 1), T m l a i

  let sig (a m j : ℕ) : ℝ := ((j : ℝ) + 1) / ((a : ℝ) * ((m : ℝ) - j))

  let eta (a m l j : ℕ) : ℝ := sig a m j ^ l / (1 - sig a m j ^ l)

  have sig_pos (a m j : ℕ) (ha : 0 < a) (hj : j < m) : 0 < sig a m j := by
    clear * - a m j ha hj sig
    unfold sig
    have h1 : (0 : ℝ) < a := by exact_mod_cast ha
    have h2 : (j : ℝ) < m := by exact_mod_cast hj
    exact div_pos (by positivity) (mul_pos h1 (by linarith))

  have sig_lt_succ (a m j : ℕ) (ha : 0 < a) (hj : j + 1 < m) :
      sig a m j < sig a m (j + 1) := by
    clear * - a m j ha hj sig
    unfold sig
    have h1 : (0 : ℝ) < a := by exact_mod_cast ha
    have h2 : (j : ℝ) + 1 < m := by exact_mod_cast hj
    push_cast
    rw [div_lt_div_iff₀ (mul_pos h1 (by linarith)) (mul_pos h1 (by linarith))]
    nlinarith [mul_pos h1 (by linarith : (0 : ℝ) < m)]

  have sig_mid (a m j : ℕ) (ha : 0 < a) (hj : j + 2 < m) :
      2 * sig a m (j + 1) ≤ sig a m j + sig a m (j + 2) := by
    clear * - a m j ha hj sig
    have h1 : (0 : ℝ) < a := by exact_mod_cast ha
    have h2 : (j : ℝ) + 2 < m := by exact_mod_cast hj
    have d0 : (0 : ℝ) < (m : ℝ) - j := by linarith
    have d1 : (0 : ℝ) < (m : ℝ) - (j + 1) := by linarith
    have d2 : (0 : ℝ) < (m : ℝ) - (j + 2) := by linarith
    have key : sig a m j + sig a m (j + 2) - 2 * sig a m (j + 1) =
        (2 * (m : ℝ) + 2) / (a * ((m : ℝ) - j) * ((m : ℝ) - (j + 1)) * ((m : ℝ) - (j + 2))) := by
      unfold sig
      push_cast
      field_simp
      ring
    have hpos : 0 ≤ (2 * (m : ℝ) + 2) /
        (a * ((m : ℝ) - j) * ((m : ℝ) - (j + 1)) * ((m : ℝ) - (j + 2))) := by
      apply div_nonneg (by positivity)
      exact (mul_pos (mul_pos (mul_pos h1 d0) d1) d2).le
    linarith

  have psi_mid (w0 w1 w2 : ℝ) (h0 : w0 < 1) (h2 : w2 < 1) (h : w1 ≤ (w0 + w2) / 2) :
      2 * (w1 / (1 - w1)) ≤ w0 / (1 - w0) + w2 / (1 - w2) := by
    clear * - w0 w1 w2 h0 h2 h
    have hp : 0 < 1 - w0 := by linarith
    have hq : 0 < 1 - w2 := by linarith
    have ht : 0 < 1 - w1 := by linarith
    have e : ∀ w : ℝ, 0 < 1 - w → w / (1 - w) = 1 / (1 - w) - 1 := by
      intro w hw
      field_simp
      ring
    rw [e w0 hp, e w1 ht, e w2 hq]
    have k1 : 1 / (1 - w1) ≤ 2 / ((1 - w0) + (1 - w2)) := by
      rw [div_le_div_iff₀ ht (by linarith)]
      linarith
    have k2 : 4 / ((1 - w0) + (1 - w2)) ≤ 1 / (1 - w0) + 1 / (1 - w2) := by
      rw [div_add_div _ _ hp.ne' hq.ne', div_le_div_iff₀ (by linarith) (mul_pos hp hq)]
      nlinarith [sq_nonneg ((1 - w0) - (1 - w2))]
    have k3 : 2 / ((1 - w0) + (1 - w2)) * 2 = 4 / ((1 - w0) + (1 - w2)) := by ring
    linarith

  have eta_convex (a m l j : ℕ) (hl : 0 < l) (ha : 0 < a) (hj : j + 2 < m)
      (hs : sig a m (j + 2) < 1) :
      2 * eta a m l (j + 1) ≤ eta a m l j + eta a m l (j + 2) := by
    clear * - a m l j hl ha hj hs sig eta sig_pos sig_lt_succ sig_mid psi_mid
    have p0 := sig_pos a m j ha (by omega)
    have p1 := sig_pos a m (j + 1) ha (by omega)
    have p2 := sig_pos a m (j + 2) ha (by omega)
    have l01 := sig_lt_succ a m j ha (by omega)
    have l12 := sig_lt_succ a m (j + 1) ha (by omega)
    have hmid := sig_mid a m j ha hj
    have hl0 : l ≠ 0 := by omega
    unfold eta
    apply psi_mid
    · exact pow_lt_one₀ p0.le (by linarith) hl0
    · exact pow_lt_one₀ p2.le hs hl0
    · have h := (convexOn_pow l).2 (Set.mem_Ici.2 p0.le) (Set.mem_Ici.2 p2.le)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
      simp only [smul_eq_mul] at h
      have h' : sig a m (j + 1) ^ l ≤ (1 / 2 * sig a m j + 1 / 2 * sig a m (j + 2)) ^ l :=
        pow_le_pow_left₀ p1.le (by linarith) l
      linarith

  have T_step (a m l j : ℕ) (ha : 0 < a) (hj : j < m) :
      T m l a (j + 1) * sig a m j ^ l = T m l a j := by
    clear * - a m l j ha hj T sig
    have h1 : (0 : ℝ) < a := by exact_mod_cast ha
    have h2 : (j : ℝ) < m := by exact_mod_cast hj
    have hc : ((m.choose (j + 1) : ℕ) : ℝ) * ((j : ℝ) + 1) = (m.choose j : ℝ) * ((m : ℝ) - j) := by
      have := Nat.choose_succ_right_eq m j
      rw [← Nat.cast_sub hj.le]
      exact_mod_cast this
    unfold T sig
    rw [← mul_pow]
    congr 1
    rw [mul_div_assoc', div_eq_iff (mul_pos h1 (by linarith)).ne']
    linear_combination (a : ℝ) ^ (j + 1) * hc

  have T_pos (a m l j : ℕ) (ha : 0 < a) (hj : j ≤ m) : 0 < T m l a j := by
    clear * - a m l j ha hj T
    unfold T
    have h1 : (0 : ℝ) < a := by exact_mod_cast ha
    have h2 : (0 : ℝ) < (m.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
    positivity

  have N_pos (a m l r : ℕ) (ha : 0 < a) : 0 < N m l a r := by
    clear * - a m l r ha T N
    unfold N
    have h1 : (0 : ℝ) < a := by exact_mod_cast ha
    have hnn : ∀ i ∈ Finset.range (r + 1), 0 ≤ T m l a i := by
      intro i _; unfold T; positivity
    have h0 : T m l a 0 ≤ ∑ i ∈ Finset.range (r + 1), T m l a i :=
      Finset.single_le_sum hnn (by simp)
    have : T m l a 0 = 1 := by simp [T]
    linarith

  have T_eta (a m l j : ℕ) (hl : 0 < l) (ha : 0 < a) (hj : j < m) (hs : sig a m j < 1) :
      T m l a (j + 1) * eta a m l j = T m l a j * (1 + eta a m l j) := by
    clear * - a m l j hl ha hj hs T sig eta sig_pos T_step
    have p := sig_pos a m j ha hj
    have hu : sig a m j ^ l < 1 := pow_lt_one₀ p.le hs (by omega)
    have hstep := T_step a m l j ha hj
    unfold eta
    have hne : (1 : ℝ) - sig a m j ^ l ≠ 0 := by linarith
    have e1 : 1 + sig a m j ^ l / (1 - sig a m j ^ l) = 1 / (1 - sig a m j ^ l) := by
      field_simp
      ring
    rw [e1, ← mul_div_assoc, hstep]
    ring

  have eta_mono (a m l j : ℕ) (hl : 0 < l) (ha : 0 < a) (hj : j + 1 < m)
      (hs : sig a m (j + 1) < 1) : eta a m l j ≤ eta a m l (j + 1) := by
    clear * - a m l j hl ha hj hs sig eta sig_pos sig_lt_succ
    have p0 := sig_pos a m j ha (by omega)
    have l01 := sig_lt_succ a m j ha hj
    have hl0 : l ≠ 0 := by omega
    have hu : sig a m j ^ l ≤ sig a m (j + 1) ^ l := pow_le_pow_left₀ p0.le l01.le l
    have hv : sig a m (j + 1) ^ l < 1 := pow_lt_one₀ (by linarith) hs hl0
    have hu0 : 0 ≤ sig a m j ^ l := by positivity
    unfold eta
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

  have inv_bound (a m l : ℕ) (hl : 0 < l) (ha : 0 < a) :
      ∀ r : ℕ, r + 1 < m → sig a m (r + 1) < 1 →
        T m l a (r + 1) * eta a m l r ≤ N m l a r * (1 + eta a m l (r + 1) - eta a m l r) := by
    clear * - a m l hl ha T N sig eta sig_pos sig_lt_succ eta_convex T_pos N_pos T_eta eta_mono
    intro r
    induction r with
    | zero =>
      intro hm hs
      have p0 := sig_pos a m 0 ha (by omega)
      have l01 := sig_lt_succ a m 0 ha hm
      have hs0 : sig a m 0 < 1 := by linarith
      rw [T_eta a m l 0 hl ha (by omega) hs0]
      have hN : N m l a 0 = 1 := by simp [N, T]
      have hT : T m l a 0 = 1 := by simp [T]
      rw [hN, hT]
      have hl0 : l ≠ 0 := by omega
      have h2 : 2 * sig a m 0 ≤ sig a m (0 + 1) := by
        have h1 : (0 : ℝ) < a := by exact_mod_cast ha
        have hm' : (1 : ℝ) < m := by exact_mod_cast hm
        unfold sig
        push_cast
        rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos h1 (by linarith)) (mul_pos h1 (by linarith))]
        nlinarith
      have hu0 : 0 ≤ sig a m 0 ^ l := by positivity
      have hv : sig a m (0 + 1) ^ l < 1 := pow_lt_one₀ (by linarith) hs hl0
      have huv : 2 * sig a m 0 ^ l ≤ sig a m (0 + 1) ^ l := by
        have a1 : (2 * sig a m 0) ^ l ≤ sig a m (0 + 1) ^ l := pow_le_pow_left₀ (by linarith) h2 l
        have a2 : (2 : ℝ) ≤ 2 ^ l := by
          calc (2 : ℝ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) (by omega)
        rw [mul_pow] at a1
        nlinarith
      have hu1 : sig a m 0 ^ l < 1 := by linarith
      have key : 2 * eta a m l 0 ≤ eta a m l (0 + 1) := by
        unfold eta
        rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith [mul_nonneg hu0 (by linarith : (0 : ℝ) ≤ sig a m (0 + 1) ^ l)]
      linarith
    | succ r ih =>
      intro hm hs
      have l12 := sig_lt_succ a m (r + 1) ha hm
      have hs1 : sig a m (r + 1) < 1 := by linarith
      have ih' := ih (by omega) hs1
      have hconv := eta_convex a m l r hl ha hm hs
      have hmono := eta_mono a m l r hl ha (by omega) hs1
      rw [T_eta a m l (r + 1) hl ha (by omega) hs1]
      have hN : N m l a (r + 1) = N m l a r + T m l a (r + 1) := by
        unfold N
        rw [Finset.sum_range_succ]
      have hNp := N_pos a m l (r + 1) ha
      have hTp := T_pos a m l (r + 1) ha (by omega)
      have e1 : N m l a (r + 1) * (1 + eta a m l (r + 1) - eta a m l r) ≤
          N m l a (r + 1) * (1 + eta a m l (r + 1 + 1) - eta a m l (r + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hNp.le
      have e2 : N m l a (r + 1) * (1 + eta a m l (r + 1) - eta a m l r) =
          N m l a r * (1 + eta a m l (r + 1) - eta a m l r) +
            T m l a (r + 1) * (1 + eta a m l (r + 1) - eta a m l r) := by
        rw [hN]; ring
      nlinarith

  have geom_le (x y x' y' : ℝ) (l : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxx : x ≤ x') (hyy : y ≤ y') :
      ∑ i ∈ Finset.range l, x ^ i * y ^ (l - 1 - i) ≤ ∑ i ∈ Finset.range l, x' ^ i * y' ^ (l - 1 - i) := by
    clear * - x y x' y' l hx hy hxx hyy
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul (pow_le_pow_left₀ hx hxx i) (pow_le_pow_left₀ hy hyy _) (pow_nonneg hy _)
      (pow_nonneg (hx.trans hxx) _)

  have pow_sub_eq (x y : ℝ) (l : ℕ) :
      x ^ l - y ^ l = (∑ i ∈ Finset.range l, x ^ i * y ^ (l - 1 - i)) * (x - y) :=
    ((Commute.all x y).geom_sum₂_mul l).symm

  have cf_key (g X Y : ℝ) (l : ℕ) (hl : 0 < l) (hY : 1 < Y) (hXY : Y < X) (hgX : X < g)
      (h : X - Y < (Y - 1) * (g - X)) :
      X ^ l - Y ^ l < (Y ^ l - 1) * (g ^ l - X ^ l) := by
    clear * - g X Y l hl hY hXY hgX h geom_le pow_sub_eq
    have hX0 : 0 < X := by linarith
    have hS : 0 < ∑ i ∈ Finset.range l, X ^ i * X ^ (l - 1 - i) := by
      apply Finset.sum_pos
      · intro i _; positivity
      · exact Finset.nonempty_range_iff.2 (by omega)
    have h1 : X ^ l - Y ^ l ≤ (∑ i ∈ Finset.range l, X ^ i * X ^ (l - 1 - i)) * (X - Y) := by
      rw [pow_sub_eq]
      exact mul_le_mul_of_nonneg_right
        (geom_le X Y X X l hX0.le (by linarith) le_rfl hXY.le) (by linarith)
    have h2 : (∑ i ∈ Finset.range l, X ^ i * X ^ (l - 1 - i)) * (g - X) ≤ g ^ l - X ^ l := by
      rw [pow_sub_eq]
      exact mul_le_mul_of_nonneg_right
        (geom_le X X g X l hX0.le hX0.le hgX.le le_rfl) (by linarith)
    have h3 : Y - 1 ≤ Y ^ l - 1 := by
      have := le_self_pow₀ hY.le (show l ≠ 0 by omega)
      linarith
    have h4 : (Y - 1) * (g ^ l - X ^ l) ≤ (Y ^ l - 1) * (g ^ l - X ^ l) :=
      mul_le_mul_of_nonneg_right h3 (by nlinarith)
    have h5 : (Y - 1) * ((∑ i ∈ Finset.range l, X ^ i * X ^ (l - 1 - i)) * (g - X)) ≤
        (Y - 1) * (g ^ l - X ^ l) := mul_le_mul_of_nonneg_left h2 (by linarith)
    nlinarith

  have cf_of_C1 (g X Y : ℝ) (l : ℕ) (hl : 0 < l) (hY : 1 < Y) (hXY : Y < X) (hgX : X < g)
      (h : X - Y < (Y - 1) * (g - X)) :
      1 - (1 / X) ^ l < (g / X) ^ l * (1 - (1 / Y) ^ l) := by
    clear * - g X Y l hl hY hXY hgX h cf_key
    have key := cf_key g X Y l hl hY hXY hgX h
    have hX0 : 0 < X := by linarith
    have hY0 : 0 < Y := by linarith
    have hA : 0 < X ^ l := by positivity
    have hB : 0 < Y ^ l := by positivity
    have e : (g / X) ^ l * (1 - (1 / Y) ^ l) - (1 - (1 / X) ^ l) =
        ((Y ^ l - 1) * (g ^ l - X ^ l) - (X ^ l - Y ^ l)) / (X ^ l * Y ^ l) := by
      rw [div_pow, div_pow, div_pow, one_pow]
      field_simp
      ring
    have hpos : 0 < ((Y ^ l - 1) * (g ^ l - X ^ l) - (X ^ l - Y ^ l)) / (X ^ l * Y ^ l) :=
      div_pos (by linarith) (mul_pos hA hB)
    linarith

  have base_of_inv (a m l r : ℕ) (g : ℝ) (hl : 0 < l) (ha : 0 < a) (hr : r + 1 < m)
      (hs : sig a m (r + 1) < 1)
      (hinv : T m l a (r + 1) * eta a m l r ≤ N m l a r * (1 + eta a m l (r + 1) - eta a m l r))
      (hcf : 1 - sig a m r ^ l < (g * sig a m r) ^ l * (1 - sig a m (r + 1) ^ l)) :
      T m l a (r + 1) < N m l a r * (g ^ l - 1) := by
    clear * - a m l r g hl ha hr hs hinv hcf T N sig eta sig_pos sig_lt_succ T_pos N_pos eta_mono
    have p0 := sig_pos a m r ha (by omega)
    have l01 := sig_lt_succ a m r ha hr
    have hl0 : l ≠ 0 := by omega
    have hu0 : 0 < sig a m r ^ l := by positivity
    have hu1 : sig a m r ^ l < 1 := pow_lt_one₀ p0.le (by linarith) hl0
    have hv1 : sig a m (r + 1) ^ l < 1 := pow_lt_one₀ (by linarith) hs hl0
    have hmono := eta_mono a m l r hl ha hr hs
    have hNp := N_pos a m l r ha
    have hTp := T_pos a m l (r + 1) ha (by omega)
    have he0 : 0 < eta a m l r := by
      unfold eta
      exact div_pos hu0 (by linarith)
    -- 1 + eta (r+1) < g^l * eta r
    have hlt : 1 + eta a m l (r + 1) < g ^ l * eta a m l r := by
      have e1 : 1 + eta a m l (r + 1) = 1 / (1 - sig a m (r + 1) ^ l) := by
        unfold eta
        have hne : (1 : ℝ) - sig a m (r + 1) ^ l ≠ 0 := by linarith
        field_simp
        ring
      have e2 : g ^ l * eta a m l r = (g * sig a m r) ^ l / (1 - sig a m r ^ l) := by
        unfold eta
        rw [mul_pow]
        ring
      rw [e1, e2, div_lt_div_iff₀ (by linarith) (by linarith)]
      linarith
    have hfin : T m l a (r + 1) * eta a m l r < N m l a r * (g ^ l - 1) * eta a m l r := by
      have : N m l a r * (1 + eta a m l (r + 1) - eta a m l r) <
          N m l a r * ((g ^ l - 1) * eta a m l r) :=
        mul_lt_mul_of_pos_left (by linarith) hNp
      nlinarith
    exact lt_of_mul_lt_mul_right hfin he0.le

  have base_nat (a m l r : ℕ)
      (h : T m l a (r + 1) < N m l a r * ((((1 : ℝ) + a) * ((r : ℝ) + 1) / ((r : ℝ) + 2)) ^ l - 1)) :
      (r + 2) ^ l * ∑ i ∈ Finset.range (r + 2), (m.choose i * a ^ i) ^ l
        < ((1 + a) * (r + 1)) ^ l * ∑ i ∈ Finset.range (r + 1), (m.choose i * a ^ i) ^ l := by
    clear * - a m l r h T N
    have hpos : (0 : ℝ) < ((r : ℝ) + 2) ^ l := by positivity
    have hreal : ((r : ℝ) + 2) ^ l * (N m l a r + T m l a (r + 1)) <
        (((1 : ℝ) + a) * ((r : ℝ) + 1)) ^ l * N m l a r := by
      have h' : N m l a r + T m l a (r + 1) <
          N m l a r * (((1 : ℝ) + a) * ((r : ℝ) + 1) / ((r : ℝ) + 2)) ^ l := by linarith
      rw [div_pow] at h'
      have h'' := mul_lt_mul_of_pos_left h' hpos
      have e : ((r : ℝ) + 2) ^ l * (N m l a r * ((((1 : ℝ) + a) * ((r : ℝ) + 1)) ^ l /
          ((r : ℝ) + 2) ^ l)) = (((1 : ℝ) + a) * ((r : ℝ) + 1)) ^ l * N m l a r := by
        field_simp
      linarith
    have hsum : N m l a r + T m l a (r + 1) = N m l a (r + 1) := by
      unfold N
      exact (Finset.sum_range_succ (fun i => T m l a i) (r + 1)).symm
    rw [hsum] at hreal
    unfold N T at hreal
    exact_mod_cast hreal

  have c1_F0 (a r : ℝ) (ha : 2 ≤ a) (hr : 9 ≤ r) :
      1 ≤ (a * r - 4 * a - 5) * ((a + 1) * (3 * r + 7)) - (r + 2) * ((2 * a + 1) * r - 2 * a - 3) := by
    clear * - a r ha hr
    obtain ⟨α, rfl⟩ : ∃ α, a = 2 + α := ⟨a - 2, by ring⟩
    obtain ⟨ρ, rfl⟩ : ∃ ρ, r = 9 + ρ := ⟨r - 9, by ring⟩
    have hα : 0 ≤ α := by linarith
    have hρ : 0 ≤ ρ := by linarith
    nlinarith [mul_nonneg hα hρ, mul_nonneg (mul_nonneg hα hα) hρ, mul_nonneg hα (mul_nonneg hρ hρ),
      mul_nonneg (mul_nonneg hα hα) (mul_nonneg hρ hρ), mul_nonneg hα hα, mul_nonneg hρ hρ]

  have c1_F2 (a r : ℝ) (ha : 2 ≤ a) (hr : 9 ≤ r) :
      1 ≤ (a * r - 2 * a - 5) * ((a + 1) * (3 * r + 7) - 2 * a * (r + 2)) -
        (r + 2) * ((2 * a + 1) * r - 3) := by
    clear * - a r ha hr
    obtain ⟨α, rfl⟩ : ∃ α, a = 2 + α := ⟨a - 2, by ring⟩
    obtain ⟨ρ, rfl⟩ : ∃ ρ, r = 9 + ρ := ⟨r - 9, by ring⟩
    have hα : 0 ≤ α := by linarith
    have hρ : 0 ≤ ρ := by linarith
    nlinarith [mul_nonneg hα hρ, mul_nonneg (mul_nonneg hα hα) hρ, mul_nonneg hα (mul_nonneg hρ hρ),
      mul_nonneg (mul_nonneg hα hα) (mul_nonneg hρ hρ), mul_nonneg hα hα, mul_nonneg hρ hρ]

  have c1_poly (a r s : ℝ) (ha : 2 ≤ a) (hr : 9 ≤ r) (hs0 : 0 ≤ s) (hs : s ≤ 2 * a) :
      (r + 2) * ((2 * a + 1) * r - 2 * a - 3 + s) <
        (a * r - 4 * a - 5 + s) * ((a + 1) * (3 * r + 7) - s * (r + 2)) := by
    clear * - a r s ha hr hs0 hs c1_F0 c1_F2
    have h0 := c1_F0 a r ha hr
    have h2 := c1_F2 a r ha hr
    have id : 2 * a * ((a * r - 4 * a - 5 + s) * ((a + 1) * (3 * r + 7) - s * (r + 2)) -
        (r + 2) * ((2 * a + 1) * r - 2 * a - 3 + s)) =
        (2 * a - s) * ((a * r - 4 * a - 5) * ((a + 1) * (3 * r + 7)) -
          (r + 2) * ((2 * a + 1) * r - 2 * a - 3)) +
        s * ((a * r - 2 * a - 5) * ((a + 1) * (3 * r + 7) - 2 * a * (r + 2)) -
          (r + 2) * ((2 * a + 1) * r - 3)) +
        2 * a * (r + 2) * s * (2 * a - s) := by ring
    have p1 := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * a - s) (by linarith : (0 : ℝ) ≤
      (a * r - 4 * a - 5) * ((a + 1) * (3 * r + 7)) - (r + 2) * ((2 * a + 1) * r - 2 * a - 3) - 1)
    have p2 := mul_nonneg hs0 (by linarith : (0 : ℝ) ≤
      (a * r - 2 * a - 5) * ((a + 1) * (3 * r + 7) - 2 * a * (r + 2)) -
        (r + 2) * ((2 * a + 1) * r - 3) - 1)
    have p3 : 0 ≤ 2 * a * (r + 2) * s * (2 * a - s) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hs0) (by linarith)
    have big : 2 * a ≤ 2 * a * ((a * r - 4 * a - 5 + s) * ((a + 1) * (3 * r + 7) - s * (r + 2)) -
        (r + 2) * ((2 * a + 1) * r - 2 * a - 3 + s)) := by
      rw [id]; nlinarith
    have ha0 : (0 : ℝ) < 2 * a := by linarith
    have := le_of_mul_le_mul_left (by linarith : 2 * a * 1 ≤ 2 * a *
      ((a * r - 4 * a - 5 + s) * ((a + 1) * (3 * r + 7) - s * (r + 2)) -
        (r + 2) * ((2 * a + 1) * r - 2 * a - 3 + s))) ha0
    linarith

  have c1_frac (a r P : ℝ) (ha : 0 < a) (hr : 0 ≤ r) (hE1 : r + 2 < P - a)
      (hE2 : P * (r + 2) < (1 + a) * (r + 1) ^ 2)
      (hF : (P + a * (r + 1)) * (r + 2) <
        (P - a - (r + 2)) * ((1 + a) * (r + 1) ^ 2 - P * (r + 2))) :
      1 < (P - a) / (r + 2) ∧ (P - a) / (r + 2) < P / (r + 1) ∧
      P / (r + 1) < (1 + a) * (r + 1) / (r + 2) ∧
      P / (r + 1) - (P - a) / (r + 2) <
        ((P - a) / (r + 2) - 1) * ((1 + a) * (r + 1) / (r + 2) - P / (r + 1)) := by
    clear * - a r P ha hr hE1 hE2 hF
    have h1 : 0 < r + 1 := by linarith
    have h2 : 0 < r + 2 := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [lt_div_iff₀ h2]; linarith
    · rw [div_lt_div_iff₀ h2 h1]; nlinarith
    · rw [div_lt_div_iff₀ h1 h2]; nlinarith
    · have e : ((P - a) / (r + 2) - 1) * ((1 + a) * (r + 1) / (r + 2) - P / (r + 1)) -
          (P / (r + 1) - (P - a) / (r + 2)) =
          ((P - a - (r + 2)) * ((1 + a) * (r + 1) ^ 2 - P * (r + 2)) -
            (P + a * (r + 1)) * (r + 2)) / ((r + 1) * (r + 2) ^ 2) := by
        field_simp
        ring
      have hpos : 0 < ((P - a - (r + 2)) * ((1 + a) * (r + 1) ^ 2 - P * (r + 2)) -
          (P + a * (r + 1)) * (r + 2)) / ((r + 1) * (r + 2) ^ 2) :=
        div_pos (by linarith) (by positivity)
      linarith

  /- The polynomial facts in the good regime, in terms of the division data. -/
  have c1_regime (a m c s : ℕ) (hdm : (2 * a + 1) * c + s = a * m + a + 2) (hs : s < 2 * a + 1)
      (hgood : (a = 1 ∧ 66 ≤ m) ∨ (2 ≤ a ∧ 17 ≤ m)) :
      (0 : ℝ) < (a : ℝ) * ((c : ℝ) + 1) - 4 * a - 5 + s ∧
      ((c : ℝ) + 1 + 2) * ((2 * (a : ℝ) + 1) * ((c : ℝ) + 1) - 2 * a - 3 + s) <
        ((a : ℝ) * ((c : ℝ) + 1) - 4 * a - 5 + s) *
          (((a : ℝ) + 1) * (3 * ((c : ℝ) + 1) + 7) - s * ((c : ℝ) + 1 + 2)) := by
    clear * - a m c s hdm hs hgood c1_poly
    rcases hgood with ⟨rfl, hm⟩ | ⟨ha, hm⟩
    · have hc : 23 ≤ c := by omega
      have hcR : (23 : ℝ) ≤ c := by exact_mod_cast hc
      have hs3 : s = 0 ∨ s = 1 ∨ s = 2 := by omega
      rcases hs3 with rfl | rfl | rfl <;> push_cast <;> constructor <;> nlinarith
    · have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
      have hsR : (s : ℝ) ≤ 2 * a := by
        have : s ≤ 2 * a := by omega
        exact_mod_cast this
      have hs0 : (0 : ℝ) ≤ s := by positivity
      by_cases hc8 : 8 ≤ c
      · have hcR : (8 : ℝ) ≤ c := by exact_mod_cast hc8
        constructor
        · nlinarith
        · have := c1_poly (a : ℝ) ((c : ℝ) + 1) s haR (by linarith) hs0 hsR
          linarith
      · -- c ≤ 7 forces a = 2, c = 7, s ∈ {3, 4}
        have hc7 : c ≤ 7 := by omega
        have h1 : (2 * a + 1) * c ≤ (2 * a + 1) * 7 := Nat.mul_le_mul_left _ hc7
        have h2 : a * 17 ≤ a * m := Nat.mul_le_mul_left _ hm
        have ha2 : a = 2 := by nlinarith
        subst ha2
        have hc' : c = 7 := by omega
        subst hc'
        have hs34 : s = 3 ∨ s = 4 := by omega
        rcases hs34 with rfl | rfl <;> push_cast <;> constructor <;> norm_num

  have base_good (l a m c s r : ℕ) (hl : 0 < l) (ha : 0 < a)
      (hdm : (2 * a + 1) * c + s = a * m + a + 2) (hs : s < 2 * a + 1) (hr : r = c + 1)
      (hE1 : (0 : ℝ) < (a : ℝ) * ((c : ℝ) + 1) - 4 * a - 5 + s)
      (hF : ((c : ℝ) + 1 + 2) * ((2 * (a : ℝ) + 1) * ((c : ℝ) + 1) - 2 * a - 3 + s) <
        ((a : ℝ) * ((c : ℝ) + 1) - 4 * a - 5 + s) *
          (((a : ℝ) + 1) * (3 * ((c : ℝ) + 1) + 7) - s * ((c : ℝ) + 1 + 2))) :
      (r + 2) ^ l * ∑ i ∈ Finset.range (r + 2), (m.choose i * a ^ i) ^ l
        < ((1 + a) * (r + 1)) ^ l * ∑ i ∈ Finset.range (r + 1), (m.choose i * a ^ i) ^ l := by
    clear * - l a m c s r hl ha hdm hs hr hE1 hF sig inv_bound cf_of_C1 base_of_inv base_nat c1_frac
    have haR : (0 : ℝ) < a := by exact_mod_cast ha
    have hrR : (r : ℝ) = (c : ℝ) + 1 := by rw [hr]; push_cast; ring
    have hsR : (s : ℝ) ≤ 2 * a := by
      have : s ≤ 2 * a := by omega
      exact_mod_cast this
    have hs0 : (0 : ℝ) ≤ s := by positivity
    have hc0 : (0 : ℝ) ≤ c := by positivity
    have hdmR : (2 * (a : ℝ) + 1) * c + s = a * m + a + 2 := by exact_mod_cast hdm
    rw [← hrR] at hE1 hF
    -- P = a (m - r) = (a+1)(r-3) + s
    have hP : (a : ℝ) * ((m : ℝ) - r) = ((a : ℝ) + 1) * ((r : ℝ) - 3) + s := by
      rw [hrR]; linarith
    have hrm : r + 1 < m := by
      have : ((r : ℝ) + 1) * a < (m : ℝ) * a := by nlinarith
      have h' : (r : ℝ) + 1 < m := lt_of_mul_lt_mul_right this haR.le
      exact_mod_cast h'
    have hr0 : (0 : ℝ) ≤ r := by positivity
    obtain ⟨hY, hXY, hgX, hC1⟩ := c1_frac (a : ℝ) (r : ℝ) ((a : ℝ) * ((m : ℝ) - r)) haR hr0
      (by rw [hP]; linarith) (by rw [hP]; nlinarith) (by rw [hP]; nlinarith)
    have cf := cf_of_C1 _ _ _ l hl hY hXY hgX hC1
    have es0 : sig a m r = 1 / ((a : ℝ) * ((m : ℝ) - r) / ((r : ℝ) + 1)) := by
      unfold sig
      rw [one_div_div]
    have es1 : sig a m (r + 1) = 1 / (((a : ℝ) * ((m : ℝ) - r) - a) / ((r : ℝ) + 2)) := by
      unfold sig
      rw [one_div_div]
      push_cast
      congr 1 <;> ring
    have hsig : sig a m (r + 1) < 1 := by
      rw [es1, div_lt_one (by linarith)]
      exact hY
    have hcf : 1 - sig a m r ^ l <
        ((1 + (a : ℝ)) * ((r : ℝ) + 1) / ((r : ℝ) + 2) * sig a m r) ^ l *
          (1 - sig a m (r + 1) ^ l) := by
      rw [es0, es1, mul_one_div]
      exact cf
    exact base_nat a m l r
      (base_of_inv a m l r _ hl ha hrm hsig (inv_bound a m l hl ha r hrm hsig) hcf)

  have c1_div (a m c s k : ℕ) (hdm : (2 * a + 1) * c + s = a * m + a + 2) (hs : s < 2 * a + 1)
      (h1 : (2 * a + 1) * k ≤ a * m + a + 2) (h2 : a * m + a + 2 < (2 * a + 1) * (k + 1)) :
      c = k := by
    clear * - a m c s k hdm hs h1 h2
    rcases Nat.lt_trichotomy c k with h | h | h
    · have := Nat.mul_le_mul_left (2 * a + 1) (Nat.succ_le_of_lt h)
      nlinarith
    · exact h
    · have := Nat.mul_le_mul_left (2 * a + 1) (Nat.succ_le_of_lt h)
      nlinarith

  /- The polynomial facts for large `a` and small `m`. -/
  have c1_regime_small (a m c s : ℕ) (hdm : (2 * a + 1) * c + s = a * m + a + 2)
      (hs : s < 2 * a + 1) (ha9 : 9 ≤ a) (hm5 : 5 ≤ m) (hm16 : m ≤ 16) :
      (0 : ℝ) < (a : ℝ) * ((c : ℝ) + 1) - 4 * a - 5 + s ∧
      ((c : ℝ) + 1 + 2) * ((2 * (a : ℝ) + 1) * ((c : ℝ) + 1) - 2 * a - 3 + s) <
        ((a : ℝ) * ((c : ℝ) + 1) - 4 * a - 5 + s) *
          (((a : ℝ) + 1) * (3 * ((c : ℝ) + 1) + 7) - s * ((c : ℝ) + 1 + 2)) := by
    clear * - a m c s hdm hs ha9 hm5 hm16 c1_div
    have haR : (9 : ℝ) ≤ a := by exact_mod_cast ha9
    have hck : c = m / 2 := by
      apply c1_div a m c s (m / 2) hdm hs <;> interval_cases m <;> norm_num <;> omega
    have hdmR : (2 * (a : ℝ) + 1) * (c : ℝ) + (s : ℝ) = (a : ℝ) * (m : ℝ) + a + 2 := by
      exact_mod_cast hdm
    have hsv : (s : ℝ) = (a : ℝ) * (m : ℝ) + a + 2 - (2 * (a : ℝ) + 1) * (c : ℝ) := by linarith
    rw [hsv, hck]
    interval_cases m <;> norm_num <;> constructor <;> nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (a : ℝ) - 9) (by linarith : (0 : ℝ) ≤ (a : ℝ) - 9)]

  have pow_add_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (l : ℕ) (hl : 0 < l) :
      x ^ l + y ^ l ≤ (x + y) ^ l := by
    clear * - x y hx hy l hl
    induction l with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have h := ih hn
        have h' := mul_le_mul_of_nonneg_right h (add_nonneg hx hy)
        rw [pow_succ, pow_succ, pow_succ]
        nlinarith [mul_nonneg (pow_nonneg hx n) hy, mul_nonneg (pow_nonneg hy n) hx]

  have base_triv (a m l r : ℕ) (hl : 0 < l) (ha : 0 < a) (h : m ≤ r) (hr1 : 1 ≤ r) :
      (r + 2) ^ l * ∑ i ∈ Finset.range (r + 2), (m.choose i * a ^ i) ^ l
        < ((1 + a) * (r + 1)) ^ l * ∑ i ∈ Finset.range (r + 1), (m.choose i * a ^ i) ^ l := by
    clear * - a m l r hl ha h hr1 T N_pos base_nat
    apply base_nat
    have hT : T m l a (r + 1) = 0 := by
      unfold T
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
      omega
    rw [hT]
    have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hr0 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    have hg : (1 : ℝ) < ((1 : ℝ) + a) * ((r : ℝ) + 1) / ((r : ℝ) + 2) := by
      rw [lt_div_iff₀ (by linarith)]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (a : ℝ) - 1) (by linarith : (0 : ℝ) ≤ (r : ℝ) + 1)]
    have := one_lt_pow₀ hg (show l ≠ 0 by omega)
    exact mul_pos (N_pos a m l r ha) (by linarith)

  have base_four (a l : ℕ) (hl : 0 < l) (ha : 0 < a) :
      (3 + 2) ^ l * ∑ i ∈ Finset.range (3 + 2), (Nat.choose 4 i * a ^ i) ^ l
        < ((1 + a) * (3 + 1)) ^ l * ∑ i ∈ Finset.range (3 + 1), (Nat.choose 4 i * a ^ i) ^ l := by
    clear * - a l hl ha T N base_nat pow_add_le
    apply base_nat
    have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hl0 : l ≠ 0 := by omega
    have hT4 : T 4 l a (3 + 1) = ((a : ℝ) ^ 4) ^ l := by
      simp [T, Nat.choose]
    have hT3 : T 4 l a 3 = (4 * (a : ℝ) ^ 3) ^ l := by
      simp [T, Nat.choose]
    have hN : 1 + T 4 l a 3 ≤ N 4 l a 3 := by
      have hnn : ∀ i ∈ Finset.range (3 + 1), 0 ≤ T 4 l a i := by
        intro i _; unfold T; positivity
      have h0 : T 4 l a 0 = 1 := by simp [T]
      unfold N
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have := hnn 1 (by simp)
      have := hnn 2 (by simp)
      linarith
    have hgv : ((1 : ℝ) + a) * (((3 : ℕ) : ℝ) + 1) / (((3 : ℕ) : ℝ) + 2) = (1 + a) * 4 / 5 := by
      norm_num
    rw [hgv, hT4]
    have hg1 : (1 : ℝ) < (1 + a) * 4 / 5 := by
      rw [lt_div_iff₀ (by norm_num)]; linarith
    have hG : (1 : ℝ) < ((1 + a) * 4 / 5) ^ l := one_lt_pow₀ hg1 hl0
    -- (g * 4a^3)^l ≥ (4a^3 + a^4)^l ≥ (4a^3)^l + (a^4)^l
    have h1 : (4 * (a : ℝ) ^ 3 + (a : ℝ) ^ 4) ^ l ≤ ((1 + a) * 4 / 5 * (4 * (a : ℝ) ^ 3)) ^ l := by
      apply pow_le_pow_left₀ (by positivity)
      have h3 : (0 : ℝ) ≤ (a : ℝ) ^ 3 := by positivity
      nlinarith
    have h2 := pow_add_le (4 * (a : ℝ) ^ 3) ((a : ℝ) ^ 4) (by positivity) (by positivity) l hl
    rw [mul_pow] at h1
    have h4 : ((a : ℝ) ^ 4) ^ l ≤ T 4 l a 3 * (((1 + a) * 4 / 5) ^ l - 1) := by
      rw [hT3]; nlinarith
    nlinarith

  have base_main (l a m : ℕ) (hl : 0 < l) (ha : 0 < a) (hm : 2 ≤ m)
      (hres : ¬ ((a = 1 ∧ 5 ≤ m ∧ m ≤ 65) ∨ (2 ≤ a ∧ a ≤ 8 ∧ 5 ≤ m ∧ m ≤ 16))) :
      ((a * m + a + 2) / (2 * a + 1) + 3) ^ l *
          ∑ i ∈ Finset.range ((a * m + a + 2) / (2 * a + 1) + 3), (m.choose i * a ^ i) ^ l <
        ((1 + a) * ((a * m + a + 2) / (2 * a + 1) + 2)) ^ l *
          ∑ i ∈ Finset.range ((a * m + a + 2) / (2 * a + 1) + 2), (m.choose i * a ^ i) ^ l := by
    clear * - l a m hl ha hm hres c1_regime base_good c1_div c1_regime_small base_triv base_four
    have hdm := Nat.div_add_mod (a * m + a + 2) (2 * a + 1)
    have hs := Nat.mod_lt (a * m + a + 2) (show 0 < 2 * a + 1 by omega)
    obtain ⟨c, hc⟩ : ∃ c, c = (a * m + a + 2) / (2 * a + 1) := ⟨_, rfl⟩
    obtain ⟨s, hsd⟩ : ∃ s, s = (a * m + a + 2) % (2 * a + 1) := ⟨_, rfl⟩
    rw [← hc, ← hsd] at hdm
    rw [← hsd] at hs
    rw [← hc]
    by_cases hm4 : m ≤ 4
    · by_cases hm3 : m ≤ 3
      · -- m ∈ {2, 3}: the index c + 1 is already at least m
        have hcm : m ≤ c + 1 := by
          by_contra hlt
          have h1 : c + 2 ≤ m := by omega
          have h2 := Nat.mul_le_mul_left (2 * a + 1) h1
          have h3 := Nat.mul_le_mul_left a hm3
          nlinarith
        exact base_triv a m l (c + 1) hl ha hcm (by omega)
      · have hm' : m = 4 := by omega
        subst hm'
        have hc2 : c = 2 := c1_div a 4 c s 2 hdm hs (by omega) (by omega)
        subst hc2
        exact base_four a l hl ha
    · by_cases h17 : (a = 1 ∧ 66 ≤ m) ∨ (2 ≤ a ∧ 17 ≤ m)
      · obtain ⟨hE1, hF⟩ := c1_regime a m c s hdm hs h17
        exact base_good l a m c s (c + 1) hl ha hdm hs rfl hE1 hF
      · have ha9 : 9 ≤ a := by
          by_contra h9
          apply hres
          rcases Nat.lt_or_ge a 2 with h | h
          · left; exact ⟨by omega, by omega, by_contra fun h66 => h17 (Or.inl ⟨by omega, by omega⟩)⟩
          · right; exact ⟨h, by omega, by omega, by_contra fun h16 => h17 (Or.inr ⟨h, by omega⟩)⟩
        have hm16 : m ≤ 16 := by
          by_contra h16
          exact h17 (Or.inr ⟨by omega, by omega⟩)
        obtain ⟨hE1, hF⟩ := c1_regime_small a m c s hdm hs ha9 (by omega) hm16
        exact base_good l a m c s (c + 1) hl ha hdm hs rfl hE1 hF

  have cf_key_k (g X Y : ℝ) (k l : ℕ) (hk : 0 < k) (hkl : k ≤ l) (hY : 1 < Y) (hXY : Y < X)
      (hgX : X < g) (h : X - Y < (Y ^ k - 1) * (g - X)) :
      X ^ l - Y ^ l < (Y ^ l - 1) * (g ^ l - X ^ l) := by
    clear * - g X Y k l hk hkl hY hXY hgX h geom_le pow_sub_eq
    have hl : 0 < l := by omega
    have hX0 : 0 < X := by linarith
    have hS : 0 < ∑ i ∈ Finset.range l, X ^ i * X ^ (l - 1 - i) := by
      apply Finset.sum_pos
      · intro i _; positivity
      · exact Finset.nonempty_range_iff.2 (by omega)
    have h1 : X ^ l - Y ^ l ≤ (∑ i ∈ Finset.range l, X ^ i * X ^ (l - 1 - i)) * (X - Y) := by
      rw [pow_sub_eq]
      exact mul_le_mul_of_nonneg_right
        (geom_le X Y X X l hX0.le (by linarith) le_rfl hXY.le) (by linarith)
    have h2 : (∑ i ∈ Finset.range l, X ^ i * X ^ (l - 1 - i)) * (g - X) ≤ g ^ l - X ^ l := by
      rw [pow_sub_eq]
      exact mul_le_mul_of_nonneg_right
        (geom_le X X g X l hX0.le hX0.le hgX.le le_rfl) (by linarith)
    have hk1 : 1 ≤ Y ^ k := one_le_pow₀ hY.le
    have h3 : Y ^ k - 1 ≤ Y ^ l - 1 := by
      have := pow_le_pow_right₀ hY.le hkl
      linarith
    have h4 : (Y ^ k - 1) * (g ^ l - X ^ l) ≤ (Y ^ l - 1) * (g ^ l - X ^ l) :=
      mul_le_mul_of_nonneg_right h3 (by nlinarith)
    have h5 : (Y ^ k - 1) * ((∑ i ∈ Finset.range l, X ^ i * X ^ (l - 1 - i)) * (g - X)) ≤
        (Y ^ k - 1) * (g ^ l - X ^ l) := mul_le_mul_of_nonneg_left h2 (by linarith)
    have h6 : (∑ i ∈ Finset.range l, X ^ i * X ^ (l - 1 - i)) * (X - Y) <
        (∑ i ∈ Finset.range l, X ^ i * X ^ (l - 1 - i)) * ((Y ^ k - 1) * (g - X)) :=
      mul_lt_mul_of_pos_left h hS
    nlinarith

  have cf_of_Ck (g X Y : ℝ) (k l : ℕ) (hk : 0 < k) (hkl : k ≤ l) (hY : 1 < Y) (hXY : Y < X)
      (hgX : X < g) (h : X - Y < (Y ^ k - 1) * (g - X)) :
      1 - (1 / X) ^ l < (g / X) ^ l * (1 - (1 / Y) ^ l) := by
    clear * - g X Y k l hk hkl hY hXY hgX h cf_key_k
    have key := cf_key_k g X Y k l hk hkl hY hXY hgX h
    have hX0 : 0 < X := by linarith
    have hY0 : 0 < Y := by linarith
    have hA : 0 < X ^ l := by positivity
    have hB : 0 < Y ^ l := by positivity
    have e : (g / X) ^ l * (1 - (1 / Y) ^ l) - (1 - (1 / X) ^ l) =
        ((Y ^ l - 1) * (g ^ l - X ^ l) - (X ^ l - Y ^ l)) / (X ^ l * Y ^ l) := by
      rw [div_pow, div_pow, div_pow, one_pow]
      field_simp
      ring
    have hpos : 0 < ((Y ^ l - 1) * (g ^ l - X ^ l) - (X ^ l - Y ^ l)) / (X ^ l * Y ^ l) :=
      div_pos (by linarith) (mul_pos hA hB)
    linarith

  /- Base inequality from the closed-form condition `C_k`, for every `l ≥ k`. -/
  have base_frac_k (l k a m r : ℕ) (hk : 0 < k) (hkl : k ≤ l) (ha : 0 < a) (hrm : r + 1 < m)
      (hY : (1 : ℝ) < ((a : ℝ) * ((m : ℝ) - r) - a) / ((r : ℝ) + 2))
      (hXY : ((a : ℝ) * ((m : ℝ) - r) - a) / ((r : ℝ) + 2) < (a : ℝ) * ((m : ℝ) - r) / ((r : ℝ) + 1))
      (hgX : (a : ℝ) * ((m : ℝ) - r) / ((r : ℝ) + 1) < (1 + (a : ℝ)) * ((r : ℝ) + 1) / ((r : ℝ) + 2))
      (hC : (a : ℝ) * ((m : ℝ) - r) / ((r : ℝ) + 1) - ((a : ℝ) * ((m : ℝ) - r) - a) / ((r : ℝ) + 2) <
        ((((a : ℝ) * ((m : ℝ) - r) - a) / ((r : ℝ) + 2)) ^ k - 1) *
          ((1 + (a : ℝ)) * ((r : ℝ) + 1) / ((r : ℝ) + 2) - (a : ℝ) * ((m : ℝ) - r) / ((r : ℝ) + 1))) :
      (r + 2) ^ l * ∑ i ∈ Finset.range (r + 2), (m.choose i * a ^ i) ^ l
        < ((1 + a) * (r + 1)) ^ l * ∑ i ∈ Finset.range (r + 1), (m.choose i * a ^ i) ^ l := by
    clear * - l k a m r hk hkl ha hrm hY hXY hgX hC sig inv_bound base_of_inv base_nat cf_of_Ck
    have hl : 0 < l := by omega
    have cf := cf_of_Ck _ _ _ k l hk hkl hY hXY hgX hC
    have es0 : sig a m r = 1 / ((a : ℝ) * ((m : ℝ) - r) / ((r : ℝ) + 1)) := by
      unfold sig
      rw [one_div_div]
    have es1 : sig a m (r + 1) = 1 / (((a : ℝ) * ((m : ℝ) - r) - a) / ((r : ℝ) + 2)) := by
      unfold sig
      rw [one_div_div]
      push_cast
      congr 1 <;> ring
    have hsig : sig a m (r + 1) < 1 := by
      rw [es1, div_lt_one (by linarith)]
      exact hY
    have hcf : 1 - sig a m r ^ l <
        ((1 + (a : ℝ)) * ((r : ℝ) + 1) / ((r : ℝ) + 2) * sig a m r) ^ l *
          (1 - sig a m (r + 1) ^ l) := by
      rw [es0, es1, mul_one_div]
      exact cf
    exact base_nat a m l r
      (base_of_inv a m l r _ hl ha hrm hsig (inv_bound a m l hl ha r hrm hsig) hcf)

  /- Base inequality when the next term is small: `t (r+1) ≤ (g - 1) t r`. Here `r = r' + 1`. -/
  have base_B (l a m r' : ℕ) (hl : 0 < l) (ha : 0 < a)
      (hB : (m.choose (r' + 1 + 1) : ℝ) * (a : ℝ) ^ (r' + 1 + 1) ≤
        ((1 + (a : ℝ)) * (((r' + 1 : ℕ) : ℝ) + 1) / (((r' + 1 : ℕ) : ℝ) + 2) - 1) *
          ((m.choose (r' + 1) : ℝ) * (a : ℝ) ^ (r' + 1))) :
      (r' + 1 + 2) ^ l * ∑ i ∈ Finset.range (r' + 1 + 2), (m.choose i * a ^ i) ^ l
        < ((1 + a) * (r' + 1 + 1)) ^ l * ∑ i ∈ Finset.range (r' + 1 + 1), (m.choose i * a ^ i) ^ l := by
    clear * - l a m r' hl ha hB T N N_pos base_nat pow_add_le
    apply base_nat
    have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hl0 : l ≠ 0 := by omega
    obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (1 + (a : ℝ)) * (((r' + 1 : ℕ) : ℝ) + 1) / (((r' + 1 : ℕ) : ℝ) + 2) :=
      ⟨_, rfl⟩
    rw [← hg] at hB ⊢
    have hr0 : (1 : ℝ) ≤ ((r' + 1 : ℕ) : ℝ) := by
      have : 1 ≤ r' + 1 := by omega
      exact_mod_cast this
    have hg1 : 1 < g := by
      rw [hg, lt_div_iff₀ (by linarith)]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (a : ℝ) - 1)
        (by linarith : (0 : ℝ) ≤ ((r' + 1 : ℕ) : ℝ) + 1)]
    have hG : 1 < g ^ l := one_lt_pow₀ hg1 hl0
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (m.choose (r' + 1 + 1) : ℝ) * (a : ℝ) ^ (r' + 1 + 1) := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (m.choose (r' + 1) : ℝ) * (a : ℝ) ^ (r' + 1) := ⟨_, rfl⟩
    rw [← hy, ← ht] at hB
    have hy0 : 0 ≤ y := by rw [hy]; positivity
    have ht0 : 0 ≤ t := by rw [ht]; positivity
    have hTy : T m l a (r' + 1 + 1) = y ^ l := by unfold T; rw [hy]
    have hTt : T m l a (r' + 1) = t ^ l := by unfold T; rw [ht]
    have h1 : (t + y) ^ l ≤ (g * t) ^ l := pow_le_pow_left₀ (by positivity) (by linarith) l
    have h2 := pow_add_le t y ht0 hy0 l hl
    rw [mul_pow] at h1
    have hN : N m l a (r' + 1) = N m l a r' + T m l a (r' + 1) := by
      unfold N
      rw [Finset.sum_range_succ]
    have hNp := N_pos a m l r' ha
    rw [hTy, hN, hTt]
    nlinarith

  have pow_dom2 (y t u : ℝ) (k l : ℕ) (hy : 0 ≤ y) (ht : 0 ≤ t) (hyu : y ≤ u) (htu : t ≤ u)
      (hk : y ^ k + t ^ k ≤ u ^ k) (hkl : k ≤ l) : y ^ l + t ^ l ≤ u ^ l := by
    clear * - y t u k l hy ht hyu htu hk hkl
    induction l, hkl using Nat.le_induction with
    | base => exact hk
    | succ n hn ih =>
      rw [pow_succ, pow_succ, pow_succ]
      have hu : 0 ≤ u := le_trans hy hyu
      nlinarith [mul_le_mul_of_nonneg_left hyu (pow_nonneg hy n),
        mul_le_mul_of_nonneg_left htu (pow_nonneg ht n), mul_le_mul_of_nonneg_right ih hu]

  /- Base inequality when `t (r+1)^k + t r^k ≤ (g t r)^k`, for every `l ≥ k`. Here `r = r' + 1`. -/
  have base_Bk (l k a m r' : ℕ) (hkl : k ≤ l) (hl : 0 < l) (ha : 0 < a)
      (hB1 : (m.choose (r' + 1 + 1) : ℝ) * (a : ℝ) ^ (r' + 1 + 1) ≤
        (1 + (a : ℝ)) * (((r' + 1 : ℕ) : ℝ) + 1) / (((r' + 1 : ℕ) : ℝ) + 2) *
          ((m.choose (r' + 1) : ℝ) * (a : ℝ) ^ (r' + 1)))
      (hBk : ((m.choose (r' + 1 + 1) : ℝ) * (a : ℝ) ^ (r' + 1 + 1)) ^ k +
          ((m.choose (r' + 1) : ℝ) * (a : ℝ) ^ (r' + 1)) ^ k ≤
        ((1 + (a : ℝ)) * (((r' + 1 : ℕ) : ℝ) + 1) / (((r' + 1 : ℕ) : ℝ) + 2) *
          ((m.choose (r' + 1) : ℝ) * (a : ℝ) ^ (r' + 1))) ^ k) :
      (r' + 1 + 2) ^ l * ∑ i ∈ Finset.range (r' + 1 + 2), (m.choose i * a ^ i) ^ l
        < ((1 + a) * (r' + 1 + 1)) ^ l * ∑ i ∈ Finset.range (r' + 1 + 1), (m.choose i * a ^ i) ^ l := by
    clear * - l k a m r' hkl hl ha hB1 hBk T N N_pos base_nat pow_dom2
    apply base_nat
    have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hl0 : l ≠ 0 := by omega
    obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (1 + (a : ℝ)) * (((r' + 1 : ℕ) : ℝ) + 1) / (((r' + 1 : ℕ) : ℝ) + 2) :=
      ⟨_, rfl⟩
    rw [← hg] at hB1 hBk ⊢
    have hr0 : (1 : ℝ) ≤ ((r' + 1 : ℕ) : ℝ) := by
      have : 1 ≤ r' + 1 := by omega
      exact_mod_cast this
    have hg1 : 1 < g := by
      rw [hg, lt_div_iff₀ (by linarith)]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (a : ℝ) - 1)
        (by linarith : (0 : ℝ) ≤ ((r' + 1 : ℕ) : ℝ) + 1)]
    have hG : 1 < g ^ l := one_lt_pow₀ hg1 hl0
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (m.choose (r' + 1 + 1) : ℝ) * (a : ℝ) ^ (r' + 1 + 1) := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (m.choose (r' + 1) : ℝ) * (a : ℝ) ^ (r' + 1) := ⟨_, rfl⟩
    rw [← hy, ← ht] at hB1 hBk
    have hy0 : 0 ≤ y := by rw [hy]; positivity
    have ht0 : 0 ≤ t := by rw [ht]; positivity
    have hTy : T m l a (r' + 1 + 1) = y ^ l := by unfold T; rw [hy]
    have hTt : T m l a (r' + 1) = t ^ l := by unfold T; rw [ht]
    have htu : t ≤ g * t := by nlinarith
    have h12 := pow_dom2 y t (g * t) k l hy0 ht0 hB1 htu hBk hkl
    rw [mul_pow] at h12
    have hN : N m l a (r' + 1) = N m l a r' + T m l a (r' + 1) := by
      unfold N
      rw [Finset.sum_range_succ]
    have hNp := N_pos a m l r' ha
    rw [hTy, hN, hTt]
    nlinarith [mul_pos hNp (by linarith : (0 : ℝ) < g ^ l - 1)]

  have res_1_5 (l : ℕ) (hl : 0 < l) :
      (5 : ℕ) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 5 i * 1 ^ i) ^ l <
        ((1 + 1) * 4) ^ l * ∑ i ∈ Finset.range 4, (Nat.choose 5 i * 1 ^ i) ^ l := by
    clear * - l hl base_B
    exact base_B l 1 5 2 hl (by norm_num)
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])

  have res_1_6 (l : ℕ) (hl : 0 < l) :
      (6 : ℕ) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 6 i * 1 ^ i) ^ l <
        ((1 + 1) * 5) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 6 i * 1 ^ i) ^ l := by
    clear * - l hl base_B
    exact base_B l 1 6 3 hl (by norm_num)
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])

  have res_1_7 (l : ℕ) (hl : 0 < l) :
      (6 : ℕ) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 7 i * 1 ^ i) ^ l <
        ((1 + 1) * 5) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 7 i * 1 ^ i) ^ l := by
    clear * - l hl base_B
    exact base_B l 1 7 3 hl (by norm_num)
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])

  have res_1_9 (l : ℕ) (hl : 0 < l) :
      (7 : ℕ) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 9 i * 1 ^ i) ^ l <
        ((1 + 1) * 6) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 9 i * 1 ^ i) ^ l := by
    clear * - l hl base_B
    exact base_B l 1 9 4 hl (by norm_num)
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])

  have res_1_20 (l : ℕ) (hl : 0 < l) :
      (10 : ℕ) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 20 i * 1 ^ i) ^ l <
        ((1 + 1) * 9) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 20 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 5 ≤ l
    · exact base_frac_k l 5 1 20 8 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 5 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_22 (l : ℕ) (hl : 0 < l) :
      (11 : ℕ) ^ l * ∑ i ∈ Finset.range 11, (Nat.choose 22 i * 1 ^ i) ^ l <
        ((1 + 1) * 10) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 22 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 4 ≤ l
    · exact base_frac_k l 4 1 22 9 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 4 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_23 (l : ℕ) (hl : 0 < l) :
      (11 : ℕ) ^ l * ∑ i ∈ Finset.range 11, (Nat.choose 23 i * 1 ^ i) ^ l <
        ((1 + 1) * 10) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 23 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 3 ≤ l
    · exact base_frac_k l 3 1 23 9 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 3 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_24 (l : ℕ) (hl : 0 < l) :
      (12 : ℕ) ^ l * ∑ i ∈ Finset.range 12, (Nat.choose 24 i * 1 ^ i) ^ l <
        ((1 + 1) * 11) ^ l * ∑ i ∈ Finset.range 11, (Nat.choose 24 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 4 ≤ l
    · exact base_frac_k l 4 1 24 10 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 4 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_25 (l : ℕ) (hl : 0 < l) :
      (12 : ℕ) ^ l * ∑ i ∈ Finset.range 12, (Nat.choose 25 i * 1 ^ i) ^ l <
        ((1 + 1) * 11) ^ l * ∑ i ∈ Finset.range 11, (Nat.choose 25 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 3 ≤ l
    · exact base_frac_k l 3 1 25 10 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 3 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_26 (l : ℕ) (hl : 0 < l) :
      (12 : ℕ) ^ l * ∑ i ∈ Finset.range 12, (Nat.choose 26 i * 1 ^ i) ^ l <
        ((1 + 1) * 11) ^ l * ∑ i ∈ Finset.range 11, (Nat.choose 26 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 2 ≤ l
    · exact base_frac_k l 2 1 26 10 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_27 (l : ℕ) (hl : 0 < l) :
      (13 : ℕ) ^ l * ∑ i ∈ Finset.range 13, (Nat.choose 27 i * 1 ^ i) ^ l <
        ((1 + 1) * 12) ^ l * ∑ i ∈ Finset.range 12, (Nat.choose 27 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 3 ≤ l
    · exact base_frac_k l 3 1 27 11 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 3 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_28 (l : ℕ) (hl : 0 < l) :
      (13 : ℕ) ^ l * ∑ i ∈ Finset.range 13, (Nat.choose 28 i * 1 ^ i) ^ l <
        ((1 + 1) * 12) ^ l * ∑ i ∈ Finset.range 12, (Nat.choose 28 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 2 ≤ l
    · exact base_frac_k l 2 1 28 11 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_29 (l : ℕ) (hl : 0 < l) :
      (13 : ℕ) ^ l * ∑ i ∈ Finset.range 13, (Nat.choose 29 i * 1 ^ i) ^ l <
        ((1 + 1) * 12) ^ l * ∑ i ∈ Finset.range 12, (Nat.choose 29 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 2 ≤ l
    · exact base_frac_k l 2 1 29 11 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_30 (l : ℕ) (hl : 0 < l) :
      (14 : ℕ) ^ l * ∑ i ∈ Finset.range 14, (Nat.choose 30 i * 1 ^ i) ^ l <
        ((1 + 1) * 13) ^ l * ∑ i ∈ Finset.range 13, (Nat.choose 30 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 2 ≤ l
    · exact base_frac_k l 2 1 30 12 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_31 (l : ℕ) (hl : 0 < l) :
      (14 : ℕ) ^ l * ∑ i ∈ Finset.range 14, (Nat.choose 31 i * 1 ^ i) ^ l <
        ((1 + 1) * 13) ^ l * ∑ i ∈ Finset.range 13, (Nat.choose 31 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 2 ≤ l
    · exact base_frac_k l 2 1 31 12 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_32 (l : ℕ) (hl : 0 < l) :
      (14 : ℕ) ^ l * ∑ i ∈ Finset.range 14, (Nat.choose 32 i * 1 ^ i) ^ l <
        ((1 + 1) * 13) ^ l * ∑ i ∈ Finset.range 13, (Nat.choose 32 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 2 ≤ l
    · exact base_frac_k l 2 1 32 12 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_33 (l : ℕ) (hl : 0 < l) :
      (15 : ℕ) ^ l * ∑ i ∈ Finset.range 15, (Nat.choose 33 i * 1 ^ i) ^ l <
        ((1 + 1) * 14) ^ l * ∑ i ∈ Finset.range 14, (Nat.choose 33 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 2 ≤ l
    · exact base_frac_k l 2 1 33 13 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_34 (l : ℕ) (hl : 0 < l) :
      (15 : ℕ) ^ l * ∑ i ∈ Finset.range 15, (Nat.choose 34 i * 1 ^ i) ^ l <
        ((1 + 1) * 14) ^ l * ∑ i ∈ Finset.range 14, (Nat.choose 34 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 2 ≤ l
    · exact base_frac_k l 2 1 34 13 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_35 (l : ℕ) (hl : 0 < l) :
      (15 : ℕ) ^ l * ∑ i ∈ Finset.range 15, (Nat.choose 35 i * 1 ^ i) ^ l <
        ((1 + 1) * 14) ^ l * ∑ i ∈ Finset.range 14, (Nat.choose 35 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 2 ≤ l
    · exact base_frac_k l 2 1 35 13 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_36 (l : ℕ) (hl : 0 < l) :
      (16 : ℕ) ^ l * ∑ i ∈ Finset.range 16, (Nat.choose 36 i * 1 ^ i) ^ l <
        ((1 + 1) * 15) ^ l * ∑ i ∈ Finset.range 15, (Nat.choose 36 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 2 ≤ l
    · exact base_frac_k l 2 1 36 14 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_37 (l : ℕ) (hl : 0 < l) :
      (16 : ℕ) ^ l * ∑ i ∈ Finset.range 16, (Nat.choose 37 i * 1 ^ i) ^ l <
        ((1 + 1) * 15) ^ l * ∑ i ∈ Finset.range 15, (Nat.choose 37 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 2 ≤ l
    · exact base_frac_k l 2 1 37 14 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_38 (l : ℕ) (hl : 0 < l) :
      (16 : ℕ) ^ l * ∑ i ∈ Finset.range 16, (Nat.choose 38 i * 1 ^ i) ^ l <
        ((1 + 1) * 15) ^ l * ∑ i ∈ Finset.range 15, (Nat.choose 38 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 2 ≤ l
    · exact base_frac_k l 2 1 38 14 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_39 (l : ℕ) (hl : 0 < l) :
      (17 : ℕ) ^ l * ∑ i ∈ Finset.range 17, (Nat.choose 39 i * 1 ^ i) ^ l <
        ((1 + 1) * 16) ^ l * ∑ i ∈ Finset.range 16, (Nat.choose 39 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 2 ≤ l
    · exact base_frac_k l 2 1 39 15 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_40 (l : ℕ) (hl : 0 < l) :
      (17 : ℕ) ^ l * ∑ i ∈ Finset.range 17, (Nat.choose 40 i * 1 ^ i) ^ l <
        ((1 + 1) * 16) ^ l * ∑ i ∈ Finset.range 16, (Nat.choose 40 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 2 ≤ l
    · exact base_frac_k l 2 1 40 15 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_41 (l : ℕ) (hl : 0 < l) :
      (17 : ℕ) ^ l * ∑ i ∈ Finset.range 17, (Nat.choose 41 i * 1 ^ i) ^ l <
        ((1 + 1) * 16) ^ l * ∑ i ∈ Finset.range 16, (Nat.choose 41 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 2 ≤ l
    · exact base_frac_k l 2 1 41 15 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_42 (l : ℕ) (hl : 0 < l) :
      (18 : ℕ) ^ l * ∑ i ∈ Finset.range 18, (Nat.choose 42 i * 1 ^ i) ^ l <
        ((1 + 1) * 17) ^ l * ∑ i ∈ Finset.range 17, (Nat.choose 42 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 2 ≤ l
    · exact base_frac_k l 2 1 42 16 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_43 (l : ℕ) (hl : 0 < l) :
      (18 : ℕ) ^ l * ∑ i ∈ Finset.range 18, (Nat.choose 43 i * 1 ^ i) ^ l <
        ((1 + 1) * 17) ^ l * ∑ i ∈ Finset.range 17, (Nat.choose 43 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 2 ≤ l
    · exact base_frac_k l 2 1 43 16 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_44 (l : ℕ) (hl : 0 < l) :
      (18 : ℕ) ^ l * ∑ i ∈ Finset.range 18, (Nat.choose 44 i * 1 ^ i) ^ l <
        ((1 + 1) * 17) ^ l * ∑ i ∈ Finset.range 17, (Nat.choose 44 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 2 ≤ l
    · exact base_frac_k l 2 1 44 16 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_45 (l : ℕ) (hl : 0 < l) :
      (19 : ℕ) ^ l * ∑ i ∈ Finset.range 19, (Nat.choose 45 i * 1 ^ i) ^ l <
        ((1 + 1) * 18) ^ l * ∑ i ∈ Finset.range 18, (Nat.choose 45 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 1 45 17 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_1_46 (l : ℕ) (hl : 0 < l) :
      (19 : ℕ) ^ l * ∑ i ∈ Finset.range 19, (Nat.choose 46 i * 1 ^ i) ^ l <
        ((1 + 1) * 18) ^ l * ∑ i ∈ Finset.range 18, (Nat.choose 46 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 2 ≤ l
    · exact base_frac_k l 2 1 46 17 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_47 (l : ℕ) (hl : 0 < l) :
      (19 : ℕ) ^ l * ∑ i ∈ Finset.range 19, (Nat.choose 47 i * 1 ^ i) ^ l <
        ((1 + 1) * 18) ^ l * ∑ i ∈ Finset.range 18, (Nat.choose 47 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 2 ≤ l
    · exact base_frac_k l 2 1 47 17 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_48 (l : ℕ) (hl : 0 < l) :
      (20 : ℕ) ^ l * ∑ i ∈ Finset.range 20, (Nat.choose 48 i * 1 ^ i) ^ l <
        ((1 + 1) * 19) ^ l * ∑ i ∈ Finset.range 19, (Nat.choose 48 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 1 48 18 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_1_49 (l : ℕ) (hl : 0 < l) :
      (20 : ℕ) ^ l * ∑ i ∈ Finset.range 20, (Nat.choose 49 i * 1 ^ i) ^ l <
        ((1 + 1) * 19) ^ l * ∑ i ∈ Finset.range 19, (Nat.choose 49 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 1 49 18 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_1_50 (l : ℕ) (hl : 0 < l) :
      (20 : ℕ) ^ l * ∑ i ∈ Finset.range 20, (Nat.choose 50 i * 1 ^ i) ^ l <
        ((1 + 1) * 19) ^ l * ∑ i ∈ Finset.range 19, (Nat.choose 50 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 2 ≤ l
    · exact base_frac_k l 2 1 50 18 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_51 (l : ℕ) (hl : 0 < l) :
      (21 : ℕ) ^ l * ∑ i ∈ Finset.range 21, (Nat.choose 51 i * 1 ^ i) ^ l <
        ((1 + 1) * 20) ^ l * ∑ i ∈ Finset.range 20, (Nat.choose 51 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 1 51 19 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_1_52 (l : ℕ) (hl : 0 < l) :
      (21 : ℕ) ^ l * ∑ i ∈ Finset.range 21, (Nat.choose 52 i * 1 ^ i) ^ l <
        ((1 + 1) * 20) ^ l * ∑ i ∈ Finset.range 20, (Nat.choose 52 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 1 52 19 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_1_53 (l : ℕ) (hl : 0 < l) :
      (21 : ℕ) ^ l * ∑ i ∈ Finset.range 21, (Nat.choose 53 i * 1 ^ i) ^ l <
        ((1 + 1) * 20) ^ l * ∑ i ∈ Finset.range 20, (Nat.choose 53 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 2 ≤ l
    · exact base_frac_k l 2 1 53 19 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_54 (l : ℕ) (hl : 0 < l) :
      (22 : ℕ) ^ l * ∑ i ∈ Finset.range 22, (Nat.choose 54 i * 1 ^ i) ^ l <
        ((1 + 1) * 21) ^ l * ∑ i ∈ Finset.range 21, (Nat.choose 54 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 1 54 20 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_1_55 (l : ℕ) (hl : 0 < l) :
      (22 : ℕ) ^ l * ∑ i ∈ Finset.range 22, (Nat.choose 55 i * 1 ^ i) ^ l <
        ((1 + 1) * 21) ^ l * ∑ i ∈ Finset.range 21, (Nat.choose 55 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 1 55 20 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_1_56 (l : ℕ) (hl : 0 < l) :
      (22 : ℕ) ^ l * ∑ i ∈ Finset.range 22, (Nat.choose 56 i * 1 ^ i) ^ l <
        ((1 + 1) * 21) ^ l * ∑ i ∈ Finset.range 21, (Nat.choose 56 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 2 ≤ l
    · exact base_frac_k l 2 1 56 20 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_57 (l : ℕ) (hl : 0 < l) :
      (23 : ℕ) ^ l * ∑ i ∈ Finset.range 23, (Nat.choose 57 i * 1 ^ i) ^ l <
        ((1 + 1) * 22) ^ l * ∑ i ∈ Finset.range 22, (Nat.choose 57 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 1 57 21 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_1_58 (l : ℕ) (hl : 0 < l) :
      (23 : ℕ) ^ l * ∑ i ∈ Finset.range 23, (Nat.choose 58 i * 1 ^ i) ^ l <
        ((1 + 1) * 22) ^ l * ∑ i ∈ Finset.range 22, (Nat.choose 58 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 1 58 21 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_1_59 (l : ℕ) (hl : 0 < l) :
      (23 : ℕ) ^ l * ∑ i ∈ Finset.range 23, (Nat.choose 59 i * 1 ^ i) ^ l <
        ((1 + 1) * 22) ^ l * ∑ i ∈ Finset.range 22, (Nat.choose 59 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 2 ≤ l
    · exact base_frac_k l 2 1 59 21 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_60 (l : ℕ) (hl : 0 < l) :
      (24 : ℕ) ^ l * ∑ i ∈ Finset.range 24, (Nat.choose 60 i * 1 ^ i) ^ l <
        ((1 + 1) * 23) ^ l * ∑ i ∈ Finset.range 23, (Nat.choose 60 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 1 60 22 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_1_61 (l : ℕ) (hl : 0 < l) :
      (24 : ℕ) ^ l * ∑ i ∈ Finset.range 24, (Nat.choose 61 i * 1 ^ i) ^ l <
        ((1 + 1) * 23) ^ l * ∑ i ∈ Finset.range 23, (Nat.choose 61 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 1 61 22 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_1_62 (l : ℕ) (hl : 0 < l) :
      (24 : ℕ) ^ l * ∑ i ∈ Finset.range 24, (Nat.choose 62 i * 1 ^ i) ^ l <
        ((1 + 1) * 23) ^ l * ∑ i ∈ Finset.range 23, (Nat.choose 62 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 2 ≤ l
    · exact base_frac_k l 2 1 62 22 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_63 (l : ℕ) (hl : 0 < l) :
      (25 : ℕ) ^ l * ∑ i ∈ Finset.range 25, (Nat.choose 63 i * 1 ^ i) ^ l <
        ((1 + 1) * 24) ^ l * ∑ i ∈ Finset.range 24, (Nat.choose 63 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 1 63 23 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_1_64 (l : ℕ) (hl : 0 < l) :
      (25 : ℕ) ^ l * ∑ i ∈ Finset.range 25, (Nat.choose 64 i * 1 ^ i) ^ l <
        ((1 + 1) * 24) ^ l * ∑ i ∈ Finset.range 24, (Nat.choose 64 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 1 64 23 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_1_65 (l : ℕ) (hl : 0 < l) :
      (25 : ℕ) ^ l * ∑ i ∈ Finset.range 25, (Nat.choose 65 i * 1 ^ i) ^ l <
        ((1 + 1) * 24) ^ l * ∑ i ∈ Finset.range 24, (Nat.choose 65 i * 1 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 2 ≤ l
    · exact base_frac_k l 2 1 65 23 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_2_5 (l : ℕ) (hl : 0 < l) :
      (5 : ℕ) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 5 i * 2 ^ i) ^ l <
        ((1 + 2) * 4) ^ l * ∑ i ∈ Finset.range 4, (Nat.choose 5 i * 2 ^ i) ^ l := by
    clear * - l hl base_B
    exact base_B l 2 5 2 hl (by norm_num)
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])

  have res_2_6 (l : ℕ) (hl : 0 < l) :
      (6 : ℕ) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 6 i * 2 ^ i) ^ l <
        ((1 + 2) * 5) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 6 i * 2 ^ i) ^ l := by
    clear * - l hl base_B
    exact base_B l 2 6 3 hl (by norm_num)
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])

  have res_2_7 (l : ℕ) (hl : 0 < l) :
      (6 : ℕ) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 7 i * 2 ^ i) ^ l <
        ((1 + 2) * 5) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 7 i * 2 ^ i) ^ l := by
    clear * - l hl base_B
    exact base_B l 2 7 3 hl (by norm_num)
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])

  have res_2_8 (l : ℕ) (hl : 0 < l) :
      (7 : ℕ) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 8 i * 2 ^ i) ^ l <
        ((1 + 2) * 6) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 8 i * 2 ^ i) ^ l := by
    clear * - l hl base_B
    exact base_B l 2 8 4 hl (by norm_num)
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])

  have res_2_9 (l : ℕ) (hl : 0 < l) :
      (7 : ℕ) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 9 i * 2 ^ i) ^ l <
        ((1 + 2) * 6) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 9 i * 2 ^ i) ^ l := by
    clear * - l hl base_B
    exact base_B l 2 9 4 hl (by norm_num)
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])

  have res_2_10 (l : ℕ) (hl : 0 < l) :
      (7 : ℕ) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 10 i * 2 ^ i) ^ l <
        ((1 + 2) * 6) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 10 i * 2 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 4 ≤ l
    · exact base_frac_k l 4 2 10 5 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 4 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_2_11 (l : ℕ) (hl : 0 < l) :
      (8 : ℕ) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 11 i * 2 ^ i) ^ l <
        ((1 + 2) * 7) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 11 i * 2 ^ i) ^ l := by
    clear * - l hl base_B
    exact base_B l 2 11 5 hl (by norm_num)
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])

  have res_2_12 (l : ℕ) (hl : 0 < l) :
      (8 : ℕ) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 12 i * 2 ^ i) ^ l <
        ((1 + 2) * 7) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 12 i * 2 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 2 ≤ l
    · exact base_frac_k l 2 2 12 6 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_2_13 (l : ℕ) (hl : 0 < l) :
      (9 : ℕ) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 13 i * 2 ^ i) ^ l <
        ((1 + 2) * 8) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 13 i * 2 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 3 ≤ l
    · exact base_frac_k l 3 2 13 7 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 3 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_2_14 (l : ℕ) (hl : 0 < l) :
      (9 : ℕ) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 14 i * 2 ^ i) ^ l <
        ((1 + 2) * 8) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 14 i * 2 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 2 ≤ l
    · exact base_frac_k l 2 2 14 7 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_2_15 (l : ℕ) (hl : 0 < l) :
      (9 : ℕ) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 15 i * 2 ^ i) ^ l <
        ((1 + 2) * 8) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 15 i * 2 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 2 ≤ l
    · exact base_frac_k l 2 2 15 7 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_2_16 (l : ℕ) (hl : 0 < l) :
      (10 : ℕ) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 16 i * 2 ^ i) ^ l <
        ((1 + 2) * 9) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 16 i * 2 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 2 ≤ l
    · exact base_frac_k l 2 2 16 8 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_3_5 (l : ℕ) (hl : 0 < l) :
      (5 : ℕ) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 5 i * 3 ^ i) ^ l <
        ((1 + 3) * 4) ^ l * ∑ i ∈ Finset.range 4, (Nat.choose 5 i * 3 ^ i) ^ l := by
    clear * - l hl base_B
    exact base_B l 3 5 2 hl (by norm_num)
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])

  have res_3_6 (l : ℕ) (hl : 0 < l) :
      (6 : ℕ) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 6 i * 3 ^ i) ^ l <
        ((1 + 3) * 5) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 6 i * 3 ^ i) ^ l := by
    clear * - l hl base_B
    exact base_B l 3 6 3 hl (by norm_num)
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])

  have res_3_7 (l : ℕ) (hl : 0 < l) :
      (6 : ℕ) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 7 i * 3 ^ i) ^ l <
        ((1 + 3) * 5) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 7 i * 3 ^ i) ^ l := by
    clear * - l hl base_B
    exact base_B l 3 7 3 hl (by norm_num)
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])

  have res_3_8 (l : ℕ) (hl : 0 < l) :
      (7 : ℕ) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 8 i * 3 ^ i) ^ l <
        ((1 + 3) * 6) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 8 i * 3 ^ i) ^ l := by
    clear * - l hl base_B
    exact base_B l 3 8 4 hl (by norm_num)
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])

  have res_3_9 (l : ℕ) (hl : 0 < l) :
      (7 : ℕ) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 9 i * 3 ^ i) ^ l <
        ((1 + 3) * 6) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 9 i * 3 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 2 ≤ l
    · exact base_frac_k l 2 3 9 5 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_3_10 (l : ℕ) (hl : 0 < l) :
      (8 : ℕ) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 10 i * 3 ^ i) ^ l <
        ((1 + 3) * 7) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 10 i * 3 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 3 ≤ l
    · exact base_frac_k l 3 3 10 6 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 3 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_3_11 (l : ℕ) (hl : 0 < l) :
      (8 : ℕ) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 11 i * 3 ^ i) ^ l <
        ((1 + 3) * 7) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 11 i * 3 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 3 11 6 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_3_12 (l : ℕ) (hl : 0 < l) :
      (8 : ℕ) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 12 i * 3 ^ i) ^ l <
        ((1 + 3) * 7) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 12 i * 3 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 3 12 6 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_3_13 (l : ℕ) (hl : 0 < l) :
      (9 : ℕ) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 13 i * 3 ^ i) ^ l <
        ((1 + 3) * 8) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 13 i * 3 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 3 13 7 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_3_14 (l : ℕ) (hl : 0 < l) :
      (9 : ℕ) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 14 i * 3 ^ i) ^ l <
        ((1 + 3) * 8) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 14 i * 3 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 3 14 7 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_3_15 (l : ℕ) (hl : 0 < l) :
      (10 : ℕ) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 15 i * 3 ^ i) ^ l <
        ((1 + 3) * 9) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 15 i * 3 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 3 15 8 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_3_16 (l : ℕ) (hl : 0 < l) :
      (10 : ℕ) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 16 i * 3 ^ i) ^ l <
        ((1 + 3) * 9) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 16 i * 3 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 3 16 8 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_4_5 (l : ℕ) (hl : 0 < l) :
      (5 : ℕ) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 5 i * 4 ^ i) ^ l <
        ((1 + 4) * 4) ^ l * ∑ i ∈ Finset.range 4, (Nat.choose 5 i * 4 ^ i) ^ l := by
    clear * - l hl base_B
    exact base_B l 4 5 2 hl (by norm_num)
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])

  have res_4_6 (l : ℕ) (hl : 0 < l) :
      (6 : ℕ) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 6 i * 4 ^ i) ^ l <
        ((1 + 4) * 5) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 6 i * 4 ^ i) ^ l := by
    clear * - l hl base_B
    exact base_B l 4 6 3 hl (by norm_num)
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])

  have res_4_7 (l : ℕ) (hl : 0 < l) :
      (6 : ℕ) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 7 i * 4 ^ i) ^ l <
        ((1 + 4) * 5) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 7 i * 4 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 2 ≤ l
    · exact base_frac_k l 2 4 7 4 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_4_8 (l : ℕ) (hl : 0 < l) :
      (7 : ℕ) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 8 i * 4 ^ i) ^ l <
        ((1 + 4) * 6) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 8 i * 4 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 3 ≤ l
    · exact base_frac_k l 3 4 8 5 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 3 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_4_9 (l : ℕ) (hl : 0 < l) :
      (7 : ℕ) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 9 i * 4 ^ i) ^ l <
        ((1 + 4) * 6) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 9 i * 4 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 4 9 5 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_4_10 (l : ℕ) (hl : 0 < l) :
      (8 : ℕ) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 10 i * 4 ^ i) ^ l <
        ((1 + 4) * 7) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 10 i * 4 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 4 10 6 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_4_11 (l : ℕ) (hl : 0 < l) :
      (8 : ℕ) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 11 i * 4 ^ i) ^ l <
        ((1 + 4) * 7) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 11 i * 4 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 4 11 6 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_4_12 (l : ℕ) (hl : 0 < l) :
      (9 : ℕ) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 12 i * 4 ^ i) ^ l <
        ((1 + 4) * 8) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 12 i * 4 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 4 12 7 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_4_13 (l : ℕ) (hl : 0 < l) :
      (9 : ℕ) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 13 i * 4 ^ i) ^ l <
        ((1 + 4) * 8) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 13 i * 4 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 4 13 7 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_4_14 (l : ℕ) (hl : 0 < l) :
      (9 : ℕ) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 14 i * 4 ^ i) ^ l <
        ((1 + 4) * 8) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 14 i * 4 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 4 14 7 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_4_15 (l : ℕ) (hl : 0 < l) :
      (10 : ℕ) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 15 i * 4 ^ i) ^ l <
        ((1 + 4) * 9) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 15 i * 4 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 4 15 8 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_4_16 (l : ℕ) (hl : 0 < l) :
      (10 : ℕ) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 16 i * 4 ^ i) ^ l <
        ((1 + 4) * 9) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 16 i * 4 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 4 16 8 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_5_5 (l : ℕ) (hl : 0 < l) :
      (5 : ℕ) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 5 i * 5 ^ i) ^ l <
        ((1 + 5) * 4) ^ l * ∑ i ∈ Finset.range 4, (Nat.choose 5 i * 5 ^ i) ^ l := by
    clear * - l hl base_B
    exact base_B l 5 5 2 hl (by norm_num)
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])

  have res_5_6 (l : ℕ) (hl : 0 < l) :
      (6 : ℕ) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 6 i * 5 ^ i) ^ l <
        ((1 + 5) * 5) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 6 i * 5 ^ i) ^ l := by
    clear * - l hl base_B
    exact base_B l 5 6 3 hl (by norm_num)
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])

  have res_5_7 (l : ℕ) (hl : 0 < l) :
      (6 : ℕ) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 7 i * 5 ^ i) ^ l <
        ((1 + 5) * 5) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 7 i * 5 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 2 ≤ l
    · exact base_frac_k l 2 5 7 4 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_5_8 (l : ℕ) (hl : 0 < l) :
      (7 : ℕ) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 8 i * 5 ^ i) ^ l <
        ((1 + 5) * 6) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 8 i * 5 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 5 8 5 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_5_9 (l : ℕ) (hl : 0 < l) :
      (7 : ℕ) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 9 i * 5 ^ i) ^ l <
        ((1 + 5) * 6) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 9 i * 5 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 5 9 5 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_5_10 (l : ℕ) (hl : 0 < l) :
      (8 : ℕ) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 10 i * 5 ^ i) ^ l <
        ((1 + 5) * 7) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 10 i * 5 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 5 10 6 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_5_11 (l : ℕ) (hl : 0 < l) :
      (8 : ℕ) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 11 i * 5 ^ i) ^ l <
        ((1 + 5) * 7) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 11 i * 5 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 5 11 6 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_5_12 (l : ℕ) (hl : 0 < l) :
      (9 : ℕ) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 12 i * 5 ^ i) ^ l <
        ((1 + 5) * 8) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 12 i * 5 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 5 12 7 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_5_13 (l : ℕ) (hl : 0 < l) :
      (9 : ℕ) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 13 i * 5 ^ i) ^ l <
        ((1 + 5) * 8) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 13 i * 5 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 5 13 7 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_5_14 (l : ℕ) (hl : 0 < l) :
      (10 : ℕ) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 14 i * 5 ^ i) ^ l <
        ((1 + 5) * 9) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 14 i * 5 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 5 14 8 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_5_15 (l : ℕ) (hl : 0 < l) :
      (10 : ℕ) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 15 i * 5 ^ i) ^ l <
        ((1 + 5) * 9) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 15 i * 5 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 5 15 8 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_5_16 (l : ℕ) (hl : 0 < l) :
      (10 : ℕ) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 16 i * 5 ^ i) ^ l <
        ((1 + 5) * 9) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 16 i * 5 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 5 16 8 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_6_5 (l : ℕ) (hl : 0 < l) :
      (5 : ℕ) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 5 i * 6 ^ i) ^ l <
        ((1 + 6) * 4) ^ l * ∑ i ∈ Finset.range 4, (Nat.choose 5 i * 6 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 3 ≤ l
    · exact base_frac_k l 3 6 5 3 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 3 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_6_6 (l : ℕ) (hl : 0 < l) :
      (6 : ℕ) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 6 i * 6 ^ i) ^ l <
        ((1 + 6) * 5) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 6 i * 6 ^ i) ^ l := by
    clear * - l hl base_B
    exact base_B l 6 6 3 hl (by norm_num)
      (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])

  have res_6_7 (l : ℕ) (hl : 0 < l) :
      (6 : ℕ) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 7 i * 6 ^ i) ^ l <
        ((1 + 6) * 5) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 7 i * 6 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 6 7 4 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_6_8 (l : ℕ) (hl : 0 < l) :
      (7 : ℕ) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 8 i * 6 ^ i) ^ l <
        ((1 + 6) * 6) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 8 i * 6 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 6 8 5 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_6_9 (l : ℕ) (hl : 0 < l) :
      (7 : ℕ) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 9 i * 6 ^ i) ^ l <
        ((1 + 6) * 6) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 9 i * 6 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 6 9 5 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_6_10 (l : ℕ) (hl : 0 < l) :
      (8 : ℕ) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 10 i * 6 ^ i) ^ l <
        ((1 + 6) * 7) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 10 i * 6 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 6 10 6 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_6_11 (l : ℕ) (hl : 0 < l) :
      (8 : ℕ) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 11 i * 6 ^ i) ^ l <
        ((1 + 6) * 7) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 11 i * 6 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 6 11 6 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_6_12 (l : ℕ) (hl : 0 < l) :
      (9 : ℕ) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 12 i * 6 ^ i) ^ l <
        ((1 + 6) * 8) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 12 i * 6 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 6 12 7 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_6_13 (l : ℕ) (hl : 0 < l) :
      (9 : ℕ) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 13 i * 6 ^ i) ^ l <
        ((1 + 6) * 8) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 13 i * 6 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 6 13 7 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_6_14 (l : ℕ) (hl : 0 < l) :
      (10 : ℕ) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 14 i * 6 ^ i) ^ l <
        ((1 + 6) * 9) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 14 i * 6 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 6 14 8 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_6_15 (l : ℕ) (hl : 0 < l) :
      (10 : ℕ) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 15 i * 6 ^ i) ^ l <
        ((1 + 6) * 9) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 15 i * 6 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 6 15 8 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_6_16 (l : ℕ) (hl : 0 < l) :
      (11 : ℕ) ^ l * ∑ i ∈ Finset.range 11, (Nat.choose 16 i * 6 ^ i) ^ l <
        ((1 + 6) * 10) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 16 i * 6 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 6 16 9 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_7_5 (l : ℕ) (hl : 0 < l) :
      (5 : ℕ) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 5 i * 7 ^ i) ^ l <
        ((1 + 7) * 4) ^ l * ∑ i ∈ Finset.range 4, (Nat.choose 5 i * 7 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 2 ≤ l
    · exact base_frac_k l 2 7 5 3 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_7_6 (l : ℕ) (hl : 0 < l) :
      (6 : ℕ) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 6 i * 7 ^ i) ^ l <
        ((1 + 7) * 5) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 6 i * 7 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 3 ≤ l
    · exact base_frac_k l 3 7 6 4 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 3 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_7_7 (l : ℕ) (hl : 0 < l) :
      (6 : ℕ) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 7 i * 7 ^ i) ^ l <
        ((1 + 7) * 5) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 7 i * 7 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 7 7 4 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_7_8 (l : ℕ) (hl : 0 < l) :
      (7 : ℕ) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 8 i * 7 ^ i) ^ l <
        ((1 + 7) * 6) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 8 i * 7 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 7 8 5 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_7_9 (l : ℕ) (hl : 0 < l) :
      (7 : ℕ) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 9 i * 7 ^ i) ^ l <
        ((1 + 7) * 6) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 9 i * 7 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 7 9 5 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_7_10 (l : ℕ) (hl : 0 < l) :
      (8 : ℕ) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 10 i * 7 ^ i) ^ l <
        ((1 + 7) * 7) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 10 i * 7 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 7 10 6 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_7_11 (l : ℕ) (hl : 0 < l) :
      (8 : ℕ) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 11 i * 7 ^ i) ^ l <
        ((1 + 7) * 7) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 11 i * 7 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 7 11 6 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_7_12 (l : ℕ) (hl : 0 < l) :
      (9 : ℕ) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 12 i * 7 ^ i) ^ l <
        ((1 + 7) * 8) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 12 i * 7 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 7 12 7 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_7_13 (l : ℕ) (hl : 0 < l) :
      (9 : ℕ) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 13 i * 7 ^ i) ^ l <
        ((1 + 7) * 8) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 13 i * 7 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 7 13 7 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_7_14 (l : ℕ) (hl : 0 < l) :
      (10 : ℕ) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 14 i * 7 ^ i) ^ l <
        ((1 + 7) * 9) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 14 i * 7 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 7 14 8 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_7_15 (l : ℕ) (hl : 0 < l) :
      (10 : ℕ) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 15 i * 7 ^ i) ^ l <
        ((1 + 7) * 9) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 15 i * 7 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 7 15 8 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_7_16 (l : ℕ) (hl : 0 < l) :
      (11 : ℕ) ^ l * ∑ i ∈ Finset.range 11, (Nat.choose 16 i * 7 ^ i) ^ l <
        ((1 + 7) * 10) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 16 i * 7 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 7 16 9 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_8_5 (l : ℕ) (hl : 0 < l) :
      (5 : ℕ) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 5 i * 8 ^ i) ^ l <
        ((1 + 8) * 4) ^ l * ∑ i ∈ Finset.range 4, (Nat.choose 5 i * 8 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 2 ≤ l
    · exact base_frac_k l 2 8 5 3 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_8_6 (l : ℕ) (hl : 0 < l) :
      (6 : ℕ) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 6 i * 8 ^ i) ^ l <
        ((1 + 8) * 5) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 6 i * 8 ^ i) ^ l := by
    clear * - l hl base_frac_k
    by_cases hk : 2 ≤ l
    · exact base_frac_k l 2 8 6 4 (by norm_num) hk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_8_7 (l : ℕ) (hl : 0 < l) :
      (6 : ℕ) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 7 i * 8 ^ i) ^ l <
        ((1 + 8) * 5) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 7 i * 8 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 8 7 4 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_8_8 (l : ℕ) (hl : 0 < l) :
      (7 : ℕ) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 8 i * 8 ^ i) ^ l <
        ((1 + 8) * 6) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 8 i * 8 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 8 8 5 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_8_9 (l : ℕ) (hl : 0 < l) :
      (7 : ℕ) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 9 i * 8 ^ i) ^ l <
        ((1 + 8) * 6) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 9 i * 8 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 8 9 5 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_8_10 (l : ℕ) (hl : 0 < l) :
      (8 : ℕ) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 10 i * 8 ^ i) ^ l <
        ((1 + 8) * 7) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 10 i * 8 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 8 10 6 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_8_11 (l : ℕ) (hl : 0 < l) :
      (8 : ℕ) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 11 i * 8 ^ i) ^ l <
        ((1 + 8) * 7) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 11 i * 8 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 8 11 6 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_8_12 (l : ℕ) (hl : 0 < l) :
      (9 : ℕ) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 12 i * 8 ^ i) ^ l <
        ((1 + 8) * 8) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 12 i * 8 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 8 12 7 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_8_13 (l : ℕ) (hl : 0 < l) :
      (9 : ℕ) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 13 i * 8 ^ i) ^ l <
        ((1 + 8) * 8) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 13 i * 8 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 8 13 7 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_8_14 (l : ℕ) (hl : 0 < l) :
      (10 : ℕ) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 14 i * 8 ^ i) ^ l <
        ((1 + 8) * 9) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 14 i * 8 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 8 14 8 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_8_15 (l : ℕ) (hl : 0 < l) :
      (10 : ℕ) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 15 i * 8 ^ i) ^ l <
        ((1 + 8) * 9) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 15 i * 8 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 8 15 8 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_8_16 (l : ℕ) (hl : 0 < l) :
      (11 : ℕ) ^ l * ∑ i ∈ Finset.range 11, (Nat.choose 16 i * 8 ^ i) ^ l <
        ((1 + 8) * 10) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 16 i * 8 ^ i) ^ l := by
    clear * - l hl base_frac_k
    exact base_frac_k l 1 8 16 9 (by norm_num) hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

  have res_1_8 (l : ℕ) (hl : 0 < l) :
      (6 : ℕ) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 8 i * 1 ^ i) ^ l <
        ((1 + 1) * 5) ^ l * ∑ i ∈ Finset.range 5, (Nat.choose 8 i * 1 ^ i) ^ l := by
    clear * - l hl base_Bk
    by_cases hk : 2 ≤ l
    · exact base_Bk l 2 1 8 3 hk hl (by norm_num)
        (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
        (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_10 (l : ℕ) (hl : 0 < l) :
      (7 : ℕ) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 10 i * 1 ^ i) ^ l <
        ((1 + 1) * 6) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 10 i * 1 ^ i) ^ l := by
    clear * - l hl base_Bk
    by_cases hk : 2 ≤ l
    · exact base_Bk l 2 1 10 4 hk hl (by norm_num)
        (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
        (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_11 (l : ℕ) (hl : 0 < l) :
      (7 : ℕ) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 11 i * 1 ^ i) ^ l <
        ((1 + 1) * 6) ^ l * ∑ i ∈ Finset.range 6, (Nat.choose 11 i * 1 ^ i) ^ l := by
    clear * - l hl base_Bk
    by_cases hk : 2 ≤ l
    · exact base_Bk l 2 1 11 4 hk hl (by norm_num)
        (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
        (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_12 (l : ℕ) (hl : 0 < l) :
      (8 : ℕ) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 12 i * 1 ^ i) ^ l <
        ((1 + 1) * 7) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 12 i * 1 ^ i) ^ l := by
    clear * - l hl base_Bk
    by_cases hk : 2 ≤ l
    · exact base_Bk l 2 1 12 5 hk hl (by norm_num)
        (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
        (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_13 (l : ℕ) (hl : 0 < l) :
      (8 : ℕ) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 13 i * 1 ^ i) ^ l <
        ((1 + 1) * 7) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 13 i * 1 ^ i) ^ l := by
    clear * - l hl base_Bk
    by_cases hk : 2 ≤ l
    · exact base_Bk l 2 1 13 5 hk hl (by norm_num)
        (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
        (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_14 (l : ℕ) (hl : 0 < l) :
      (8 : ℕ) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 14 i * 1 ^ i) ^ l <
        ((1 + 1) * 7) ^ l * ∑ i ∈ Finset.range 7, (Nat.choose 14 i * 1 ^ i) ^ l := by
    clear * - l hl base_Bk
    by_cases hk : 2 ≤ l
    · exact base_Bk l 2 1 14 5 hk hl (by norm_num)
        (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
        (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_15 (l : ℕ) (hl : 0 < l) :
      (9 : ℕ) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 15 i * 1 ^ i) ^ l <
        ((1 + 1) * 8) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 15 i * 1 ^ i) ^ l := by
    clear * - l hl base_Bk
    by_cases hk : 2 ≤ l
    · exact base_Bk l 2 1 15 6 hk hl (by norm_num)
        (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
        (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_16 (l : ℕ) (hl : 0 < l) :
      (9 : ℕ) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 16 i * 1 ^ i) ^ l <
        ((1 + 1) * 8) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 16 i * 1 ^ i) ^ l := by
    clear * - l hl base_Bk
    by_cases hk : 2 ≤ l
    · exact base_Bk l 2 1 16 6 hk hl (by norm_num)
        (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
        (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_17 (l : ℕ) (hl : 0 < l) :
      (9 : ℕ) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 17 i * 1 ^ i) ^ l <
        ((1 + 1) * 8) ^ l * ∑ i ∈ Finset.range 8, (Nat.choose 17 i * 1 ^ i) ^ l := by
    clear * - l hl base_Bk
    by_cases hk : 2 ≤ l
    · exact base_Bk l 2 1 17 6 hk hl (by norm_num)
        (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
        (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_18 (l : ℕ) (hl : 0 < l) :
      (10 : ℕ) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 18 i * 1 ^ i) ^ l <
        ((1 + 1) * 9) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 18 i * 1 ^ i) ^ l := by
    clear * - l hl base_Bk
    by_cases hk : 2 ≤ l
    · exact base_Bk l 2 1 18 7 hk hl (by norm_num)
        (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
        (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_19 (l : ℕ) (hl : 0 < l) :
      (10 : ℕ) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 19 i * 1 ^ i) ^ l <
        ((1 + 1) * 9) ^ l * ∑ i ∈ Finset.range 9, (Nat.choose 19 i * 1 ^ i) ^ l := by
    clear * - l hl base_Bk
    by_cases hk : 2 ≤ l
    · exact base_Bk l 2 1 19 7 hk hl (by norm_num)
        (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
        (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have res_1_21 (l : ℕ) (hl : 0 < l) :
      (11 : ℕ) ^ l * ∑ i ∈ Finset.range 11, (Nat.choose 21 i * 1 ^ i) ^ l <
        ((1 + 1) * 10) ^ l * ∑ i ∈ Finset.range 10, (Nat.choose 21 i * 1 ^ i) ^ l := by
    clear * - l hl base_Bk
    by_cases hk : 2 ≤ l
    · exact base_Bk l 2 1 21 8 hk hl (by norm_num)
        (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
        (by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial])
    · have hlt : l < 2 := by omega
      interval_cases l
      all_goals
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]

  have base_all (l a m : ℕ) (hl : 0 < l) (ha : 0 < a) (hm : 2 ≤ m) :
      ((a * m + a + 2) / (2 * a + 1) + 3) ^ l *
          ∑ i ∈ Finset.range ((a * m + a + 2) / (2 * a + 1) + 3), (m.choose i * a ^ i) ^ l <
        ((1 + a) * ((a * m + a + 2) / (2 * a + 1) + 2)) ^ l *
          ∑ i ∈ Finset.range ((a * m + a + 2) / (2 * a + 1) + 2), (m.choose i * a ^ i) ^ l := by
    clear * - l a m hl ha hm base_main res_1_5 res_1_6 res_1_7 res_1_9 res_1_20 res_1_22 res_1_23 res_1_24 res_1_25 res_1_26 res_1_27 res_1_28 res_1_29 res_1_30 res_1_31 res_1_32 res_1_33 res_1_34 res_1_35 res_1_36 res_1_37 res_1_38 res_1_39 res_1_40 res_1_41 res_1_42 res_1_43 res_1_44 res_1_45 res_1_46 res_1_47 res_1_48 res_1_49 res_1_50 res_1_51 res_1_52 res_1_53 res_1_54 res_1_55 res_1_56 res_1_57 res_1_58 res_1_59 res_1_60 res_1_61 res_1_62 res_1_63 res_1_64 res_1_65 res_2_5 res_2_6 res_2_7 res_2_8 res_2_9 res_2_10 res_2_11 res_2_12 res_2_13 res_2_14 res_2_15 res_2_16 res_3_5 res_3_6 res_3_7 res_3_8 res_3_9 res_3_10 res_3_11 res_3_12 res_3_13 res_3_14 res_3_15 res_3_16 res_4_5 res_4_6 res_4_7 res_4_8 res_4_9 res_4_10 res_4_11 res_4_12 res_4_13 res_4_14 res_4_15 res_4_16 res_5_5 res_5_6 res_5_7 res_5_8 res_5_9 res_5_10 res_5_11 res_5_12 res_5_13 res_5_14 res_5_15 res_5_16 res_6_5 res_6_6 res_6_7 res_6_8 res_6_9 res_6_10 res_6_11 res_6_12 res_6_13 res_6_14 res_6_15 res_6_16 res_7_5 res_7_6 res_7_7 res_7_8 res_7_9 res_7_10 res_7_11 res_7_12 res_7_13 res_7_14 res_7_15 res_7_16 res_8_5 res_8_6 res_8_7 res_8_8 res_8_9 res_8_10 res_8_11 res_8_12 res_8_13 res_8_14 res_8_15 res_8_16 res_1_8 res_1_10 res_1_11 res_1_12 res_1_13 res_1_14 res_1_15 res_1_16 res_1_17 res_1_18 res_1_19 res_1_21
    by_cases hR : (a = 1 ∧ 5 ≤ m ∧ m ≤ 65) ∨ (2 ≤ a ∧ a ≤ 8 ∧ 5 ≤ m ∧ m ≤ 16)
    swap
    · exact base_main l a m hl ha hm hR
    rcases hR with ⟨rfl, h5, h65⟩ | ⟨h2, h8, h5, h16⟩
    · interval_cases m
      · exact res_1_5 l hl
      · exact res_1_6 l hl
      · exact res_1_7 l hl
      · exact res_1_8 l hl
      · exact res_1_9 l hl
      · exact res_1_10 l hl
      · exact res_1_11 l hl
      · exact res_1_12 l hl
      · exact res_1_13 l hl
      · exact res_1_14 l hl
      · exact res_1_15 l hl
      · exact res_1_16 l hl
      · exact res_1_17 l hl
      · exact res_1_18 l hl
      · exact res_1_19 l hl
      · exact res_1_20 l hl
      · exact res_1_21 l hl
      · exact res_1_22 l hl
      · exact res_1_23 l hl
      · exact res_1_24 l hl
      · exact res_1_25 l hl
      · exact res_1_26 l hl
      · exact res_1_27 l hl
      · exact res_1_28 l hl
      · exact res_1_29 l hl
      · exact res_1_30 l hl
      · exact res_1_31 l hl
      · exact res_1_32 l hl
      · exact res_1_33 l hl
      · exact res_1_34 l hl
      · exact res_1_35 l hl
      · exact res_1_36 l hl
      · exact res_1_37 l hl
      · exact res_1_38 l hl
      · exact res_1_39 l hl
      · exact res_1_40 l hl
      · exact res_1_41 l hl
      · exact res_1_42 l hl
      · exact res_1_43 l hl
      · exact res_1_44 l hl
      · exact res_1_45 l hl
      · exact res_1_46 l hl
      · exact res_1_47 l hl
      · exact res_1_48 l hl
      · exact res_1_49 l hl
      · exact res_1_50 l hl
      · exact res_1_51 l hl
      · exact res_1_52 l hl
      · exact res_1_53 l hl
      · exact res_1_54 l hl
      · exact res_1_55 l hl
      · exact res_1_56 l hl
      · exact res_1_57 l hl
      · exact res_1_58 l hl
      · exact res_1_59 l hl
      · exact res_1_60 l hl
      · exact res_1_61 l hl
      · exact res_1_62 l hl
      · exact res_1_63 l hl
      · exact res_1_64 l hl
      · exact res_1_65 l hl
    · interval_cases a <;> interval_cases m
      · exact res_2_5 l hl
      · exact res_2_6 l hl
      · exact res_2_7 l hl
      · exact res_2_8 l hl
      · exact res_2_9 l hl
      · exact res_2_10 l hl
      · exact res_2_11 l hl
      · exact res_2_12 l hl
      · exact res_2_13 l hl
      · exact res_2_14 l hl
      · exact res_2_15 l hl
      · exact res_2_16 l hl
      · exact res_3_5 l hl
      · exact res_3_6 l hl
      · exact res_3_7 l hl
      · exact res_3_8 l hl
      · exact res_3_9 l hl
      · exact res_3_10 l hl
      · exact res_3_11 l hl
      · exact res_3_12 l hl
      · exact res_3_13 l hl
      · exact res_3_14 l hl
      · exact res_3_15 l hl
      · exact res_3_16 l hl
      · exact res_4_5 l hl
      · exact res_4_6 l hl
      · exact res_4_7 l hl
      · exact res_4_8 l hl
      · exact res_4_9 l hl
      · exact res_4_10 l hl
      · exact res_4_11 l hl
      · exact res_4_12 l hl
      · exact res_4_13 l hl
      · exact res_4_14 l hl
      · exact res_4_15 l hl
      · exact res_4_16 l hl
      · exact res_5_5 l hl
      · exact res_5_6 l hl
      · exact res_5_7 l hl
      · exact res_5_8 l hl
      · exact res_5_9 l hl
      · exact res_5_10 l hl
      · exact res_5_11 l hl
      · exact res_5_12 l hl
      · exact res_5_13 l hl
      · exact res_5_14 l hl
      · exact res_5_15 l hl
      · exact res_5_16 l hl
      · exact res_6_5 l hl
      · exact res_6_6 l hl
      · exact res_6_7 l hl
      · exact res_6_8 l hl
      · exact res_6_9 l hl
      · exact res_6_10 l hl
      · exact res_6_11 l hl
      · exact res_6_12 l hl
      · exact res_6_13 l hl
      · exact res_6_14 l hl
      · exact res_6_15 l hl
      · exact res_6_16 l hl
      · exact res_7_5 l hl
      · exact res_7_6 l hl
      · exact res_7_7 l hl
      · exact res_7_8 l hl
      · exact res_7_9 l hl
      · exact res_7_10 l hl
      · exact res_7_11 l hl
      · exact res_7_12 l hl
      · exact res_7_13 l hl
      · exact res_7_14 l hl
      · exact res_7_15 l hl
      · exact res_7_16 l hl
      · exact res_8_5 l hl
      · exact res_8_6 l hl
      · exact res_8_7 l hl
      · exact res_8_8 l hl
      · exact res_8_9 l hl
      · exact res_8_10 l hl
      · exact res_8_11 l hl
      · exact res_8_12 l hl
      · exact res_8_13 l hl
      · exact res_8_14 l hl
      · exact res_8_15 l hl
      · exact res_8_16 l hl
  intro l a m hl ha hm
  exact base_all l a m hl ha hm

-- The dominant-term and large-weight arguments for this reduction.

set_option maxHeartbeats 20000000 in
private theorem proved_regimes :
    (∀ l a m : ℕ, 0 < l → 0 < a → 2 ≤ m → m / 2 ≤ a * (m % 2 + 1) →
      ∃ r ≤ m, (∀ s ≤ m, s ≠ r → x m l (a : ℝ) s < x m l (a : ℝ) r) ∧
        (a * m + a + 2) / (2 * a + 1) ≤ r + 1 ∧ r ≤ (a * m + a + 2) / (2 * a + 1) + 1) ∧
    (∀ a m l r : ℕ, 0 < a → 2 ≤ m → 0 < l → m ^ 3 * (m + 1) ≤ l → r < m →
      x m l (a : ℝ) r ≠ x m l (a : ℝ) (r + 1)) ∧
    (∀ a : ℝ, 0 < a → ∀ l m r : ℕ, 0 < l → 0 < r → r < m → m ≤ 2 * r + 1 →
      x m l a (r + 1) < x m l a r) := by
  let row (a : ℝ) (l m r : ℕ) : ℝ :=
    ∑ i ∈ Finset.range (r + 1), ((m.choose i : ℝ) * a ^ i) ^ l

  have denom_lower (a : ℝ) (ha : 0 < a) (l r : ℕ) (hl : 0 < l) :
      (1 + a ^ l) * row a l r r ≤ row a l (r + 1) (r + 1) := by
    have pascal (i : ℕ) : ((r + 1).choose (i + 1) : ℝ) * a ^ (i + 1) =
        (r.choose (i + 1) : ℝ) * a ^ (i + 1) + a * ((r.choose i : ℝ) * a ^ i) := by
      rw [Nat.choose_succ_succ', Nat.cast_add, pow_succ]
      ring
    have term (i : ℕ) :
        ((r.choose (i + 1) : ℝ) * a ^ (i + 1)) ^ l +
          a ^ l * ((r.choose i : ℝ) * a ^ i) ^ l ≤
        (((r + 1).choose (i + 1) : ℝ) * a ^ (i + 1)) ^ l := by
      rw [pascal, ← mul_pow]
      exact pow_add_pow_le (by positivity) (by positivity) hl.ne'
    have hs := Finset.sum_le_sum (s := Finset.range (r + 1)) fun i _ => term i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    unfold row
    rw [Finset.sum_range_succ' (n := r + 1)]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_pow] at *
    linarith [D_shift a l r hl]

  have descent_half (a : ℝ) (ha : 0 < a) (l m r : ℕ) (hl : 0 < l)
      (hr : 0 < r) (hrm : r < m) (hm : m ≤ 2 * r + 1) :
      x m l a (r + 1) < x m l a r := by
    let t (i : ℕ) : ℝ := (m.choose i : ℝ) * a ^ i
    have hrrec : (m.choose (r + 1) : ℝ) * ((r : ℝ) + 1) =
        (m.choose r : ℝ) * ((m : ℝ) - r) := by
      have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_succ_right_eq m r)
      simpa [Nat.cast_sub hrm.le] using h
    have hrbound : ((m : ℝ) - r) ≤ (r : ℝ) + 1 := by
      have h : (m : ℝ) ≤ 2 * (r : ℝ) + 1 := by exact_mod_cast hm
      linarith
    have hchoose : (m.choose (r + 1) : ℝ) ≤ (m.choose r : ℝ) := by
      apply le_of_mul_le_mul_right _ (show (0 : ℝ) < (r : ℝ) + 1 by positivity)
      rw [hrrec]
      exact mul_le_mul_of_nonneg_left hrbound (by positivity)
    have ht : t (r + 1) ≤ a * t r := by
      dsimp [t]
      rw [pow_succ]
      calc
        (m.choose (r + 1) : ℝ) * (a ^ r * a) ≤ (m.choose r : ℝ) * (a ^ r * a) :=
          mul_le_mul_of_nonneg_right hchoose (by positivity)
        _ = a * ((m.choose r : ℝ) * a ^ r) := by ring
    have hpow : t (r + 1) ^ l ≤ a ^ l * t r ^ l := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by dsimp [t]; positivity) ht l
    have hpos : 0 < row a l m r := by
      apply Finset.sum_pos'
      · intro i _; positivity
      · exact ⟨0, by simp, by simp⟩
    have hrlt : t r ^ l < row a l m r := by
      unfold row
      rw [Finset.sum_range_succ]
      change t r ^ l < (∑ i ∈ Finset.range r, t i ^ l) + t r ^ l
      have hprefix : 0 < ∑ i ∈ Finset.range r, t i ^ l := by
        apply Finset.sum_pos'
        · intro i _; dsimp [t]; positivity
        · exact ⟨0, Finset.mem_range.2 hr, by simp [t]⟩
      linarith
    have hstep : row a l m (r + 1) = row a l m r + t (r + 1) ^ l := by
      simp only [row, Finset.sum_range_succ (n := r + 1), t]
    have hnum : row a l m (r + 1) < (1 + a ^ l) * row a l m r := by
      rw [hstep]
      have h := mul_lt_mul_of_pos_left hrlt (pow_pos ha l)
      linarith [hpow]
    change row a l m (r + 1) / row a l (r + 1) (r + 1) < row a l m r / row a l r r
    have hd0 : 0 < row a l r r := tail_D_pos a ha l r
    have hd1 : 0 < row a l (r + 1) (r + 1) := tail_D_pos a ha l (r + 1)
    apply (div_lt_div_iff₀ hd1 hd0).2
    calc
      row a l m (r + 1) * row a l r r <
          ((1 + a ^ l) * row a l m r) * row a l r r :=
        mul_lt_mul_of_pos_right hnum (tail_D_pos a ha l r)
      _ = row a l m r * ((1 + a ^ l) * row a l r r) := by ring
      _ ≤ row a l m r * row a l (r + 1) (r + 1) :=
        mul_le_mul_of_nonneg_left (denom_lower a ha l r hl) hpos.le

  have large_weight (l a m : ℕ) (hl : 0 < l) (ha : 0 < a) (hm : 2 ≤ m)
      (hlarge : m / 2 ≤ a * (m % 2 + 1)) :
      ∃ r ≤ m, (∀ s ≤ m, s ≠ r → x m l (a : ℝ) s < x m l (a : ℝ) r) ∧
          (a * m + a + 2) / (2 * a + 1) ≤ r + 1 ∧ r ≤ (a * m + a + 2) / (2 * a + 1) + 1 := by
    let k := m / 2
    let e := m % 2
    have hk : 0 < k := by dsimp [k]; omega
    have he : e ≤ 1 := by dsimp [e]; omega
    have hme : m = 2 * k + e := by dsimp [k, e]; omega
    have hka : k ≤ a * (e + 1) := hlarge
    have asc (i : ℕ) (hi : i < k) : x m l (a : ℝ) i < x m l (a : ℝ) (i + 1) := by
      apply ascent l a m i hl ha
      have hki : i + 1 ≤ k := by omega
      have hau := Nat.mul_le_mul_left (2 * a + 1) hki
      nlinarith
    have desc (i : ℕ) (hi : k ≤ i) (him : i < m) : x m l (a : ℝ) (i + 1) < x m l (a : ℝ) i :=
      descent_half (a : ℝ) (by exact_mod_cast ha) l m i hl (by omega) him (by omega)
    have hmono : StrictMonoOn (x m l (a : ℝ)) (Set.Iic k) :=
      strictMonoOn_Iic_of_lt_succ fun i hi => by simpa using asc i hi
    have hanti : StrictAntiOn (x m l (a : ℝ)) (Set.Icc k m) := by
      refine strictAntiOn_of_succ_lt Set.ordConnected_Icc ?_
      intro i _ hi his
      have hlo : k ≤ i := hi.1
      have hhi : i + 1 ≤ m := by simpa using his.2
      simpa using desc i hlo (by omega)
    have low : 2 * k ≤ m := by omega
    have high : m ≤ 2 * k + 1 := by omega
    have ka : k ≤ 2 * a := le_trans hka (by nlinarith)
    have pos : 0 < 2 * a + 1 := by omega
    refine ⟨k, by omega, ?_, ?_, ?_⟩
    · intro s hsm hsk
      rcases lt_or_gt_of_ne hsk with h | h
      · exact hmono (show s ∈ Set.Iic k from h.le) (Set.mem_Iic.2 (le_refl k)) h
      · exact hanti ⟨le_rfl, by omega⟩ ⟨h.le, hsm⟩ h
    · apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul pos).2
      nlinarith [Nat.mul_le_mul_left a high]
    · have h : k - 1 ≤ (a * m + a + 2) / (2 * a + 1) := by
        apply (Nat.le_div_iff_mul_le pos).2
        have hk' : k - 1 + 1 = k := by omega
        nlinarith [Nat.mul_le_mul_left a low, congrArg (fun n : ℕ => n * (2 * a + 1)) hk']
      omega




  have shift_dominant_unequal (a d b : ℕ) (hd : 0 < d)
      (hb : 0 < b) (hba : b ≤ a) : ¬ (a * d + b ∣ (a * d + b + d) ^ 2) := by
    set t := a * d + b with ht
    intro h
    have hdecomp : (t + d) ^ 2 = t * (t + 2 * d) + d ^ 2 := by ring
    rw [hdecomp, Nat.dvd_add_right (show t ∣ t * (t + 2 * d) from dvd_mul_right _ _)] at h
    obtain ⟨q, hq⟩ := h
    have hqpos : 0 < q := by
      by_contra! hzero
      have hz : q = 0 := by omega
      simp [hz, hd.ne'] at hq
    have hqd : a * q < d := by
      by_contra! hge
      have hmul := Nat.mul_le_mul_right d hge
      nlinarith [Nat.mul_pos hb hqpos]
    have hcarry : d ≤ b * q := by
      have hsucc : a * q + 1 ≤ d := by omega
      have hmul := Nat.mul_le_mul_left d hsucc
      nlinarith
    exact (not_le_of_gt hqd) (hcarry.trans (Nat.mul_le_mul_right q hba))

  have rational_power_separates (u v count l : ℕ) (hu : 0 < u) (hv : 0 < v) (huv : u ≠ v)
      (hl : v * count ≤ l) :
      (count : ℝ) < ((u : ℝ) / v) ^ l ∨ (count : ℝ) < ((v : ℝ) / u) ^ l := by
    have bound (n : ℕ) (hn : 0 < n) (hnv : n ≤ v) :
        (count : ℝ) < (1 + ((n : ℝ)⁻¹)) ^ l := by
      have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
      have hnn : 0 ≤ (n : ℝ)⁻¹ := by positivity
      have hb := one_add_le_pow_of_two_add_nonneg (a := (n : ℝ)⁻¹) (by positivity) l
      have hnl : n * count ≤ l := (Nat.mul_le_mul_right count hnv).trans hl
      have hr : (count : ℝ) ≤ (l : ℝ) * (n : ℝ)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hnR]
        exact_mod_cast (by simpa [mul_comm] using hnl : count * n ≤ l)
      linarith
    rcases lt_or_gt_of_ne huv with h | h
    · right
      refine (bound u hu h.le).trans_le (pow_le_pow_left₀ (by positivity) ?_ l)
      rw [le_div_iff₀ (by exact_mod_cast hu : (0 : ℝ) < u)]
      have hx : (u : ℝ) + 1 ≤ v := by exact_mod_cast h
      simpa [add_mul, one_mul, inv_mul_cancel₀ (by exact_mod_cast hu.ne' : (u : ℝ) ≠ 0)] using hx
    · left
      refine (bound v hv le_rfl).trans_le (pow_le_pow_left₀ (by positivity) ?_ l)
      rw [le_div_iff₀ (by exact_mod_cast hv : (0 : ℝ) < v)]
      have hx : (v : ℝ) + 1 ≤ u := by exact_mod_cast h
      simpa [add_mul, one_mul, inv_mul_cancel₀ (by exact_mod_cast hv.ne' : (v : ℝ) ≠ 0)] using hx





  let term (a n i : ℕ) : ℝ := (n.choose i : ℝ) * (a : ℝ) ^ i

  have term_pos (a n i : ℕ) (ha : 0 < a) (hi : i ≤ n) : 0 < term a n i := by
    have hc : (0 : ℝ) < n.choose i := by exact_mod_cast Nat.choose_pos hi
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    exact mul_pos hc (pow_pos ha' i)

  have term_adjacent (a n i : ℕ) :
      ((i : ℝ) + 1) * term a n (i + 1) = (a : ℝ) * ((n - i : ℕ) : ℝ) * term a n i := by
    have h : (n.choose (i + 1) : ℝ) * ((i : ℝ) + 1) =
        (n.choose i : ℝ) * ((n - i : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq n i
    unfold term
    rw [pow_succ]
    linear_combination ((a : ℝ) ^ (i + 1)) * h

  have term_step_le (a n i : ℕ) (h : i + 1 ≤ a * (n - i)) :
      term a n i ≤ term a n (i + 1) := by
    have h' : (i : ℝ) + 1 ≤ (a : ℝ) * ((n - i : ℕ) : ℝ) := by exact_mod_cast h
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < (i : ℝ) + 1 by positivity)
    rw [term_adjacent]
    exact mul_le_mul_of_nonneg_right h' (by unfold term; positivity)

  have term_step_ge (a n i : ℕ) (h : a * (n - i) ≤ i + 1) :
      term a n (i + 1) ≤ term a n i := by
    have h' : (a : ℝ) * ((n - i : ℕ) : ℝ) ≤ (i : ℝ) + 1 := by exact_mod_cast h
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < (i : ℝ) + 1 by positivity)
    rw [term_adjacent]
    exact mul_le_mul_of_nonneg_right h' (by unfold term; positivity)

  have mode_le (n a : ℕ) : n - n / (a + 1) ≤ n := Nat.sub_le ..

  have mode_max (n a : ℕ) (i : ℕ) (hi : i ≤ n) :
      term a n i ≤ term a n (n - n / (a + 1)) := by
    let d := n / (a + 1)
    let j := n - d
    have hd : d * (a + 1) ≤ n := Nat.div_mul_le_self ..
    have hdiv : n < (d + 1) * (a + 1) := by
      simpa [d, mul_comm] using Nat.lt_mul_div_succ n (show 0 < a + 1 by omega)
    have hdn : d ≤ n := Nat.div_le_self ..
    have hj : d + j = n := by dsimp [j]; omega
    have hjn : j ≤ n := Nat.sub_le ..
    have hlo : j * (a + 1) ≤ a * (n + 1) := by
      have h : n ≤ (d + 1) * (a + 1) - 1 := by omega
      have h' : (d + 1) * (a + 1) - 1 + 1 = (d + 1) * (a + 1) := by omega
      nlinarith
    have hhi : a * (n + 1) < (j + 1) * (a + 1) := by nlinarith
    have term_up (k : ℕ) (hk : k < j) : term a n k ≤ term a n (k + 1) := by
      apply term_step_le
      have hk' : k + 1 ≤ j := by omega
      have hn' : n - k + k = n := by omega
      nlinarith [Nat.mul_le_mul_right (a + 1) hk', congrArg (fun t : ℕ => a * t) hn']
    have term_down (k : ℕ) (hjk : j ≤ k) (hk : k < n) : term a n (k + 1) ≤ term a n k := by
      apply term_step_ge
      have hk' : j + 1 ≤ k + 1 := by omega
      have hn' : n - k + k = n := by omega
      nlinarith [Nat.mul_le_mul_right (a + 1) hk', congrArg (fun t : ℕ => a * t) hn']
    by_cases hij : i ≤ j
    · have hm : MonotoneOn (term a n) (Set.Iic j) := by
        refine monotoneOn_of_le_succ Set.ordConnected_Iic ?_
        intro k _ _ hk
        have hkj : k + 1 ≤ j := by simpa using hk
        simpa using term_up k (by omega)
      exact hm (Set.mem_Iic.2 hij) (Set.mem_Iic.2 (le_refl j)) hij
    · have hm : AntitoneOn (term a n) (Set.Icc j n) := by
        refine antitoneOn_of_succ_le Set.ordConnected_Icc ?_
        intro k _ hk hs
        have hkn : k + 1 ≤ n := by simpa using hs.2
        simpa using term_down k hk.1 (by omega)
      exact hm ⟨le_rfl, hjn⟩ ⟨by omega, hi⟩ (by omega)

  have prefix_max (n a k : ℕ) (ha : 0 < a) (hk : 2 * k ≤ n)
      (i : ℕ) (hi : i ≤ k) : term a n i ≤ term a n k := by
    have hm : MonotoneOn (term a n) (Set.Iic k) := by
      refine monotoneOn_of_le_succ Set.ordConnected_Iic ?_
      intro j _ _ hj
      have hj' : j + 1 ≤ k := by simpa using hj
      have hn : j + 1 ≤ n - j := by omega
      have ha' : 1 ≤ a := by omega
      have h := Nat.mul_le_mul_right (n - j) ha'
      simpa using term_step_le a n j (hn.trans (by simpa using h))
    exact hm (Set.mem_Iic.2 hi) (Set.mem_Iic.2 (le_refl k)) hi

  have norm_bounds (a n l k j : ℕ) (ha : 0 < a) (hj : j ≤ k) (hjn : j ≤ n)
      (hmax : ∀ i ≤ k, term a n i ≤ term a n j) :
      1 ≤ row (a : ℝ) l n k / term a n j ^ l ∧
        row (a : ℝ) l n k / term a n j ^ l ≤ (k : ℝ) + 1 := by
    have hpos := pow_pos (term_pos a n j ha hjn) l
    constructor
    · apply (le_div_iff₀ hpos).2
      rw [one_mul]
      exact Finset.single_le_sum (f := fun i => term a n i ^ l)
        (fun i _ => by unfold term; positivity) (Finset.mem_range_succ_iff.2 hj)
    · apply (div_le_iff₀ hpos).2
      calc
        row (a : ℝ) l n k ≤ ∑ _i ∈ Finset.range (k + 1), term a n j ^ l := by
          exact Finset.sum_le_sum (fun i hi =>
            pow_le_pow_left₀ (by unfold term; positivity) (hmax i (Finset.mem_range_succ_iff.1 hi)) l)
        _ = ((k : ℝ) + 1) * term a n j ^ l := by simp [nsmul_eq_mul]

  have term_row_same (a r j : ℕ) :
      (((r + 1 - j : ℕ) : ℝ)) * term a (r + 1) j = ((r : ℝ) + 1) * term a r j := by
    have h : (r.choose j : ℝ) * ((r : ℝ) + 1) =
        ((r + 1).choose j : ℝ) * ((r + 1 - j : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_mul_succ_eq r j
    unfold term
    linear_combination -((a : ℝ) ^ j) * h

  have term_row_shift (a r j : ℕ) :
      ((j : ℝ) + 1) * term a (r + 1) (j + 1) =
        (a : ℝ) * ((r : ℝ) + 1) * term a r j := by
    have h : ((r + 1).choose (j + 1) : ℝ) * ((j : ℝ) + 1) =
        (r.choose j : ℝ) * ((r : ℝ) + 1) := by
      exact_mod_cast (Nat.choose_succ_right_eq (r + 1) j).trans (Nat.choose_mul_succ_eq r j).symm
    unfold term
    rw [pow_succ]
    linear_combination ((a : ℝ) ^ (j + 1)) * h

  have dominant_ratio (a m r : ℕ) (ha : 0 < a) (hm : 2 * r + 2 ≤ m) :
      ∃ u : ℕ, 0 < u ∧
        (term a m (r + 1) * term a r (r - r / (a + 1)) =
          ((u : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2) *
            (term a m r * term a (r + 1) (r + 1 - (r + 1) / (a + 1)))) ∧
        (u = (r + 1) ^ 2 → (r + 1) * (a + 1) + a * r ≤ a * m) := by
    let d := r / (a + 1)
    let e := (r + 1) / (a + 1)
    let j := r - d
    let j' := r + 1 - e
    let s := r + 1
    let b := r % (a + 1) + 1
    have hd : d ≤ r := Nat.div_le_self ..
    have hj : j + d = r := Nat.sub_add_cancel hd
    have hmp : 0 < m - r := by omega
    have hsp : 0 < s := Nat.succ_pos r
    have hs : s = d * (a + 1) + b := by
      have h := Nat.mod_add_div r (a + 1)
      dsimp [s, d, b]
      rw [mul_comm (r / (a + 1)) (a + 1)]
      omega
    have hb : 0 < b := by dsimp [b]; omega
    have hbhi : b ≤ a + 1 := by
      have h := Nat.mod_lt r (show 0 < a + 1 by omega)
      dsimp [b]; omega
    have hpos : 0 < a + 1 := by omega
    have hsr : (s : ℝ) ≠ 0 := by dsimp [s]; push_cast; positivity
    have hA : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
    have hnum : (s : ℝ) * term a m (r + 1) = (a : ℝ) * ((m - r : ℕ) : ℝ) * term a m r := by
      simpa [s] using term_adjacent a m r
    by_cases hbs : b = a + 1
    · have hdiv : s = (d + 1) * (a + 1) := by rw [hs, hbs]; ring
      have he : e = d + 1 := by
        change s / (a + 1) = d + 1
        rw [hdiv, Nat.mul_div_cancel _ hpos]
      have hj' : j' = j := by
        change r + 1 - e = r - d
        rw [he]
        omega
      have hdiff : r + 1 - j = d + 1 := by
        calc
          r + 1 - j = (j + d) + 1 - j := by rw [hj]
          _ = d + 1 := by simp [Nat.add_assoc]
      have hden : ((d : ℝ) + 1) * term a (r + 1) j = (s : ℝ) * term a r j := by
        simpa [hdiff, s] using term_row_same a r j
      let u := a * (m - r) * (d + 1)
      refine ⟨u, Nat.mul_pos (Nat.mul_pos ha hmp) (Nat.succ_pos d), ?_, ?_⟩
      · change term a m (r + 1) * term a r j = (u : ℝ) / (s : ℝ) ^ 2 *
          (term a m r * term a (r + 1) j')
        rw [hj']
        field_simp [hsr]
        calc
          _ = ((s : ℝ) * term a m (r + 1)) * ((s : ℝ) * term a r j) := by ring
          _ = _ := by rw [hnum, ← hden]; dsimp [u]; push_cast; ring
      · intro h
        change u = s ^ 2 at h
        have hfac : a * (m - r) = s * (a + 1) := by
          apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos d)
          calc
            a * (m - r) * (d + 1) = s ^ 2 := h
            _ = s * (a + 1) * (d + 1) := by rw [pow_two, hdiv]; ring
        apply le_of_eq
        change s * (a + 1) + a * r = a * m
        rw [← hfac, ← Nat.mul_add, Nat.sub_add_cancel (show r ≤ m by omega)]
    · have hbl : b ≤ a := by omega
      have he : e = d := by
        change s / (a + 1) = d
        apply le_antisymm
        · apply Nat.le_of_lt_succ
          apply (Nat.div_lt_iff_lt_mul hpos).2
          nlinarith
        · apply (Nat.le_div_iff_mul_le hpos).2
          nlinarith
      have hj' : j' = j + 1 := by
        change r + 1 - e = r - d + 1
        rw [he]
        omega
      have hs' : s = a * d + b + d := by rw [hs]; ring
      have huj : j + 1 = a * d + b := by
        apply Nat.add_right_cancel (m := d)
        calc
          (j + 1) + d = (j + d) + 1 := by omega
          _ = s := by rw [hj]
          _ = (a * d + b) + d := hs' 
      let u := (m - r) * (j + 1)
      refine ⟨u, Nat.mul_pos hmp (Nat.succ_pos j), ?_, ?_⟩
      · change term a m (r + 1) * term a r j = (u : ℝ) / (s : ℝ) ^ 2 *
          (term a m r * term a (r + 1) j')
        rw [hj']
        field_simp [hsr]
        apply mul_left_cancel₀ hA
        have hden : ((j : ℝ) + 1) * term a (r + 1) (j + 1) =
            (a : ℝ) * (s : ℝ) * term a r j := by simpa [s] using term_row_shift a r j
        calc
          _ = ((s : ℝ) * term a m (r + 1)) * ((a : ℝ) * (s : ℝ) * term a r j) := by ring
          _ = _ := by rw [hnum, ← hden]; dsimp [u]; push_cast; ring
      · intro h
        change u = s ^ 2 at h
        by_cases hd0 : d = 0
        · have hjs : j + 1 = s := by change r - d + 1 = r + 1; rw [hd0, Nat.sub_zero]
          have hms : s < m - r := by dsimp [s]; omega
          have hmul := Nat.mul_lt_mul_of_pos_right hms hsp
          change (m - r) * (j + 1) = s ^ 2 at h
          rw [hjs, pow_two] at h
          exact ((ne_of_lt hmul) h.symm).elim
        · have hdvd : a * d + b ∣ (a * d + b + d) ^ 2 := by
            rw [← hs', ← h]
            dsimp [u]
            rw [huj]
            exact dvd_mul_left ..
          exact (shift_dominant_unequal a d b (Nat.pos_of_ne_zero hd0) hb hbl hdvd).elim

  have normalized_no_tie (u v count l : ℕ)
      (hu : 0 < u) (hv : 0 < v) (hne : u ≠ v) (hl : v * count ≤ l)
      (N₀ N₁ D₀ D₁ T₀ T₁ B₀ B₁ : ℝ)
      (ht₀ : 0 < T₀) (ht₁ : 0 < T₁) (hb₀ : 0 < B₀) (hb₁ : 0 < B₁)
      (hrel : T₁ * B₀ = ((u : ℝ) / v) * (T₀ * B₁))
      (hlo : 1 ≤ (N₁ / T₁ ^ l) * (D₀ / B₀ ^ l))
      (hhi : (N₁ / T₁ ^ l) * (D₀ / B₀ ^ l) ≤ count)
      (hlo' : 1 ≤ (N₀ / T₀ ^ l) * (D₁ / B₁ ^ l))
      (hhi' : (N₀ / T₀ ^ l) * (D₁ / B₁ ^ l) ≤ count) :
      N₁ * D₀ ≠ N₀ * D₁ := by
    intro heq
    let L := (N₁ / T₁ ^ l) * (D₀ / B₀ ^ l)
    let R := (N₀ / T₀ ^ l) * (D₁ / B₁ ^ l)
    have hL : (T₁ * B₀) ^ l * L = N₁ * D₀ := by
      dsimp [L]
      rw [mul_pow]
      field_simp [ht₁.ne', hb₀.ne']
    have hR : (T₀ * B₁) ^ l * R = N₀ * D₁ := by
      dsimp [R]
      rw [mul_pow]
      field_simp [ht₀.ne', hb₁.ne']
    have he : ((u : ℝ) / v) ^ l * L = R := by
      apply mul_left_cancel₀ (pow_ne_zero l (mul_ne_zero ht₀.ne' hb₁.ne'))
      rw [← mul_assoc, mul_comm ((T₀ * B₁) ^ l), ← mul_pow, ← hrel]
      exact hL.trans (heq.trans hR.symm)
    rcases rational_power_separates u v count l hu hv hne hl with h | h
    · have hmul := mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ ((u : ℝ) / v) ^ l)
      change ((u : ℝ) / v) ^ l * 1 ≤ ((u : ℝ) / v) ^ l * L at hmul
      rw [mul_one, he] at hmul
      exact (not_le_of_gt h) (hmul.trans hhi')
    · have hu' : (u : ℝ) ≠ 0 := by exact_mod_cast hu.ne'
      have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
      have hrecip : ((v : ℝ) / u) ^ l * ((u : ℝ) / v) ^ l = 1 := by
        rw [← mul_pow, show (v : ℝ) / u * ((u : ℝ) / v) = 1 by field_simp [hu', hv'], one_pow]
      have he' := congrArg (fun y : ℝ => ((v : ℝ) / u) ^ l * y) he
      change ((v : ℝ) / u) ^ l * (((u : ℝ) / v) ^ l * L) = ((v : ℝ) / u) ^ l * R at he'
      rw [← mul_assoc, hrecip, one_mul] at he'
      have hmul := mul_le_mul_of_nonneg_left hlo' (by positivity : 0 ≤ ((v : ℝ) / u) ^ l)
      change ((v : ℝ) / u) ^ l * 1 ≤ ((v : ℝ) / u) ^ l * R at hmul
      rw [mul_one, ← he'] at hmul
      exact (not_le_of_gt h) (hmul.trans hhi)

  have no_adjacent_tie_large_exponent (a m l r : ℕ) (ha : 0 < a) (hm : 2 ≤ m) (hl : 0 < l)
      (hlarge : m ^ 3 * (m + 1) ≤ l) (hr : r < m) :
      x m l (a : ℝ) r ≠ x m l (a : ℝ) (r + 1) := by
    by_cases hr0 : r = 0
    · subst r
      have hmul := Nat.mul_le_mul_left a hm
      exact (ascent l a m 0 hl ha (by nlinarith)).ne
    by_cases hcomp : m ≤ 2 * r + 1
    · exact (descent_half (a : ℝ) (by exact_mod_cast ha) l m r hl (by omega) hr hcomp).ne.symm
    have hsmall : 2 * r + 2 ≤ m := by omega
    obtain ⟨u, hu, hrel, hcase⟩ := dominant_ratio a m r ha hsmall
    by_cases hne : u = (r + 1) ^ 2
    · exact (ascent l a m r hl ha (hcase hne)).ne
    let s := r + 1
    let j := r - r / (a + 1)
    let j' := s - s / (a + 1)
    have hj : j ≤ r := mode_le r a
    have hj' : j' ≤ s := mode_le s a
    have hsm : s ≤ m := by omega
    have h₁ := norm_bounds a m l s s ha le_rfl hsm (prefix_max m a s ha (by dsimp [s]; omega))
    have h₂ := norm_bounds a r l r j ha hj hj (fun i hi => mode_max r a i hi)
    have h₃ := norm_bounds a m l r r ha le_rfl hr.le (prefix_max m a r ha (by omega))
    have h₄ := norm_bounds a s l s j' ha hj' hj' (fun i hi => mode_max s a i hi)
    have hstep : s ^ 2 * (s * (s + 1)) ≤ l := by
      calc
        _ ≤ m ^ 2 * (m * (m + 1)) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hsm 2) (Nat.mul_le_mul hsm (Nat.add_le_add_right hsm 1))
        _ = m ^ 3 * (m + 1) := by ring
        _ ≤ l := hlarge
    have hlo (p q : ℝ) (hp : 1 ≤ p) (hq : 1 ≤ q) : 1 ≤ p * q := by
      simpa using mul_le_mul hp hq (by positivity : 0 ≤ (1 : ℝ)) (by linarith : 0 ≤ p)
    have hhigh (p q : ℝ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hp' : p ≤ (s : ℝ) + 1) (hq' : q ≤ s) :
        p * q ≤ ((s * (s + 1) : ℕ) : ℝ) := by
      have h := mul_le_mul hp' hq' (by linarith : 0 ≤ q) (by positivity : 0 ≤ (s : ℝ) + 1)
      simpa [mul_comm] using h
    have hhi₁ : (row (a : ℝ) l m s / term a m s ^ l) * (row (a : ℝ) l r r / term a r j ^ l) ≤
        ((s * (s + 1) : ℕ) : ℝ) :=
      hhigh _ _ h₁.1 h₂.1 h₁.2 (by simpa [s] using h₂.2)
    have hhi₂ : (row (a : ℝ) l m r / term a m r ^ l) * (row (a : ℝ) l s s / term a s j' ^ l) ≤
        ((s * (s + 1) : ℕ) : ℝ) := by
      rw [mul_comm]
      exact hhigh _ _ h₄.1 h₃.1 h₄.2 (by simpa [s] using h₃.2)
    have H := normalized_no_tie u (s ^ 2) (s * (s + 1)) l hu
      (pow_pos (show 0 < s by dsimp [s]; omega) 2) hne hstep
      (row (a : ℝ) l m r) (row (a : ℝ) l m s) (row (a : ℝ) l r r) (row (a : ℝ) l s s)
      (term a m r) (term a m s) (term a r j) (term a s j')
      (term_pos a m r ha hr.le) (term_pos a m s ha hsm) (term_pos a r j ha hj) (term_pos a s j' ha hj')
      (by simpa only [Nat.cast_pow] using hrel) (hlo _ _ h₁.1 h₂.1) hhi₁ (hlo _ _ h₃.1 h₄.1) hhi₂
    intro heq
    have hD₀ : 0 < row (a : ℝ) l r r := tail_D_pos _ (by exact_mod_cast ha) _ _
    have hD₁ : 0 < row (a : ℝ) l s s := tail_D_pos _ (by exact_mod_cast ha) _ _
    exact H ((div_eq_div_iff hD₁.ne' hD₀.ne').1 heq.symm)
  exact ⟨large_weight, no_adjacent_tie_large_exponent, descent_half⟩

def H1 : Prop := ∀ l a m r : ℕ, 0 < l → 0 < a → Odd a → 2 ≤ m →
  l < m ^ 3 * (m + 1) → a * (m % 2 + 1) < m / 2 →
  1 ≤ r → 2 * r + 2 ≤ m →
  (a * m + a + 2) / (2 * a + 1) = r + 1 →
  a * m < (r + 1) * (a + 1) + a * r →
  (a : ℤ) ^ l ∣ ((r : ℤ) + 1) ^ l - (r : ℤ) ^ l →
  x m l (a : ℝ) (r + 2) ≤ x m l (a : ℝ) r →
  x m l (a : ℝ) r ≠ x m l (a : ℝ) (r + 1)

def H2 : Prop := ∀ l a m r : ℕ, 0 < l → 0 < a → Odd a → 2 ≤ m →
  l < m ^ 3 * (m + 1) → a * (m % 2 + 1) < m / 2 →
  1 ≤ r → 2 * r + 2 ≤ m →
  (a * m + a + 2) / (2 * a + 1) = r →
  (a : ℤ) ^ l ∣ ((r : ℤ) + 1) ^ l - (r : ℤ) ^ l →
  x m l (a : ℝ) (r - 1) ≤ x m l (a : ℝ) r →
  x m l (a : ℝ) r ≠ x m l (a : ℝ) (r + 1)

theorem main : H1 → H2 → OMA.R_arxiv_2604_14639_R1.H3 := by
  intro hleft hright l a m hl ha hm
  obtain ⟨hweight, hexponent, hhalf⟩ := proved_regimes
  by_cases hlarge : m / 2 ≤ a * (m % 2 + 1)
  · exact hweight l a m hl ha hm hlarge
  let f := x m l (a : ℝ)
  let c := (a * m + a + 2) / (2 * a + 1)
  have hpos : 0 < 2 * a + 1 := by omega
  have hclo : c * (2 * a + 1) ≤ a * m + a + 2 := Nat.div_mul_le_self ..
  have hchi : a * m + a + 2 < (c + 1) * (2 * a + 1) := by
    simpa [c, mul_comm] using Nat.lt_mul_div_succ (a * m + a + 2) hpos
  have hcm : c < m := by
    apply (Nat.div_lt_iff_lt_mul hpos).2
    nlinarith [Nat.mul_le_mul_left a hm]
  have hup (r : ℕ) (hr : r + 2 ≤ c) : f r < f (r + 1) := by
    have hfac := Nat.mul_le_mul_right (2 * a + 1) hr
    exact ascent l a m r hl ha (by nlinarith)
  have hdown : ∀ r, c + 1 ≤ r → f (r + 1) < f r :=
    descent_tail l a m (c + 1) hl ha (by nlinarith) (merged_descent_base l a m hl ha hm)
  have no_peak_tie (r : ℕ) (hr : r < m) (hpeak : ∀ t ≤ m, f t ≤ f r) : f r ≠ f (r + 1) := by
    by_cases hh : m ^ 3 * (m + 1) ≤ l
    · exact hexponent a m l r ha hm hl hh hr
    by_cases hz : r = 0
    · subst r
      have hmul := Nat.mul_le_mul_left a hm
      exact (ascent l a m 0 hl ha (by nlinarith)).ne
    by_cases hpost : m ≤ 2 * r + 1
    · exact (hhalf (a : ℝ) (by exact_mod_cast ha) l m r hl (by omega) hr hpost).ne.symm
    by_cases hlo : r + 2 ≤ c
    · exact (hup r hlo).ne
    by_cases hhi : c + 1 ≤ r
    · exact (hdown r hhi).ne.symm
    obtain ⟨j, hrj⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
    by_cases hev : Even a
    · rw [hrj]
      exact no_tie_even a m l j hl ha hev
    have hod : Odd a := Nat.not_even_iff_odd.mp hev
    intro ht
    have htie := ht
    change x m l (a : ℝ) r = x m l (a : ℝ) (r + 1) at htie
    rw [hrj] at htie
    have hdvd := tie_x_dvd a m l j ha htie
    have hd : (a : ℤ) ^ l ∣ ((r : ℤ) + 1) ^ l - (r : ℤ) ^ l := by
      rw [hrj]
      push_cast
      simpa [add_assoc] using hdvd
    have hw : c = r + 1 ∨ c = r := by omega
    rcases hw with hw | hw
    · by_cases ha0 : (r + 1) * (a + 1) + a * r ≤ a * m
      · exact (ascent l a m r hl ha ha0).ne ht
      · exact hleft l a m r hl ha hod hm (by omega) (by omega) (by omega) (by omega)
          hw (lt_of_not_ge ha0) hd (hpeak (r + 2) (by omega)) ht
    · exact hright l a m r hl ha hod hm (by omega) (by omega) (by omega) (by omega) hw hd (hpeak (r - 1) ((Nat.sub_le r 1).trans hr.le)) ht
  have hun : Unimodal f m := by
    have haR : 0 < (a : ℝ) := by exact_mod_cast ha
    by_cases he : l = 1
    · simpa [f, he] using OMA.R_arxiv_2604_14639_R1.unimodal_l1 m a haR
    · exact merged_unimodality m l (by omega) (by omega) a haR
  obtain ⟨r, hr, hinc, hdec⟩ := hun
  have hmono : MonotoneOn f (Set.Iic r) := by
    refine monotoneOn_of_le_succ Set.ordConnected_Iic ?_
    intro j _ _ hjs
    have hjr : j + 1 ≤ r := by simpa using hjs
    simpa using hinc j (by omega)
  have hanti : AntitoneOn f (Set.Icc r m) := by
    refine antitoneOn_of_succ_le Set.ordConnected_Icc ?_
    intro j _ hj hjs
    have hjm : j + 1 ≤ m := by simpa using hjs.2
    simpa using hdec j hj.1 (by omega)
  have hweak (s : ℕ) (hs : s ≤ m) : f s ≤ f r := by
    rcases le_total s r with h | h
    · exact hmono (Set.mem_Iic.2 h) (Set.mem_Iic.2 (le_refl r)) h
    · exact hanti ⟨le_rfl, hr⟩ ⟨h, hs⟩ h
  have hmax (s : ℕ) (hs : s ≤ m) (hsr : s ≠ r) : f s < f r := by
    refine lt_of_le_of_ne (hweak s hs) ?_
    intro he
    rcases lt_or_gt_of_ne hsr with h | h
    · have hrp : 0 < r := (Nat.zero_le s).trans_lt h
      have hp : r - 1 < r := Nat.sub_lt hrp Nat.one_pos
      have hsp : s ≤ r - 1 := by omega
      have hpr : f (r - 1) = f r := le_antisymm (hweak _ (hp.le.trans hr))
        (he ▸ hmono (Set.mem_Iic.2 h.le) (Set.mem_Iic.2 hp.le) hsp)
      have hnt := no_peak_tie (r - 1) (hp.trans_le hr) (fun t ht => hpr ▸ hweak t ht)
      rw [Nat.sub_add_cancel hrp] at hnt
      exact hnt hpr
    · have hrs : r + 1 ≤ s := by omega
      have hrm : r + 1 ≤ m := hrs.trans hs
      have hz := hanti (show r + 1 ∈ Set.Icc r m from ⟨by omega, hrm⟩) ⟨h.le, hs⟩ hrs
      exact (no_peak_tie r (h.trans_le hs) hweak) ((le_antisymm (hweak _ hrm) (he ▸ hz)).symm)
  refine ⟨r, hr, hmax, ?_, ?_⟩
  · change c ≤ r + 1
    by_contra! h
    exact (hup r (by omega)).not_ge (hmax (r + 1) (by omega) (by omega)).le
  · change r ≤ c + 1
    by_contra! h
    have hnext : (c + 1) + 1 ≤ r := h
    have hrpos : 0 < r := (Nat.zero_le (c + 1)).trans_lt h
    have ht := hdown (r - 1) (Nat.le_sub_of_add_le hnext)
    rw [Nat.sub_add_cancel hrpos] at ht
    have hprev : r - 1 < r := Nat.sub_lt hrpos Nat.one_pos
    exact (not_lt_of_gt ht) (hmax (r - 1) (hprev.le.trans hr) hprev.ne)

end OMA.R_arxiv_2604_14639_R1_H3_R1
