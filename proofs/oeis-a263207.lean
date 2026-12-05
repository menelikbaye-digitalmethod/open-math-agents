import OMAStatements.S_oeis_a263207
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The sharp cut bound and its equality case for OEIS A263207

Write each cut count as `dᵢ + 1`. Balance means the product of `(dᵢ + 2) / dᵢ`
equals two. The construction of Janecke has partial product `2 - 1 / D k`
after its first `k` coordinates, before adjusting its final coordinate.

If another sorted prefix were the first to exceed that ratio while remaining
below two, a logarithmic tangent inequality, summed with increasing weights,
would bound its denominator product by `D k`. Its integral numerator would
then force a gap of at least `1 / D k` below two. Strictness in the tangent
inequality also identifies every coordinate of a maximizing subdivision.

Janecke gives the construction at https://oeis.org/A263207. Haddley states
the equivalent piece-count formula in Theorem 3.2 of *Doubling Hypercuboids*.
The prefix bound below compares all choices of the earlier cuts.
-/

namespace OMA.Hyper

open OMA.S_oeis_a263207

noncomputable def logFactor (d : ℕ) : ℝ := Real.log (((d : ℝ) + 2) / d)

private theorem tangent_strict_real (d g : ℝ) (hd : 0 < d) (hg : 0 < g) (hne : d ≠ g) :
    (d + 2) * (Real.log ((d + 2) / d) - Real.log ((g + 2) / g)) <
      2 * (Real.log g - Real.log d) := by
  have hd' : 0 < d + 2 := by linarith
  have hg' : 0 < g + 2 := by linarith
  have h₁ := Real.log_le_sub_one_of_pos
    (div_pos (mul_pos hg hd') (mul_pos hd hg'))
  have ratio_ne : (d + 2) / (g + 2) ≠ 1 := by
    intro h
    apply hne
    have h' := (div_eq_iff hg'.ne').mp h
    linarith
  have h₂ := Real.log_lt_sub_one_of_pos (div_pos hd' hg') ratio_ne
  have zero_sum :
      d * (g * (d + 2) / (d * (g + 2)) - 1) +
      2 * ((d + 2) / (g + 2) - 1) = 0 := by
    field_simp
    ring
  rw [Real.log_div (mul_pos hg hd').ne' (mul_pos hd hg').ne',
    Real.log_mul hg.ne' hd'.ne', Real.log_mul hd.ne' hg'.ne'] at h₁
  rw [Real.log_div hd'.ne' hg'.ne'] at h₂
  rw [Real.log_div hd'.ne' hd.ne', Real.log_div hg'.ne' hg.ne']
  linarith [mul_le_mul_of_nonneg_left h₁ hd.le]

theorem tangent_strict (d g : ℕ) (hd : 0 < d) (hg : 0 < g) (hne : d ≠ g) :
    ((d : ℝ) + 2) * (logFactor d - logFactor g) <
      2 * (Real.log g - Real.log d) :=
  tangent_strict_real d g (by exact_mod_cast hd) (by exact_mod_cast hg) (by exact_mod_cast hne)

private theorem tangent (d g : ℕ) (hd : 0 < d) (hg : 0 < g) :
    ((d : ℝ) + 2) * (logFactor d - logFactor g) ≤ 2 * (Real.log g - Real.log d) := by
  rcases eq_or_ne d g with rfl | h
  · simp
  · exact (tangent_strict d g hd hg h).le

/-- Nonpositive proper partial sums and a nonnegative total remain nonnegative
when the terms receive increasing, nonnegative weights. -/
theorem weighted_nonneg {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    (k : ℕ) (w x : ℕ → R) (hw : ∀ i < k, 0 ≤ w i)
    (hm : ∀ i, i + 1 < k → w i ≤ w (i + 1))
    (hpre : ∀ j < k, (∑ i ∈ Finset.range j, x i) ≤ 0)
    (hfull : 0 ≤ ∑ i ∈ Finset.range k, x i) :
    0 ≤ ∑ i ∈ Finset.range k, w i * x i := by
  have bound (j : ℕ) (hj : j + 1 ≤ k) :
      w j * (∑ i ∈ Finset.range (j + 1), x i) ≤
        ∑ i ∈ Finset.range (j + 1), w i * x i := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun i => w i * x i), mul_add]
      apply add_le_add_left
      exact (mul_le_mul_of_nonpos_right (hm j (by omega)) (hpre _ (by omega))).trans
        (ih (by omega))
  cases k with
  | zero => simp
  | succ k => exact (mul_nonneg (hw k (by omega)) hfull).trans (bound k le_rfl)

def D : ℕ → ℕ
  | 0 => 1
  | k + 1 => D k * (4 * D k - 1)

def g (i : ℕ) : ℕ := 4 * D i - 1

def den (d : ℕ → ℕ) (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, d i

def num (d : ℕ → ℕ) (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, (d i + 2)

private theorem den_pos' (d : ℕ → ℕ) {k : ℕ} (hd : ∀ i < k, 0 < d i) :
    0 < den d k := Finset.prod_pos (fun i hi => hd i (Finset.mem_range.mp hi))

private theorem num_pos' (d : ℕ → ℕ) (k : ℕ) : 0 < num d k :=
  Finset.prod_pos (fun _ _ => Nat.add_pos_right _ (by decide : 0 < 2))

private theorem log_den (d : ℕ → ℕ) {k : ℕ} (hd : ∀ i < k, 0 < d i) :
    Real.log (den d k) = ∑ i ∈ Finset.range k, Real.log (d i) := by
  simp only [den, Nat.cast_prod]
  exact Real.log_prod fun i hi => by exact_mod_cast (hd i (Finset.mem_range.mp hi)).ne'

private theorem log_ratio (d : ℕ → ℕ) {k : ℕ} (hd : ∀ i < k, 0 < d i) :
    Real.log (num d k) - Real.log (den d k) =
      ∑ i ∈ Finset.range k, logFactor (d i) := by
  rw [log_den d hd]
  simp only [num, Nat.cast_prod, Nat.cast_add, Nat.cast_ofNat]
  rw [Real.log_prod (fun i (_ : i ∈ Finset.range k) =>
    (by positivity : ((d i : ℝ) + 2) ≠ 0)), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  unfold logFactor
  rw [Real.log_div (by positivity) (by exact_mod_cast (hd i (Finset.mem_range.mp hi)).ne')]

private theorem log_order (d g : ℕ → ℕ) (k : ℕ)
    (hd : ∀ i < k, 0 < d i) (hg : ∀ i < k, 0 < g i)
    (h : num d k * den g k ≤ num g k * den d k) :
    (∑ i ∈ Finset.range k, logFactor (d i)) ≤
      ∑ i ∈ Finset.range k, logFactor (g i) := by
  rw [← log_ratio d hd, ← log_ratio g hg]
  have hp : 0 < num d k * den g k := Nat.mul_pos (num_pos' _ _) (den_pos' _ hg)
  have h' := Real.log_le_log (by exact_mod_cast hp : (0 : ℝ) < ↑(num d k * den g k))
    (by exact_mod_cast h : ((num d k * den g k : ℕ) : ℝ) ≤ ↑(num g k * den d k))
  simp only [Nat.cast_mul] at h'
  rw [Real.log_mul (by exact_mod_cast (num_pos' d k).ne') (by exact_mod_cast (den_pos' g hg).ne'),
      Real.log_mul (by exact_mod_cast (num_pos' g k).ne') (by exact_mod_cast (den_pos' d hd).ne')] at h'
  linarith

private theorem weighted_crossing (k : ℕ) (d g : ℕ → ℕ)
    (hd : ∀ i < k, 0 < d i) (hg : ∀ i < k, 0 < g i)
    (hs : ∀ i, i + 1 < k → d i ≤ d (i + 1))
    (hpre : ∀ j < k, num d j * den g j ≤ num g j * den d j)
    (hfull : num g k * den d k ≤ num d k * den g k) :
    0 ≤ ∑ i ∈ Finset.range k, ((d i : ℝ) + 2) * (logFactor (d i) - logFactor (g i)) := by
  let x (i : ℕ) := logFactor (d i) - logFactor (g i)
  have hparts (j : ℕ) (hj : j < k) : (∑ i ∈ Finset.range j, x i) ≤ 0 := by
    simp only [x, Finset.sum_sub_distrib, sub_nonpos]
    exact log_order d g j (fun i hi => hd i (hi.trans hj)) (fun i hi => hg i (hi.trans hj)) (hpre j hj)
  have hall : 0 ≤ ∑ i ∈ Finset.range k, x i := by
    simp only [x, Finset.sum_sub_distrib, sub_nonneg]
    exact log_order g d k hg hd hfull
  exact weighted_nonneg k (fun i => (d i : ℝ) + 2) x (fun i _ => by positivity)
    (fun i hi => by exact_mod_cast Nat.add_le_add_right (hs i hi) 2) hparts hall

/-- At a first crossing of the greedy prefix ratios, the competitor's denominator
product can be no larger. The weights in the logarithmic tangent inequality
increase with the sorted cut counts. -/
theorem product_comparison (k : ℕ) (d g : ℕ → ℕ)
    (hd : ∀ i < k, 0 < d i) (hg : ∀ i < k, 0 < g i)
    (hs : ∀ i, i+1 < k → d i ≤ d (i+1))
    (hpre : ∀ j < k, num d j * den g j ≤ num g j * den d j)
    (hfull : num g k * den d k ≤ num d k * den g k) :
    den d k ≤ den g k := by
  have hw := weighted_crossing k d g hd hg hs hpre hfull
  have ht := Finset.sum_le_sum (s := Finset.range k) (fun i hi =>
    tangent (d i) (g i) (hd i (Finset.mem_range.mp hi)) (hg i (Finset.mem_range.mp hi)))
  have hsum := hw.trans ht
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← log_den g hg, ← log_den d hd] at hsum
  have hl : Real.log (den d k) ≤ Real.log (den g k) := by linarith
  have h := (Real.log_le_log_iff (by exact_mod_cast den_pos' d hd)
    (by exact_mod_cast den_pos' g hg)).mp hl
  exact_mod_cast h

theorem comparison_rigid (k : ℕ) (d g : ℕ → ℕ)
    (hd : ∀ i < k, 0 < d i) (hg : ∀ i < k, 0 < g i)
    (hs : ∀ i, i+1 < k → d i ≤ d (i+1))
    (hpre : ∀ j < k, num d j * den g j ≤ num g j * den d j)
    (hfull : num g k * den d k ≤ num d k * den g k)
    (he : den d k = den g k) : ∀ i < k, d i = g i := by
  intro i hi
  by_contra hne
  have hw := weighted_crossing k d g hd hg hs hpre hfull
  have ht := Finset.sum_lt_sum (s := Finset.range k) (fun j hj =>
    tangent (d j) (g j) (hd j (Finset.mem_range.mp hj)) (hg j (Finset.mem_range.mp hj)))
    ⟨i, Finset.mem_range.mpr hi, tangent_strict (d i) (g i) (hd i hi) (hg i hi) hne⟩
  have hsum := lt_of_le_of_lt hw ht
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← log_den g hg, ← log_den d hd, he] at hsum
  linarith

theorem den_succ (d : ℕ → ℕ) (k : ℕ) : den d (k + 1) = den d k * d k :=
  Finset.prod_range_succ _ _

theorem num_succ (d : ℕ → ℕ) (k : ℕ) : num d (k + 1) = num d k * (d k + 2) :=
  Finset.prod_range_succ _ _

theorem D_pos (k : ℕ) : 0 < D k := by
  induction k with
  | zero => decide
  | succ k ih =>
    change 0 < D k * (4 * D k - 1)
    exact Nat.mul_pos ih (by omega)

theorem g_pos (k : ℕ) : 0 < g k := by
  have := D_pos k
  unfold g
  omega

theorem den_g (k : ℕ) : den g k = D k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [den_succ, ih]; rfl

theorem num_g (k : ℕ) : num g k = 2 * D k - 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [num_succ, ih]
    change (2 * D k - 1) * ((4 * D k - 1) + 2) = 2 * (D k * (4 * D k - 1)) - 1
    obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (D_pos k))
    rw [ha]
    rw [show 2 * (a + 1) - 1 = 2*a + 1 by omega,
        show 4 * (a + 1) - 1 = 4*a + 3 by omega]
    apply Nat.eq_sub_of_add_eq
    simp only [Nat.succ_eq_add_one]
    ring

private theorem earlier_below (d : ℕ → ℕ) (k j : ℕ) (hj : j ≤ k)
    (h : num d k < 2 * den d k) : num d j < 2 * den d j := by
  induction k with
  | zero => simpa [Nat.eq_zero_of_le_zero hj] using h
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · exact h
    · apply ih (by omega)
      rw [num_succ, den_succ, ← Nat.mul_assoc] at h
      by_contra! h'
      have h₁ := Nat.mul_le_mul_right (d k) h'
      have h₂ := Nat.mul_le_mul_left (num d k) (Nat.le_add_right (d k) 2)
      omega

/-- Each proper prefix of a solution lies at or below the greedy prefix ratio. -/
theorem prefix_bound (d : ℕ → ℕ) (k : ℕ)
    (hd : ∀ i < k, 0 < d i) (hs : ∀ i, i + 1 < k → d i ≤ d (i + 1))
    (hbelow : num d k < 2 * den d k) :
    num d k * D k ≤ (2 * D k - 1) * den d k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_contra! hbad
    have hpre (j : ℕ) (hj : j < k) : num d j * den g j ≤ num g j * den d j := by
      rw [den_g, num_g]
      exact ih j hj (fun i hi => hd i (hi.trans hj)) (fun i hi => hs i (hi.trans hj))
        (earlier_below d k j hj.le hbelow)
    have hfull : num g k * den d k ≤ num d k * den g k := by
      rw [num_g, den_g]
      exact hbad.le
    have hden := product_comparison k d g hd (fun i _ => g_pos i) hs hpre hfull
    rw [den_g] at hden
    have hgap := Nat.mul_le_mul_right (D k) (Nat.succ_le_of_lt hbelow)
    have hD : 2 * D k - 1 + 1 = 2 * D k := by have := D_pos k; omega
    have hsplit := congrArg (· * den d k) hD
    simp only [Nat.add_mul, Nat.one_mul] at hsplit
    rw [Nat.succ_mul] at hgap
    nlinarith only [hbad, hden, hgap, hsplit]

theorem cutSeq_eq (k : ℕ) : cutSeq k = 4 * D k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [cutSeq, D, ih, Nat.mul_assoc]

private theorem cutSeq_ge_four (k : ℕ) : 4 ≤ cutSeq k := by
  rw [cutSeq_eq]
  have := D_pos k
  omega

theorem canonical (k : ℕ) : Balanced (k + 1) (greedyCuts k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have := cutSeq_ge_four i
    unfold greedyCuts
    split <;> omega
  · intro i hi
    have h₁ : i ≠ k := by omega
    have h₂ : 2 ≤ cutSeq i - 1 := by have := cutSeq_ge_four i; omega
    have h₃ := Nat.mul_le_mul_left (cutSeq i) h₂
    have h₄ := cutSeq_ge_four i
    rw [greedyCuts, if_neg h₁, greedyCuts]
    simp only [cutSeq]
    split <;> omega
  · have numerator : (∏ i ∈ Finset.range k, (greedyCuts k i + 1)) = num g k := by
      apply Finset.prod_congr rfl
      intro i hi
      have hik : i ≠ k := Nat.ne_of_lt (Finset.mem_range.mp hi)
      simp only [greedyCuts, if_neg hik, cutSeq_eq, g]
      have := D_pos i
      omega
    have denominator : (∏ i ∈ Finset.range k, (greedyCuts k i - 1)) = den g k := by
      apply Finset.prod_congr rfl
      intro i hi
      have hik : i ≠ k := Nat.ne_of_lt (Finset.mem_range.mp hi)
      simp only [greedyCuts, if_neg hik, cutSeq_eq, g]
    rw [Finset.prod_range_succ, Finset.prod_range_succ, numerator, denominator, num_g, den_g]
    simp only [greedyCuts, ↓reduceIte, cutSeq_eq]
    have hD := D_pos k
    obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hD)
    rw [ha]
    simp only [Nat.succ_eq_add_one]
    rw [show 2 * (a + 1) - 1 = 2 * a + 1 by omega,
        show 4 * (a + 1) - 1 = 4 * a + 3 by omega,
        show 4 * a + 3 - 1 = 4 * a + 2 by omega]
    ring

theorem upper (k : ℕ) (c : ℕ → ℕ) (h : Balanced (k + 1) c) :
    c k ≤ cutSeq k - 1 := by
  obtain ⟨hc, hmono, hbal⟩ := h
  let d := fun i => c i - 1
  have hd (i) (hi : i < k + 1) : 0 < d i := by
    dsimp [d]
    have := hc i hi
    omega
  have offset (i) (hi : i < k + 1) : d i + 2 = c i + 1 := by
    dsimp [d]
    have := hc i hi
    omega
  have balance : num d (k + 1) = 2 * den d (k + 1) := by
    unfold num den
    rw [Finset.prod_congr rfl (fun i hi => offset i (Finset.mem_range.mp hi))]
    exact hbal
  rw [num_succ, den_succ, ← Nat.mul_assoc] at balance
  have pn : 0 < num d k :=
    Finset.prod_pos fun i _ => Nat.succ_pos _
  have pd : 0 < den d k :=
    Finset.prod_pos fun i hi => hd i (by simpa using (Finset.mem_range.mp hi).trans_le (Nat.le_succ k))
  have below : num d k < 2 * den d k := by
    by_contra! hge
    have hm := Nat.mul_le_mul_right (d k) hge
    nlinarith only [hm, balance, pn]
  have ratio := prefix_bound d k (fun i hi => hd i (by omega))
    (fun i hi => Nat.sub_le_sub_right (hmono i (by omega)) 1) below
  have hD := D_pos k
  have shifted : 2 * D k - 1 + 1 = 2 * D k := by omega
  have mulbound := Nat.mul_le_mul_right (d k + 2) ratio
  have cancel : den d k * (2 * D k * d k) ≤ den d k * ((2 * D k - 1) * (d k + 2)) := by
    calc
      _ = (2 * den d k * d k) * D k := by ring
      _ = (num d k * D k) * (d k + 2) := by rw [← balance]; ring
      _ ≤ _ := by simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using mulbound
  have bound := Nat.le_of_mul_le_mul_left cancel pd
  rw [← shifted] at bound
  simp only [Nat.add_sub_cancel] at bound
  have he := offset k (Nat.lt_succ_self k)
  rw [cutSeq_eq]
  nlinarith only [bound, shifted, he, Nat.sub_add_cancel (by omega : 1 ≤ 4 * D k)]

end OMA.Hyper

theorem OMA.solution : type_of% @OMA.S_oeis_a263207.main :=
  fun k => ⟨OMA.Hyper.canonical k, OMA.Hyper.upper k⟩
