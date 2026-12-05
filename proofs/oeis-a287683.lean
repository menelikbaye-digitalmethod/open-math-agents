import OMAStatements.S_oeis_a287683
import Mathlib

/-!
# OEIS A287683: infinitely many practical quintuples (Melfi 1999, Conjecture 4)

Centers `n = 2·3^e` with `e = f + 1`: the five numbers are `6(3^f − 1)`, `2(3^e − 1)`, `2·3^e`,
`2(3^e + 1)`, `6(3^f + 1)`. Reducing the conjecture to the practicality of `2(3^a ± 1)` and
`6(3^b ± 1)` with consecutive exponents is due to Melfi, *On 5-tuples of twin practical numbers*
(1999), Prop. 1 / Thm. 1, pp. 732-733.

New here (proof by Astra/GPT, Lean formalization by Opus/Claude): explicit cores
`I = 2·5·7·23·…·79` (scale 2, deficiency 22) and `O = 3·11·13·17·19` (scale 6, deficiency 7),
certified by cyclotomic block chains (`Φ_d(3)` bounds, Stewart/Margenstern block lemma) and
pruned divisor-degree threshold checks evaluated in the kernel; extension of readiness by
admissible odd multipliers; and the exponent recurrence `e' = e(1 + 180 f)`, `f' = f(1 + 180 e)`
(insert 179 resp. 181 first), which keeps `e' − f' = 1` forever.
-/

/-! Cyclotomic values at 3: Möbius-product bounds `3^φ(n)/2 ≤ Φ_n(3) ≤ 2·3^φ(n)` and the
factorizations `3^H - 1 = ∏_{d ∣ H} Φ_d(3)`, `3^H + 1 = ∏_{d ∣ 2H, d ∤ H} Φ_d(3)`. -/
namespace Cyc3
open Polynomial

/-- `Φ_n(3)` as an integer. -/
noncomputable def ci (n : ℕ) : ℤ := (cyclotomic n ℤ).eval 3

/-- `Φ_n(3)` as a real number. -/
noncomputable def cr (n : ℕ) : ℝ := (cyclotomic n ℝ).eval 3

lemma cr_eq (n : ℕ) : cr n = (ci n : ℝ) := by
  have h := cyclotomic.eval_apply (3 : ℤ) n (Int.castRingHom ℝ)
  simpa [cr, ci] using h

lemma cr_pos {n : ℕ} (hn : 0 < n) : 0 < cr n := by
  rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | h
  · norm_num [cr]
  · have h1 := sub_one_pow_totient_lt_cyclotomic_eval (q := (3 : ℝ)) h (by norm_num)
    have h2 : (0 : ℝ) < (3 - 1) ^ n.totient := by positivity
    exact lt_trans h2 h1

lemma ci_pos {n : ℕ} (hn : 0 < n) : 0 < ci n := by
  have := cr_pos hn
  rw [cr_eq] at this
  exact_mod_cast this

lemma prod_cr {n : ℕ} (hn : 0 < n) : ∏ i ∈ n.divisors, cr i = 3 ^ n - 1 := by
  have h := congrArg (eval (3 : ℝ)) (prod_cyclotomic_eq_X_pow_sub_one hn ℝ)
  simpa [cr, eval_prod] using h

lemma prod_ci {n : ℕ} (hn : 0 < n) : ∏ i ∈ n.divisors, ci i = 3 ^ n - 1 := by
  have h := congrArg (eval (3 : ℤ)) (prod_cyclotomic_eq_X_pow_sub_one hn ℤ)
  simpa [ci, eval_prod] using h

/-- Möbius form of `Φ_n(3)`. -/
lemma cr_moebius {n : ℕ} (hn : 0 < n) :
    ∏ x ∈ n.divisorsAntidiagonal, ((3 : ℝ) ^ x.2 - 1) ^ ArithmeticFunction.moebius x.1 = cr n := by
  have key := (ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_of_nonzero
    (f := cr) (g := fun n => (3 : ℝ) ^ n - 1)
    (fun n hn => (cr_pos hn).ne')
    (fun n hn => by
      have : (1 : ℝ) < 3 ^ n := one_lt_pow₀ (by norm_num) hn.ne'
      linarith)).mp (fun n hn => prod_cr hn)
  exact key n hn

/-- Möbius form of `3^φ(n)`. -/
lemma pow_totient_moebius {n : ℕ} (hn : 0 < n) :
    ∏ x ∈ n.divisorsAntidiagonal, ((3 : ℝ) ^ x.2) ^ ArithmeticFunction.moebius x.1 =
      (3 : ℝ) ^ n.totient := by
  have key := (ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_of_nonzero
    (f := fun n => (3 : ℝ) ^ n.totient) (g := fun n => (3 : ℝ) ^ n)
    (fun n _ => by positivity) (fun n _ => by positivity)).mp (fun n _ => by
      rw [Finset.prod_pow_eq_pow_sum, Nat.sum_totient])
  exact key n hn

lemma prod_one_sub_ge {ι : Type*} (s : Finset ι) (b : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ b i)
    (h1 : ∀ i ∈ s, b i ≤ 1) : 1 - ∑ i ∈ s, b i ≤ ∏ i ∈ s, (1 - b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hb0 := h0 a (Finset.mem_insert_self a s)
    have hb1 := h1 a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hS : 0 ≤ ∑ i ∈ s, b i := Finset.sum_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    nlinarith [mul_le_mul_of_nonneg_left ih' (by linarith : (0 : ℝ) ≤ 1 - b a)]

lemma geom_third (n : ℕ) : ∑ e ∈ Finset.Icc 1 n, ((1 : ℝ) / 3) ^ e ≤ 1 / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    -- show the partial sums are (1 - 3^-n)/2
    have hform : ∀ m : ℕ, ∑ e ∈ Finset.Icc 1 m, ((1 : ℝ) / 3) ^ e = (1 - ((1 : ℝ) / 3) ^ m) / 2 := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_Icc_succ_top (by omega), ihm, pow_succ]
        ring
    rw [hform n]
    have : (0 : ℝ) ≤ ((1 : ℝ) / 3) ^ n * (1 / 3) := by positivity
    rw [pow_succ]
    nlinarith

/-- The product `∏_{e ∣ n} (1 - 3^-e)` is at least `1/2`. -/
lemma prod_antidiag_ge {n : ℕ} (hn : 0 < n) :
    (1 : ℝ) / 2 ≤ ∏ x ∈ n.divisorsAntidiagonal, (1 - ((1 : ℝ) / 3) ^ x.2) := by
  have hsum : ∑ x ∈ n.divisorsAntidiagonal, ((1 : ℝ) / 3) ^ x.2 ≤ 1 / 2 := by
    rw [Nat.sum_divisorsAntidiagonal' (fun _ b => ((1 : ℝ) / 3) ^ b)]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
      (geom_third n)
    intro d hd
    have hd' := Nat.mem_divisors.mp hd
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd'.1 hn, Nat.le_of_dvd hn hd'.1⟩
  have := prod_one_sub_ge n.divisorsAntidiagonal (fun x => ((1 : ℝ) / 3) ^ x.2)
    (fun _ _ => by positivity) (fun _ _ => pow_le_one₀ (by norm_num) (by norm_num))
  linarith

lemma moebius_cases (k : ℕ) :
    ArithmeticFunction.moebius k = -1 ∨ ArithmeticFunction.moebius k = 0 ∨
      ArithmeticFunction.moebius k = 1 := by
  have h := ArithmeticFunction.abs_moebius_le_one (n := k)
  have : -1 ≤ ArithmeticFunction.moebius k ∧ ArithmeticFunction.moebius k ≤ 1 := abs_le.mp h
  omega

lemma zpow_bounds {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (k : ℕ) :
    a ≤ a ^ ArithmeticFunction.moebius k ∧ a ^ ArithmeticFunction.moebius k ≤ a⁻¹ := by
  have hinv : 1 ≤ a⁻¹ := one_le_inv₀ ha0 |>.mpr ha1
  rcases moebius_cases k with h | h | h <;> rw [h]
  · simp only [zpow_neg, zpow_one]; constructor <;> linarith
  · simp only [zpow_zero]; constructor <;> linarith
  · simp only [zpow_one]; constructor <;> linarith

/-- **Main bound.** `3^φ(n) / 2 ≤ Φ_n(3) ≤ 2 · 3^φ(n)`. -/
theorem cr_bounds {n : ℕ} (hn : 0 < n) :
    (3 : ℝ) ^ n.totient / 2 ≤ cr n ∧ cr n ≤ 2 * (3 : ℝ) ^ n.totient := by
  set A := ∏ x ∈ n.divisorsAntidiagonal, (1 - ((1 : ℝ) / 3) ^ x.2) with hA
  have hApos : 0 < A := lt_of_lt_of_le (by norm_num) (prod_antidiag_ge hn)
  have hA2 : (1 : ℝ) / 2 ≤ A := prod_antidiag_ge hn
  have hratio : cr n = (3 : ℝ) ^ n.totient *
      ∏ x ∈ n.divisorsAntidiagonal, (1 - ((1 : ℝ) / 3) ^ x.2) ^ ArithmeticFunction.moebius x.1 := by
    rw [← cr_moebius hn, ← pow_totient_moebius hn, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [← mul_zpow]
    congr 1
    have : (3 : ℝ) ^ x.2 ≠ 0 := by positivity
    field_simp
    rw [div_pow, one_pow]
    field_simp
  have hfac : ∀ x ∈ n.divisorsAntidiagonal,
      0 < 1 - ((1 : ℝ) / 3) ^ x.2 ∧ 1 - ((1 : ℝ) / 3) ^ x.2 ≤ 1 := by
    intro x hx
    have h2 : 0 < x.2 := by
      have := Nat.mem_divisorsAntidiagonal.mp hx
      rcases Nat.eq_zero_or_pos x.2 with h | h
      · rw [h, mul_zero] at this; omega
      · exact h
    have : ((1 : ℝ) / 3) ^ x.2 < 1 := pow_lt_one₀ (by norm_num) (by norm_num) h2.ne'
    constructor
    · linarith
    · have : 0 ≤ ((1 : ℝ) / 3) ^ x.2 := by positivity
      linarith
  have hlow : A ≤ ∏ x ∈ n.divisorsAntidiagonal,
      (1 - ((1 : ℝ) / 3) ^ x.2) ^ ArithmeticFunction.moebius x.1 :=
    Finset.prod_le_prod (fun x hx => (hfac x hx).1.le)
      (fun x hx => (zpow_bounds (hfac x hx).1 (hfac x hx).2 x.1).1)
  have hhigh : ∏ x ∈ n.divisorsAntidiagonal,
      (1 - ((1 : ℝ) / 3) ^ x.2) ^ ArithmeticFunction.moebius x.1 ≤ A⁻¹ := by
    rw [hA, ← Finset.prod_inv_distrib]
    exact Finset.prod_le_prod
      (fun x hx => zpow_nonneg (hfac x hx).1.le _)
      (fun x hx => (zpow_bounds (hfac x hx).1 (hfac x hx).2 x.1).2)
  have hAinv : A⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hApos (by norm_num)]; linarith
  have h3 : (0 : ℝ) < 3 ^ n.totient := by positivity
  rw [hratio]
  constructor
  · nlinarith
  · nlinarith

/-- `Φ_n(3)` as a natural number. -/
noncomputable def cn (n : ℕ) : ℕ := (ci n).toNat

lemma cn_cast {n : ℕ} (hn : 0 < n) : ((cn n : ℕ) : ℤ) = ci n :=
  Int.toNat_of_nonneg (ci_pos hn).le

lemma cn_pos {n : ℕ} (hn : 0 < n) : 0 < cn n := by
  have := ci_pos hn
  rw [← cn_cast hn] at this
  exact_mod_cast this

lemma cn_real {n : ℕ} (hn : 0 < n) : ((cn n : ℕ) : ℝ) = cr n := by
  rw [cr_eq, ← cn_cast hn]; rfl

/-- `3^φ(n) ≤ 2 Φ_n(3)` and `Φ_n(3) ≤ 2 · 3^φ(n)` in ℕ. -/
theorem cn_bounds {n : ℕ} (hn : 0 < n) : 3 ^ n.totient ≤ 2 * cn n ∧ cn n ≤ 2 * 3 ^ n.totient := by
  obtain ⟨h1, h2⟩ := cr_bounds hn
  rw [← cn_real hn] at h1 h2
  constructor
  · have : ((3 ^ n.totient : ℕ) : ℝ) ≤ ((2 * cn n : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have : ((cn n : ℕ) : ℝ) ≤ ((2 * 3 ^ n.totient : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

lemma prod_cn {H : ℕ} (hH : 0 < H) : ∏ d ∈ H.divisors, cn d = 3 ^ H - 1 := by
  have h := prod_ci hH
  have hz : ((∏ d ∈ H.divisors, cn d : ℕ) : ℤ) = ((3 ^ H - 1 : ℕ) : ℤ) := by
    push_cast
    rw [Finset.prod_congr rfl fun d hd => cn_cast (Nat.pos_of_mem_divisors hd), h]
    have : 1 ≤ 3 ^ H := Nat.one_le_pow _ _ (by norm_num)
    push_cast [this]; ring
  exact_mod_cast hz

/-- The divisor family of `3^H + 1`. -/
def plusSet (H : ℕ) : Finset ℕ := (2 * H).divisors \ H.divisors

lemma prod_cn_plus {H : ℕ} (hH : 0 < H) : ∏ d ∈ plusSet H, cn d = 3 ^ H + 1 := by
  have hsub : H.divisors ⊆ (2 * H).divisors := Nat.divisors_subset_of_dvd (by omega) (Dvd.intro_left 2 rfl)
  have h2 := prod_cn (H := 2 * H) (by omega)
  rw [← Finset.prod_sdiff hsub, prod_cn hH] at h2
  have hpos : 0 < 3 ^ H - 1 := by
    have : 3 ≤ 3 ^ H := Nat.le_self_pow hH.ne' 3
    omega
  have e : 3 ^ (2 * H) - 1 = (3 ^ H + 1) * (3 ^ H - 1) := by
    have h1 : 3 ^ (2 * H) = 3 ^ H * 3 ^ H := by rw [two_mul, pow_add]
    rw [h1]
    have := Nat.mul_self_sub_mul_self_eq (3 ^ H) 1
    simpa using this
  rw [e] at h2
  exact Nat.eq_of_mul_eq_mul_right hpos h2

lemma totient_plusSet {H : ℕ} (hH : 0 < H) : ∑ d ∈ plusSet H, d.totient = H := by
  have hsub : H.divisors ⊆ (2 * H).divisors := Nat.divisors_subset_of_dvd (by omega) (Dvd.intro_left 2 rfl)
  have h := Nat.sum_totient (2 * H)
  rw [← Finset.sum_sdiff hsub, Nat.sum_totient] at h
  unfold plusSet; omega

end Cyc3


/-! Practical numbers: Margenstern's step and a keyed chain over a Finset of blocks. -/
namespace Prac

def IsPractical (m : ℕ) : Prop := 0 < m ∧ ∀ n ≤ m, ∃ s ⊆ m.divisors, ∑ d ∈ s, d = n
/-- A finset of naturals is complete when each element is at most one more than the sum of the
smaller elements. -/
def Complete (S : Finset ℕ) : Prop := ∀ x ∈ S, x ≤ 1 + ∑ y ∈ S.filter (· < x), y

/-- Every number up to the total of a complete finset is a sum of some of its elements. -/
lemma complete_subsetSum (S : Finset ℕ) (hS : Complete S) :
    ∀ N ≤ ∑ y ∈ S, y, ∃ T ⊆ S, ∑ y ∈ T, y = N := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro N hN
    exact ⟨∅, Finset.empty_subset _, by simp at hN ⊢; omega⟩
  | insert M S hlt ih =>
    have hMS : M ∉ S := fun h => lt_irrefl _ (hlt M h)
    have hS' : Complete S := by
      intro x hx
      have h1 := hS x (Finset.mem_insert_of_mem hx)
      have hxM := hlt x hx
      rwa [Finset.filter_insert, if_neg (by omega)] at h1
    have hM := hS M (Finset.mem_insert_self M S)
    rw [Finset.filter_insert, if_neg (lt_irrefl M), Finset.filter_true_of_mem hlt] at hM
    intro N hN
    rw [Finset.sum_insert hMS] at hN
    by_cases h : N ≤ ∑ y ∈ S, y
    · obtain ⟨T, hT, hsum⟩ := ih hS' N h
      exact ⟨T, hT.trans (Finset.subset_insert M S), hsum⟩
    · obtain ⟨T, hT, hsum⟩ := ih hS' (N - M) (by omega)
      refine ⟨insert M T, Finset.insert_subset_insert M hT, ?_⟩
      have hMT : M ∉ T := fun h => hMS (hT h)
      rw [Finset.sum_insert hMT, hsum]
      omega

/-- The divisors of a practical number form a complete finset. -/
lemma complete_divisors {m : ℕ} (hm : IsPractical m) : Complete m.divisors := by
  intro x hx
  have hxm : x ≤ m := Nat.divisor_le hx
  have hx0 : 0 < x := Nat.pos_of_mem_divisors hx
  obtain ⟨T, hT, hsum⟩ := hm.2 (x - 1) (by omega)
  have hsub : T ⊆ m.divisors.filter (· < x) := by
    intro d hd
    rw [Finset.mem_filter]
    refine ⟨hT hd, ?_⟩
    have hdle : d ≤ ∑ i ∈ T, i := Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hd
    omega
  have h2 : ∑ i ∈ T, i ≤ ∑ y ∈ m.divisors.filter (· < x), y :=
    Finset.sum_le_sum_of_subset (f := fun i : ℕ => i) hsub
  omega

/-- A practical number represents every number up to the sum of its divisors. -/
lemma practical_subsetSum_sigma {m : ℕ} (hm : IsPractical m) {N : ℕ}
    (hN : N ≤ ∑ d ∈ m.divisors, d) : ∃ T ⊆ m.divisors, ∑ d ∈ T, d = N :=
  complete_subsetSum _ (complete_divisors hm) N hN

/-- Margenstern's lemma: if `m` is practical and `0 < n ≤ σ(m) + 1` then `m * n` is practical. -/
lemma practical_mul {m n : ℕ} (hm : IsPractical m) (hn0 : 0 < n)
    (hn : n ≤ ∑ d ∈ m.divisors, d + 1) : IsPractical (m * n) := by
  have hmn : 0 < m * n := Nat.mul_pos hm.1 hn0
  refine ⟨hmn, ?_⟩
  intro N hN
  have hr : N % n < n := Nat.mod_lt _ hn0
  have hq : N / n ≤ m := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact hN)
  obtain ⟨R, hR, hRs⟩ := practical_subsetSum_sigma hm (N := N % n) (by omega)
  obtain ⟨Q, hQ, hQs⟩ := hm.2 (N / n) hq
  refine ⟨R ∪ Q.image (n * ·), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Nat.mem_divisors.mpr
        ⟨Dvd.dvd.mul_right (Nat.dvd_of_mem_divisors (hR hx)) n, hmn.ne'⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      refine Nat.mem_divisors.mpr ⟨?_, hmn.ne'⟩
      rw [Nat.mul_comm m n]
      exact Nat.mul_dvd_mul_left n (Nat.dvd_of_mem_divisors (hQ hd))
  · have hdisj : Disjoint R (Q.image (n * ·)) := by
      rw [Finset.disjoint_left]
      intro x hxR hxQ
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hxQ
      have hd0 : 0 < d := Nat.pos_of_mem_divisors (hQ hd)
      have h1 : n * d ≤ N % n := by
        rw [← hRs]; exact Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hxR
      have h2 : n ≤ n * d := Nat.le_mul_of_pos_right n hd0
      omega
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hn0 h),
      ← Finset.mul_sum, hRs, hQs]
    have := Nat.div_add_mod N n
    omega

/-- Margenstern's lemma with the product written as a numeral. -/
lemma practical_mul' {m n N : ℕ} (hm : IsPractical m) (hN : m * n = N) (hn0 : 0 < n)
    (hn : n ≤ ∑ d ∈ m.divisors, d + 1) : IsPractical N := hN ▸ practical_mul hm hn0 hn

lemma practical_one : IsPractical 1 := by
  refine ⟨Nat.one_pos, ?_⟩
  intro m hm
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
  · exact ⟨∅, Finset.empty_subset _, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩


lemma le_sigma {m : ℕ} (hm : 0 < m) : m ≤ ∑ d ∈ m.divisors, d :=
  Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self m hm.ne')

/-- Block lemma: `M` practical and `0 < b ≤ M + 1` give `M b` practical. -/
lemma practical_block {M b : ℕ} (hM : IsPractical M) (hb0 : 0 < b) (hb : b ≤ M + 1) :
    IsPractical (M * b) :=
  practical_mul hM hb0 (le_trans hb (by have := le_sigma hM.1; omega))

/-- Keyed chain: adjoin the blocks `V t` (`t ∈ T`) in increasing order of the injective key `κ`.
Each block satisfies `3^(g t) ≤ 3 V t` and `V t < 3^(g t + 1)`; the base is practical with
`3^X ≤ m`. -/
theorem chain_key {ι : Type*} [DecidableEq ι] (κ : ι → ℕ) (V g : ι → ℕ) {m X : ℕ}
    (hm : IsPractical m) (hX : 3 ^ X ≤ m) :
    ∀ T : Finset ι, Set.InjOn κ T → (∀ t ∈ T, 0 < V t) → (∀ t ∈ T, V t < 3 ^ (g t + 1)) →
    (∀ t ∈ T, 3 ^ g t ≤ 3 * V t) →
    (∀ t ∈ T, g t + 1 + (T.filter (fun s => κ s < κ t)).card ≤
        X + ∑ s ∈ T.filter (fun s => κ s < κ t), g s) →
    IsPractical (m * ∏ t ∈ T, V t) ∧ 3 ^ (X + ∑ t ∈ T, g t) ≤ 3 ^ T.card * (m * ∏ t ∈ T, V t) := by
  intro T
  induction T using Finset.induction_on_max_value κ with
  | empty => intro _ _ _ _ _; simpa using And.intro hm hX
  | insert a s ha hmax ih =>
    intro hinj hV hup hlo hcond
    have hinj' : Set.InjOn κ (s : Set ι) := hinj.mono (by simp)
    -- filters of `insert a s` below an element of `s` (or below `a`) are filters of `s`
    have hlt : ∀ t ∈ s, κ t < κ a := by
      intro t ht
      rcases lt_or_eq_of_le (hmax t ht) with h | h
      · exact h
      · exact absurd (hinj (by simp [ht]) (by simp) h) (by rintro rfl; exact ha ht)
    have hf : ∀ t ∈ s, (insert a s).filter (fun x => κ x < κ t) = s.filter (fun x => κ x < κ t) := by
      intro t ht
      rw [Finset.filter_insert, if_neg (by have := hlt t ht; omega)]
    have hfa : (insert a s).filter (fun x => κ x < κ a) = s := by
      rw [Finset.filter_insert, if_neg (lt_irrefl _)]
      exact Finset.filter_true_of_mem hlt
    obtain ⟨ihP, ihL⟩ := ih hinj' (fun t ht => hV t (by simp [ht])) (fun t ht => hup t (by simp [ht]))
      (fun t ht => hlo t (by simp [ht])) (fun t ht => by rw [← hf t ht]; exact hcond t (by simp [ht]))
    have hca := hcond a (by simp)
    rw [hfa] at hca
    set M := m * ∏ t ∈ s, V t with hMdef
    have hVa := hV a (by simp)
    have hupa := hup a (by simp)
    have hloa := hlo a (by simp)
    have h3 : 3 ^ s.card * 3 ^ (g a + 1) ≤ 3 ^ s.card * M := by
      rw [← pow_add]
      exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) ihL
    have hbig : 3 ^ (g a + 1) ≤ M := Nat.le_of_mul_le_mul_left h3 (by positivity)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have e1 : m * (V a * ∏ t ∈ s, V t) = M * V a := by rw [hMdef]; ring
    rw [e1]
    refine ⟨practical_block ihP hVa (by omega), ?_⟩
    calc 3 ^ (X + (g a + ∑ t ∈ s, g t)) = 3 ^ (X + ∑ t ∈ s, g t) * 3 ^ g a := by
          rw [← pow_add]; ring_nf
      _ ≤ (3 ^ s.card * M) * (3 * V a) := Nat.mul_le_mul ihL hloa
      _ = 3 ^ (s.card + 1) * (M * V a) := by ring

end Prac


/-! Soundness of the pruned subset recursions used by the §5 threshold certificate:
`Gs ps x m = Σ_{d ∣ ∏ ps} [m φ(d) < x] (m φ(d) − 1)` and
`Gb (suff ps) x m = Σ_{d ∣ ∏ ps} [x ≤ m φ(d)] (m φ(d) − 1)` for a list of distinct primes. -/
namespace Thresh

def Gs : List ℕ → ℕ → ℕ → ℕ
  | [], x, m => if m < x then m - 1 else 0
  | p :: ps, x, m => if x ≤ m then 0 else Gs ps x m + Gs ps x (m * (p - 1))

def Gb : List (ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], x, m => if x ≤ m then m - 1 else 0
  | a :: as, x, m => if m * a.2 < x then 0 else Gb as x m + Gb as x (m * a.1)

def suff : List ℕ → List (ℕ × ℕ)
  | [] => []
  | p :: ps => (p - 1, (p - 1) * ((ps.map (· - 1)).prod)) :: suff ps

/-- `(p n).divisors` splits into the divisors of `n` and `p` times them. -/
lemma divisors_prime_mul {p n : ℕ} (hp : p.Prime) (_hpn : ¬ p ∣ n) (hn : 0 < n) :
    (p * n).divisors = n.divisors ∪ n.divisors.image (p * ·) := by
  ext d
  simp only [Finset.mem_union, Finset.mem_image, Nat.mem_divisors]
  constructor
  · rintro ⟨hd, -⟩
    by_cases hc : Nat.Coprime d p
    · exact Or.inl ⟨hc.dvd_of_dvd_mul_left hd, hn.ne'⟩
    · have hpd : p ∣ d := (Nat.Prime.dvd_iff_not_coprime hp).mpr (fun h => hc h.symm)
      obtain ⟨e, rfl⟩ := hpd
      exact Or.inr ⟨e, ⟨Nat.dvd_of_mul_dvd_mul_left hp.pos hd, hn.ne'⟩, rfl⟩
  · rintro (⟨hd, -⟩ | ⟨e, ⟨he, -⟩, rfl⟩)
    · exact ⟨Dvd.dvd.mul_left hd p, (Nat.mul_pos hp.pos hn).ne'⟩
    · exact ⟨Nat.mul_dvd_mul_left p he, (Nat.mul_pos hp.pos hn).ne'⟩

lemma disjoint_prime_mul {p n : ℕ} (hpn : ¬ p ∣ n) :
    Disjoint n.divisors (n.divisors.image (p * ·)) := by
  rw [Finset.disjoint_left]
  intro d hd hd'
  obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hd'
  exact hpn ((Dvd.intro e rfl).trans (Nat.dvd_of_mem_divisors hd))

/-- Distinct primes. -/
def Good (ps : List ℕ) : Prop := ps.Nodup ∧ ∀ q ∈ ps, q.Prime

lemma not_dvd_prod {p : ℕ} {ps : List ℕ} (h : Good (p :: ps)) : ¬ p ∣ ps.prod := by
  intro hd
  have hp : p.Prime := h.2 p (by simp)
  obtain ⟨q, hq, hpq⟩ := (Nat.Prime.prime hp).dvd_prod_iff.mp hd
  have hqp : q.Prime := h.2 q (by simp [hq])
  have : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq
  subst this
  exact (List.nodup_cons.mp h.1).1 hq

lemma prod_pos (ps : List ℕ) (h : ∀ q ∈ ps, q.Prime) : 0 < ps.prod :=
  List.prod_pos fun q hq => (h q hq).pos

lemma Good.tail {p : ℕ} {ps : List ℕ} (h : Good (p :: ps)) : Good ps :=
  ⟨(List.nodup_cons.mp h.1).2, fun q hq => h.2 q (by simp [hq])⟩

/-- Generic splitting of a divisor sum over `∏ (p :: ps)`. -/
lemma sum_split {p : ℕ} {ps : List ℕ} (h : Good (p :: ps)) (f : ℕ → ℕ) :
    ∑ d ∈ (p :: ps).prod.divisors, f d =
      ∑ d ∈ ps.prod.divisors, f d + ∑ d ∈ ps.prod.divisors, f (p * d) := by
  have hp : p.Prime := h.2 p (by simp)
  have hnd := not_dvd_prod h
  have hpos := prod_pos ps h.tail.2
  rw [List.prod_cons, divisors_prime_mul hp hnd hpos, Finset.sum_union (disjoint_prime_mul hnd),
    Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hp.pos hab)]

lemma totient_prime_mul {p : ℕ} {ps : List ℕ} (h : Good (p :: ps)) {d : ℕ}
    (hd : d ∈ ps.prod.divisors) : (p * d).totient = (p - 1) * d.totient := by
  have hp : p.Prime := h.2 p (by simp)
  have hcop : Nat.Coprime p d := (Nat.Prime.coprime_iff_not_dvd hp).mpr
    (fun hpd => not_dvd_prod h (hpd.trans (Nat.dvd_of_mem_divisors hd)))
  rw [Nat.totient_mul hcop, Nat.totient_prime hp]

theorem Gs_sound (ps : List ℕ) (h : Good ps) (x m : ℕ) :
    Gs ps x m = ∑ d ∈ ps.prod.divisors, (if m * d.totient < x then m * d.totient - 1 else 0) := by
  induction ps generalizing m with
  | nil => simp [Gs]
  | cons p ps ih =>
    rw [sum_split h]
    by_cases hx : x ≤ m
    · rw [Gs, if_pos hx]
      have hz : ∀ s : Finset ℕ, (∀ d ∈ s, 0 < d) → ∀ k : ℕ, 1 ≤ k →
          ∑ d ∈ s, (if m * (k * d.totient) < x then m * (k * d.totient) - 1 else 0) = 0 := by
        intro s hs k hk
        refine Finset.sum_eq_zero fun d hd => if_neg ?_
        have h1 : 1 ≤ d.totient := Nat.totient_pos.mpr (hs d hd)
        have : m ≤ m * (k * d.totient) := Nat.le_mul_of_pos_right m (Nat.mul_pos hk h1)
        omega
      have hpos : ∀ d ∈ ps.prod.divisors, 0 < d := fun d hd => Nat.pos_of_mem_divisors hd
      have e1 := hz _ hpos 1 le_rfl
      simp only [one_mul] at e1
      rw [e1, zero_add]
      by_cases hp1 : p = 1
      · exact absurd (h.2 p (by simp)) (by rw [hp1]; exact Nat.not_prime_one)
      have hp2 : 1 ≤ p - 1 := by have := (h.2 p (by simp)).two_le; omega
      rw [Finset.sum_congr rfl (fun d hd => by rw [totient_prime_mul h hd])]
      exact (hz _ hpos (p - 1) hp2).symm
    · rw [Gs, if_neg hx, ih h.tail m, ih h.tail (m * (p - 1))]
      congr 1
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [totient_prime_mul h hd, Nat.mul_assoc]

lemma totient_le_prod (ps : List ℕ) (h : Good ps) :
    ∀ d ∈ ps.prod.divisors, d.totient ≤ (ps.map (· - 1)).prod := by
  induction ps with
  | nil => intro d hd; simp at hd; subst hd; simp
  | cons p ps ih =>
    intro d hd
    have hp : p.Prime := h.2 p (by simp)
    have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
    rw [List.prod_cons, divisors_prime_mul hp (not_dvd_prod h) (prod_pos ps h.tail.2)] at hd
    rw [List.map_cons, List.prod_cons]
    rcases Finset.mem_union.mp hd with hd | hd
    · exact le_trans (ih h.tail d hd) (Nat.le_mul_of_pos_left _ hp1)
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
      rw [totient_prime_mul h he]
      exact Nat.mul_le_mul_left _ (ih h.tail e he)

theorem Gb_sound (ps : List ℕ) (h : Good ps) (x m : ℕ) :
    Gb (suff ps) x m = ∑ d ∈ ps.prod.divisors, (if x ≤ m * d.totient then m * d.totient - 1 else 0) := by
  induction ps generalizing m with
  | nil => simp [Gb, suff]
  | cons p ps ih =>
    rw [sum_split h]
    simp only [suff, Gb]
    by_cases hx : m * ((p - 1) * (ps.map (· - 1)).prod) < x
    · rw [if_pos hx]
      have hle := totient_le_prod (p :: ps) h
      have hz : ∀ s : Finset ℕ, (∀ d ∈ s, m * d.totient < x) →
          ∑ d ∈ s, (if x ≤ m * d.totient then m * d.totient - 1 else 0) = 0 :=
        fun s hs => Finset.sum_eq_zero fun d hd => if_neg (by have := hs d hd; omega)
      have hsub : ps.prod.divisors ⊆ (p :: ps).prod.divisors := by
        rw [List.prod_cons]
        exact Nat.divisors_subset_of_dvd (by have := prod_pos (p :: ps) h.2; rw [List.prod_cons] at this; omega)
          (Dvd.intro_left p rfl)
      have hmem : ∀ e ∈ ps.prod.divisors, p * e ∈ (p :: ps).prod.divisors := by
        intro e he
        rw [List.prod_cons, divisors_prime_mul (h.2 p (by simp)) (not_dvd_prod h) (prod_pos ps h.tail.2)]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
      have hbound : ∀ d ∈ (p :: ps).prod.divisors, m * d.totient < x := by
        intro d hd
        have := Nat.mul_le_mul_left m (hle d hd)
        simp only [List.map_cons, List.prod_cons] at this
        omega
      rw [hz _ (fun d hd => hbound d (hsub hd)), zero_add]
      exact (Finset.sum_eq_zero fun d hd => if_neg (by have := hbound _ (hmem d hd); omega)).symm
    · rw [if_neg hx, ih h.tail m, ih h.tail (m * (p - 1))]
      congr 1
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [totient_prime_mul h hd, Nat.mul_assoc]

/-- Threshold covering: if `x_{k+1} + 1 ≤ X + F(x_k)` along the chain and `F` is monotone, then every
`g` in `[x_0, x_last)` satisfies `g + 1 ≤ X + F g`. -/
theorem cover (F : ℕ → ℕ) (hF : Monotone F) (X : ℕ) :
    ∀ (a : ℕ) (xs : List ℕ), List.IsChain (fun a b => b + 1 ≤ X + F a) (a :: xs) →
      ∀ g, a ≤ g → g < (a :: xs).getLast (List.cons_ne_nil a xs) → g + 1 ≤ X + F g := by
  intro a xs
  induction xs generalizing a with
  | nil => intro _ g h1 h2; simp at h2; omega
  | cons b xs ih =>
    intro hc g h1 h2
    have hab : b + 1 ≤ X + F a := (List.isChain_cons_cons.mp hc).1
    have hrest := (List.isChain_cons_cons.mp hc).2
    by_cases hgb : g < b
    · have := hF h1
      omega
    · exact ih b hrest g (by omega) (by simpa using h2)

/-- `F(x) = Σ_{d ∈ D} [φ d < x] (φ d − 1)` is monotone in `x`. -/
lemma F_mono (D : Finset ℕ) (k : ℕ) :
    Monotone (fun x => ∑ d ∈ D, (if k * d.totient < x then k * d.totient - 1 else 0)) := by
  intro x y hxy
  refine Finset.sum_le_sum fun d _ => ?_
  split_ifs with h1 h2 <;> omega

end Thresh


/-! §3 divisor decomposition: for a prime `p ∤ H` and `j ≥ 1`,
`(H p^j).divisors = (H p^(j-1)).divisors ⊔ H.divisors.image (· * p^j)`, and the same for the
plus family `(2M).divisors \ M.divisors` when moreover `p` is odd. -/
namespace Decomp

/-- Every divisor of `H p^j` is `e p^i` with `e ∣ H`, `i ≤ j`. -/
lemma dvd_mul_prime_pow {p H j d : ℕ} (hp : p.Prime) (hd : d ∣ H * p ^ j) :
    ∃ e i, e ∣ H ∧ i ≤ j ∧ d = e * p ^ i := by
  obtain ⟨k₁, k₂, h1, h2, rfl⟩ := Nat.dvd_mul.mp hd
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp h2
  exact ⟨k₁, i, h1, hi, rfl⟩

lemma coprime_of_dvd {p H e : ℕ} (hp : p.Prime) (hpH : ¬ p ∣ H) (he : e ∣ H) : Nat.Coprime e p :=
  (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun h => hpH (h.trans he)))

/-- `e p^i ∣ M p^j` with `p ∤ e`, `p ∤ M` iff `e ∣ M` and `i ≤ j`. -/
lemma mul_pow_dvd_iff {p M e i j : ℕ} (hp : p.Prime) (hpe : ¬ p ∣ e) (hpM : ¬ p ∣ M) (_hM : 0 < M) :
    e * p ^ i ∣ M * p ^ j ↔ e ∣ M ∧ i ≤ j := by
  have ce : Nat.Coprime e (p ^ j) := Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpe).symm
  have cM : Nat.Coprime (p ^ i) M := Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpM)
  constructor
  · intro h
    refine ⟨ce.dvd_of_dvd_mul_right (dvd_trans (Dvd.intro _ rfl) h), ?_⟩
    have h2 : p ^ i ∣ M * p ^ j := dvd_trans (Dvd.intro_left _ rfl) h
    have h3 : p ^ i ∣ p ^ j := cM.dvd_of_dvd_mul_left h2
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h3
  · rintro ⟨h1, h2⟩
    exact Nat.mul_dvd_mul h1 (Nat.pow_dvd_pow p h2)

/-- Minus family. -/
theorem divisors_succ {p H j : ℕ} (hp : p.Prime) (hpH : ¬ p ∣ H) (hH : 0 < H) :
    (H * p ^ (j + 1)).divisors = (H * p ^ j).divisors ∪ H.divisors.image (· * p ^ (j + 1)) := by
  have hpos : ∀ k, 0 < H * p ^ k := fun k => Nat.mul_pos hH (pow_pos hp.pos k)
  ext d
  simp only [Finset.mem_union, Finset.mem_image, Nat.mem_divisors]
  constructor
  · rintro ⟨hd, -⟩
    obtain ⟨e, i, he, hi, rfl⟩ := dvd_mul_prime_pow hp hd
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · exact Or.inl ⟨(mul_pow_dvd_iff hp (fun h' => hpH (h'.trans he)) hpH hH).mpr ⟨he, by omega⟩,
        (hpos j).ne'⟩
    · exact Or.inr ⟨e, ⟨he, hH.ne'⟩, by rw [show i = j + 1 by omega]⟩
  · rintro (⟨hd, -⟩ | ⟨e, ⟨he, -⟩, rfl⟩)
    · exact ⟨hd.trans (Nat.mul_dvd_mul_left H (Nat.pow_dvd_pow p (by omega))), (hpos _).ne'⟩
    · exact ⟨Nat.mul_dvd_mul he dvd_rfl, (hpos _).ne'⟩

theorem disjoint_succ {p H j : ℕ} (hp : p.Prime) (hpH : ¬ p ∣ H) (hH : 0 < H) :
    Disjoint (H * p ^ j).divisors (H.divisors.image (· * p ^ (j + 1))) := by
  rw [Finset.disjoint_left]
  intro d hd hd'
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd'
  have he' := Nat.dvd_of_mem_divisors he
  have := (mul_pow_dvd_iff hp (fun h' => hpH (h'.trans he')) hpH hH).mp (Nat.dvd_of_mem_divisors hd)
  omega

/-- Plus family `(2M).divisors \ M.divisors`. -/
def plusSet (M : ℕ) : Finset ℕ := (2 * M).divisors \ M.divisors

theorem plusSet_succ {p H j : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpH : ¬ p ∣ H) (hH : 0 < H) :
    plusSet (H * p ^ (j + 1)) = plusSet (H * p ^ j) ∪ (plusSet H).image (· * p ^ (j + 1)) := by
  have hp2H : ¬ p ∣ 2 * H := by
    intro h
    rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    · exact hpH h
  have h2H : 0 < 2 * H := by omega
  have hpos : ∀ k, 0 < H * p ^ k := fun k => Nat.mul_pos hH (pow_pos hp.pos k)
  have e2 : ∀ k, 2 * (H * p ^ k) = (2 * H) * p ^ k := fun k => by ring
  ext d
  simp only [plusSet, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Nat.mem_divisors, e2]
  constructor
  · rintro ⟨⟨hd, -⟩, hnd⟩
    obtain ⟨e, i, he, hi, rfl⟩ := dvd_mul_prime_pow hp hd
    have hpe : ¬ p ∣ e := fun h' => hp2H (h'.trans he)
    have hnot : ¬ e ∣ H := fun h' => hnd ⟨(mul_pow_dvd_iff hp hpe hpH hH).mpr ⟨h', hi⟩, (hpos _).ne'⟩
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · refine Or.inl ⟨⟨(mul_pow_dvd_iff hp hpe hp2H h2H).mpr ⟨he, by omega⟩, (Nat.mul_pos h2H (pow_pos hp.pos _)).ne'⟩, fun h' => hnot ?_⟩
      exact ((mul_pow_dvd_iff hp hpe hpH hH).mp h'.1).1
    · exact Or.inr ⟨e, ⟨⟨he, h2H.ne'⟩, fun h' => hnot h'.1⟩, by rw [show i = j + 1 by omega]⟩
  · rintro (⟨⟨hd, -⟩, hnd⟩ | ⟨e, ⟨⟨he, -⟩, hne⟩, rfl⟩)
    · obtain ⟨e, i, he, hi, rfl⟩ := dvd_mul_prime_pow hp hd
      have hpe : ¬ p ∣ e := fun h' => hp2H (h'.trans he)
      refine ⟨⟨(mul_pow_dvd_iff hp hpe hp2H h2H).mpr ⟨he, by omega⟩, (Nat.mul_pos h2H (pow_pos hp.pos _)).ne'⟩,
        fun h' => hnd ⟨?_, (hpos _).ne'⟩⟩
      exact (mul_pow_dvd_iff hp hpe hpH hH).mpr ⟨((mul_pow_dvd_iff hp hpe hpH hH).mp h'.1).1, hi⟩
    · have hpe : ¬ p ∣ e := fun h' => hp2H (h'.trans he)
      refine ⟨⟨Nat.mul_dvd_mul he dvd_rfl, (Nat.mul_pos h2H (pow_pos hp.pos _)).ne'⟩, fun h' => hne ⟨?_, hH.ne'⟩⟩
      exact ((mul_pow_dvd_iff hp hpe hpH hH).mp h'.1).1

theorem disjoint_plus_succ {p H j : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpH : ¬ p ∣ H) (hH : 0 < H) :
    Disjoint (plusSet (H * p ^ j)) ((plusSet H).image (· * p ^ (j + 1))) := by
  have hp2H : ¬ p ∣ 2 * H := by
    intro h
    rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    · exact hpH h
  rw [Finset.disjoint_left]
  intro d hd hd'
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd'
  have he2 : e ∣ 2 * H := Nat.dvd_of_mem_divisors (Finset.mem_sdiff.mp he).1
  have hpe : ¬ p ∣ e := fun h' => hp2H (h'.trans he2)
  have hd1 : e * p ^ (j + 1) ∣ 2 * (H * p ^ j) := Nat.dvd_of_mem_divisors (Finset.mem_sdiff.mp hd).1
  rw [show 2 * (H * p ^ j) = (2 * H) * p ^ j by ring] at hd1
  have := (mul_pow_dvd_iff hp hpe hp2H (by omega)).mp hd1
  omega

/-- `φ(e p^(j+1)) = φ(e) (p − 1) p^j` for `p ∤ e`. -/
lemma totient_mul_pow {p e j : ℕ} (hp : p.Prime) (hpe : ¬ p ∣ e) :
    (e * p ^ (j + 1)).totient = e.totient * ((p - 1) * p ^ j) := by
  have hc : Nat.Coprime e (p ^ (j + 1)) :=
    Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpe).symm
  rw [Nat.totient_mul hc, Nat.totient_prime_pow_succ hp]
  ring

/-- A family of positive integers whose totients sum to `H` has at most `H/2 + 1` members. -/
theorem card_le_of_totient_sum (D : Finset ℕ) (hD : ∀ d ∈ D, 0 < d) {H : ℕ}
    (hs : ∑ d ∈ D, d.totient = H) : 2 * D.card ≤ H + 2 := by
  have hpt : ∀ d ∈ D, 2 ≤ d.totient + (if d ≤ 2 then 1 else 0) := by
    intro d hd
    have h0 := hD d hd
    have h1 : 0 < d.totient := Nat.totient_pos.mpr h0
    split_ifs with h
    · omega
    · have he : Even d.totient := Nat.totient_even (by omega)
      obtain ⟨r, hr⟩ := he
      omega
  have hsum : ∑ d ∈ D, 2 ≤ ∑ d ∈ D, (d.totient + (if d ≤ 2 then 1 else 0)) :=
    Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, hs, Finset.sum_boole] at hsum
  simp only [Finset.sum_const, smul_eq_mul] at hsum
  have hsmall : (D.filter (· ≤ 2)).card ≤ 2 := by
    have : D.filter (· ≤ 2) ⊆ Finset.Icc 1 2 := by
      intro d hd
      obtain ⟨hdD, hd2⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_Icc.mpr ⟨hD d hdD, hd2⟩
    simpa using Finset.card_le_card this
  push_cast at hsum
  omega

end Decomp


namespace Step3
open Cyc3

/-- §3 practicality step: adjoin the block `{e p^(j+1) : e ∈ F H}` in the order of `κ`. -/
theorem step_prac {F : ℕ → Finset ℕ} {c C H p j : ℕ} (κ : ℕ → ℕ) (hκ : Set.InjOn κ (F H))
    (hp : p.Prime) (hC : 2 ≤ C) (hCp : 2 * C * p ≤ H)
    (hdec : F (H * p ^ (j + 1)) = F (H * p ^ j) ∪ (F H).image (· * p ^ (j + 1)))
    (hdis : Disjoint (F (H * p ^ j)) ((F H).image (· * p ^ (j + 1))))
    (hpos : ∀ d ∈ F H, 0 < d) (hnp : ∀ d ∈ F H, ¬ p ∣ d)
    (htot : ∑ d ∈ F H, d.totient = H)
    (hdef : ∀ d ∈ F H, d.totient ≤ C + ∑ s ∈ (F H).filter (fun s => κ s < κ d), s.totient)
    (hm : Prac.IsPractical (c * ∏ d ∈ F (H * p ^ j), cn d))
    (hX : 3 ^ (H * p ^ j) ≤ c * ∏ d ∈ F (H * p ^ j), cn d) :
    Prac.IsPractical (c * ∏ d ∈ F (H * p ^ (j + 1)), cn d) := by
  have hinj : Set.InjOn (· * p ^ (j + 1)) (F H : Set ℕ) :=
    fun a _ b _ hab => Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) hab
  rw [hdec, Finset.prod_union hdis, Finset.prod_image hinj, ← mul_assoc]
  set t := (p - 1) * p ^ j with ht
  have hg : ∀ e ∈ F H, (e * p ^ (j + 1)).totient = e.totient * t := fun e he =>
    Decomp.totient_mul_pow hp (hnp e he)
  have hcard := Decomp.card_le_of_totient_sum (F H) hpos htot
  have hpj : 1 ≤ p ^ j := Nat.one_le_pow _ _ hp.pos
  have hp1 : 1 ≤ p := hp.pos
  have key := Prac.chain_key κ (fun e => cn (e * p ^ (j + 1))) (fun e => (e * p ^ (j + 1)).totient)
    hm hX (F H) hκ
    (fun e he => cn_pos (Nat.mul_pos (hpos e he) (pow_pos hp.pos (j + 1))))
    (fun e he => by
      have := (cn_bounds (Nat.mul_pos (hpos e he) (pow_pos hp.pos (j + 1)))).2
      have h3 : 2 * 3 ^ (e * p ^ (j + 1)).totient < 3 ^ ((e * p ^ (j + 1)).totient + 1) := by
        rw [pow_succ 3 ((e * p ^ (j + 1)).totient)]; have : 0 < 3 ^ (e * p ^ (j + 1)).totient := by positivity
        omega
      omega)
    (fun e he => by
      have := (cn_bounds (Nat.mul_pos (hpos e he) (pow_pos hp.pos (j + 1)))).1
      omega)
    (fun e he => by
      rw [Finset.sum_congr rfl (fun s hs => hg s (Finset.mem_filter.mp hs).1), ← Finset.sum_mul,
        hg e he]
      set S := ∑ s ∈ (F H).filter (fun s => κ s < κ e), s.totient
      have hd : e.totient ≤ C + S := hdef e he
      have hk : ((F H).filter (fun s => κ s < κ e)).card + 1 ≤ (F H).card := by
        have hsub : (F H).filter (fun s => κ s < κ e) ⊂ F H := by
          refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
          have := Finset.mem_filter.mp (h he)
          exact lt_irrefl _ this.2
        have := Finset.card_lt_card hsub
        omega
      -- e.totient * t + 1 + k ≤ H p^j + S t
      have h1 : e.totient * t ≤ C * t + S * t := by
        rw [← add_mul]; exact Nat.mul_le_mul_right t hd
      have h2 : 2 * (C * t) + 2 * C * p ^ j ≤ H * p ^ j := by
        have : 2 * C * (p - 1) + 2 * C ≤ H := by
          have hpq : p = (p - 1) + 1 := by omega
          have : 2 * C * (p - 1) + 2 * C = 2 * C * p := by
            conv_rhs => rw [hpq]
            ring
          omega
        calc 2 * (C * t) + 2 * C * p ^ j = (2 * C * (p - 1) + 2 * C) * p ^ j := by rw [ht]; ring
          _ ≤ H * p ^ j := Nat.mul_le_mul_right _ this
      have h3 : 2 * C ≤ 2 * C * p ^ j := Nat.le_mul_of_pos_right _ hpj
      have h4 : H ≤ H * p ^ j := Nat.le_mul_of_pos_right _ hpj
      omega)
  exact key.1

/-- Deficiency condition of a keyed family. -/
def Defic (D : Finset ℕ) (κ : ℕ → ℕ) (C : ℕ) : Prop :=
  Set.InjOn κ (D : Set ℕ) ∧ ∀ d ∈ D, d.totient ≤ C + ∑ s ∈ D.filter (fun s => κ s < κ d), s.totient

/-- §3 deficiency step: old blocks keep their key, the new block comes after them in the order of `κ0`. -/
theorem step_def {F : ℕ → Finset ℕ} {C H p a : ℕ} (κ0 κa : ℕ → ℕ) (hp : p.Prime)
    (hCp : (p - 1) * C ≤ H)
    (h0 : Defic (F H) κ0 C) (ha : Defic (F (H * p ^ a)) κa C)
    (hdec : F (H * p ^ (a + 1)) = F (H * p ^ a) ∪ (F H).image (· * p ^ (a + 1)))
    (hdis : Disjoint (F (H * p ^ a)) ((F H).image (· * p ^ (a + 1))))
    (hnp : ∀ d ∈ F H, ¬ p ∣ d) (htot : ∑ d ∈ F (H * p ^ a), d.totient = H * p ^ a) :
    ∃ κ', Defic (F (H * p ^ (a + 1))) κ' C := by
  classical
  set N := ∑ x ∈ F (H * p ^ a), κa x + 1 with hN
  have hNa : ∀ x ∈ F (H * p ^ a), κa x < N := fun x hx => by
    have := Finset.single_le_sum (f := κa) (fun _ _ => Nat.zero_le _) hx
    omega
  set κ' : ℕ → ℕ := fun x => if x ∈ F (H * p ^ a) then κa x else N + κ0 (x / p ^ (a + 1)) with hκ'
  have hpp : 0 < p ^ (a + 1) := pow_pos hp.pos _
  have hdivq : ∀ e, e * p ^ (a + 1) / p ^ (a + 1) = e := fun e => Nat.mul_div_cancel e hpp
  have hnew_not : ∀ e ∈ F H, e * p ^ (a + 1) ∉ F (H * p ^ a) := fun e he hmem =>
    Finset.disjoint_left.mp hdis hmem (Finset.mem_image_of_mem _ he)
  have kold : ∀ x ∈ F (H * p ^ a), κ' x = κa x := fun x hx => by simp [hκ', hx]
  have knew : ∀ e ∈ F H, κ' (e * p ^ (a + 1)) = N + κ0 e := fun e he => by
    simp [hκ', hnew_not e he, hdivq]
  refine ⟨κ', ?_, ?_⟩
  · -- injectivity
    intro x hx y hy hxy
    simp only [Finset.mem_coe, hdec, Finset.mem_union, Finset.mem_image] at hx hy
    rcases hx with hx | ⟨e, he, rfl⟩ <;> rcases hy with hy | ⟨e', he', rfl⟩
    · rw [kold x hx, kold y hy] at hxy; exact ha.1 hx hy hxy
    · rw [kold x hx, knew e' he'] at hxy; have := hNa x hx; omega
    · rw [knew e he, kold y hy] at hxy; have := hNa y hy; omega
    · rw [knew e he, knew e' he'] at hxy
      have : κ0 e = κ0 e' := by omega
      rw [h0.1 he he' this]
  · intro x hx
    rw [hdec] at hx
    rcases Finset.mem_union.mp hx with hx | hx
    · -- old element: its old predecessors stay predecessors
      have hsub : (F (H * p ^ a)).filter (fun s => κa s < κa x) ⊆
          (F (H * p ^ (a + 1))).filter (fun s => κ' s < κ' x) := by
        intro s hs
        obtain ⟨hs1, hs2⟩ := Finset.mem_filter.mp hs
        refine Finset.mem_filter.mpr ⟨by rw [hdec]; exact Finset.mem_union_left _ hs1, ?_⟩
        rw [kold s hs1, kold x hx]; exact hs2
      have := Finset.sum_le_sum_of_subset (f := Nat.totient) hsub
      have := ha.2 x hx
      omega
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      set t := (p - 1) * p ^ a
      have hsub1 : F (H * p ^ a) ⊆ (F (H * p ^ (a + 1))).filter (fun s => κ' s < κ' (e * p ^ (a + 1))) := by
        intro s hs
        refine Finset.mem_filter.mpr ⟨by rw [hdec]; exact Finset.mem_union_left _ hs, ?_⟩
        rw [kold s hs, knew e he]; have := hNa s hs; omega
      have hsub2 : ((F H).filter (fun s => κ0 s < κ0 e)).image (· * p ^ (a + 1)) ⊆
          (F (H * p ^ (a + 1))).filter (fun s => κ' s < κ' (e * p ^ (a + 1))) := by
        intro s hs
        obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨he'1, he'2⟩ := Finset.mem_filter.mp he'
        have hm1 : e' * p ^ (a + 1) ∈ F (H * p ^ (a + 1)) := by
          rw [hdec]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ he'1)
        refine Finset.mem_filter.mpr ⟨hm1, ?_⟩
        rw [knew e' he'1, knew e he]; omega
      have hdisj : Disjoint (F (H * p ^ a)) (((F H).filter (fun s => κ0 s < κ0 e)).image (· * p ^ (a + 1))) :=
        Finset.disjoint_of_subset_right (Finset.image_subset_image (Finset.filter_subset _ _)) hdis
      have hsub := Finset.union_subset hsub1 hsub2
      have hle := Finset.sum_le_sum_of_subset (f := Nat.totient) hsub
      rw [Finset.sum_union hdisj, htot,
        Finset.sum_image (fun u _ v _ huv => Nat.eq_of_mul_eq_mul_right hpp huv)] at hle
      have hg : ∀ u ∈ F H, (u * p ^ (a + 1)).totient = u.totient * t := fun u hu =>
        Decomp.totient_mul_pow hp (hnp u hu)
      rw [Finset.sum_congr rfl (fun u hu => hg u (Finset.mem_filter.mp hu).1), ← Finset.sum_mul] at hle
      rw [hg e he]
      have hd := h0.2 e he
      set S := ∑ s ∈ (F H).filter (fun s => κ0 s < κ0 e), s.totient
      have h1 : e.totient * t ≤ C * t + S * t := by rw [← add_mul]; exact Nat.mul_le_mul_right t hd
      have h2 : C * t ≤ H * p ^ a := by
        calc C * t = ((p - 1) * C) * p ^ a := by ring
          _ ≤ H * p ^ a := Nat.mul_le_mul_right _ hCp
      omega

/-- §3 for one sign family: readiness at `H` propagates to every `H p^a`. -/
theorem extend {F : ℕ → Finset ℕ} {c C H p : ℕ} (hp : p.Prime) (hC : 2 ≤ C) (hCp : 2 * C * p ≤ H)
    (hdecA : ∀ j, F (H * p ^ (j + 1)) = F (H * p ^ j) ∪ (F H).image (· * p ^ (j + 1)))
    (hdisA : ∀ j, Disjoint (F (H * p ^ j)) ((F H).image (· * p ^ (j + 1))))
    (hpos : ∀ d ∈ F H, 0 < d) (hnp : ∀ d ∈ F H, ¬ p ∣ d)
    (htotA : ∀ j, ∑ d ∈ F (H * p ^ j), d.totient = H * p ^ j)
    (hXA : ∀ j, 3 ^ (H * p ^ j) ≤ c * ∏ d ∈ F (H * p ^ j), cn d)
    (κ0 : ℕ → ℕ) (h0 : Defic (F H) κ0 C) (hm0 : Prac.IsPractical (c * ∏ d ∈ F H, cn d)) :
    ∀ a, Prac.IsPractical (c * ∏ d ∈ F (H * p ^ a), cn d) ∧ ∃ κ, Defic (F (H * p ^ a)) κ C := by
  have htot0 : ∑ d ∈ F H, d.totient = H := by simpa using htotA 0
  have hCp' : (p - 1) * C ≤ H := by
    have : (p - 1) * C ≤ 2 * C * p := by
      calc (p - 1) * C ≤ p * C := Nat.mul_le_mul_right _ (Nat.sub_le p 1)
        _ ≤ 2 * C * p := by nlinarith
    omega
  intro a
  induction a with
  | zero => simpa using And.intro hm0 ⟨κ0, h0⟩
  | succ a ih =>
    obtain ⟨hma, κa, hκa⟩ := ih
    refine ⟨step_prac κ0 h0.1 hp hC hCp (hdecA a) (hdisA a) hpos hnp htot0 h0.2 hma (hXA a), ?_⟩
    exact step_def κ0 κa hp hCp' h0 hκa (hdecA a) (hdisA a) hnp (htotA a)

/-- Readiness of an exponent `H` at scale `c` and deficiency `C` (both sign families). -/
def Ready (c C H : ℕ) : Prop :=
  Prac.IsPractical (c * (3 ^ H - 1)) ∧ Prac.IsPractical (c * (3 ^ H + 1)) ∧
    (∃ κ, Defic H.divisors κ C) ∧ (∃ κ, Defic (Decomp.plusSet H) κ C)

lemma plusSet_eq (M : ℕ) : Decomp.plusSet M = Cyc3.plusSet M := rfl

/-- **§3.** Readiness propagates from `H` to `H p^a` for an odd prime `p ∤ H` with `2Cp ≤ H`. -/
theorem ready_extend {c C H p : ℕ} (hH : 0 < H) (hc : 2 ≤ c) (hC : 2 ≤ C) (hp : p.Prime) (hp2 : p ≠ 2)
    (hpH : ¬ p ∣ H) (hCp : 2 * C * p ≤ H) (hR : Ready c C H) : ∀ a, Ready c C (H * p ^ a) := by
  obtain ⟨hm, hp', ⟨κm, hκm⟩, ⟨κp, hκp⟩⟩ := hR
  have hp2H : ¬ p ∣ 2 * H := by
    intro h
    rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    · exact hpH h
  have hposj : ∀ j, 0 < H * p ^ j := fun j => Nat.mul_pos hH (pow_pos hp.pos j)
  have hge : ∀ M : ℕ, 0 < M → 3 ^ M ≤ c * (3 ^ M - 1) ∧ 3 ^ M ≤ c * (3 ^ M + 1) := by
    intro M hM
    have : 3 ≤ 3 ^ M := Nat.le_self_pow hM.ne' 3
    constructor
    · have : 3 ^ M ≤ 2 * (3 ^ M - 1) := by omega
      exact le_trans this (Nat.mul_le_mul_right _ hc)
    · have : 3 ^ M ≤ 2 * (3 ^ M + 1) := by omega
      exact le_trans this (Nat.mul_le_mul_right _ hc)
  have em := extend (F := Nat.divisors) (c := c) hp hC hCp
    (fun j => Decomp.divisors_succ hp hpH hH) (fun j => Decomp.disjoint_succ hp hpH hH)
    (fun d hd => Nat.pos_of_mem_divisors hd)
    (fun d hd h => hpH (h.trans (Nat.dvd_of_mem_divisors hd)))
    (fun j => Nat.sum_totient _)
    (fun j => by rw [Cyc3.prod_cn (hposj j)]; exact (hge _ (hposj j)).1)
    κm hκm (by rw [Cyc3.prod_cn hH]; exact hm)
  have ep := extend (F := Decomp.plusSet) (c := c) hp hC hCp
    (fun j => Decomp.plusSet_succ hp hp2 hpH hH) (fun j => Decomp.disjoint_plus_succ hp hp2 hpH hH)
    (fun d hd => Nat.pos_of_mem_divisors (Finset.mem_sdiff.mp hd).1)
    (fun d hd h => hp2H (h.trans (Nat.dvd_of_mem_divisors (Finset.mem_sdiff.mp hd).1)))
    (fun j => by rw [plusSet_eq]; exact Cyc3.totient_plusSet (hposj j))
    (fun j => by rw [plusSet_eq, Cyc3.prod_cn_plus (hposj j)]; exact (hge _ (hposj j)).2)
    κp hκp (by rw [plusSet_eq, Cyc3.prod_cn_plus hH]; exact hp')
  intro a
  obtain ⟨hma, κa, hκa⟩ := em a
  obtain ⟨hpa, κb, hκb⟩ := ep a
  rw [Cyc3.prod_cn (hposj a)] at hma
  rw [plusSet_eq, Cyc3.prod_cn_plus (hposj a)] at hpa
  exact ⟨hma, hpa, ⟨κa, hκa⟩, ⟨κb, hκb⟩⟩

end Step3

namespace FinalA287683
open Step3

lemma bridge {m : ℕ} (h : Prac.IsPractical m) : OMA.S_oeis_a287683.IsPractical m :=
  ⟨h.1, fun k _ hk => by obtain ⟨s, hs, he⟩ := h.2 k hk; exact ⟨s, hs, he⟩⟩

lemma practical_two_three_pow (e : ℕ) : Prac.IsPractical (2 * 3 ^ e) := by
  induction e with
  | zero =>
    have := Prac.practical_block Prac.practical_one (b := 2) (by norm_num) (by norm_num)
    simpa using this
  | succ e ih =>
    have h := Prac.practical_block ih (b := 3) (by norm_num)
      (by have := Nat.one_le_pow e 3 (by norm_num); omega)
    simpa [pow_succ, Nat.mul_assoc] using h

/-- Assembly: an unbounded family of exponents `e ≥ 2` whose inner readiness (scale 2) at `e` and
outer readiness (scale 6) at `e − 1` hold gives the statement. Only practicality is used. -/
theorem assemble (E : ℕ → ℕ) (hE : ∀ N, N < E N) (h2 : ∀ N, 2 ≤ E N)
    (hin : ∀ N, Prac.IsPractical (2 * (3 ^ E N - 1)) ∧ Prac.IsPractical (2 * (3 ^ E N + 1)))
    (hout : ∀ N, Prac.IsPractical (6 * (3 ^ (E N - 1) - 1)) ∧
      Prac.IsPractical (6 * (3 ^ (E N - 1) + 1))) :
    type_of% @OMA.S_oeis_a287683.main := by
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  set e := E N with he
  have he2 : 2 ≤ e := h2 N
  obtain ⟨f, hf⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
  have hf' : e - 1 = f := by omega
  have h3 : 3 ^ e = 3 * 3 ^ f := by rw [hf, pow_succ]; ring
  have hf1 : 1 ≤ 3 ^ f := Nat.one_le_pow _ _ (by norm_num)
  have hfpos : 1 ≤ f := by omega
  have hf3 : 3 ≤ 3 ^ f := Nat.le_self_pow (by omega) 3
  refine ⟨2 * 3 ^ e, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [h3]; omega
  · have := (hout N).1; rw [hf'] at this
    have e1 : 2 * 3 ^ e - 6 = 6 * (3 ^ f - 1) := by rw [h3]; omega
    rw [e1]; exact bridge this
  · have := (hin N).1
    have e1 : 2 * 3 ^ e - 2 = 2 * (3 ^ e - 1) := by omega
    rw [e1]; exact bridge this
  · exact bridge (practical_two_three_pow e)
  · have := (hin N).2
    have e1 : 2 * 3 ^ e + 2 = 2 * (3 ^ e + 1) := by ring
    rw [e1]; exact bridge this
  · have := (hout N).2; rw [hf'] at this
    have e1 : 2 * 3 ^ e + 6 = 6 * (3 ^ f + 1) := by rw [h3]; ring
    rw [e1]; exact bridge this
  · have : e < 3 ^ e := Nat.lt_pow_self (by norm_num)
    have := hE N
    omega

end FinalA287683

/-! §5 generic tools: doubly pruned divisor-degree sums, keyed family readiness. -/
namespace Core5
open Cyc3

/-- Pruned sum over the subsets of a prime list. Entries are
`(p - 1, ∏ (q - 1), ∏ q, 2 ^ length)` for the list from this prime on. -/
def G3 : List (ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], x, m => if m < x then m - 1 else 0
  | a :: as, x, m => if x ≤ m then 0 else if m * a.2.1 < x then m * a.2.2.1 - a.2.2.2
      else G3 as x m + G3 as x (m * a.1)

def tri : List ℕ → List (ℕ × ℕ × ℕ × ℕ)
  | [] => []
  | p :: ps => (p - 1, ((p :: ps).map (· - 1)).prod, (p :: ps).prod, 2 ^ (ps.length + 1)) :: tri ps

lemma card_divisors_prod (ps : List ℕ) (h : Thresh.Good ps) :
    (ps.prod).divisors.card = 2 ^ ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have e := Thresh.sum_split h (fun _ => 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at e
    rw [e, ih h.tail, List.length_cons, pow_succ]
    ring

theorem G3_sound (ps : List ℕ) (h : Thresh.Good ps) (x m : ℕ) :
    G3 (tri ps) x m =
      ∑ d ∈ ps.prod.divisors, (if m * d.totient < x then m * d.totient - 1 else 0) := by
  induction ps generalizing m with
  | nil => simp [G3, tri]
  | cons p ps ih =>
    simp only [tri, G3]
    by_cases hx : x ≤ m
    · rw [if_pos hx]
      symm
      refine Finset.sum_eq_zero fun d hd => if_neg ?_
      have h1 : 1 ≤ d.totient := Nat.totient_pos.mpr (Nat.pos_of_mem_divisors hd)
      have : m ≤ m * d.totient := Nat.le_mul_of_pos_right m h1
      omega
    rw [if_neg hx]
    by_cases hw : m * ((p :: ps).map (· - 1)).prod < x
    · rw [if_pos hw]
      have hle := Thresh.totient_le_prod (p :: ps) h
      rw [Finset.sum_congr rfl (fun d hd =>
        if_pos (lt_of_le_of_lt (Nat.mul_le_mul_left m (hle d hd)) hw))]
      have hcard := card_divisors_prod (p :: ps) h
      rw [List.length_cons] at hcard
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · simp
      have hsum : ∑ d ∈ (p :: ps).prod.divisors, (m * d.totient - 1) +
          ((p :: ps).prod.divisors).card = m * (p :: ps).prod := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
        rw [Finset.sum_congr rfl (fun d hd => Nat.sub_add_cancel
          (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hm0.ne'
            (Nat.totient_pos.mpr (Nat.pos_of_mem_divisors hd)).ne')))]
        rw [← Finset.mul_sum, Nat.sum_totient]
      omega
    · rw [if_neg hw, ih h.tail m, ih h.tail (m * (p - 1)), Thresh.sum_split h]
      congr 1
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Thresh.totient_prime_mul h hd, Nat.mul_assoc]

/-- Threshold covering with the sharp link condition `b ≤ X + F a`. -/
theorem cover2 (F : ℕ → ℕ) (hF : Monotone F) (X : ℕ) :
    ∀ (a : ℕ) (xs : List ℕ), List.IsChain (fun a b => b ≤ X + F a) (a :: xs) →
      ∀ g, a ≤ g → g < (a :: xs).getLast (List.cons_ne_nil a xs) → g + 1 ≤ X + F g := by
  intro a xs
  induction xs generalizing a with
  | nil => intro _ g h1 h2; simp at h2; omega
  | cons b xs ih =>
    intro hc g h1 h2
    have hab : b ≤ X + F a := (List.isChain_cons_cons.mp hc).1
    have hrest := (List.isChain_cons_cons.mp hc).2
    by_cases hgb : g < b
    · have := hF h1
      omega
    · exact ih b hrest g (by omega) (by simpa using h2)

/-- Divisor-degree sum `Σ_{d ∈ D, φ d < x} (φ d − 1)`. -/
def FS (D : Finset ℕ) (x : ℕ) : ℕ := ∑ s ∈ D, (if s.totient < x then s.totient - 1 else 0)

lemma FS_mono (D : Finset ℕ) : Monotone (FS D) := by
  intro x y hxy
  refine Finset.sum_le_sum fun d _ => ?_
  split_ifs with h1 h2 <;> omega

/-- One chain link: from the full-family value `FS D a = v`. -/
lemma link {D P : Finset ℕ} {M X Pc a b v : ℕ} (hPD : P ⊆ D) (hPM : ∀ d ∈ P, d.totient ≤ M)
    (hPc : ∑ s ∈ P, (s.totient - 1) = Pc) (ha : M < a) (hv : FS D a = v) (hb : b + Pc ≤ X + v) :
    b ≤ X + FS (D \ P) a := by
  have e := Finset.sum_sdiff hPD (f := fun s => if s.totient < a then s.totient - 1 else 0)
  have e2 : ∑ s ∈ P, (if s.totient < a then s.totient - 1 else 0) = Pc := by
    rw [← hPc]
    exact Finset.sum_congr rfl fun s hs => if_pos (by have := hPM s hs; omega)
  unfold FS at hv ⊢
  omega

/-- The key `φ d · B + d`. -/
def key (B : ℕ) (d : ℕ) : ℕ := d.totient * B + d

lemma key_lt {B s t : ℕ} (hs : s < B) (h : s.totient < t.totient) : key B s < key B t := by
  unfold key
  have : (s.totient + 1) * B ≤ t.totient * B := Nat.mul_le_mul_right _ h
  nlinarith

lemma key_inj {B : ℕ} {D : Finset ℕ} (hB : ∀ d ∈ D, d < B) : Set.InjOn (key B) (D : Set ℕ) := by
  intro s hs t ht hst
  unfold key at hst
  have h1 : (s + s.totient * B) % B = (t + t.totient * B) % B := by rw [add_comm s, add_comm t, hst]
  rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hB s hs),
    Nat.mod_eq_of_lt (hB t ht)] at h1
  exact h1

/-- **Family readiness** from an exact base `P` and a tail threshold condition. -/
theorem family {D P : Finset ℕ} {c C X B M L : ℕ} (hPD : P ⊆ D) (hpos : ∀ d ∈ D, 0 < d)
    (hB : ∀ d ∈ D, d < B)
    (hm : Prac.IsPractical (c * ∏ d ∈ P, cn d)) (hX : 3 ^ X ≤ c * ∏ d ∈ P, cn d)
    (hPM : ∀ d ∈ P, d.totient ≤ M) (hMX : M + 1 ≤ X)
    (hsmall : ∀ g ≤ M, g ≤ C + ∑ s ∈ P, (if s.totient < g then s.totient else 0))
    (hXC : X ≤ C + 1 + ∑ s ∈ P, s.totient)
    (htail : ∀ g, M < g → g < L → g + 1 ≤ X + FS (D \ P) g)
    (hL : ∀ d ∈ D, d.totient < L) :
    Prac.IsPractical (c * ∏ d ∈ D, cn d) ∧ Step3.Defic D (key B) C := by
  set T := D \ P with hT
  have hTD : T ⊆ D := Finset.sdiff_subset
  have hφ : ∀ d ∈ D, 1 ≤ d.totient := fun d hd => Nat.totient_pos.mpr (hpos d hd)
  -- Σ_A φ = Σ_A (φ - 1) + #A on D
  have hsplit : ∀ A ⊆ D, ∑ s ∈ A, s.totient = ∑ s ∈ A, (s.totient - 1) + A.card := by
    intro A hA
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s hs => (Nat.sub_add_cancel (hφ s (hA hs))).symm
  -- FS over T is bounded by the keyed predecessor sum
  have hFS : ∀ t ∈ D, FS T t.totient ≤
      ∑ s ∈ T.filter (fun s => key B s < key B t), (s.totient - 1) := by
    intro t ht
    unfold FS
    rw [← Finset.sum_filter]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)) le_rfl
    intro s hs
    obtain ⟨hs1, hs2⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨hs1, key_lt (hB s (hTD hs1)) hs2⟩
  constructor
  · have hprod : c * ∏ d ∈ D, cn d = (c * ∏ d ∈ P, cn d) * ∏ d ∈ T, cn d := by
      rw [← Finset.prod_sdiff hPD]; ring
    rw [hprod]
    refine (Prac.chain_key (key B) cn Nat.totient hm hX T ((key_inj hB).mono (by simpa using hTD))
      (fun t ht => cn_pos (hpos t (hTD ht)))
      (fun t ht => by
        have := (cn_bounds (hpos t (hTD ht))).2
        have h3 : 2 * 3 ^ t.totient < 3 ^ (t.totient + 1) := by
          rw [pow_succ]; have : 0 < 3 ^ t.totient := by positivity
          omega
        omega)
      (fun t ht => by have := (cn_bounds (hpos t (hTD ht))).1; omega)
      (fun t ht => ?_)).1
    set A := T.filter (fun s => key B s < key B t)
    have hAD : A ⊆ D := (Finset.filter_subset _ _).trans hTD
    rw [hsplit A hAD]
    by_cases hg : t.totient ≤ M
    · omega
    · have h1 := htail t.totient (by omega) (hL t (hTD ht))
      have h2 : FS T t.totient ≤ ∑ s ∈ A, (s.totient - 1) := hFS t (hTD ht)
      omega
  · refine ⟨key_inj hB, fun d hd => ?_⟩
    have hsub : D.filter (fun s => s.totient < d.totient) ⊆ D.filter (fun s => key B s < key B d) := by
      intro s hs
      obtain ⟨hs1, hs2⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨hs1, key_lt (hB s hs1) hs2⟩
    have hle := Finset.sum_le_sum_of_subset (f := Nat.totient) hsub
    have hsD : ∑ s ∈ D.filter (fun s => s.totient < d.totient), s.totient =
        ∑ s ∈ T, (if s.totient < d.totient then s.totient else 0) +
          ∑ s ∈ P, (if s.totient < d.totient then s.totient else 0) := by
      rw [Finset.sum_filter, Finset.sum_sdiff hPD]
    by_cases hg : d.totient ≤ M
    · have := hsmall d.totient hg
      have : ∑ s ∈ T, (if s.totient < d.totient then s.totient else 0) ≥ 0 := Nat.zero_le _
      omega
    · have hdT : d ∈ T := Finset.mem_sdiff.mpr ⟨hd, fun h => hg (hPM d h)⟩
      have h1 := htail d.totient (by omega) (hL d hd)
      have hP : ∑ s ∈ P, (if s.totient < d.totient then s.totient else 0) = ∑ s ∈ P, s.totient :=
        Finset.sum_congr rfl fun s hs => if_pos (by have := hPM s hs; omega)
      have hT2 : FS T d.totient ≤ ∑ s ∈ T, (if s.totient < d.totient then s.totient else 0) := by
        unfold FS
        exact Finset.sum_le_sum fun s _ => by split_ifs <;> omega
      omega

/-- Practicality along an explicit sorted factor list. -/
def okList : ℕ → List ℕ → Bool
  | _, [] => true
  | m, b :: bs => decide (0 < b) && decide (b ≤ m + 1) && okList (m * b) bs

theorem prac_list : ∀ (bs : List ℕ) (m : ℕ), Prac.IsPractical m → okList m bs = true →
    Prac.IsPractical (m * bs.prod) := by
  intro bs
  induction bs with
  | nil => intro m hm _; simpa using hm
  | cons b bs ih =>
    intro m hm hok
    simp only [okList, Bool.and_eq_true, decide_eq_true_eq] at hok
    have h1 := Prac.practical_block hm hok.1.1 hok.1.2
    have := ih (m * b) h1 hok.2
    simpa [List.prod_cons, Nat.mul_assoc] using this

/-- Exact cyclotomic values from the factorization `∏_{e ∣ d} Φ_e(3) = 3^d − 1`. -/
lemma cn_eq {d k v : ℕ} (hd : 0 < d) (hk : ∏ e ∈ d.divisors.erase d, cn e = k) (hkpos : 0 < k)
    (hv : k * v = 3 ^ d - 1) : cn d = v := by
  have h := prod_cn hd
  rw [← Finset.mul_prod_erase _ _ (Nat.mem_divisors_self d hd.ne'), hk, ← hv, mul_comm] at h
  exact Nat.eq_of_mul_eq_mul_left hkpos (by rw [mul_comm] at h; linarith)

/-- The plus family of an odd number `n` doubled: `plusSet (2n) = {4 d : d ∣ n}`. -/
lemma plusSet_two_mul {n : ℕ} (hn : Odd n) :
    Decomp.plusSet (2 * n) = n.divisors.image (4 * ·) := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hcop : Nat.Coprime 4 n := by
    have : Nat.Coprime 2 n := (Nat.coprime_two_left).mpr hn
    simpa using Nat.Coprime.pow_left 2 this
  ext d
  simp only [Decomp.plusSet, Finset.mem_sdiff, Nat.mem_divisors, Finset.mem_image]
  constructor
  · rintro ⟨⟨hd, -⟩, hnd⟩
    have hd4 : d ∣ 4 * n := by rw [show 2 * (2 * n) = 4 * n by ring] at hd; exact hd
    have hg : d = Nat.gcd d 4 * Nat.gcd d n := by
      rw [← Nat.Coprime.gcd_mul d hcop]; exact (Nat.gcd_eq_left hd4).symm
    have h4 : Nat.gcd d 4 ∣ 4 := Nat.gcd_dvd_right d 4
    have hcases : Nat.gcd d 4 = 1 ∨ Nat.gcd d 4 = 2 ∨ Nat.gcd d 4 = 4 := by
      have : Nat.gcd d 4 ∈ Nat.divisors 4 := Nat.mem_divisors.mpr ⟨h4, by norm_num⟩
      have e : Nat.divisors 4 = {1, 2, 4} := by decide
      rw [e] at this; simpa using this
    rcases hcases with h1 | h1 | h1
    · exact absurd ⟨by rw [hg, h1, one_mul]; exact (Nat.gcd_dvd_right d n).trans (Dvd.intro_left 2 rfl),
        by omega⟩ hnd
    · exact absurd ⟨by rw [hg, h1]; exact Nat.mul_dvd_mul_left 2 (Nat.gcd_dvd_right d n), by omega⟩ hnd
    · exact ⟨Nat.gcd d n, ⟨Nat.gcd_dvd_right d n, hn0⟩, by rw [h1] at hg; omega⟩
  · rintro ⟨e, ⟨he, -⟩, rfl⟩
    refine ⟨⟨by rw [show 2 * (2 * n) = 4 * n by ring]; exact Nat.mul_dvd_mul_left 4 he, by omega⟩, ?_⟩
    rintro ⟨h, -⟩
    have : 2 ∣ n := by
      have h2 : 2 * (2 * e) ∣ 2 * n := by rw [← mul_assoc]; exact h
      have := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
      exact (Dvd.intro e rfl).trans this
    exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr this)

/-- The plus family of an odd number: `plusSet n = {2 d : d ∣ n}`. -/
lemma plusSet_odd {n : ℕ} (hn : Odd n) : Decomp.plusSet n = n.divisors.image (2 * ·) := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hcop : Nat.Coprime 2 n := (Nat.coprime_two_left).mpr hn
  ext d
  simp only [Decomp.plusSet, Finset.mem_sdiff, Nat.mem_divisors, Finset.mem_image]
  constructor
  · rintro ⟨⟨hd, -⟩, hnd⟩
    have hg : d = Nat.gcd d 2 * Nat.gcd d n := by
      rw [← Nat.Coprime.gcd_mul d hcop]; exact (Nat.gcd_eq_left hd).symm
    have hcases : Nat.gcd d 2 = 1 ∨ Nat.gcd d 2 = 2 := by
      have : Nat.gcd d 2 ∈ Nat.divisors 2 := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d 2, by norm_num⟩
      have e : Nat.divisors 2 = {1, 2} := by decide
      rw [e] at this; simpa using this
    rcases hcases with h1 | h1
    · exact absurd ⟨by rw [hg, h1, one_mul]; exact Nat.gcd_dvd_right d n, hn0⟩ hnd
    · exact ⟨Nat.gcd d n, ⟨Nat.gcd_dvd_right d n, hn0⟩, by rw [h1] at hg; omega⟩
  · rintro ⟨e, ⟨he, -⟩, rfl⟩
    refine ⟨⟨Nat.mul_dvd_mul_left 2 he, by omega⟩, ?_⟩
    rintro ⟨h, -⟩
    exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr ((Dvd.intro e rfl).trans h))

lemma totient_four_mul {d : ℕ} (hd : Odd d) : (4 * d).totient = 2 * d.totient := by
  have hcop : Nat.Coprime 4 d := by
    have : Nat.Coprime 2 d := (Nat.coprime_two_left).mpr hd
    simpa using Nat.Coprime.pow_left 2 this
  rw [Nat.totient_mul hcop]
  have : Nat.totient 4 = 2 := by decide
  rw [this]

lemma totient_two_mul {d : ℕ} (hd : Odd d) : (2 * d).totient = d.totient := by
  have hcop : Nat.Coprime 2 d := (Nat.coprime_two_left).mpr hd
  rw [Nat.totient_mul hcop, Nat.totient_two, one_mul]

end Core5

namespace Core5Eval
open Core5

def Ip : List ℕ := [79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 7, 5, 2]
def IpT : List (ℕ × ℕ × ℕ × ℕ) := [(78, 5793412940023065477120000, 23220858987642605439239390, 131072), (72, 74274524872090583040000, 293934923894210195433410, 65536), (70, 1031590623223480320000, 4026505806770002677170, 32768), (66, 14737008903192576000, 56711349391126798270, 16384), (60, 223288013684736000, 846438050613832810, 8192), (58, 3721466894745600, 13876033616620210, 4096), (52, 64163222323200, 235187010451190, 2048), (46, 1233908121600, 4437490763230, 1024), (42, 26824089600, 94414697090, 512), (40, 638668800, 2195690630, 256), (36, 15966720, 53553430, 128), (30, 443520, 1447390, 64), (28, 14784, 46690, 32), (22, 528, 1610, 16), (6, 24, 70, 8), (4, 4, 10, 4), (1, 1, 2, 2)]
lemma IpT_eq : tri Ip = IpT := by decide +kernel

def Io : List ℕ := [79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 7, 5]
def IoT : List (ℕ × ℕ × ℕ × ℕ) := [(78, 5793412940023065477120000, 11610429493821302719619695, 65536), (72, 74274524872090583040000, 146967461947105097716705, 32768), (70, 1031590623223480320000, 2013252903385001338585, 16384), (66, 14737008903192576000, 28355674695563399135, 8192), (60, 223288013684736000, 423219025306916405, 4096), (58, 3721466894745600, 6938016808310105, 2048), (52, 64163222323200, 117593505225595, 1024), (46, 1233908121600, 2218745381615, 512), (42, 26824089600, 47207348545, 256), (40, 638668800, 1097845315, 128), (36, 15966720, 26776715, 64), (30, 443520, 723695, 32), (28, 14784, 23345, 16), (22, 528, 805, 8), (6, 24, 35, 4), (4, 4, 5, 2)]
lemma IoT_eq : tri Io = IoT := by decide +kernel

def Op : List ℕ := [19, 17, 13, 11, 3]
def OpT : List (ℕ × ℕ × ℕ × ℕ) := [(18, 69120, 138567, 32), (16, 3840, 7293, 16), (12, 240, 429, 8), (10, 20, 33, 4), (2, 2, 3, 2)]
lemma OpT_eq : tri Op = OpT := by decide +kernel

theorem evI1_0 : G3 IpT 23 1 = 58 := by decide +kernel  -- 37 calls
theorem evI1_1 : G3 IpT 66 1 = 870 := by decide +kernel  -- 159 calls
theorem evI1_2 : G3 IpT 878 1 = 26746 := by decide +kernel  -- 267 calls
theorem evI1_3 : G3 IpT 26754 1 = 5187446 := by decide +kernel  -- 1259 calls
theorem evI1_4 : G3 IpT 5187454 1 = 6250124718 := by decide +kernel  -- 5893 calls
theorem evI1_5 : G3 IpT 6250124726 1 = 27484734274386 := by decide +kernel  -- 16767 calls
theorem evI1_6 : G3 IpT 27484734274394 1 = 183917440632858488 := by decide +kernel  -- 22551 calls
theorem evI1_7 : G3 IpT 183917440632858496 1 = 481637607475354084828 := by decide +kernel  -- 10105 calls
theorem evI1_8 : G3 IpT 481637607475354084836 1 = 154857220695574893905622 := by decide +kernel  -- 1251 calls
theorem evI1_9 : G3 IpT 154857220695574893905630 1 = 4674831661821292873860334 := by decide +kernel  -- 57 calls
theorem evI1_10 : G3 IpT 4674831661821292873860342 1 = 11634033107596474484868320 := by decide +kernel  -- 33 calls

theorem evI2_0 : G3 IoT 45 2 = 62 := by decide +kernel  -- 37 calls
theorem evI2_1 : G3 IoT 66 2 = 223 := by decide +kernel  -- 47 calls
theorem evI2_2 : G3 IoT 227 2 = 1850 := by decide +kernel  -- 263 calls
theorem evI2_3 : G3 IoT 1854 2 = 30406 := by decide +kernel  -- 275 calls
theorem evI2_4 : G3 IoT 30410 2 = 2854644 := by decide +kernel  -- 1249 calls
theorem evI2_5 : G3 IoT 2854648 2 = 1109370728 := by decide +kernel  -- 4079 calls
theorem evI2_6 : G3 IoT 1109370732 2 = 1809284669710 := by decide +kernel  -- 16829 calls
theorem evI2_7 : G3 IoT 1809284669714 2 = 5916296340344263 := by decide +kernel  -- 26353 calls
theorem evI2_8 : G3 IoT 5916296340344267 2 = 14176592555335090314 := by decide +kernel  -- 18209 calls
theorem evI2_9 : G3 IoT 14176592555335090318 2 = 8157116859371167042096 := by decide +kernel  -- 4135 calls
theorem evI2_10 : G3 IoT 8157116859371167042100 2 = 707052790098284336530727 := by decide +kernel  -- 327 calls
theorem evI2_11 : G3 IoT 707052790098284336530731 2 = 6806188990910586587333857 := by decide +kernel  -- 33 calls
theorem evI2_12 : G3 IoT 6806188990910586587333861 2 = 11634033107596474484933855 := by decide +kernel  -- 33 calls

theorem evO1_0 : G3 OpT 17 1 = 36 := by decide +kernel  -- 21 calls
theorem evO1_1 : G3 OpT 43 1 = 161 := by decide +kernel  -- 19 calls
theorem evO1_2 : G3 OpT 168 1 = 439 := by decide +kernel  -- 23 calls
theorem evO1_3 : G3 OpT 446 1 = 3042 := by decide +kernel  -- 21 calls
theorem evO1_4 : G3 OpT 3049 1 = 10574 := by decide +kernel  -- 25 calls
theorem evO1_5 : G3 OpT 10581 1 = 34857 := by decide +kernel  -- 9 calls
theorem evO1_6 : G3 OpT 34864 1 = 69416 := by decide +kernel  -- 11 calls

end Core5Eval

namespace Core5Inst
open Cyc3 Core5 Core5Eval

theorem family_cert {D P : Finset ℕ} {c C X B M L Pc : ℕ} (G : ℕ → ℕ)
    (hPD : P ⊆ D) (hpos : ∀ d ∈ D, 0 < d) (hB : ∀ d ∈ D, d < B)
    (hm : Prac.IsPractical (c * ∏ d ∈ P, cn d)) (hX : 3 ^ X ≤ c * ∏ d ∈ P, cn d)
    (hPM : ∀ d ∈ P, d.totient ≤ M) (hMX : M + 1 ≤ X)
    (hsmall : ∀ g ≤ M, g ≤ C + ∑ s ∈ P, (if s.totient < g then s.totient else 0))
    (hXC : X ≤ C + 1 + ∑ s ∈ P, s.totient)
    (hPc : ∑ s ∈ P, (s.totient - 1) = Pc) (hG : ∀ x, FS D x = G x)
    (xs : List ℕ) (hch : List.IsChain (fun a b => M < a ∧ b + Pc ≤ X + G a) ((M + 1) :: xs))
    (hlast : L ≤ ((M + 1) :: xs).getLast (List.cons_ne_nil _ _))
    (hL : ∀ d ∈ D, d.totient < L) :
    Prac.IsPractical (c * ∏ d ∈ D, cn d) ∧ Step3.Defic D (key B) C := by
  refine family hPD hpos hB hm hX hPM hMX hsmall hXC (fun g hg1 hg2 => ?_) hL
  exact cover2 (FS (D \ P)) (FS_mono _) X (M + 1) xs
    (hch.imp fun a b h => link hPD hPM hPc h.1 (hG a) h.2) g (by omega) (by omega)

lemma cv1 : cn 1 = 2 := by
  refine cn_eq (k := 1) (by norm_num) ?_ (by norm_num) (by norm_num)
  rw [show (1 : ℕ).divisors.erase 1 = ∅ from by decide, Finset.prod_empty]

lemma cv2 : cn 2 = 4 := by
  refine cn_eq (k := 2) (by norm_num) ?_ (by norm_num) (by norm_num)
  rw [show (2 : ℕ).divisors.erase 2 = {1} from by decide, Finset.prod_singleton, cv1] <;> norm_num

lemma cv3 : cn 3 = 13 := by
  refine cn_eq (k := 2) (by norm_num) ?_ (by norm_num) (by norm_num)
  rw [show (3 : ℕ).divisors.erase 3 = {1} from by decide, Finset.prod_singleton, cv1] <;> norm_num

lemma cv4 : cn 4 = 10 := by
  refine cn_eq (k := 8) (by norm_num) ?_ (by norm_num) (by norm_num)
  rw [show (4 : ℕ).divisors.erase 4 = {1, 2} from by decide, Finset.prod_insert (by decide), Finset.prod_singleton, cv1, cv2] <;> norm_num

lemma cv5 : cn 5 = 121 := by
  refine cn_eq (k := 2) (by norm_num) ?_ (by norm_num) (by norm_num)
  rw [show (5 : ℕ).divisors.erase 5 = {1} from by decide, Finset.prod_singleton, cv1] <;> norm_num

lemma cv6 : cn 6 = 7 := by
  refine cn_eq (k := 104) (by norm_num) ?_ (by norm_num) (by norm_num)
  rw [show (6 : ℕ).divisors.erase 6 = {1, 2, 3} from by decide, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, cv1, cv2, cv3] <;> norm_num

lemma cv7 : cn 7 = 1093 := by
  refine cn_eq (k := 2) (by norm_num) ?_ (by norm_num) (by norm_num)
  rw [show (7 : ℕ).divisors.erase 7 = {1} from by decide, Finset.prod_singleton, cv1] <;> norm_num

lemma cv10 : cn 10 = 61 := by
  refine cn_eq (k := 968) (by norm_num) ?_ (by norm_num) (by norm_num)
  rw [show (10 : ℕ).divisors.erase 10 = {1, 2, 5} from by decide, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, cv1, cv2, cv5] <;> norm_num

lemma cv11 : cn 11 = 88573 := by
  refine cn_eq (k := 2) (by norm_num) ?_ (by norm_num) (by norm_num)
  rw [show (11 : ℕ).divisors.erase 11 = {1} from by decide, Finset.prod_singleton, cv1] <;> norm_num

lemma cv13 : cn 13 = 797161 := by
  refine cn_eq (k := 2) (by norm_num) ?_ (by norm_num) (by norm_num)
  rw [show (13 : ℕ).divisors.erase 13 = {1} from by decide, Finset.prod_singleton, cv1] <;> norm_num

lemma cv14 : cn 14 = 547 := by
  refine cn_eq (k := 8744) (by norm_num) ?_ (by norm_num) (by norm_num)
  rw [show (14 : ℕ).divisors.erase 14 = {1, 2, 7} from by decide, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, cv1, cv2, cv7] <;> norm_num

lemma cv17 : cn 17 = 64570081 := by
  refine cn_eq (k := 2) (by norm_num) ?_ (by norm_num) (by norm_num)
  rw [show (17 : ℕ).divisors.erase 17 = {1} from by decide, Finset.prod_singleton, cv1] <;> norm_num

lemma cv20 : cn 20 = 5905 := by
  refine cn_eq (k := 590480) (by norm_num) ?_ (by norm_num) (by norm_num)
  rw [show (20 : ℕ).divisors.erase 20 = {1, 2, 4, 5, 10} from by decide, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, cv1, cv2, cv4, cv5, cv10] <;> norm_num

lemma cv22 : cn 22 = 44287 := by
  refine cn_eq (k := 708584) (by norm_num) ?_ (by norm_num) (by norm_num)
  rw [show (22 : ℕ).divisors.erase 22 = {1, 2, 11} from by decide, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, cv1, cv2, cv11] <;> norm_num

lemma cv23 : cn 23 = 47071589413 := by
  refine cn_eq (k := 2) (by norm_num) ?_ (by norm_num) (by norm_num)
  rw [show (23 : ℕ).divisors.erase 23 = {1} from by decide, Finset.prod_singleton, cv1] <;> norm_num

lemma cv26 : cn 26 = 398581 := by
  refine cn_eq (k := 6377288) (by norm_num) ?_ (by norm_num) (by norm_num)
  rw [show (26 : ℕ).divisors.erase 26 = {1, 2, 13} from by decide, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, cv1, cv2, cv13] <;> norm_num

lemma cv28 : cn 28 = 478297 := by
  refine cn_eq (k := 47829680) (by norm_num) ?_ (by norm_num) (by norm_num)
  rw [show (28 : ℕ).divisors.erase 28 = {1, 2, 4, 7, 14} from by decide, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, cv1, cv2, cv4, cv7, cv14] <;> norm_num

lemma cv46 : cn 46 = 23535794707 := by
  refine cn_eq (k := 376572715304) (by norm_num) ?_ (by norm_num) (by norm_num)
  rw [show (46 : ℕ).divisors.erase 46 = {1, 2, 23} from by decide, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, cv1, cv2, cv23] <;> norm_num

lemma cv92 : cn 92 = 886293811965250109593 := by
  refine cn_eq (k := 88629381196525010959280) (by norm_num) ?_ (by norm_num) (by norm_num)
  rw [show (92 : ℕ).divisors.erase 92 = {1, 2, 4, 23, 46} from by decide, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, cv1, cv2, cv4, cv23, cv46] <;> norm_num

lemma prodP_Im : 2 * ∏ d ∈ ({1, 2, 5, 10, 7, 14, 23} : Finset ℕ), cn d = 3323544814475345527408 := by
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, cv1, cv2, cv5, cv10, cv7, cv14, cv23] <;> norm_num
lemma pracP_Im : Prac.IsPractical (2 * ∏ d ∈ ({1, 2, 5, 10, 7, 14, 23} : Finset ℕ), cn d) := by
  have h := prac_list [2, 2, 2, 2, 11, 11, 47, 61, 547, 1093, 1001523179] 1 Prac.practical_one (by decide)
  rw [prodP_Im]; norm_num at h; exact h
lemma chain_Im : List.IsChain (fun a b => 22 < a ∧ b + 37 ≤ 45 + (fun x => G3 IpT x 1) a) [23, 66, 878, 26754, 5187454, 6250124726, 27484734274394, 183917440632858496, 481637607475354084836, 154857220695574893905630, 4674831661821292873860342, 11634033107596474484868328] := by
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, evI1_0, evI1_1, evI1_2, evI1_3, evI1_4, evI1_5, evI1_6, evI1_7, evI1_8, evI1_9, evI1_10]
  norm_num

lemma prodP_Ip : 2 * ∏ d ∈ ({4, 20, 28, 92} : Finset ℕ), cn d = 50063968390160255659991168590100 := by
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, cv4, cv20, cv28, cv92] <;> norm_num
lemma pracP_Ip : Prac.IsPractical (2 * ∏ d ∈ ({4, 20, 28, 92} : Finset ℕ), cn d) := by
  have h := prac_list [2, 2, 5, 5, 29, 1181, 16493, 12553493, 70601370627701] 1 Prac.practical_one (by decide)
  rw [prodP_Ip]; norm_num at h; exact h
lemma chain_Ip : List.IsChain (fun a b => 44 < a ∧ b + 62 ≤ 66 + (fun x => G3 IoT x 2) a) [45, 66, 227, 1854, 30410, 2854648, 1109370732, 1809284669714, 5916296340344267, 14176592555335090318, 8157116859371167042100, 707052790098284336530731, 6806188990910586587333861, 11634033107596474484933859] := by
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, evI2_0, evI2_1, evI2_2, evI2_3, evI2_4, evI2_5, evI2_6, evI2_7, evI2_8, evI2_9, evI2_10, evI2_11, evI2_12]
  norm_num

lemma prodP_Om : 6 * ∏ d ∈ ({1, 3, 11, 13, 17} : Finset ℕ), cn d = 711218962875478432908 := by
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, cv1, cv3, cv11, cv13, cv17] <;> norm_num
lemma pracP_Om : Prac.IsPractical (6 * ∏ d ∈ ({1, 3, 11, 13, 17} : Finset ℕ), cn d) := by
  have h := prac_list [2, 2, 3, 13, 23, 1871, 3851, 34511, 797161] 1 Prac.practical_one (by decide)
  rw [prodP_Om]; norm_num at h; exact h
lemma chain_Om : List.IsChain (fun a b => 16 < a ∧ b + 36 ≤ 43 + (fun x => G3 OpT x 1) a) [17, 43, 168, 446, 3049, 10581, 34864, 69423] := by
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, evO1_0, evO1_1, evO1_2, evO1_3, evO1_4, evO1_5, evO1_6]
  norm_num


theorem evO2_0 : G3 OpT 13 1 = 21 := by decide +kernel
theorem evO2_1 : G3 OpT 26 1 = 95 := by decide +kernel
theorem evO2_2 : G3 OpT 100 1 = 161 := by decide +kernel
theorem evO2_3 : G3 OpT 166 1 = 439 := by decide +kernel
theorem evO2_4 : G3 OpT 444 1 = 3042 := by decide +kernel
theorem evO2_5 : G3 OpT 3047 1 = 10574 := by decide +kernel
theorem evO2_6 : G3 OpT 10579 1 = 34857 := by decide +kernel
theorem evO2_7 : G3 OpT 34862 1 = 69416 := by decide +kernel

lemma prodP_Op : 6 * ∏ d ∈ ({2, 6, 22, 26} : Finset ℕ), cn d = 2965528733496 := by
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, cv2, cv6, cv22, cv26] <;> norm_num
lemma pracP_Op : Prac.IsPractical (6 * ∏ d ∈ ({2, 6, 22, 26} : Finset ℕ), cn d) := by
  have h := prac_list [2, 2, 2, 3, 7, 67, 661, 398581] 1 Prac.practical_one (by decide)
  rw [prodP_Op]; norm_num at h; exact h
lemma chain_Op : List.IsChain (fun a b => 12 < a ∧ b + 21 ≤ 26 + (fun x => G3 OpT x 1) a) [13, 26, 100, 166, 444, 3047, 10579, 34862, 69421] := by
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, evO2_0, evO2_1, evO2_2, evO2_3, evO2_4, evO2_5, evO2_6, evO2_7]
  norm_num

end Core5Inst

/-! §4 admissibility: `E = K R` where every prime `q ∣ R` satisfies `2 C q ≤ K · s_q(R)`,
`s_q(R)` the part of `R` at primes below `q`. Admissible implies ready; insertion of any
`b` coprime to `2K` with `2 C b ≤ K R` preserves admissibility. -/
namespace Adm4
open Step3

/-- The part of `R` at primes below `q`. -/
def sm (q R : ℕ) : ℕ := ∏ r ∈ (Finset.range q).filter Nat.Prime, r ^ R.factorization r

def AdmR (K C R : ℕ) : Prop :=
  0 < R ∧ Nat.Coprime R (2 * K) ∧ ∀ q, q.Prime → q ∣ R → 2 * C * q ≤ K * sm q R

lemma sm_self {q R : ℕ} (hR : 0 < R) (h : ∀ r, r.Prime → r ∣ R → r < q) : sm q R = R := by
  have e := Nat.factorization_prod_pow_eq_self hR.ne'
  rw [Finsupp.prod, Nat.support_factorization] at e
  conv_rhs => rw [← e]
  unfold sm
  symm
  refine Finset.prod_subset ?_ ?_
  · intro r hr
    have hp := Nat.prime_of_mem_primeFactors hr
    have hd := Nat.dvd_of_mem_primeFactors hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (h r hp hd), hp⟩
  · intro r _ hr
    rw [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization]), pow_zero]

lemma sm_mono {q R b : ℕ} (hR : R ≠ 0) (hb : b ≠ 0) : sm q R ≤ sm q (R * b) := by
  unfold sm
  refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun r hr => ?_
  have hp := (Finset.mem_filter.mp hr).2
  rw [Nat.factorization_mul hR hb, Finsupp.add_apply]
  exact Nat.pow_le_pow_right hp.pos (by omega)

lemma sm_congr {q R R' : ℕ} (h : ∀ r, r.Prime → r < q → R.factorization r = R'.factorization r) :
    sm q R = sm q R' := by
  unfold sm
  refine Finset.prod_congr rfl fun r hr => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hr
  rw [h r h2 (Finset.mem_range.mp h1)]

lemma sm_gap {q p R : ℕ} (hqp : q ≤ p)
    (h : ∀ r, r.Prime → q ≤ r → r < p → R.factorization r = 0) : sm p R = sm q R := by
  unfold sm
  symm
  refine Finset.prod_subset ?_ ?_
  · intro r hr
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp h1; omega), h2⟩
  · intro r hr hr'
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hr
    have : q ≤ r := by
      by_contra hc
      exact hr' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h2⟩)
    rw [h r h2 this (Finset.mem_range.mp h1), pow_zero]

lemma not_dvd_of_coprime {R K p : ℕ} (hc : Nat.Coprime R (2 * K)) (hp : p.Prime) (hpR : p ∣ R)
    (hpK : p ∣ 2 * K) : False := by
  have h := Nat.Coprime.coprime_dvd_right hpK (Nat.Coprime.coprime_dvd_left hpR hc)
  rw [Nat.coprime_self] at h
  exact hp.one_lt.ne' h

/-- **Admissible ⇒ ready.** -/
theorem adm_ready {c C K : ℕ} (hK : 0 < K) (hc : 2 ≤ c) (hC : 2 ≤ C) (hRK : Ready c C K) :
    ∀ R, AdmR K C R → Ready c C (K * R) := by
  have main : ∀ B R, (∀ r, r.Prime → r ∣ R → r < B) → AdmR K C R → Ready c C (K * R) := by
    intro B
    induction B with
    | zero =>
      intro R hB hA
      have : R = 1 := by
        by_contra h1
        obtain ⟨r, hr, hrR⟩ := Nat.exists_prime_and_dvd h1
        exact absurd (hB r hr hrR) (Nat.not_lt_zero _)
      subst this; simpa using hRK
    | succ B ih =>
      intro R hB hA
      by_cases hBR : B.Prime ∧ B ∣ R
      · obtain ⟨hBp, hBd⟩ := hBR
        obtain ⟨hR0, hcop, hq⟩ := hA
        set a := R.factorization B
        set R' := R / B ^ a with hR'def
        have hsplit : B ^ a * R' = R := Nat.ordProj_mul_ordCompl_eq_self R B
        have hR'0 : 0 < R' := by
          rcases Nat.eq_zero_or_pos R' with h | h
          · rw [h, mul_zero] at hsplit; omega
          · exact h
        have hR'd : R' ∣ R := Dvd.intro_left _ hsplit
        have hBR' : ¬ B ∣ R' := Nat.not_dvd_ordCompl hBp hR0.ne'
        have hfac : ∀ t, t ≠ B → R'.factorization t = R.factorization t := by
          intro t ht
          rw [hR'def, Nat.factorization_ordCompl R B, Finsupp.erase_ne ht]
        have hprim : ∀ r, r.Prime → r ∣ R' → r < B := by
          intro r hr hrd
          have h1 := hB r hr (hrd.trans hR'd)
          have h2 : r ≠ B := by rintro rfl; exact hBR' hrd
          omega
        have hA' : AdmR K C R' := by
          refine ⟨hR'0, Nat.Coprime.coprime_dvd_left hR'd hcop, fun r hr hrd => ?_⟩
          have := hq r hr (hrd.trans hR'd)
          rwa [sm_congr (R' := R') (fun t _ htr => (hfac t (by have := hprim r hr hrd; omega)).symm)]
            at this
        have hReady := ih R' hprim hA'
        have hsmB : sm B R = R' := by
          rw [sm_congr (R' := R') (fun t _ htB => (hfac t (by omega)).symm)]
          exact sm_self hR'0 hprim
        have hCB : 2 * C * B ≤ K * R' := hsmB ▸ hq B hBp hBd
        have hB2 : B ≠ 2 := by
          rintro rfl
          exact not_dvd_of_coprime hcop Nat.prime_two hBd (Dvd.intro K rfl)
        have hBKR : ¬ B ∣ K * R' := by
          intro h
          rcases (Nat.Prime.dvd_mul hBp).mp h with h | h
          · exact not_dvd_of_coprime hcop hBp hBd (h.trans (Dvd.intro_left 2 rfl))
          · exact hBR' h
        have := ready_extend (Nat.mul_pos hK hR'0) hc hC hBp hB2 hBKR hCB hReady a
        rw [← hsplit]
        rwa [show K * (B ^ a * R') = K * R' * B ^ a by ring]
      · refine ih R (fun r hr hrd => ?_) hA
        have h1 := hB r hr hrd
        have h2 : r ≠ B := by rintro rfl; exact hBR ⟨hr, hrd⟩
        omega
  intro R hA
  exact main (R + 1) R (fun r _ hrd => by have := Nat.le_of_dvd hA.1 hrd; omega) hA

lemma adm_one (K C : ℕ) : AdmR K C 1 :=
  ⟨Nat.one_pos, Nat.coprime_one_left _, fun q hq hd => absurd (Nat.le_of_dvd Nat.one_pos hd)
    (by have := hq.two_le; omega)⟩

/-- **Insertion lemma.** -/
theorem adm_insert {K C R b : ℕ} (hA : AdmR K C R) (hb : 0 < b) (hbc : Nat.Coprime b (2 * K))
    (hle : 2 * C * b ≤ K * R) : AdmR K C (R * b) := by
  obtain ⟨hR0, hcop, hq⟩ := hA
  refine ⟨Nat.mul_pos hR0 hb, Nat.Coprime.mul hcop hbc, fun q hqp hqd => ?_⟩
  have hmono := sm_mono (q := q) hR0.ne' hb.ne'
  have hKm : K * sm q R ≤ K * sm q (R * b) := Nat.mul_le_mul_left K hmono
  by_cases hqR : q ∣ R
  · exact le_trans (hq q hqp hqR) hKm
  · have hqb : q ∣ b := ((Nat.Prime.dvd_mul hqp).mp hqd).resolve_left hqR
    have hqb' : q ≤ b := Nat.le_of_dvd hb hqb
    set S := R.primeFactors.filter (q < ·)
    by_cases hS : S.Nonempty
    · set p := S.min' hS
      have hpS : p ∈ S := Finset.min'_mem S hS
      obtain ⟨hpR, hqp'⟩ := Finset.mem_filter.mp hpS
      have hpp := Nat.prime_of_mem_primeFactors hpR
      have hpd := Nat.dvd_of_mem_primeFactors hpR
      have hgap : sm p R = sm q R := by
        refine sm_gap hqp'.le fun r hr hqr hrp => ?_
        rcases eq_or_lt_of_le hqr with rfl | hlt
        · exact Nat.factorization_eq_zero_of_not_dvd hqR
        · by_contra hne
          have hrd : r ∣ R := Nat.dvd_of_factorization_pos hne
          have hrS : r ∈ S := Finset.mem_filter.mpr
            ⟨Nat.mem_primeFactors.mpr ⟨hr, hrd, hR0.ne'⟩, hlt⟩
          have := Finset.min'_le S r hrS
          omega
      have h1 := hq p hpp hpd
      rw [hgap] at h1
      have : 2 * C * q ≤ 2 * C * p := Nat.mul_le_mul_left _ hqp'.le
      omega
    · have hall : ∀ r, r.Prime → r ∣ R → r < q := by
        intro r hr hrd
        by_contra hc
        rcases eq_or_lt_of_le (not_lt.mp hc) with h | h
        · exact hqR (h ▸ hrd)
        · exact hS ⟨r, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr, hrd, hR0.ne'⟩, h⟩⟩
      rw [sm_self hR0 hall] at hmono
      have : 2 * C * q ≤ 2 * C * b := Nat.mul_le_mul_left _ hqb'
      have : K * R ≤ K * sm q (R * b) := Nat.mul_le_mul_left K hmono
      omega

end Adm4

/-! §6–7: initial consecutive admissible exponents and the polynomial recurrence. -/
namespace Rec67
open Step3 Adm4

def Iv : ℕ := 23220858987642605439239390
def Ov : ℕ := 138567

/-- gcd trick: if `2K ∣ U + a` and `a` is coprime to `2K`, then `U` is coprime to `2K`. -/
lemma coprime_of_add {U a K : ℕ} (ha : Nat.Coprime a (2 * K)) (h : 2 * K ∣ U + a) :
    Nat.Coprime U (2 * K) := by
  set g := Nat.gcd U (2 * K)
  have hgU : g ∣ U := Nat.gcd_dvd_left _ _
  have hgK : g ∣ 2 * K := Nat.gcd_dvd_right _ _
  have hga : g ∣ a := (Nat.dvd_add_right hgU).mp (hgK.trans h)
  have : g ∣ Nat.gcd a (2 * K) := Nat.dvd_gcd hga hgK
  rw [ha] at this
  exact Nat.dvd_one.mp this

lemma coprime_add_mul {a K t : ℕ} (ha : Nat.Coprime a (2 * K)) :
    Nat.Coprime (a + 2 * K * t) (2 * K) := by
  unfold Nat.Coprime at ha ⊢
  rw [show a + 2 * K * t = a + t * (2 * K) by ring, Nat.gcd_add_mul_right_left]
  exact ha

/-- The state: inner multiplier `R` and outer multiplier `S` with `Iv R = Ov S + 1`. -/
structure Inv (R S : ℕ) : Prop where
  adI : AdmR Iv 22 R
  adO : AdmR Ov 7 S
  eq : Iv * R = Ov * S + 1
  d179 : 179 ∣ R
  d181 : 181 ∣ S

def step (x : ℕ × ℕ) : ℕ × ℕ :=
  (x.1 * (1 + 180 * (Ov * x.2)), x.2 * (1 + 180 * (Iv * x.1)))

def R0 : ℕ := 179 * 109 * 3952512471860852939026064197
def S0 : ℕ := 181 ^ 10 * 317 * 1080254871903310987440322211

lemma inv0 : Inv R0 S0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 := adm_insert (adm_one Iv 22) (b := 179) (by norm_num) (by unfold Iv; norm_num)
      (by unfold Iv; norm_num)
    have h2 := adm_insert h1 (b := 109) (by norm_num) (by unfold Iv; norm_num) (by unfold Iv; norm_num)
    have h3 := adm_insert h2 (b := 3952512471860852939026064197) (by norm_num)
      (by unfold Iv; norm_num) (by unfold Iv; norm_num)
    unfold R0; simpa using h3
  · have hb : ∀ k ≤ 10, AdmR Ov 7 (181 ^ k) := by
      intro k
      induction k with
      | zero => intro _; simpa using adm_one Ov 7
      | succ k ih =>
        intro hk
        have := adm_insert (ih (by omega)) (b := 181) (by norm_num) (by unfold Ov; norm_num)
          (by
            have : 1 ≤ 181 ^ k := Nat.one_le_pow _ _ (by norm_num)
            unfold Ov; omega)
        rwa [← pow_succ] at this
    have h1 := adm_insert (hb 10 le_rfl) (b := 317) (by norm_num) (by unfold Ov; norm_num)
      (by unfold Ov; norm_num)
    have h2 := adm_insert h1 (b := 1080254871903310987440322211) (by norm_num)
      (by unfold Ov; norm_num) (by unfold Ov; norm_num)
    unfold S0; simpa using h2
  · unfold Iv Ov R0 S0; norm_num
  · unfold R0; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl 179) _) _
  · unfold S0; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_pow_self 181 (by norm_num)) _) _

lemma inv_step {R S : ℕ} (h : Inv R S) : Inv (step (R, S)).1 (step (R, S)).2 := by
  obtain ⟨hI, hO, heq, h179, h181⟩ := h
  simp only [step]
  set e := Iv * R with he
  set f := Ov * S with hf
  have hR0 := hI.1
  have hS0 := hO.1
  have hf1 : 1 ≤ f := Nat.mul_pos (by unfold Ov; norm_num) hS0
  have hIpos : 0 < Iv := by unfold Iv; norm_num
  have hOpos : 0 < Ov := by unfold Ov; norm_num
  -- inner multiplier U = 1 + 180 f = 180 e - 179
  set U := 1 + 180 * f with hU
  have hUe : U + 179 = 180 * e := by omega
  have h179e : 179 ∣ e := Dvd.dvd.mul_left h179 Iv
  have h179U : 179 ∣ U := by
    have : 179 ∣ U + 179 := hUe ▸ Dvd.dvd.mul_left h179e 180
    exact (Nat.dvd_add_left (dvd_refl 179)).mp this
  obtain ⟨W, hW⟩ := h179U
  have hcopU : Nat.Coprime U (2 * Iv) := by
    refine coprime_of_add (a := 179) (by unfold Iv; norm_num) ?_
    rw [hUe, he]
    exact ⟨90 * R, by ring⟩
  have hcopW : Nat.Coprime W (2 * Iv) :=
    Nat.Coprime.coprime_dvd_left (Dvd.intro_left 179 hW.symm) hcopU
  have hA1 := adm_insert hI (b := 179) (by norm_num) (by unfold Iv; norm_num)
    (by
      have : Iv ≤ Iv * R := Nat.le_mul_of_pos_right _ hR0
      unfold Iv at this ⊢; omega)
  have hW0 : 0 < W := by omega
  have hA2 := adm_insert hA1 (b := W) hW0 hcopW
    (by
      have : Iv * (R * 179) = 179 * e := by rw [he]; ring
      rw [this]; omega)
  -- outer multiplier V = 1 + 180 e = 180 f + 181
  set V := 1 + 180 * e with hV
  have hVf : V = 180 * f + 181 := by omega
  have h181f : 181 ∣ f := Dvd.dvd.mul_left h181 Ov
  have h181V : 181 ∣ V := by
    rw [hVf]; exact (Nat.dvd_add_right (Dvd.dvd.mul_left h181f 180)).mpr (dvd_refl 181)
  obtain ⟨Z, hZ⟩ := h181V
  have hcopV : Nat.Coprime V (2 * Ov) := by
    have e1 : V = 181 + 2 * Ov * (90 * S) := by rw [hVf, hf]; ring
    rw [e1]
    exact coprime_add_mul (by unfold Ov; norm_num)
  have hcopZ : Nat.Coprime Z (2 * Ov) :=
    Nat.Coprime.coprime_dvd_left (Dvd.intro_left 181 hZ.symm) hcopV
  have hB1 := adm_insert hO (b := 181) (by norm_num) (by unfold Ov; norm_num)
    (by
      have : Ov ≤ Ov * S := Nat.le_mul_of_pos_right _ hS0
      unfold Ov at this ⊢; omega)
  have hZ0 : 0 < Z := by omega
  have hB2 := adm_insert hB1 (b := Z) hZ0 hcopZ
    (by
      have : Ov * (S * 181) = 181 * f := by rw [hf]; ring
      rw [this]; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hW, show R * (179 * W) = R * 179 * W by ring]; exact hA2
  · rw [hZ, show S * (181 * Z) = S * 181 * Z by ring]; exact hB2
  · -- e U = f V + 1
    have h1 : Iv * (R * U) = e * U := by rw [he]; ring
    have h2 : Ov * (S * V) = f * V := by rw [hf]; ring
    rw [h1, h2, hU, hV]
    have : e = f + 1 := by omega
    rw [this]; ring
  · exact Dvd.dvd.mul_right h179 _
  · exact Dvd.dvd.mul_right h181 _

def seq (n : ℕ) : ℕ × ℕ := Nat.rec (R0, S0) (fun _ x => step x) n

lemma seq_succ (n : ℕ) : seq (n + 1) = step (seq n) := rfl

lemma inv_seq : ∀ n, Inv (seq n).1 (seq n).2 := by
  intro n
  induction n with
  | zero => exact inv0
  | succ n ih =>
    rw [seq_succ]
    have := inv_step ih
    simpa using this

lemma grow (n : ℕ) : (seq n).1 < (seq (n + 1)).1 := by
  rw [seq_succ]
  have h := inv_seq n
  simp only [step]
  have hR := h.adI.1
  have : 1 ≤ Ov * (seq n).2 := Nat.mul_pos (by unfold Ov; norm_num) h.adO.1
  nlinarith

theorem final (hI : Ready 2 22 Iv) (hO : Ready 6 7 Ov) : type_of% @OMA.S_oeis_a287683.main := by
  have hIpos : 0 < Iv := by unfold Iv; norm_num
  have hOpos : 0 < Ov := by unfold Ov; norm_num
  have hge : ∀ n, n < Iv * (seq n).1 := by
    intro n
    induction n with
    | zero => exact Nat.mul_pos hIpos (inv_seq 0).adI.1
    | succ n ih =>
      have := Nat.mul_lt_mul_of_pos_left (grow n) hIpos
      omega
  refine FinalA287683.assemble (fun n => Iv * (seq n).1) hge (fun n => ?_) (fun n => ?_) (fun n => ?_)
  · have : Iv ≤ Iv * (seq n).1 := Nat.le_mul_of_pos_right _ (inv_seq n).adI.1
    unfold Iv at this ⊢; omega
  · have h := adm_ready hIpos (by norm_num) (by norm_num) hI _ (inv_seq n).adI
    exact ⟨h.1, h.2.1⟩
  · have h := adm_ready hOpos (by norm_num) (by norm_num) hO _ (inv_seq n).adO
    have e : Iv * (seq n).1 - 1 = Ov * (seq n).2 := by have := (inv_seq n).eq; omega
    simp only [e]
    exact ⟨h.1, h.2.1⟩

end Rec67

namespace Core5Ready
open Cyc3 Core5 Core5Eval Core5Inst Rec67

lemma Ip_good : Thresh.Good Ip := by
  refine ⟨by decide, ?_⟩
  simp only [Ip, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, forall_const, and_true]
  norm_num

lemma Io_good : Thresh.Good Io := by
  refine ⟨by decide, ?_⟩
  simp only [Io, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, forall_const, and_true]
  norm_num

lemma Op_good : Thresh.Good Op := by
  refine ⟨by decide, ?_⟩
  simp only [Op, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, forall_const, and_true]
  norm_num

lemma Ip_prod : Ip.prod = Iv := by unfold Ip Iv; norm_num
lemma Io_prod : 2 * Io.prod = Iv := by unfold Io Iv; norm_num
lemma Op_prod : Op.prod = Ov := by unfold Op Ov; norm_num

lemma Io_odd : Odd Io.prod := by unfold Io; decide
lemma Ov_odd : Odd Ov := by unfold Ov; decide

lemma odd_of_dvd {n d : ℕ} (hn : Odd n) (hd : d ∣ n) : Odd d := Odd.of_dvd_nat hn hd

lemma plus_I : Decomp.plusSet Iv = Io.prod.divisors.image (4 * ·) := by
  rw [← Io_prod]; exact plusSet_two_mul Io_odd

lemma plus_O : Decomp.plusSet Ov = Ov.divisors.image (2 * ·) := plusSet_odd Ov_odd

lemma mem_plus {H d : ℕ} (h1 : d ∣ 2 * H) (h2 : ¬ d ∣ H) (hH : 0 < H) : d ∈ Decomp.plusSet H := by
  simp only [Decomp.plusSet, Finset.mem_sdiff, Nat.mem_divisors]
  exact ⟨⟨h1, by omega⟩, fun h => h2 h.1⟩

lemma ready_I : Step3.Ready 2 22 Iv := by
  have hIv : 0 < Iv := by unfold Iv; norm_num
  have hmin := family_cert (D := Iv.divisors) (P := {1, 2, 5, 10, 7, 14, 23}) (c := 2) (C := 22)
    (X := 45) (B := Iv + 1) (M := 22) (L := 5793412940023065477120001) (Pc := 37)
    (fun x => G3 IpT x 1)
    (by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      refine Nat.mem_divisors.mpr ⟨?_, hIv.ne'⟩
      unfold Iv
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (fun d hd => Nat.pos_of_mem_divisors hd)
    (fun d hd => Nat.lt_succ_of_le (Nat.divisor_le hd))
    pracP_Im (by rw [prodP_Im]; norm_num) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by
      intro x
      rw [← IpT_eq, G3_sound Ip Ip_good, Ip_prod]
      simp only [FS, one_mul])
    _ chain_Im (by decide)
    (by
      intro d hd
      have := Thresh.totient_le_prod Ip Ip_good d (by rw [Ip_prod]; exact hd)
      have e : (Ip.map (· - 1)).prod = 5793412940023065477120000 := by unfold Ip; norm_num
      omega)
  have hplus := family_cert (D := Decomp.plusSet Iv) (P := {4, 20, 28, 92}) (c := 2) (C := 22)
    (X := 66) (B := 2 * Iv + 1) (M := 44) (L := 11586825880046130954240001) (Pc := 62)
    (fun x => G3 IoT x 2)
    (by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      refine mem_plus ?_ ?_ hIv <;> unfold Iv <;>
        rcases hd with rfl | rfl | rfl | rfl <;> norm_num)
    (fun d hd => Nat.pos_of_mem_divisors (Finset.mem_sdiff.mp hd).1)
    (fun d hd => Nat.lt_succ_of_le (Nat.divisor_le (Finset.mem_sdiff.mp hd).1))
    pracP_Ip (by rw [prodP_Ip]; norm_num) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by
      intro x
      rw [← IoT_eq, G3_sound Io Io_good, plus_I]
      simp only [FS]
      rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [totient_four_mul (odd_of_dvd Io_odd (Nat.dvd_of_mem_divisors hd))])
    _ chain_Ip (by decide)
    (by
      rw [plus_I]
      intro d hd
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
      rw [totient_four_mul (odd_of_dvd Io_odd (Nat.dvd_of_mem_divisors he))]
      have := Thresh.totient_le_prod Io Io_good e he
      have e2 : (Io.map (· - 1)).prod = 5793412940023065477120000 := by unfold Io; norm_num
      omega)
  refine ⟨?_, ?_, ⟨_, hmin.2⟩, ⟨_, hplus.2⟩⟩
  · rw [← prod_cn hIv]; exact hmin.1
  · rw [← prod_cn_plus hIv, ← Step3.plusSet_eq]; exact hplus.1

lemma ready_O : Step3.Ready 6 7 Ov := by
  have hOv : 0 < Ov := by unfold Ov; norm_num
  have hG : ∀ x, FS Ov.divisors x = G3 OpT x 1 := by
    intro x
    rw [← OpT_eq, G3_sound Op Op_good, Op_prod]
    simp only [FS, one_mul]
  have hmin := family_cert (D := Ov.divisors) (P := {1, 3, 11, 13, 17}) (c := 6) (C := 7)
    (X := 43) (B := Ov + 1) (M := 16) (L := 69121) (Pc := 36)
    (fun x => G3 OpT x 1)
    (by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      refine Nat.mem_divisors.mpr ⟨?_, hOv.ne'⟩
      unfold Ov
      rcases hd with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (fun d hd => Nat.pos_of_mem_divisors hd)
    (fun d hd => Nat.lt_succ_of_le (Nat.divisor_le hd))
    pracP_Om (by rw [prodP_Om]; norm_num) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    hG _ chain_Om (by decide)
    (by
      intro d hd
      have := Thresh.totient_le_prod Op Op_good d (by rw [Op_prod]; exact hd)
      have e : (Op.map (· - 1)).prod = 69120 := by unfold Op; norm_num
      omega)
  have hplus := family_cert (D := Decomp.plusSet Ov) (P := {2, 6, 22, 26}) (c := 6) (C := 7)
    (X := 26) (B := 2 * Ov + 1) (M := 12) (L := 69121) (Pc := 21)
    (fun x => G3 OpT x 1)
    (by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      refine mem_plus ?_ ?_ hOv <;> unfold Ov <;>
        rcases hd with rfl | rfl | rfl | rfl <;> norm_num)
    (fun d hd => Nat.pos_of_mem_divisors (Finset.mem_sdiff.mp hd).1)
    (fun d hd => Nat.lt_succ_of_le (Nat.divisor_le (Finset.mem_sdiff.mp hd).1))
    pracP_Op (by rw [prodP_Op]; norm_num) (by decide) (by norm_num) (by decide) (by decide) (by decide)
    (by
      intro x
      rw [← hG x, plus_O]
      simp only [FS]
      rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [totient_two_mul (odd_of_dvd Ov_odd (Nat.dvd_of_mem_divisors hd))])
    _ chain_Op (by decide)
    (by
      rw [plus_O]
      intro d hd
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
      rw [totient_two_mul (odd_of_dvd Ov_odd (Nat.dvd_of_mem_divisors he))]
      have := Thresh.totient_le_prod Op Op_good e (by rw [Op_prod]; exact he)
      have e2 : (Op.map (· - 1)).prod = 69120 := by unfold Op; norm_num
      omega)
  refine ⟨?_, ?_, ⟨_, hmin.2⟩, ⟨_, hplus.2⟩⟩
  · rw [← prod_cn hOv]; exact hmin.1
  · rw [← prod_cn_plus hOv, ← Step3.plusSet_eq]; exact hplus.1

theorem solution : type_of% @OMA.S_oeis_a287683.main := Rec67.final ready_I ready_O

end Core5Ready

theorem OMA.solution : type_of% @OMA.S_oeis_a287683.main := Core5Ready.solution
