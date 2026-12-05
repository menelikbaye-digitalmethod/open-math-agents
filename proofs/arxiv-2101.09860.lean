import OMAStatements.S_arxiv_2101_09860
import Mathlib

-- Lemmas 4.2 and 4.3 of arXiv:2101.09860. Lemma 4.2 is a comparison of coefficients. For Lemma 4.3
-- the n-th coefficient equation reads a_n = (q^n + q^(-n)) b_n + (terms in b_1, ..., b_(n-1)), and
-- q^n + q^(-n) is nonzero because q^(4n) is not 1; so b is built and determined recursively.

namespace OMA.Proof_arxiv_2101_09860

open Finset OMA.S_arxiv_2101_09860

variable {F A : Type*} [Field F] [CommRing A] [Algebra F A]

/-- The sum of the statement, for a coefficient sequence. -/
noncomputable def sS (q : F) (b : ℕ → A) (s : Finset ℕ) (n : ℕ) : A :=
  ∑ i ∈ s, b i * b (n - i) * algebraMap F A (q ^ (2 * (i : ℤ) - (n : ℤ)))

theorem lemma42 (q : F) (hq0 : q ≠ 0) (b : PowerSeries A) (n : ℕ) :
    PowerSeries.coeff n (qProd q b) = qSum q b (range (n + 1)) n := by
  unfold qProd qSum
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi2 : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have e : q ^ (2 * (i : ℤ) - (n : ℤ)) = q ^ i * (q⁻¹) ^ (n - i) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi2
    rw [Nat.add_sub_cancel_left, inv_pow, ← zpow_natCast q i, ← zpow_natCast q k, ← zpow_neg,
      ← zpow_add₀ hq0]
    congr 1
    push_cast
    ring
  simp only [PowerSeries.coeff_rescale, e, map_mul, map_pow]
  ring

theorem split (q : F) (b : ℕ → A) (hb : b 0 = 1) (n : ℕ) (hn : 1 ≤ n) :
    sS q b (range (n + 1)) n = (q ^ n + (q ^ n)⁻¹) • b n + sS q b (Ico 1 n) n := by
  unfold sS
  have e1 : q ^ (2 * (n : ℤ) - (n : ℤ)) = q ^ n := by
    rw [show 2 * (n : ℤ) - (n : ℤ) = (n : ℤ) by ring, zpow_natCast]
  have e2 : q ^ (2 * ((0 : ℕ) : ℤ) - (n : ℤ)) = (q ^ n)⁻¹ := by
    rw [show 2 * ((0 : ℕ) : ℤ) - (n : ℤ) = -(n : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  rw [Finset.sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
    e1, e2, hb, Nat.sub_self, hb, Nat.sub_zero, Algebra.smul_def, map_add]
  ring

theorem dne (q : F) (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (n : ℕ) (hn : 1 ≤ n) :
    q ^ n + (q ^ n)⁻¹ ≠ 0 := by
  intro h
  have hx : q ^ n ≠ 0 := pow_ne_zero n hq0
  have h2 : q ^ n * q ^ n = -1 := by
    have h3 : (q ^ n + (q ^ n)⁻¹) * q ^ n = 0 := by rw [h, zero_mul]
    rw [add_mul, inv_mul_cancel₀ hx] at h3
    linear_combination h3
  refine hq (4 * n) (by omega) ?_
  rw [show 4 * n = n + n + n + n by ring, pow_add, pow_add, pow_add]
  linear_combination (q ^ n * q ^ n - 1) * h2

theorem tcongr (q : F) (f g : ℕ → A) (n : ℕ) (h : ∀ i < n, f i = g i) :
    sS q f (Ico 1 n) n = sS q g (Ico 1 n) n := by
  unfold sS
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi2 := Finset.mem_Ico.mp hi
  rw [h i hi2.2, h (n - i) (by omega)]

theorem formula (q : F) (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (a b : ℕ → A)
    (hb : b 0 = 1) (h : ∀ n, a n = sS q b (range (n + 1)) n) (n : ℕ) (hn : 1 ≤ n) :
    b n = (q ^ n + (q ^ n)⁻¹)⁻¹ • (a n - sS q b (Ico 1 n) n) := by
  rw [h n, split q b hb n hn, add_sub_cancel_right, smul_smul,
    inv_mul_cancel₀ (dne q hq0 hq n hn), one_smul]

theorem uniq (q : F) (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (a b c : ℕ → A)
    (hb : b 0 = 1) (hc : c 0 = 1) (h : ∀ n, a n = sS q b (range (n + 1)) n)
    (h2 : ∀ n, a n = sS q c (range (n + 1)) n) (n : ℕ) : b n = c n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hb, hc]
    · rw [formula q hq0 hq a b hb h n hn, formula q hq0 hq a c hc h2 n hn, tcongr q b c n ih]

/-- Stage N of the recursive construction: correct in the entries 0, ..., N. -/
noncomputable def g (q : F) (a : ℕ → A) : ℕ → ℕ → A
  | 0 => fun _ => 1
  | N + 1 => Function.update (g q a N) (N + 1)
      ((q ^ (N + 1) + (q ^ (N + 1))⁻¹)⁻¹ • (a (N + 1) - sS q (g q a N) (Ico 1 (N + 1)) (N + 1)))

theorem g_stable (q : F) (a : ℕ → A) (N n : ℕ) (h : n ≤ N) : g q a N n = g q a n n := by
  induction N with
  | zero => rw [Nat.le_zero.mp h]
  | succ N ih =>
    rcases Nat.lt_or_eq_of_le h with h1 | h1
    · have h2 : g q a (N + 1) n = g q a N n := by
        change Function.update (g q a N) (N + 1) _ n = _
        exact Function.update_of_ne (by omega) _ _
      rw [h2, ih (by omega)]
    · rw [h1]

theorem g_zero (q : F) (a : ℕ → A) : g q a 0 0 = 1 := rfl

theorem g_succ (q : F) (a : ℕ → A) (N : ℕ) : g q a (N + 1) (N + 1) =
    (q ^ (N + 1) + (q ^ (N + 1))⁻¹)⁻¹ •
      (a (N + 1) - sS q (fun i => g q a i i) (Ico 1 (N + 1)) (N + 1)) := by
  rw [← tcongr q (g q a N) (fun i => g q a i i) (N + 1) (fun i hi => g_stable q a N i (by omega))]
  change Function.update (g q a N) (N + 1) _ (N + 1) = _
  exact Function.update_self _ _ _

theorem exist (q : F) (hq0 : q ≠ 0) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (a : ℕ → A)
    (ha : a 0 = 1) (n : ℕ) : a n = sS q (fun i => g q a i i) (range (n + 1)) n := by
  rcases n with _ | N
  · simp [sS, g_zero, ha]
  · rw [split q (fun i => g q a i i) (g_zero q a) (N + 1) (by omega)]
    rw [g_succ, smul_smul, mul_inv_cancel₀ (dne q hq0 hq (N + 1) (by omega)), one_smul]
    ring

end OMA.Proof_arxiv_2101_09860

open Finset OMA.S_arxiv_2101_09860 OMA.Proof_arxiv_2101_09860 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2101_09860.main := by
  intro F A _ _ _ q hq0 hq
  have key : ∀ a b : PowerSeries A,
      a = qProd q b ↔ ∀ n : ℕ, PowerSeries.coeff n a = qSum q b (range (n + 1)) n := by
    intro a b
    constructor
    · rintro rfl n
      exact lemma42 q hq0 b n
    · intro h
      refine PowerSeries.ext fun n => ?_
      rw [h n, lemma42 q hq0 b n]
  refine ⟨key, fun a ha => ?_⟩
  have ha2 : PowerSeries.coeff 0 a = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, ha]
  have hc : ∀ b : PowerSeries A, PowerSeries.constantCoeff b = 1 → PowerSeries.coeff 0 b = 1 :=
    fun b hb => by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hb]
  refine ⟨⟨PowerSeries.mk (fun i => g q (fun n => PowerSeries.coeff n a) i i), ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    exact g_zero q _
  · rw [key]
    intro n
    have e := exist q hq0 hq (fun n => PowerSeries.coeff n a) ha2 n
    simp only [qSum, PowerSeries.coeff_mk]
    exact e
  · rintro b ⟨hb, hab⟩
    refine PowerSeries.ext fun n => ?_
    rw [PowerSeries.coeff_mk]
    exact uniq q hq0 hq (fun n => PowerSeries.coeff n a) (fun n => PowerSeries.coeff n b)
      (fun i => g q (fun n => PowerSeries.coeff n a) i i) (hc b hb) (g_zero q _) ((key a b).mp hab) (exist q hq0 hq _ ha2) n
  · intro b hb hab n hn
    exact formula q hq0 hq (fun n => PowerSeries.coeff n a) (fun n => PowerSeries.coeff n b)
      (hc b hb) ((key a b).mp hab) n hn
