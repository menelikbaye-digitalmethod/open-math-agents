import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H1_R1
import Mathlib

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R2.H1.R1.H1.R1

Splits step H1 of Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R2.H1.R1 (the r = 65537
branch of the a = 16 mod 32 layer with 65537^2 | n) into three hypotheses:
1. H1: self-contained exponent constraints on the 65537-adic valuation of n, forcing 16 | e(65537),
   e(65537) != 32 mod 64, e(65537) != 64 mod 128, and excluding 3, 13, 29, 53 when e = 16 mod 32.
2. H2: second small repeated prime s in S \ {65537} below 293593 supplied by 2^a + 1 (forcing
   s = 1 mod 32).
3. H3: second small repeated prime s in S \ {65537} below 293593 not dividing 2^a + 1, with
   explicit odd prime-power supplier dichotomy.

Unconditionally proved in main:
- Because 65537 is in S, S.card <= 20, and prod (1 + 5 / z) > 2501 / 2500, there exists a second
  repeated prime s in S \ {65537} with 2626 <= s < 293593.
- If s | 2^a + 1, then 32 | s - 1 via the 2-adic order of 2 modulo s.
- If not s | 2^a + 1, then s^2 | p^e + 1 for some odd prime p != s dividing n, or s divides two
  distinct odd prime-power unitary factors.
- Uniformity over s < 293593 via Finset.sup.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2 (direct_order_dvd odd_square_suppliers)

private theorem product_bounds (s : Finset ℕ) (t : ℕ → ℚ) (ht : ∀ i, 0 ≤ t i) :
    1 + ∑ i ∈ s, t i ≤ ∏ i ∈ s, (1 + t i) ∧
    (∏ i ∈ s, (1 + t i)) - 1 ≤ (∏ i ∈ s, (1 + t i)) * ∑ i ∈ s, t i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hs : 0 ≤ ∑ i ∈ s, t i := Finset.sum_nonneg fun i _ => ht i
    have hp : 1 ≤ ∏ i ∈ s, (1 + t i) := by linarith [ih.1]
    have h1 := mul_nonneg (ht a) (sub_nonneg.mpr hp)
    have h2 := mul_nonneg (mul_nonneg (ht a) (by linarith : 0 ≤ ∏ i ∈ s, (1 + t i)))
      (add_nonneg (ht a) hs)
    constructor <;> nlinarith [ih.1, ih.2]

theorem second_small_kernel_member {S : Finset ℕ} (h65 : 65537 ∈ S) (hc : S.card ≤ 20)
    (hthick : 2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) :
    ∃ s ∈ S, s ≠ 65537 ∧ s < 293593 := by
  let T : Finset ℕ := S.erase 65537
  by_contra! hall
  have hTcard : T.card ≤ 19 := by
    have h1 := Finset.card_erase_of_mem h65
    dsimp [T]
    omega
  have hTcardQ : (T.card : ℚ) ≤ 19 := by exact_mod_cast hTcard
  have hsum : (∑ z ∈ T, (5 / (z : ℚ))) ≤ 95 / 293593 := calc
    ∑ z ∈ T, (5 / (z : ℚ)) ≤ ∑ _z ∈ T, (5 / 293593 : ℚ) := by
      apply Finset.sum_le_sum
      intro z hz
      have hne : z ≠ 65537 := (Finset.mem_erase.mp hz).1
      have hzS : z ∈ S := Finset.mem_of_mem_erase hz
      have hzge : (293593 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hall z hzS hne
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hzge
    _ = (T.card : ℚ) * (5 / 293593) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 95 / 293593 := by linarith
  have hPb := product_bounds T (fun z => 5 / (z : ℚ)) (fun _ => by positivity)
  have hPpos : 0 ≤ ∏ z ∈ T, (1 + 5 / (z : ℚ)) := by
    have hsn : 0 ≤ ∑ z ∈ T, (5 / (z : ℚ)) := Finset.sum_nonneg (fun _ _ => by positivity)
    linarith [hPb.1]
  have hPle : ∏ z ∈ T, (1 + 5 / (z : ℚ)) ≤ 293593 / 293498 := by
    nlinarith [mul_nonneg hPpos (sub_nonneg.mpr hsum), hPb.2]
  have hprod : ∏ z ∈ S, (1 + 5 / (z : ℚ)) =
      (1 + 5 / (65537 : ℚ)) * ∏ z ∈ T, (1 + 5 / (z : ℚ)) := by
    simpa [T] using (Finset.mul_prod_erase S (fun z => 1 + 5 / (z : ℚ)) h65).symm
  rw [hprod] at hthick
  nlinarith

theorem mod_32_of_base2 {s a : ℕ} (hs : s.Prime) (hgt : 2 < s) (h16 : 16 ∣ a)
    (hbase : s ∣ 2 ^ a + 1) : s % 32 = 1 := by
  have hord := direct_order_dvd (k := 4) hs hgt h16 hbase
  norm_num at hord
  omega

private theorem uniform_bound (m : ℕ) (b1 b2 : ℕ → ℕ) :
    ∃ A : ℕ, ∀ s < m, b1 s ≤ A ∧ b2 s ≤ A := by
  refine ⟨(Finset.range m).sup (fun s => max (b1 s) (b2 s)), ?_⟩
  intro s hs
  have h := Finset.le_sup (s := Finset.range m) (f := fun t => max (b1 t) (b2 t))
    (Finset.mem_range.mpr hs)
  exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩

/-- Exponent constraints on the 65537-adic valuation of a unitary perfect number n. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    65537 ^ 2 ∣ n → Even (n.factorization 65537) →
    5 ∣ n → 19 ∣ n → ¬ 5 ^ 2 ∣ n → ¬ 19 ^ 2 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    16 ∣ n.factorization 65537 ∧
    n.factorization 65537 % 64 ≠ 32 ∧
    n.factorization 65537 % 128 ≠ 64 ∧
    (n.factorization 65537 % 32 = 16 →
      ¬ 3 ∣ n.factorization 65537 ∧ ¬ 13 ∣ n.factorization 65537 ∧
      ¬ 29 ∣ n.factorization 65537 ∧ ¬ 53 ∣ n.factorization 65537)

/-- Base-2 supplier branch for the second small repeated prime s in S \ {65537} below 293593. -/
def H2 : Prop :=
  ∀ s : ℕ, s < 293593 → s ≠ 65537 → 2626 ≤ s → s % 32 = 1 →
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
      3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 991 ∣ n → 1783 ∣ n →
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
        ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
        (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
        ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
      (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
      2 ≤ S.card → S.card ≤ 20 →
      (∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z) →
      padicValNat 2 n % 32 = 16 → ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
      80 ≤ padicValNat 2 n → 65537 ^ 2 ∣ n →
      16 ∣ n.factorization 65537 → n.factorization 65537 % 64 ≠ 32 →
      n.factorization 65537 % 128 ≠ 64 →
      (n.factorization 65537 % 32 = 16 →
        ¬ 3 ∣ n.factorization 65537 ∧ ¬ 13 ∣ n.factorization 65537 ∧
        ¬ 29 ∣ n.factorization 65537 ∧ ¬ 53 ∣ n.factorization 65537) →
      s ∈ S → s ∣ 2 ^ padicValNat 2 n + 1 →
      padicValNat 2 n ≤ A

/-- Non-base-2 supplier branch for the second small repeated prime s in S \ {65537} below 293593. -/
def H3 : Prop :=
  ∀ s : ℕ, s < 293593 → s ≠ 65537 → 2626 ≤ s →
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
      3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 991 ∣ n → 1783 ∣ n →
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
        ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
        (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
        ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
      (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
      2 ≤ S.card → S.card ≤ 20 →
      (∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z) →
      padicValNat 2 n % 32 = 16 → ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
      80 ≤ padicValNat 2 n → 65537 ^ 2 ∣ n →
      16 ∣ n.factorization 65537 → n.factorization 65537 % 64 ≠ 32 →
      n.factorization 65537 % 128 ≠ 64 →
      (n.factorization 65537 % 32 = 16 →
        ¬ 3 ∣ n.factorization 65537 ∧ ¬ 13 ∣ n.factorization 65537 ∧
        ¬ 29 ∣ n.factorization 65537 ∧ ¬ 53 ∣ n.factorization 65537) →
      s ∈ S → ¬ s ∣ 2 ^ padicValNat 2 n + 1 →
      ((∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ s ∧ s ^ 2 ∣ p ^ n.factorization p + 1) ∨
        (∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, p ≠ q ∧ p ≠ 2 ∧ p ≠ s ∧ q ≠ 2 ∧ q ≠ s ∧
          s ∣ p ^ n.factorization p + 1 ∧ s ∣ q ^ n.factorization q + 1)) →
      padicValNat 2 n ≤ A

/-- Combines the 65537 exponent constraints and the second small kernel prime split into parent H1. -/
theorem main :
    H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H1_R1.H1 := by
  classical
  intro h1 h2 h3 r _hrlt
  let b2 (s : ℕ) :=
    if h : s < 293593 ∧ s ≠ 65537 ∧ 2626 ≤ s ∧ s % 32 = 1 then
      (h2 s h.1 h.2.1 h.2.2.1 h.2.2.2).choose
    else 0
  let b3 (s : ℕ) :=
    if h : s < 293593 ∧ s ≠ 65537 ∧ 2626 ≤ s then
      (h3 s h.1 h.2.1 h.2.2).choose
    else 0
  obtain ⟨A, hA⟩ := uniform_bound 293593 b2 b3
  refine ⟨A, ?_⟩
  intro n hn hsq S hS hadm1 hadm2 _h4 h3p h5 h7 h19 hres h16 _h64 h31 hl h223 h991 h1783
    _h48 hthick hc hr _hbase _hr32 _h16384 hlb hm32 h65 hnot3 hnot7 ha80 hcard2 hz2626 hr65
  have h65S : 65537 ∈ S := hr65 ▸ hr
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have heven65 : Even (n.factorization 65537) :=
    (hres S (Finset.Subset.refl S) hNS hadm2).2 65537 h65S (by decide)
  have hnot5sq : ¬ 5 ^ 2 ∣ n := fun h52 =>
    (by decide : ¬ 128 ≤ 5) (hadm1 5 ((hS 5).mpr ⟨by decide, by decide, h52⟩)).1
  have hnot19sq : ¬ 19 ^ 2 ∣ n := fun h192 =>
    (by decide : ¬ 128 ≤ 19) (hadm1 19 ((hS 19).mpr ⟨by decide, by decide, h192⟩)).1
  obtain ⟨he16, he64, he128, heodd⟩ := h1 n hn h65 heven65 h5 h19 hnot5sq hnot19sq hl
  obtain ⟨s, hsS, hsne, hslt⟩ := second_small_kernel_member h65S hc hthick
  have hsge : 2626 ≤ s := hz2626 s hsS
  obtain ⟨hsp, _hs2, hssq⟩ := (hS s).mp hsS
  by_cases hsb : s ∣ 2 ^ padicValNat 2 n + 1
  · have hs32 : s % 32 = 1 := mod_32_of_base2 hsp (lt_of_lt_of_le (by decide : 2 < 2626) hsge) h16 hsb
    have hc2 : s < 293593 ∧ s ≠ 65537 ∧ 2626 ≤ s ∧ s % 32 = 1 := ⟨hslt, hsne, hsge, hs32⟩
    have hle : padicValNat 2 n ≤ b2 s := by
      dsimp only [b2]
      rw [dif_pos hc2]
      exact (h2 s hslt hsne hsge hs32).choose_spec n hn hsq S hS hadm1 hadm2 h3p h5 h7 h19 h31
        h223 h991 h1783 hres hl hthick hcard2 hc hlb hm32 hnot3 hnot7 ha80 h65 he16 he64 he128
        heodd hsS hsb
    exact hle.trans (hA s hslt).1
  · have hsuppl := odd_square_suppliers hsp hssq (prod_eq_two_mul hn) hsb
    have hc3 : s < 293593 ∧ s ≠ 65537 ∧ 2626 ≤ s := ⟨hslt, hsne, hsge⟩
    have hle : padicValNat 2 n ≤ b3 s := by
      dsimp only [b3]
      rw [dif_pos hc3]
      exact (h3 s hslt hsne hsge).choose_spec n hn hsq S hS hadm1 hadm2 h3p h5 h7 h19 h31
        h223 h991 h1783 hres hl hthick hcard2 hc hlb hm32 hnot3 hnot7 ha80 h65 he16 he64 he128
        heodd hsS hsb hsuppl
    exact hle.trans (hA s hslt).2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H1_R1_H1_R1
