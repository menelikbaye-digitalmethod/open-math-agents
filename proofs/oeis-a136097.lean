import OMAStatements.S_oeis_a136097
import Mathlib

/-!
# A136097: the central terms of the inverse Gaussian-binomial matrix are divisible by
# `[n+1]_q q^(n(n-1)/2)`

Write `[n] = 1 + q + ⋯ + q^(n-1)` and `[n]! = [1] [2] ⋯ [n]`, and let `G = (gauss q i j)`.
1. `gauss q n k · [k]! · [n-k]! = [n]!` (`gauss_mul_fac`). Hence the product rule
   `[i,k] [k,j] = [i,j] [i-j, k-j]`, after cancelling factorials, which are nonzero for `q > 1`.
2. Gauss's identity `∑_l (-1)^l q^C(l,2) [m+1, l] = 0`. It telescopes from the q-Pascal rule.
3. So `G⁻¹ = ((-1)^(i-j) q^C(i-j,2) [i,j])`, and the central term is `(-1)^n q^C(n,2) [2n, n]`.
4. `[n] [2n, n] = [n+1] [2n, n+1]` (from 1). Hence `[2n, n] = [n+1] ([2n, n] - q [2n, n+1])`,
   the integrality of the q-Catalan numbers. Finally `(q^(n+1) - 1)/(q - 1) = [n+1]`.
-/

namespace OMA.P136097

open OMA.S_oeis_a136097 Finset

section
variable (q : ℤ)

/-- The q-integer `[n] = ∑_{i<n} q^i`. -/
def qint (n : ℕ) : ℤ := ∑ i ∈ range n, q ^ i

/-- The q-factorial. -/
def qfac : ℕ → ℤ
  | 0 => 1
  | n + 1 => qint q (n + 1) * qfac n

lemma qint_add (a b : ℕ) : qint q a + q ^ a * qint q b = qint q (a + b) := by
  unfold qint
  rw [Finset.sum_range_add, Finset.mul_sum]
  simp [pow_add]

lemma qint_succ' (n : ℕ) : qint q (n + 1) = 1 + q * qint q n := by
  have := qint_add q 1 n
  rw [add_comm 1 n] at this
  rw [← this]
  simp [qint]

lemma gauss_zero_right (n : ℕ) : gauss q n 0 = 1 := by
  cases n <;> rfl

lemma gauss_succ_succ (i j : ℕ) :
    gauss q (i + 1) (j + 1) = gauss q i j + q ^ (j + 1) * gauss q i (j + 1) := rfl

lemma gauss_eq_zero_of_lt : ∀ n k : ℕ, n < k → gauss q n k = 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rfl
  | succ n ih =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [gauss_succ_succ, ih k (by omega), ih (k + 1) (by omega)]
    ring

lemma gauss_self (n : ℕ) : gauss q n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [gauss_succ_succ, ih, gauss_eq_zero_of_lt q n (n + 1) (by omega)]; ring

lemma gauss_mul_fac : ∀ n k : ℕ, k ≤ n → gauss q n k * qfac q k * qfac q (n - k) = qfac q n := by
  intro n
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    simp [gauss_zero_right, qfac]
  | succ n ih =>
    intro k hk
    rcases k with _ | k
    · simp [gauss_zero_right, qfac]
    · rw [gauss_succ_succ, Nat.succ_sub_succ]
      have h1 := ih k (by omega)
      rcases Nat.eq_or_lt_of_le (show k ≤ n by omega) with hkn | hlt
      · subst hkn
        rw [gauss_eq_zero_of_lt q k (k + 1) (by omega), Nat.sub_self]
        rw [Nat.sub_self] at h1
        have f1 : qfac q (k + 1) = qint q (k + 1) * qfac q k := rfl
        rw [f1]
        linear_combination qint q (k + 1) * h1
      · have h2 := ih (k + 1) (by omega)
        set d := n - (k + 1) with hd
        have hs : n - k = d + 1 := by omega
        have hq : qint q (k + 1) + q ^ (k + 1) * qint q (d + 1) = qint q (n + 1) := by
          rw [qint_add]; congr 1; omega
        rw [hs] at h1 ⊢
        have f1 : qfac q (k + 1) = qint q (k + 1) * qfac q k := rfl
        have f2 : qfac q (d + 1) = qint q (d + 1) * qfac q d := rfl
        have f3 : qfac q (n + 1) = qint q (n + 1) * qfac q n := rfl
        rw [f1, f2, f3]
        rw [f2] at h1
        rw [f1] at h2
        linear_combination qint q (k + 1) * h1 + q ^ (k + 1) * qint q (d + 1) * h2 +
          qfac q n * hq

lemma qint_pos (hq : 1 < q) (n : ℕ) (hn : 1 ≤ n) : 0 < qint q n := by
  unfold qint
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ']
  have : 0 ≤ ∑ i ∈ range m, q ^ (i + 1) := Finset.sum_nonneg fun i _ => by positivity
  simp only [pow_zero]
  linarith

lemma qfac_pos (hq : 1 < q) : ∀ n, 0 < qfac q n := by
  intro n
  induction n with
  | zero => simp [qfac]
  | succ n ih => exact mul_pos (qint_pos q hq _ (by omega)) ih

lemma gauss_prod (hq : 1 < q) {i j k : ℕ} (hjk : j ≤ k) (hki : k ≤ i) :
    gauss q i k * gauss q k j = gauss q i j * gauss q (i - j) (k - j) := by
  have hne : qfac q j * qfac q (k - j) * qfac q (i - k) ≠ 0 :=
    (mul_pos (mul_pos (qfac_pos q hq j) (qfac_pos q hq _)) (qfac_pos q hq _)).ne'
  apply mul_right_cancel₀ hne
  have e1 := gauss_mul_fac q k j hjk
  have e2 := gauss_mul_fac q i k hki
  have e3 := gauss_mul_fac q i j (by omega)
  have e4 := gauss_mul_fac q (i - j) (k - j) (by omega)
  rw [show i - j - (k - j) = i - k by omega] at e4
  calc gauss q i k * gauss q k j * (qfac q j * qfac q (k - j) * qfac q (i - k))
      = gauss q i k * (gauss q k j * qfac q j * qfac q (k - j)) * qfac q (i - k) := by ring
    _ = qfac q i := by rw [e1, ← e2]
    _ = gauss q i j * qfac q j * (gauss q (i - j) (k - j) * qfac q (k - j) * qfac q (i - k)) := by
        rw [e4, e3]
    _ = gauss q i j * gauss q (i - j) (k - j) * (qfac q j * qfac q (k - j) * qfac q (i - k)) := by
        ring

/-- Gauss's identity: the alternating sum `∑_l (-1)^l q^C(l,2) [m+1, l]` vanishes. -/
lemma gauss_alt (m : ℕ) :
    ∑ l ∈ range (m + 2), (-1 : ℤ) ^ l * q ^ (l.choose 2) * gauss q (m + 1) l = 0 := by
  set h : ℕ → ℤ := fun l => (-1 : ℤ) ^ l * q ^ ((l + 1).choose 2) * gauss q m l with hh
  have key : ∀ l, (-1 : ℤ) ^ (l + 1) * q ^ ((l + 1).choose 2) * gauss q (m + 1) (l + 1) =
      h (l + 1) - h l := by
    intro l
    rw [gauss_succ_succ]
    simp only [hh]
    rw [show (l + 1 + 1).choose 2 = (l + 1).choose 2 + (l + 1) by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring]
    rw [pow_add, pow_succ]
    ring
  rw [Finset.sum_range_succ', Finset.sum_congr rfl fun l _ => key l, Finset.sum_range_sub]
  simp only [hh, gauss_eq_zero_of_lt q m (m + 1) (by omega), gauss_zero_right]
  simp

end

/-- The inverse of the Gaussian-binomial matrix. -/
def Hinv (q : ℤ) (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  fun i j => (-1 : ℤ) ^ (i.val - j.val) * q ^ ((i.val - j.val).choose 2) * gauss q i j

lemma row_sum (q : ℤ) (hq : 1 < q) (i j : ℕ) :
    ∑ k ∈ range (i + 1), gauss q i k * ((-1 : ℤ) ^ (k - j) * q ^ ((k - j).choose 2) * gauss q k j) =
      if i = j then 1 else 0 := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [if_neg hij.ne]
    refine Finset.sum_eq_zero fun k hk => ?_
    have : k < j := by simp at hk; omega
    rw [gauss_eq_zero_of_lt q k j this]; ring
  · rw [if_pos rfl]
    rw [Finset.sum_eq_single i]
    · simp [gauss_self]
    · intro k hk hki
      have : k < i := by simp at hk; omega
      rw [gauss_eq_zero_of_lt q k i this]; ring
    · intro h; simp at h
  · rw [if_neg hij.ne']
    -- only `j ≤ k ≤ i` contributes; reindex `k = j + l`
    have hsplit : ∑ k ∈ range (i + 1), gauss q i k *
        ((-1 : ℤ) ^ (k - j) * q ^ ((k - j).choose 2) * gauss q k j) =
        ∑ k ∈ Finset.Ico j (i + 1), gauss q i k *
        ((-1 : ℤ) ^ (k - j) * q ^ ((k - j).choose 2) * gauss q k j) := by
      symm
      apply Finset.sum_subset
      · intro k hk; simp at hk ⊢; omega
      · intro k hk hk'
        have : k < j := by simp at hk hk'; omega
        rw [gauss_eq_zero_of_lt q k j this]; ring
    rw [hsplit, Finset.sum_Ico_eq_sum_range]
    have hterm : ∀ l ∈ range (i + 1 - j), gauss q i (j + l) *
        ((-1 : ℤ) ^ (j + l - j) * q ^ ((j + l - j).choose 2) * gauss q (j + l) j) =
        gauss q i j * ((-1 : ℤ) ^ l * q ^ (l.choose 2) * gauss q (i - j) l) := by
      intro l hl
      have hl' : l < i + 1 - j := List.mem_range.1 (by simpa using hl)
      rw [show j + l - j = l by omega]
      have := gauss_prod q hq (i := i) (j := j) (k := j + l) (by omega) (by omega)
      rw [show j + l - j = l by omega] at this
      calc gauss q i (j + l) * ((-1 : ℤ) ^ l * q ^ (l.choose 2) * gauss q (j + l) j)
          = (gauss q i (j + l) * gauss q (j + l) j) * ((-1 : ℤ) ^ l * q ^ (l.choose 2)) := by ring
        _ = gauss q i j * gauss q (i - j) l * ((-1 : ℤ) ^ l * q ^ (l.choose 2)) := by rw [this]
        _ = _ := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    obtain ⟨m, hm⟩ : ∃ m, i - j = m + 1 := ⟨i - j - 1, by omega⟩
    rw [show i + 1 - j = m + 2 by omega, hm, gauss_alt q m, mul_zero]

lemma mul_Hinv (q : ℤ) (hq : 1 < q) (m : ℕ) : gaussMatrix q m * Hinv q m = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [gaussMatrix, Hinv]
  rw [Fin.sum_univ_eq_sum_range (fun k => gauss q i k *
    ((-1 : ℤ) ^ (k - j.val) * q ^ ((k - j.val).choose 2) * gauss q k j))]
  have hsub : ∑ k ∈ range m, gauss q i k *
      ((-1 : ℤ) ^ (k - j.val) * q ^ ((k - j.val).choose 2) * gauss q k j) =
      ∑ k ∈ range (i.val + 1), gauss q i k *
      ((-1 : ℤ) ^ (k - j.val) * q ^ ((k - j.val).choose 2) * gauss q k j) := by
    symm
    apply Finset.sum_subset
    · intro k hk; simp at hk ⊢; omega
    · intro k _ hk
      have : i.val < k := by simp at hk; omega
      rw [gauss_eq_zero_of_lt q i k this]; ring
  rw [hsub, row_sum q hq]
  simp [Fin.ext_iff]

lemma central (q : ℤ) (hq : 1 < q) (n : ℕ) :
    qint q n * gauss q (2 * n) n = qint q (n + 1) * gauss q (2 * n) (n + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [qint, gauss_eq_zero_of_lt q 0 1 (by omega)]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hne : qfac q k * qfac q (k + 1) ≠ 0 :=
    (mul_pos (qfac_pos q hq k) (qfac_pos q hq _)).ne'
  apply mul_right_cancel₀ hne
  have e1 := gauss_mul_fac q (2 * (k + 1)) (k + 1) (by omega)
  have e2 := gauss_mul_fac q (2 * (k + 1)) (k + 1 + 1) (by omega)
  rw [show 2 * (k + 1) - (k + 1) = k + 1 by omega] at e1
  rw [show 2 * (k + 1) - (k + 1 + 1) = k by omega] at e2
  have f1 : qfac q (k + 1) = qint q (k + 1) * qfac q k := rfl
  have f2 : qfac q (k + 1 + 1) = qint q (k + 1 + 1) * qfac q (k + 1) := rfl
  calc qint q (k + 1) * gauss q (2 * (k + 1)) (k + 1) * (qfac q k * qfac q (k + 1))
      = gauss q (2 * (k + 1)) (k + 1) * qfac q (k + 1) * qfac q (k + 1) := by rw [f1]; ring
    _ = qfac q (2 * (k + 1)) := e1
    _ = gauss q (2 * (k + 1)) (k + 1 + 1) * qfac q (k + 1 + 1) * qfac q k := e2.symm
    _ = _ := by rw [f2]; ring

theorem main' :
    ∀ q : ℤ, 1 < q → ∀ n : ℕ,
      (q ^ (n + 1) - 1) / (q - 1) * q ^ (n * (n - 1) / 2) ∣
        (gaussMatrix q (2 * n + 1))⁻¹ ⟨2 * n, by omega⟩ ⟨n, by omega⟩ := by
  intro q hq n
  rw [Matrix.inv_eq_right_inv (mul_Hinv q hq _)]
  simp only [Hinv]
  rw [show 2 * n - n = n by omega, Nat.choose_two_right]
  have hdiv : (q ^ (n + 1) - 1) / (q - 1) = qint q (n + 1) := by
    have : qint q (n + 1) * (q - 1) = q ^ (n + 1) - 1 := by
      unfold qint; exact geom_sum_mul q (n + 1)
    rw [← this, Int.mul_ediv_cancel _ (by omega)]
  rw [hdiv]
  have hcat : gauss q (2 * n) n =
      qint q (n + 1) * (gauss q (2 * n) n - q * gauss q (2 * n) (n + 1)) := by
    have hc := central q hq n
    have hs := qint_succ' q n
    linear_combination (-q) * hc - gauss q (2 * n) n * hs
  rw [hcat]
  exact ⟨(-1 : ℤ) ^ n * (gauss q (2 * n) n - q * gauss q (2 * n) (n + 1)), by ring⟩

end OMA.P136097

theorem OMA.solution : type_of% @OMA.S_oeis_a136097.main := OMA.P136097.main'
