import OMAStatements.S_oeis_a276091
import Mathlib

namespace ZetaAux

open Nat OMA.S_oeis_a276091

def t (n i : ℕ) : ℕ := if n / i ! % (i + 1) = 0 then 0 else (n / i ! % (i + 1) + 1) * (i + 1) !

lemma t_zero_of_lt {n i : ℕ} (h : n < i !) : t n i = 0 := by
  simp [t, Nat.div_eq_of_lt h]

lemma t_at_zero (n : ℕ) : t n 0 = 0 := by simp [t, Nat.mod_one]

lemma F_def (n : ℕ) : A255411 n = ∑ i ∈ Finset.Icc 1 n, t n i := rfl

lemma F_eq_range (n N : ℕ) (hN : n < N !) : A255411 n = ∑ i ∈ Finset.range N, t n i := by
  have h1 : A255411 n = ∑ i ∈ Finset.range (N + n + 1), t n i := by
    rw [F_def]
    apply Finset.sum_subset
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      simp only [Finset.mem_range]
      omega
    · intro i hi hni
      simp only [Finset.mem_Icc, Finset.mem_range, not_and, not_le] at hi hni
      by_cases h0 : i = 0
      · subst h0; exact t_at_zero n
      · apply t_zero_of_lt
        have := Nat.self_le_factorial i
        have := hni (by omega)
        omega
  rw [h1]
  symm
  apply Finset.sum_subset
  · intro i hi
    simp only [Finset.mem_range] at hi ⊢
    omega
  · intro i _ hni
    simp only [Finset.mem_range, not_lt] at hni
    exact t_zero_of_lt (lt_of_lt_of_le hN (Nat.factorial_le hni))

lemma digit_eq (n i : ℕ) : n / i ! % (i + 1) = n % (i + 1) ! / i ! := by
  rw [Nat.factorial_succ, mul_comm (i + 1), Nat.mod_mul_right_div_self]

lemma t_mod (n i K : ℕ) (h : (i + 1) ! ∣ K) : t (n % K) i = t n i := by
  unfold t
  rw [digit_eq (n % K), digit_eq n, Nat.mod_mod_of_dvd _ h]

lemma F_top {n k : ℕ} (hk : 1 ≤ k) (h1 : k ! ≤ n) (h2 : n < (k + 1) !) :
    A255411 n = (n / k ! + 1) * (k + 1) ! + A255411 (n % k !) := by
  rw [F_eq_range n (k + 1) h2, Finset.sum_range_succ,
    F_eq_range (n % k !) k (Nat.mod_lt _ (Nat.factorial_pos k))]
  have hsum : ∑ i ∈ Finset.range k, t n i = ∑ i ∈ Finset.range k, t (n % k !) i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_range] at hi
    rw [t_mod n i (k !) (Nat.factorial_dvd_factorial (by omega))]
  have htk : t n k = (n / k ! + 1) * (k + 1) ! := by
    unfold t
    have hd1 : 1 ≤ n / k ! :=
      (Nat.le_div_iff_mul_le (Nat.factorial_pos k)).mpr (by simpa using h1)
    have hd2 : n / k ! < k + 1 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.factorial_pos k)]
      rw [Nat.factorial_succ] at h2
      linarith
    rw [Nat.mod_eq_of_lt hd2]
    have : n / k ! ≠ 0 := by omega
    simp [this]
  rw [hsum, htk]
  ring

lemma exists_top {n : ℕ} (hn : 0 < n) : ∃ k, 1 ≤ k ∧ k ! ≤ n ∧ n < (k + 1) ! := by
  refine ⟨Nat.findGreatest (fun k => k ! ≤ n) n, ?_, ?_, ?_⟩
  · exact Nat.le_findGreatest hn (by simp; omega)
  · exact Nat.findGreatest_spec (P := fun k => k ! ≤ n) (m := 1) hn (by simp; omega)
  · set k := Nat.findGreatest (fun k => k ! ≤ n) n with hkdef
    by_cases hk : k + 1 ≤ n
    · have := Nat.findGreatest_is_greatest (P := fun k => k ! ≤ n) (Nat.lt_succ_self k) hk
      simpa using this
    · have := Nat.self_le_factorial (k + 1)
      omega

lemma F_ge (n : ℕ) : 2 * n ≤ A255411 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    obtain ⟨k, hk, h1, h2⟩ := exists_top hn
    rw [F_top hk h1 h2]
    have hfpos := Nat.factorial_pos k
    have hlt : n % k ! < n := lt_of_lt_of_le (Nat.mod_lt _ hfpos) h1
    have hr := ih _ hlt
    have hdm := Nat.div_add_mod n (k !)
    have hfs : (k + 1) ! = (k + 1) * k ! := Nat.factorial_succ k
    rw [hfs]
    set q := n / (k !)
    set r := n % (k !)
    set f := (k !)
    nlinarith [Nat.zero_le (q * f), Nat.zero_le (k * f), Nat.zero_le (k * q * f)]

/-! ### The greedy A001563-base side -/

lemma w_mono {a b : ℕ} (h : a ≤ b) : A001563 a ≤ A001563 b :=
  Nat.mul_le_mul h (Nat.factorial_le h)

lemma A276340_zero : A276340 0 = 0 := by
  rw [A276340.eq_def]; simp

lemma A276340_eq {n : ℕ} (h : n ≠ 0) : A276340 n =
    n / A001563 (leadPos n) * A001563 (leadPos n + 1) + A276340 (n % A001563 (leadPos n)) := by
  rw [A276340.eq_def]; simp [h]

lemma leadPos_spec {n : ℕ} (h : n ≠ 0) : 1 ≤ leadPos n ∧ A001563 (leadPos n) ≤ n := by
  refine ⟨Nat.le_findGreatest (Nat.one_le_iff_ne_zero.mpr h) (by simp [A001563]; omega), ?_⟩
  exact Nat.findGreatest_spec (P := fun k => A001563 k ≤ n) (m := 0) (Nat.zero_le _)
    (by simp [A001563])

lemma leadPos_lt {n k : ℕ} (h : n ≠ 0) (hk : n < A001563 k) : leadPos n < k := by
  by_contra hc
  push_neg at hc
  have := w_mono hc
  have := (leadPos_spec h).2
  omega

lemma leadPos_eq {n k : ℕ} (hk : 1 ≤ k) (h1 : A001563 k ≤ n) (h2 : n < A001563 (k + 1)) :
    leadPos n = k := by
  unfold leadPos
  rw [Nat.findGreatest_eq_iff]
  refine ⟨?_, fun _ => h1, ?_⟩
  · have : k ≤ A001563 k := Nat.le_mul_of_pos_right k (Nat.factorial_pos k)
    omega
  · intro j hj _ hP
    have := w_mono (show k + 1 ≤ j by omega)
    omega

lemma G_top {n k : ℕ} (hk : 1 ≤ k) (h1 : A001563 k ≤ n) (h2 : n < (k + 1) !) :
    A276340 n = A001563 (k + 1) + A276340 (n - A001563 k) := by
  have hwpos : 0 < A001563 k := Nat.mul_pos hk (Nat.factorial_pos k)
  have hne : n ≠ 0 := by omega
  have hw1 : (k + 1) ! ≤ A001563 (k + 1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hlp : leadPos n = k := leadPos_eq hk h1 (lt_of_lt_of_le h2 hw1)
  rw [A276340_eq hne, hlp]
  have hfs : (k + 1) ! = (k + 1) * k ! := Nat.factorial_succ k
  have h2w : n < 2 * A001563 k := by
    unfold A001563 at *
    rw [hfs] at h2
    nlinarith [Nat.factorial_pos k]
  have hq : n / A001563 k = 1 := by
    apply Nat.div_eq_of_lt_le <;> omega
  have hr : n % A001563 k = n - A001563 k := by
    rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
  rw [hq, hr, one_mul]

lemma key_ineq {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) :
    (k - 1) * A001563 (j + 1) ≤ k ^ 2 * A001563 j := by
  unfold A001563
  rw [Nat.factorial_succ]
  obtain ⟨d, rfl⟩ : ∃ d, k = j + 1 + d := ⟨k - j - 1, by omega⟩
  have e : j + 1 + d - 1 = j + d := by omega
  rw [e]
  have h1 : 1 ≤ j * j := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have : (j + d) * ((j + 1) * ((j + 1))) ≤ (j + 1 + d) ^ 2 * j := by
    nlinarith [Nat.mul_le_mul_left d h1, Nat.zero_le (d * d * j)]
  have hf := Nat.factorial_pos j
  calc (j + d) * ((j + 1) * ((j + 1) * j !)) = ((j + d) * ((j + 1) * (j + 1))) * j ! := by ring
    _ ≤ ((j + 1 + d) ^ 2 * j) * j ! := Nat.mul_le_mul_right _ this
    _ = (j + 1 + d) ^ 2 * (j * j !) := by ring

lemma G_bound (k : ℕ) (hk : 2 ≤ k) :
    ∀ n, n < A001563 k → (k - 1) * A276340 n ≤ k ^ 2 * n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [A276340_zero]
    have hne : n ≠ 0 := by omega
    rw [A276340_eq hne]
    obtain ⟨hj1, hjn⟩ := leadPos_spec hne
    have hjk : leadPos n < k := leadPos_lt hne hn
    have hwpos : 0 < A001563 (leadPos n) := Nat.mul_pos hj1 (Nat.factorial_pos _)
    have hr : n % A001563 (leadPos n) < n := lt_of_lt_of_le (Nat.mod_lt _ hwpos) hjn
    have ihr := ih _ hr (lt_trans hr hn)
    have key := key_ineq hj1 hjk
    have hdm := Nat.div_add_mod n (A001563 (leadPos n))
    set q := n / A001563 (leadPos n)
    set r := n % A001563 (leadPos n)
    calc (k - 1) * (q * A001563 (leadPos n + 1) + A276340 r)
        = q * ((k - 1) * A001563 (leadPos n + 1)) + (k - 1) * A276340 r := by ring
      _ ≤ q * (k ^ 2 * A001563 (leadPos n)) + k ^ 2 * r :=
          Nat.add_le_add (Nat.mul_le_mul_left _ key) ihr
      _ = k ^ 2 * (A001563 (leadPos n) * q + r) := by ring
      _ = k ^ 2 * n := by rw [hdm]

lemma caseB {n k : ℕ} (hk : 2 ≤ k) (h1 : k ! ≤ n) (h2 : n < A001563 k) :
    A276340 n < A255411 n := by
  have hG := G_bound k hk n h2
  have hfs : (k + 1) ! = (k + 1) * k ! := Nat.factorial_succ k
  have hfpos := Nat.factorial_pos k
  have h2' : n < (k + 1) ! := by
    unfold A001563 at h2; rw [hfs]; nlinarith
  have hF := F_top (by omega) h1 h2'
  have hdm := Nat.div_add_mod n (k !)
  have hr : n % k ! < k ! := Nat.mod_lt _ hfpos
  have hFr := F_ge (n % k !)
  have hqk : n / k ! < k := by
    rw [Nat.div_lt_iff_lt_mul hfpos]; unfold A001563 at h2; linarith
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have e : m + 1 - 1 = m := by omega
  rw [e] at hG
  have hmain : (m + 1) ^ 2 * n < m * A255411 n := by
    rw [hF, hfs]
    set q := n / ((m + 1) !)
    set r := n % ((m + 1) !)
    set f := ((m + 1) !)
    set Fr := A255411 r
    have hq : q ≤ m := by omega
    have hr' : r + 1 ≤ f := hr
    have hm : 1 ≤ m := by omega
    nlinarith [Nat.mul_le_mul_left m hFr, Nat.mul_le_mul_left f hq,
      Nat.mul_le_mul_left (m ^ 2 + 1) hr', Nat.mul_le_mul_left f hm, hdm]
  have : m * A276340 n < m * A255411 n := lt_of_le_of_lt hG hmain
  exact Nat.lt_of_mul_lt_mul_left this

/-! ### The A276091 side -/

def bitTerm (n k : ℕ) : ℕ := if n.testBit k then A001563 (k + 1) else 0

lemma A_def (n : ℕ) : A276091 n = ∑ k ∈ Finset.range n, bitTerm n k := rfl

lemma A_eq_range (n N : ℕ) (hN : n < 2 ^ N) :
    A276091 n = ∑ k ∈ Finset.range N, bitTerm n k := by
  have h1 : A276091 n = ∑ k ∈ Finset.range (max n N), bitTerm n k := by
    rw [A_def]
    apply Finset.sum_subset (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega)
    intro k _ hnk
    simp only [Finset.mem_range, not_lt] at hnk
    have : n < 2 ^ k := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right two_pos hnk)
    simp [bitTerm, Nat.testBit_eq_false_of_lt this]
  rw [h1]
  symm
  apply Finset.sum_subset (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega)
  intro k _ hnk
  simp only [Finset.mem_range, not_lt] at hnk
  have : n < 2 ^ k := lt_of_lt_of_le hN (Nat.pow_le_pow_right two_pos hnk)
  simp [bitTerm, Nat.testBit_eq_false_of_lt this]

lemma sum_w (N : ℕ) : ∑ k ∈ Finset.range N, A001563 (k + 1) + 1 = (N + 1) ! := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, add_right_comm, ih, A001563, Nat.factorial_succ (N + 1)]
    ring

lemma A_lt (n N : ℕ) (hN : n < 2 ^ N) : A276091 n < (N + 1) ! := by
  rw [A_eq_range n N hN, ← sum_w N]
  have : ∑ k ∈ Finset.range N, bitTerm n k ≤ ∑ k ∈ Finset.range N, A001563 (k + 1) := by
    apply Finset.sum_le_sum
    intro k _
    unfold bitTerm
    split_ifs <;> simp
  omega

lemma A_add (n N : ℕ) (hN : n < 2 ^ N) :
    A276091 (2 ^ N + n) = A001563 (N + 1) + A276091 n := by
  have hlt : 2 ^ N + n < 2 ^ (N + 1) := by rw [pow_succ]; omega
  rw [A_eq_range _ (N + 1) hlt, Finset.sum_range_succ, A_eq_range n N hN]
  have hsum : ∑ k ∈ Finset.range N, bitTerm (2 ^ N + n) k = ∑ k ∈ Finset.range N, bitTerm n k := by
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_range] at hk
    simp [bitTerm, Nat.testBit_two_pow_add_gt hk]
  have htop : bitTerm (2 ^ N + n) N = A001563 (N + 1) := by
    simp [bitTerm, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hN]
  rw [hsum, htop, add_comm]

lemma decomp {n : ℕ} (hn : n ≠ 0) : ∃ M n', n = 2 ^ M + n' ∧ n' < 2 ^ M := by
  refine ⟨Nat.log 2 n, n - 2 ^ Nat.log 2 n, ?_, ?_⟩
  · have := Nat.pow_log_le_self 2 hn
    omega
  · have h1 := Nat.pow_log_le_self 2 hn
    have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    rw [pow_succ] at h2
    omega

lemma A_ge {n N : ℕ} (h : 2 ^ N ≤ n) : A001563 (N + 1) ≤ A276091 n := by
  have hn : n ≠ 0 := by have := Nat.one_le_two_pow (n := N); omega
  obtain ⟨M, n', rfl, hn'⟩ := decomp hn
  rw [A_add n' M hn']
  have hNM : N ≤ M := by
    by_contra hc
    push_neg at hc
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show M + 1 ≤ N by omega)
    rw [pow_succ] at this
    omega
  have := w_mono (show N + 1 ≤ M + 1 by omega)
  omega

lemma bracket {n m k : ℕ} (hn : A276091 n = m) (hm : 0 < m) (h1 : k ! ≤ m)
    (h2 : m < (k + 1) !) : A001563 k ≤ m ∧ ∃ n', A276091 n' = m - A001563 k := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp [A276091] at hn
    omega
  obtain ⟨M, n', rfl, hn'⟩ := decomp hn0
  rw [A_add n' M hn'] at hn
  have hlt := A_lt n' M hn'
  have hw1 : (M + 1) ! ≤ A001563 (M + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hfs : (M + 1 + 1) ! = A001563 (M + 1) + (M + 1) ! := by
    rw [Nat.factorial_succ (M + 1), A001563]; ring
  have hkM : k = M + 1 := by
    rcases lt_trichotomy k (M + 1) with hc | hc | hc
    · have := Nat.factorial_le (show k + 1 ≤ M + 1 by omega)
      omega
    · exact hc
    · have := Nat.factorial_le (show M + 1 + 1 ≤ k by omega)
      omega
  subst hkM
  exact ⟨by omega, n', by omega⟩

end ZetaAux

open Nat ZetaAux in
theorem OMA.solution : type_of% @OMA.S_oeis_a276091.main := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨fun _ => ⟨0, by simp [OMA.S_oeis_a276091.A276091]⟩, fun _ => ?_⟩
    simp [OMA.S_oeis_a276091.A255411, A276340_zero]
  obtain ⟨k, hk, h1, h2⟩ := exists_top hm
  by_cases hcase : OMA.S_oeis_a276091.A001563 k ≤ m
  · have hF := F_top hk h1 h2
    have hfs : (k + 1) ! = (k + 1) * k ! := Nat.factorial_succ k
    have hfpos := Nat.factorial_pos k
    have hwdef : OMA.S_oeis_a276091.A001563 k = k * k ! := rfl
    have hq : m / k ! = k := by
      apply Nat.div_eq_of_lt_le
      · rw [← hwdef]; exact hcase
      · rw [← hfs]; exact h2
    have hdm := Nat.div_add_mod m (k !)
    have hr : m % k ! = m - OMA.S_oeis_a276091.A001563 k := by
      rw [hq] at hdm; rw [hwdef]; rw [mul_comm] at hdm; omega
    have hG := G_top hk hcase h2
    have hwpos : 0 < OMA.S_oeis_a276091.A001563 k := Nat.mul_pos hk hfpos
    have hlt : m - OMA.S_oeis_a276091.A001563 k < m := by omega
    rw [hF, hq, hr, hG]
    have hw' : (k + 1) * (k + 1) ! = OMA.S_oeis_a276091.A001563 (k + 1) := rfl
    rw [hw', Nat.add_left_cancel_iff, ih _ hlt]
    constructor
    · rintro ⟨n', hn'⟩
      have hlt' : n' < 2 ^ (k - 1) := by
        by_contra hc
        push_neg at hc
        have := A_ge hc
        rw [show k - 1 + 1 = k by omega] at this
        have : k ! ≤ OMA.S_oeis_a276091.A001563 k := Nat.le_mul_of_pos_left _ hk
        have : m < (k + 1) * k ! := hfs ▸ h2
        rw [hwdef] at *
        nlinarith
      refine ⟨2 ^ (k - 1) + n', ?_⟩
      rw [A_add n' (k - 1) hlt', show k - 1 + 1 = k by omega, hn']
      omega
    · rintro ⟨n, hn⟩
      obtain ⟨_, n', hn'⟩ := bracket hn hm h1 h2
      exact ⟨n', hn'⟩
  · push_neg at hcase
    have hk2 : 2 ≤ k := by
      by_contra hc
      have : k = 1 := by omega
      subst this
      simp [OMA.S_oeis_a276091.A001563] at hcase
      omega
    have hB := caseB hk2 h1 hcase
    constructor
    · intro h; omega
    · rintro ⟨n, hn⟩
      obtain ⟨hw, _⟩ := bracket hn hm h1 h2
      omega
