import OMAReductions.R_oeis_a137051_R1_H3_R1

-- Step oeis-a137051.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a137051.R1.H3.R1
-- Credit: @leandromusser

namespace OMA.P_oeis_a137051_R1_H3_R1_H1

open OMA.S_oeis_a137051 Finset

/-! ### Part 1: Basic decimal digit membership lemmas -/

private lemma digit_mem_of_pow_le {n i : ℕ} (h : 10 ^ i ≤ n) :
    (n / 10 ^ i) % 10 ∈ Nat.digits 10 n := by
  induction i generalizing n with
  | zero =>
    have hn : n ≠ 0 := by omega
    rw [pow_zero, Nat.div_one, Nat.digits_def' (by omega) (Nat.pos_of_ne_zero hn)]
    exact List.mem_cons_self
  | succ i ih =>
    have hn : 0 < n := lt_of_lt_of_le (by positivity) h
    have hdiv : 10 ^ i ≤ n / 10 := by
      rw [Nat.le_div_iff_mul_le (by decide)]
      simpa [pow_succ] using h
    rw [Nat.digits_def' (by omega) hn]
    apply List.mem_cons_of_mem
    have hpow : n / 10 ^ (i + 1) = (n / 10) / 10 ^ i := by
      rw [Nat.div_div_eq_div_mul, mul_comm, pow_succ]
    rw [hpow]
    exact ih hdiv

private lemma pow_mod_digit_eq {n k i : ℕ} (hi : i < k) :
    ((n % 10 ^ k) / 10 ^ i) % 10 = (n / 10 ^ i) % 10 := by
  have h10k : 10 ^ k = 10 ^ i * (10 * 10 ^ (k - i - 1)) := by
    have hk : k = i + 1 + (k - i - 1) := by omega
    conv_lhs => rw [hk]
    rw [pow_add, pow_add, pow_one, mul_assoc]
  have hdiv := Nat.div_add_mod n (10 ^ k)
  have hsplit : n / 10 ^ i = 10 * (10 ^ (k - i - 1) * (n / 10 ^ k)) + (n % 10 ^ k) / 10 ^ i := by
    have hpos : 0 < 10 ^ i := by positivity
    have heq : n = 10 ^ i * (10 * (10 ^ (k - i - 1) * (n / 10 ^ k))) + n % 10 ^ k := by
      calc n = 10 ^ k * (n / 10 ^ k) + n % 10 ^ k := hdiv.symm
        _ = (10 ^ i * (10 * 10 ^ (k - i - 1))) * (n / 10 ^ k) + n % 10 ^ k := by rw [h10k]
        _ = 10 ^ i * (10 * (10 ^ (k - i - 1) * (n / 10 ^ k))) + n % 10 ^ k := by ring
    conv_lhs => rw [heq]
    rw [Nat.mul_add_div hpos]
  rw [hsplit, Nat.mul_add_mod]

private lemma digit_mem_of_mod_pow {n k i : ℕ} (h : 10 ^ k ≤ n) (hi : i < k) :
    ((n % 10 ^ k) / 10 ^ i) % 10 ∈ Nat.digits 10 n := by
  rw [pow_mod_digit_eq hi]
  exact digit_mem_of_pow_le (le_trans (Nat.pow_le_pow_right (by decide) hi.le) h)

private lemma usesDigits_mod_pow {n k i : ℕ} (hu : UsesDigits n) (h : 10 ^ k ≤ n) (hi : i < k) :
    ((n % 10 ^ k) / 10 ^ i) % 10 ∈ ({1, 4, 5, 8, 9} : Finset ℕ) :=
  hu _ (digit_mem_of_mod_pow h hi)

/-! ### Part 2: Fast decidable residue predicate and iterative lifting to 10^7 -/

private def okDig (d : ℕ) : Bool :=
  d == 1 || d == 4 || d == 5 || d == 8 || d == 9

private lemma okDig_iff (d : ℕ) : okDig d = true ↔ d ∈ ({1, 4, 5, 8, 9} : Finset ℕ) := by
  simp [okDig]; tauto

private def lastKOk (x : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => okDig (x % 10) && lastKOk (x / 10) k

private lemma lastKOk_of_usesDigits {n k : ℕ} (hu : UsesDigits n) (h : 10 ^ k ≤ n) :
    lastKOk (n % 10 ^ k) k = true := by
  have aux : ∀ m x : ℕ, (∀ i < m, ((x / 10 ^ i) % 10) ∈ ({1, 4, 5, 8, 9} : Finset ℕ)) →
      lastKOk x m = true := by
    intro m
    induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro x hx
      simp only [lastKOk, Bool.and_eq_true]
      refine ⟨(okDig_iff _).mpr ?_, ih (x / 10) ?_⟩
      · simpa using hx 0 (Nat.zero_lt_succ m)
      · intro i hi
        have h1 := hx (i + 1) (Nat.succ_lt_succ hi)
        rwa [show x / 10 ^ (i + 1) = (x / 10) / 10 ^ i by
          rw [Nat.div_div_eq_div_mul, mul_comm, pow_succ]] at h1
  exact aux k (n % 10 ^ k) (fun i hi => usesDigits_mod_pow hu h hi)

private def lastKDigs (x : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => (x % 10) :: lastKDigs (x / 10) k

private lemma mem_lastKDigs_iff {x k d : ℕ} :
    d ∈ lastKDigs x k ↔ ∃ i < k, (x / 10 ^ i) % 10 = d := by
  induction k generalizing x with
  | zero => simp [lastKDigs]
  | succ k ih =>
    simp only [lastKDigs, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, h⟩)
      · exact ⟨0, Nat.zero_lt_succ k, by simp⟩
      · refine ⟨i + 1, Nat.succ_lt_succ hi, ?_⟩
        rwa [show x / 10 ^ (i + 1) = (x / 10) / 10 ^ i by
          rw [Nat.div_div_eq_div_mul, mul_comm, pow_succ]]
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => left; simp
      | succ i =>
        right
        refine ⟨i, Nat.lt_of_succ_lt_succ hi, ?_⟩
        rw [Nat.div_div_eq_div_mul, mul_comm, pow_succ]

private lemma lastKDigs_subset_digits {n k : ℕ} (h : 10 ^ k ≤ n) :
    (lastKDigs (n % 10 ^ k) k).toFinset ⊆ (Nat.digits 10 n).toFinset := by
  intro d hd
  rw [List.mem_toFinset] at hd ⊢
  rcases mem_lastKDigs_iff.mp hd with ⟨i, hi, rfl⟩
  exact digit_mem_of_mod_pow h hi

private def validRes (k r : ℕ) : Bool :=
  let m := 10 ^ k
  let s2 := (r * r) % m
  let s4 := (s2 * s2) % m
  lastKOk s2 k && lastKOk s4 k && ((lastKDigs s2 k).dedup.length ≤ 3)

private lemma validRes_of_hyp {r k : ℕ} (hu2 : UsesDigits (r ^ 2)) (hu4 : UsesDigits (r ^ 4))
    (hc2 : (Nat.digits 10 (r ^ 2)).toFinset.card ≤ 3)
    (h2 : 10 ^ k ≤ r ^ 2) (h4 : 10 ^ k ≤ r ^ 4) :
    validRes k (r % 10 ^ k) = true := by
  unfold validRes
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have hs2 : ((r % 10 ^ k) * (r % 10 ^ k)) % 10 ^ k = r ^ 2 % 10 ^ k := by
    rw [sq, ← Nat.mul_mod]
  have hs4 : (((r % 10 ^ k) * (r % 10 ^ k)) % 10 ^ k * (((r % 10 ^ k) * (r % 10 ^ k)) % 10 ^ k)) % 10 ^ k =
      r ^ 4 % 10 ^ k := by
    rw [hs2, ← Nat.mul_mod, show r ^ 2 * r ^ 2 = r ^ 4 by ring]
  rw [hs4, hs2]
  refine ⟨⟨lastKOk_of_usesDigits hu2 h2, lastKOk_of_usesDigits hu4 h4⟩, ?_⟩
  have hcard : (lastKDigs (r ^ 2 % 10 ^ k) k).dedup.length = (lastKDigs (r ^ 2 % 10 ^ k) k).toFinset.card := by
    have htf : (lastKDigs (r ^ 2 % 10 ^ k) k).dedup.toFinset = (lastKDigs (r ^ 2 % 10 ^ k) k).toFinset := by
      ext x; simp
    rw [← htf, List.toFinset_card_of_nodup (List.nodup_dedup _)]
  rw [hcard]
  exact (Finset.card_le_card (lastKDigs_subset_digits h2)).trans hc2

private lemma mod_lift_eq {r k : ℕ} :
    r % 10 ^ (k + 1) = r % 10 ^ k + ((r / 10 ^ k) % 10) * 10 ^ k := by
  have h1 := Nat.div_add_mod r (10 ^ k)
  have h2 := Nat.div_add_mod (r / 10 ^ k) 10
  have hdiv : r = 10 ^ (k + 1) * ((r / 10 ^ k) / 10) + (r % 10 ^ k + ((r / 10 ^ k) % 10) * 10 ^ k) := by
    calc r = 10 ^ k * (r / 10 ^ k) + r % 10 ^ k := h1.symm
      _ = 10 ^ k * (10 * ((r / 10 ^ k) / 10) + (r / 10 ^ k) % 10) + r % 10 ^ k := by rw [h2]
      _ = (10 ^ k * 10) * ((r / 10 ^ k) / 10) + (r % 10 ^ k + ((r / 10 ^ k) % 10) * 10 ^ k) := by ring
      _ = 10 ^ (k + 1) * ((r / 10 ^ k) / 10) + (r % 10 ^ k + ((r / 10 ^ k) % 10) * 10 ^ k) := by rw [pow_succ]
  have hlt : r % 10 ^ k + ((r / 10 ^ k) % 10) * 10 ^ k < 10 ^ (k + 1) := by
    have hpos : 0 < 10 ^ k := by positivity
    have hlt1 : r % 10 ^ k < 10 ^ k := Nat.mod_lt r hpos
    have hlt2 : (r / 10 ^ k) % 10 ≤ 9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    rw [pow_succ]
    nlinarith
  conv_lhs => rw [hdiv]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private def L1 : List ℕ := [1, 3, 5, 7, 9]
private def L2 : List ℕ := [21, 71, 29, 79]
private def L3 : List ℕ := [21, 521, 271, 771, 229, 729, 479, 979]
private def L4 : List ℕ := [2521, 7521, 1271, 6271, 3729, 8729, 2479, 7479]
private def L5 : List ℕ := [47521, 97521, 16271, 66271, 33729, 83729, 2479, 52479]
private def L6 : List ℕ := [197521, 697521, 416271, 916271, 83729, 583729, 302479, 802479]
private def L7 : List ℕ := [697521, 5697521, 2416271, 7416271, 2583729, 7583729, 4302479, 9302479]

private def liftCheck (k : ℕ) (prev next : List ℕ) : Bool :=
  prev.all fun a => (List.range 10).all fun d =>
    !(validRes (k + 1) (a + d * 10 ^ k)) || (a + d * 10 ^ k) ∈ next

private lemma liftCheck_sound {k : ℕ} {prev next : List ℕ}
    (hchk : liftCheck k prev next = true)
    {r : ℕ} (hprev : r % 10 ^ k ∈ prev) (hv : validRes (k + 1) (r % 10 ^ (k + 1)) = true) :
    r % 10 ^ (k + 1) ∈ next := by
  have hall1 := List.all_eq_true.mp hchk (r % 10 ^ k) hprev
  have hd_mem : (r / 10 ^ k) % 10 ∈ List.range 10 :=
    List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hall2 := List.all_eq_true.mp hall1 _ hd_mem
  rw [← mod_lift_eq] at hall2
  simp only [hv, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hall2
  exact hall2

private lemma hL1_check : (List.range 10).all (fun a => !(validRes 1 a) || a ∈ L1) = true := by decide
private lemma hL2_check : liftCheck 1 L1 L2 = true := by decide
private lemma hL3_check : liftCheck 2 L2 L3 = true := by decide
private lemma hL4_check : liftCheck 3 L3 L4 = true := by decide
private lemma hL5_check : liftCheck 4 L4 L5 = true := by decide
private lemma hL6_check : liftCheck 5 L5 L6 = true := by decide
private lemma hL7_check : liftCheck 6 L6 L7 = true := by decide

private lemma mem_L1 {r : ℕ} (hu2 : UsesDigits (r ^ 2)) (hu4 : UsesDigits (r ^ 4))
    (hc2 : (Nat.digits 10 (r ^ 2)).toFinset.card ≤ 3) (h2 : 10 ≤ r ^ 2) (h4 : 10 ≤ r ^ 4) :
    r % 10 ∈ L1 := by
  have hv := validRes_of_hyp (k := 1) hu2 hu4 hc2 (by simpa using h2) (by simpa using h4)
  have hall := List.all_eq_true.mp hL1_check (r % 10) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simp only [pow_one] at hv
  simp only [hv, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hall
  exact hall

private lemma mem_L2 {r : ℕ} (hu2 : UsesDigits (r ^ 2)) (hu4 : UsesDigits (r ^ 4))
    (hc2 : (Nat.digits 10 (r ^ 2)).toFinset.card ≤ 3) (h2 : 10 ^ 2 ≤ r ^ 2) (h4 : 10 ^ 2 ≤ r ^ 4) :
    r % 10 ^ 2 ∈ L2 :=
  liftCheck_sound hL2_check
    (mem_L1 hu2 hu4 hc2 (le_trans (by decide) h2) (le_trans (by decide) h4))
    (validRes_of_hyp hu2 hu4 hc2 h2 h4)

private lemma mem_L4 {r : ℕ} (hu2 : UsesDigits (r ^ 2)) (hu4 : UsesDigits (r ^ 4))
    (hc2 : (Nat.digits 10 (r ^ 2)).toFinset.card ≤ 3) (h2 : 10 ^ 4 ≤ r ^ 2) (h4 : 10 ^ 4 ≤ r ^ 4) :
    r % 10 ^ 4 ∈ L4 := by
  have hm2 := mem_L2 hu2 hu4 hc2 (le_trans (by decide) h2) (le_trans (by decide) h4)
  have hm3 := liftCheck_sound hL3_check hm2
    (validRes_of_hyp hu2 hu4 hc2 (le_trans (by decide) h2) (le_trans (by decide) h4))
  exact liftCheck_sound hL4_check hm3 (validRes_of_hyp hu2 hu4 hc2 h2 h4)

private lemma mem_L7 {r : ℕ} (hu2 : UsesDigits (r ^ 2)) (hu4 : UsesDigits (r ^ 4))
    (hc2 : (Nat.digits 10 (r ^ 2)).toFinset.card ≤ 3) (h2 : 10 ^ 7 ≤ r ^ 2) (h4 : 10 ^ 7 ≤ r ^ 4) :
    r % 10 ^ 7 ∈ L7 := by
  have hm4 := mem_L4 hu2 hu4 hc2 (le_trans (by decide) h2) (le_trans (by decide) h4)
  have hm5 := liftCheck_sound hL5_check hm4
    (validRes_of_hyp hu2 hu4 hc2 (le_trans (by decide) h2) (le_trans (by decide) h4))
  have hm6 := liftCheck_sound hL6_check hm5
    (validRes_of_hyp hu2 hu4 hc2 (le_trans (by decide) h2) (le_trans (by decide) h4))
  exact liftCheck_sound hL7_check hm6 (validRes_of_hyp hu2 hu4 hc2 h2 h4)

private lemma L7_forces_digits :
    L7.all (fun a =>
      let m := 10 ^ 7
      let d2 := lastKDigs ((a * a) % m) 7
      let d4 := lastKDigs (((a * a) % m * ((a * a) % m)) % m) 7
      (1 ∈ d2 && 4 ∈ d2 && 5 ∈ d2) &&
      (1 ∈ d4 && 4 ∈ d4 && 5 ∈ d4 && 8 ∈ d4)) = true := by decide

/-! ### Part 3: Leading 3-digit prefix of r^2 forces digit 9 in r^4 -/

private lemma leading_prefix_forces_nine {N : ℕ} (hN : 10 ^ 8 ≤ N)
    (hdigN : (Nat.digits 10 N).toFinset = {1, 4, 5})
    (huN2 : UsesDigits (N * N)) :
    9 ∈ (Nat.digits 10 (N * N)).toFinset := by
  have hNpos : 0 < N := by omega
  let L := (Nat.digits 10 N).length
  have hpow_hi : N < 10 ^ L := Nat.lt_base_pow_length_digits (by decide)
  have hL9 : 9 ≤ L := by
    by_contra hlt
    push Not at hlt
    have hle : 10 ^ L ≤ 10 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hpow_lo : 10 ^ (L - 1) ≤ N := by
    have h1 : 10 ^ L ≤ 10 * N := Nat.base_pow_length_digits_le 10 N (by decide) hNpos.ne'
    have h2 : 10 ^ L = 10 * 10 ^ (L - 1) := by
      have : L = (L - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_comm]
    omega
  let t := L - 3
  have ht : t + 3 = L := by dsimp [t]; omega
  let p := N / 10 ^ t
  have hp_lo : 100 ≤ p := by
    dsimp [p]
    rw [Nat.le_div_iff_mul_le (by positivity)]
    have : 100 * 10 ^ t = 10 ^ (L - 1) := by
      have h1 : L - 1 = 2 + t := by omega
      rw [h1, pow_add]; norm_num
    rw [this]; exact hpow_lo
  have hp_hi : p < 1000 := by
    dsimp [p]
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have : 1000 * 10 ^ t = 10 ^ L := by
      rw [← ht, pow_add, mul_comm]; norm_num
    rw [this]; exact hpow_hi
  have hp_dig : ∀ i < 3, (p / 10 ^ i) % 10 ∈ ({1, 4, 5} : Finset ℕ) := by
    intro i hi
    have hpow_le : 10 ^ (t + i) ≤ N := by
      refine le_trans (Nat.pow_le_pow_right (by decide) (by omega : t + i ≤ L - 1)) hpow_lo
    have hmem := digit_mem_of_pow_le hpow_le
    rw [← List.mem_toFinset, hdigN] at hmem
    have hdiv_eq : p / 10 ^ i = N / 10 ^ (t + i) := by
      dsimp [p]; rw [Nat.div_div_eq_div_mul, pow_add]
    rwa [hdiv_eq]
  have hd0 := hp_dig 0 (by decide)
  have hd1 := hp_dig 1 (by decide)
  have hd2 := hp_dig 2 (by decide)
  -- Bounds on N: p * 10^t ≤ N < (p + 1) * 10^t
  have hN_lo : p * 10 ^ t ≤ N := Nat.div_mul_le_self N (10 ^ t)
  have hN_hi : N < (p + 1) * 10 ^ t := by
    have hdm := Nat.div_add_mod N (10 ^ t)
    have hmod := Nat.mod_lt N (show 0 < 10 ^ t by positivity)
    have hcomm : 10 ^ t * p = p * 10 ^ t := mul_comm _ _
    dsimp [p] at hcomm ⊢
    linarith
  have hsq_lo : p * p * 10 ^ (2 * t) ≤ N * N := by
    calc p * p * 10 ^ (2 * t) = (p * 10 ^ t) * (p * 10 ^ t) := by rw [two_mul, pow_add]; ring
      _ ≤ N * N := Nat.mul_le_mul hN_lo hN_lo
  have hsq_hi : N * N < (p + 1) * (p + 1) * 10 ^ (2 * t) := by
    calc N * N < ((p + 1) * 10 ^ t) * ((p + 1) * 10 ^ t) := Nat.mul_lt_mul'' hN_hi hN_hi
      _ = (p + 1) * (p + 1) * 10 ^ (2 * t) := by rw [two_mul, pow_add]; ring
  -- Choose shift d = 3 if p < 317 else 4 so q = (N * N) / 10 ^ (2 * t + d) has 2 digits
  let d : ℕ := if p < 317 then 3 else 4
  let q : ℕ := (N * N) / 10 ^ (2 * t + d)
  have hq_lo : p * p / 10 ^ d ≤ q := by
    dsimp [q]
    rw [Nat.le_div_iff_mul_le (by positivity)]
    have h1 : (p * p / 10 ^ d) * 10 ^ d ≤ p * p := Nat.div_mul_le_self _ _
    calc (p * p / 10 ^ d) * 10 ^ (2 * t + d)
        = ((p * p / 10 ^ d) * 10 ^ d) * 10 ^ (2 * t) := by rw [pow_add]; ring
      _ ≤ p * p * 10 ^ (2 * t) := Nat.mul_le_mul_right _ h1
      _ ≤ N * N := hsq_lo
  have hq_hi : q ≤ ((p + 1) * (p + 1) - 1) / 10 ^ d := by
    dsimp [q]
    have hle2 : N * N < (((p + 1) * (p + 1) - 1) / 10 ^ d + 1) * 10 ^ (2 * t + d) := by
      have hdiv_lt : (p + 1) * (p + 1) - 1 < (((p + 1) * (p + 1) - 1) / 10 ^ d + 1) * 10 ^ d := by
        have hdm := Nat.div_add_mod ((p + 1) * (p + 1) - 1) (10 ^ d)
        have hmod := Nat.mod_lt ((p + 1) * (p + 1) - 1) (show 0 < 10 ^ d by positivity)
        have hcomm := mul_comm (10 ^ d) (((p + 1) * (p + 1) - 1) / 10 ^ d)
        linarith
      have hmul : (p + 1) * (p + 1) * 10 ^ (2 * t) ≤
          (((p + 1) * (p + 1) - 1) / 10 ^ d + 1) * 10 ^ (2 * t + d) := by
        have hle' : (p + 1) * (p + 1) ≤ (((p + 1) * (p + 1) - 1) / 10 ^ d + 1) * 10 ^ d := by omega
        calc (p + 1) * (p + 1) * 10 ^ (2 * t)
            ≤ ((((p + 1) * (p + 1) - 1) / 10 ^ d + 1) * 10 ^ d) * 10 ^ (2 * t) :=
              Nat.mul_le_mul_right _ hle'
          _ = (((p + 1) * (p + 1) - 1) / 10 ^ d + 1) * 10 ^ (2 * t + d) := by rw [pow_add]; ring
      exact lt_of_lt_of_le hsq_hi hmul
    have := (Nat.div_lt_iff_lt_mul (show 0 < 10 ^ (2 * t + d) by positivity)).mpr hle2
    omega
  -- Check that both digits of q are valid digits of N * N and force q = 19
  have h10_le_q : 10 ≤ q := by
    have h10 : 10 ≤ p * p / 10 ^ d := by
      dsimp [d]; split_ifs with h
      · rw [Nat.le_div_iff_mul_le (by decide)]; nlinarith
      · rw [Nat.le_div_iff_mul_le (by decide)]; nlinarith
    exact le_trans h10 hq_lo
  have hq_d0 : q % 10 ∈ ({1, 4, 5, 8, 9} : Finset ℕ) := by
    have hpow : 10 ^ (2 * t + d) ≤ N * N := by
      calc 10 ^ (2 * t + d) ≤ 10 * 10 ^ (2 * t + d) := Nat.le_mul_of_pos_left _ (by decide)
        _ ≤ q * 10 ^ (2 * t + d) := Nat.mul_le_mul_right _ h10_le_q
        _ ≤ N * N := Nat.div_mul_le_self _ _
    exact huN2 _ (digit_mem_of_pow_le hpow)
  have hq_d1 : (q / 10) % 10 ∈ ({1, 4, 5, 8, 9} : Finset ℕ) := by
    have hpow : 10 ^ (2 * t + d + 1) ≤ N * N := by
      calc 10 ^ (2 * t + d + 1) = 10 * 10 ^ (2 * t + d) := by rw [pow_succ, mul_comm]
        _ ≤ q * 10 ^ (2 * t + d) := Nat.mul_le_mul_right _ h10_le_q
        _ ≤ N * N := Nat.div_mul_le_self _ _
    have hmem := digit_mem_of_pow_le hpow
    have hdiv_eq : (N * N) / 10 ^ (2 * t + d + 1) = q / 10 := by
      dsimp [q]; rw [Nat.div_div_eq_div_mul, pow_succ]
    rw [hdiv_eq] at hmem
    exact huN2 _ hmem
  have hq_eq_19 : q = 19 := by
    have hp_eq : p = 100 * ((p / 100) % 10) + 10 * ((p / 10) % 10) + p % 10 := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd0 hd1 hd2 hq_d0 hq_d1
    simp only [pow_zero, Nat.div_one] at hd0
    simp only [pow_one] at hd1
    have h100 : (10 : ℕ) ^ 2 = 100 := by decide
    rw [h100] at hd2
    rcases hd2 with h2 | h2 | h2 <;> rcases hd1 with h1 | h1 | h1 <;> rcases hd0 with h0 | h0 | h0 <;>
    · have hpv : p = 100 * ((p / 100) % 10) + 10 * ((p / 10) % 10) + p % 10 := hp_eq
      rw [h2, h1, h0] at hpv
      rw [hpv] at hq_lo hq_hi
      dsimp [d] at hq_lo hq_hi
      rw [hpv] at hq_lo hq_hi
      norm_num at hq_lo hq_hi
      omega
  rw [List.mem_toFinset]
  have hpow : 10 ^ (2 * t + d) ≤ N * N := by
    calc 10 ^ (2 * t + d) ≤ 10 * 10 ^ (2 * t + d) := Nat.le_mul_of_pos_left _ (by decide)
      _ ≤ q * 10 ^ (2 * t + d) := Nat.mul_le_mul_right _ h10_le_q
      _ ≤ N * N := Nat.div_mul_le_self _ _
  have hmem := digit_mem_of_pow_le hpow
  change q % 10 ∈ Nat.digits 10 (N * N) at hmem
  rw [hq_eq_19] at hmem
  exact hmem

/-! ### Part 4: Main proof of H1 -/

private lemma not_usesDigits_small :
    ∀ r : ℕ, r ∈ ([2, 4, 5, 6, 7, 8, 9, 71, 29, 79,
      2521, 7521, 1271, 6271, 3729, 8729, 2479, 7479] : List ℕ) →
      ¬ (UsesDigits (r ^ 2) ∧ UsesDigits (r ^ 4)) := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · intro ⟨h2, h4⟩
    first
    | exact absurd h2 (by unfold UsesDigits; decide)
    | exact absurd h4 (by unfold UsesDigits; decide)

theorem h1_proof : OMA.R_oeis_a137051_R1_H3_R1.H1 := by
  intro r hr hu2 hu4 hc2
  by_cases h10000 : 10000 ≤ r
  · right; right; right
    have h2 : 10 ^ 7 ≤ r ^ 2 := by nlinarith
    have h4 : 10 ^ 7 ≤ r ^ 4 := by
      calc (10 : ℕ) ^ 7 ≤ r ^ 2 := h2
        _ ≤ r ^ 2 * r ^ 2 := Nat.le_mul_of_pos_right _ (by nlinarith)
        _ = r ^ 4 := by ring
    have hm7 : r % 10 ^ 7 ∈ L7 := mem_L7 hu2 hu4 hc2 h2 h4
    have hall := List.all_eq_true.mp L7_forces_digits (r % 10 ^ 7) hm7
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
    have hs2 : ((r % 10 ^ 7) * (r % 10 ^ 7)) % 10 ^ 7 = r ^ 2 % 10 ^ 7 := by
      rw [sq, ← Nat.mul_mod]
    have hs4 : (((r % 10 ^ 7) * (r % 10 ^ 7)) % 10 ^ 7 *
        (((r % 10 ^ 7) * (r % 10 ^ 7)) % 10 ^ 7)) % 10 ^ 7 = r ^ 4 % 10 ^ 7 := by
      rw [hs2, ← Nat.mul_mod, show r ^ 2 * r ^ 2 = r ^ 4 by ring]
    rw [hs4, hs2] at hall
    have hsub2 : ({1, 4, 5} : Finset ℕ) ⊆ (Nat.digits 10 (r ^ 2)).toFinset := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      apply lastKDigs_subset_digits h2
      rw [List.mem_toFinset]
      rcases hd with rfl | rfl | rfl
      · exact hall.1.1.1
      · exact hall.1.1.2
      · exact hall.1.2
    have hdig2 : (Nat.digits 10 (r ^ 2)).toFinset = {1, 4, 5} :=
      (Finset.eq_of_subset_of_card_le hsub2 (by simpa using hc2)).symm
    have h9 : 9 ∈ (Nat.digits 10 (r ^ 4)).toFinset := by
      have hsq : r ^ 2 * r ^ 2 = r ^ 4 := by ring
      rw [← hsq]
      exact leading_prefix_forces_nine (by nlinarith) hdig2 (by rwa [hsq])
    have hdig4 : (Nat.digits 10 (r ^ 4)).toFinset = {1, 4, 5, 8, 9} := by
      apply Finset.Subset.antisymm
      · intro d hd
        exact hu4 d (List.mem_toFinset.mp hd)
      · intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · exact lastKDigs_subset_digits h4 (List.mem_toFinset.mpr hall.2.1.1.1)
        · exact lastKDigs_subset_digits h4 (List.mem_toFinset.mpr hall.2.1.1.2)
        · exact lastKDigs_subset_digits h4 (List.mem_toFinset.mpr hall.2.1.2)
        · exact lastKDigs_subset_digits h4 (List.mem_toFinset.mpr hall.2.2)
        · exact h9
    exact ⟨h10000, hdig2, hdig4⟩
  · -- Small case r < 10000
    push Not at h10000
    by_cases h10 : r < 10
    · interval_cases r
      · left; rfl
      · exact absurd ⟨hu2, hu4⟩ (not_usesDigits_small 2 (by decide))
      · right; left; rfl
      · exact absurd ⟨hu2, hu4⟩ (not_usesDigits_small 4 (by decide))
      · exact absurd ⟨hu2, hu4⟩ (not_usesDigits_small 5 (by decide))
      · exact absurd ⟨hu2, hu4⟩ (not_usesDigits_small 6 (by decide))
      · exact absurd ⟨hu2, hu4⟩ (not_usesDigits_small 7 (by decide))
      · exact absurd ⟨hu2, hu4⟩ (not_usesDigits_small 8 (by decide))
      · exact absurd ⟨hu2, hu4⟩ (not_usesDigits_small 9 (by decide))
    · push Not at h10
      by_cases h100 : r < 100
      · have hm2 : r % 10 ^ 2 ∈ L2 := mem_L2 hu2 hu4 hc2 (by nlinarith)
          (by
            calc (10 : ℕ) ^ 2 ≤ r ^ 2 := by nlinarith
              _ ≤ r ^ 2 * r ^ 2 := Nat.le_mul_of_pos_right _ (by nlinarith)
              _ = r ^ 4 := by ring)
        rw [Nat.mod_eq_of_lt (by omega : r < 10 ^ 2)] at hm2
        simp only [L2, List.mem_cons, List.not_mem_nil, or_false] at hm2
        rcases hm2 with rfl | rfl | rfl | rfl
        · right; right; left; rfl
        · exact absurd ⟨hu2, hu4⟩ (not_usesDigits_small 71 (by decide))
        · exact absurd ⟨hu2, hu4⟩ (not_usesDigits_small 29 (by decide))
        · exact absurd ⟨hu2, hu4⟩ (not_usesDigits_small 79 (by decide))
      · push Not at h100
        have hm4 : r % 10 ^ 4 ∈ L4 := mem_L4 hu2 hu4 hc2 (by nlinarith)
          (by
            calc (10 : ℕ) ^ 4 ≤ r ^ 2 := by nlinarith
              _ ≤ r ^ 2 * r ^ 2 := Nat.le_mul_of_pos_right _ (by nlinarith)
              _ = r ^ 4 := by ring)
        rw [Nat.mod_eq_of_lt (by omega : r < 10 ^ 4)] at hm4
        simp only [L4, List.mem_cons, List.not_mem_nil, or_false] at hm4
        rcases hm4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd ⟨hu2, hu4⟩ (not_usesDigits_small 2521 (by decide))
        · exact absurd ⟨hu2, hu4⟩ (not_usesDigits_small 7521 (by decide))
        · exact absurd ⟨hu2, hu4⟩ (not_usesDigits_small 1271 (by decide))
        · exact absurd ⟨hu2, hu4⟩ (not_usesDigits_small 6271 (by decide))
        · exact absurd ⟨hu2, hu4⟩ (not_usesDigits_small 3729 (by decide))
        · exact absurd ⟨hu2, hu4⟩ (not_usesDigits_small 8729 (by decide))
        · exact absurd ⟨hu2, hu4⟩ (not_usesDigits_small 2479 (by decide))
        · exact absurd ⟨hu2, hu4⟩ (not_usesDigits_small 7479 (by decide))

end OMA.P_oeis_a137051_R1_H3_R1_H1

theorem OMA.solution : OMA.R_oeis_a137051_R1_H3_R1.H1 := OMA.P_oeis_a137051_R1_H3_R1_H1.h1_proof
