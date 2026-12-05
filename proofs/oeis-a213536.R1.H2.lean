import OMAReductions.R_oeis_a213536_R1

namespace BenstockAperiodicity

open OMA.S_oeis_a213536

private def value (j : ℕ) : ℕ := a (j + 1)

private def argument (j : ℕ) : ℕ := if j % 2 = 0 then j + 7 else j + 3

private def jump (j : ℕ) : ℕ := Nat.gcd (argument j) (value j)

private theorem value_succ (j : ℕ) : value (j + 1) = value j + jump j := by
  change a (j + 2) = _
  rw [a]
  have hp : (j + 2) % 2 = j % 2 := by omega
  simp only [hp, value, jump, argument]

private theorem difference (j : ℕ) : d (j + 2) = jump j := by
  unfold d
  rw [show j + 2 - 1 = j + 1 by omega]
  change value (j + 1) - value j = jump j
  rw [value_succ, Nat.add_sub_cancel_left]

private theorem jump_pos (j : ℕ) : 0 < jump j := by
  apply Nat.gcd_pos_of_pos_left
  unfold argument
  split <;> omega

private theorem jump_dvd_argument (j : ℕ) : jump j ∣ argument j :=
  Nat.gcd_dvd_left _ _

private theorem jump_dvd_value (j : ℕ) : jump j ∣ value j :=
  Nat.gcd_dvd_right _ _

private theorem invariant (j : ℕ) : 2 * j + 14 ≤ value j ∧ value j % 2 = j % 2 := by
  induction j with
  | zero => decide
  | succ j ih =>
    obtain ⟨hl, hp⟩ := ih
    have hj : jump j % 2 = 1 := by
      by_contra! hj
      have hd : 2 ∣ jump j := Nat.dvd_of_mod_eq_zero (by omega)
      by_cases he : j % 2 = 0
      · have ha := Nat.mod_eq_zero_of_dvd (hd.trans (jump_dvd_argument j))
        simp [argument, he] at ha
        omega
      · have ha := Nat.mod_eq_zero_of_dvd (hd.trans (jump_dvd_value j))
        omega
    rw [value_succ]
    refine ⟨?_, by omega⟩
    by_cases he : value j = 2 * j + 14
    · have hpar : j % 2 = 0 := by omega
      have ha : argument j = j + 7 := if_pos hpar
      have hdiv : j + 7 ∣ value j := ⟨2, by omega⟩
      have hd : j + 7 ∣ jump j := Nat.dvd_gcd (ha.symm ▸ dvd_rfl) hdiv
      have hle := Nat.le_of_dvd (jump_pos j) hd
      omega
    · have hpos := jump_pos j
      omega

private def gap (j : ℕ) : ℕ := value j - (2 * j + 14)

private theorem value_eq (j : ℕ) : value j = 2 * j + 14 + gap j := by
  have h := (invariant j).1
  unfold gap
  omega

private theorem gap_parity (j : ℕ) : gap j % 2 = j % 2 := by
  have h := (invariant j).2
  have e := value_eq j
  omega

private theorem gap_succ (j : ℕ) : gap (j + 1) + 2 = gap j + jump j := by
  have h := value_succ j
  rw [value_eq j, value_eq (j + 1)] at h
  omega

private theorem jump_odd (j : ℕ) : jump j % 2 = 1 := by
  have h := gap_succ j
  have h₀ := gap_parity j
  have h₁ := gap_parity (j + 1)
  omega

private theorem jump_dvd_gap (j : ℕ) :
    jump j ∣ gap j + (if j % 2 = 0 then 0 else 8) := by
  have h := jump_dvd_argument j
  have hv := jump_dvd_value j
  have hm := Nat.dvd_sub hv (dvd_mul_of_dvd_right h 2)
  rw [value_eq j] at hm
  by_cases he : j % 2 = 0
  · rw [if_pos he]
    rw [argument, if_pos he] at hm
    rwa [show 2 * j + 14 + gap j - 2 * (j + 7) = gap j + 0 by omega] at hm
  · rw [if_neg he]
    rw [argument, if_neg he] at hm
    rwa [show 2 * j + 14 + gap j - 2 * (j + 3) = gap j + 8 by omega] at hm

private theorem two_mul_le_of_odd_dvd_even {d m : ℕ} (hm : 0 < m)
    (hd : d % 2 = 1) (he : m % 2 = 0) (hdiv : d ∣ m) : 2 * d ≤ m := by
  obtain ⟨k, hk⟩ := hdiv
  rw [hk, Nat.mul_mod, hd, Nat.one_mul, Nat.mod_mod] at he
  have hk₂ : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp_all
  rw [hk, Nat.mul_comm 2]
  exact Nat.mul_le_mul_left _ hk₂

-- An even common multiple of the jumps gives an upper barrier for the gap.
private theorem bound_gap_succ {j M : ℕ} (hM : M % 2 = 0)
    (hdiv : jump j ∣ M) (hgap : gap j + 4 ≤ M) : gap (j + 1) + 4 ≤ M := by
  have hs := gap_succ j
  have hpar := gap_parity j
  have hd := jump_dvd_gap j
  by_cases he : j % 2 = 0
  · simp only [if_pos he, Nat.add_zero] at hd
    have hsub := Nat.dvd_sub hdiv hd
    have hle := two_mul_le_of_odd_dvd_even (by omega) (jump_odd j) (by omega) hsub
    omega
  · rw [if_neg he] at hd
    by_cases hside : gap j + 8 ≤ M
    · have hn : 0 < M - (gap j + 8) := by omega
      have hb := Nat.le_of_dvd hn (Nat.dvd_sub hdiv hd)
      omega
    · have hn : 0 < gap j + 8 - M := by omega
      have hb := Nat.le_of_dvd hn (Nat.dvd_sub hd hdiv)
      omega

private theorem jump_dvd_period {N P : ℕ} (hP : P % 2 = 0)
    (hp : ∀ j ≥ N, jump (j + P) = jump j) {j : ℕ} (hj : N ≤ j) :
    jump j ∣ P := by
  have h := jump_dvd_argument (j + P)
  rw [hp j hj] at h
  have harg : argument (j + P) = argument j + P := by
    unfold argument
    have he : (j + P) % 2 = j % 2 := by omega
    rw [he]
    split <;> omega
  rw [harg] at h
  simpa using Nat.dvd_sub h (jump_dvd_argument j)

private theorem gap_bounded {N P : ℕ} (hP : P % 2 = 0) (hpos : 0 < P)
    (hp : ∀ j ≥ N, jump (j + P) = jump j) :
    ∃ M : ℕ, ∀ j ≥ N, gap j + 4 ≤ M := by
  let M := P * (gap N + 4)
  have hM : M % 2 = 0 := by simp [M, Nat.mul_mod, hP]
  refine ⟨M, ?_⟩
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    dsimp [M]
    calc
      gap N + 4 = 1 * (gap N + 4) := by rw [one_mul]
      _ ≤ P * (gap N + 4) := Nat.mul_le_mul_right _ hpos
  | succ j hj ih =>
    have hh := jump_dvd_period hP hp hj
    have hd : jump j ∣ M := hh.trans (dvd_mul_right _ _)
    exact bound_gap_succ hM hd ih

private theorem additive_period {N P : ℕ}
    (hp : ∀ j ≥ N, jump (j + P) = jump j) :
    ∃ D : ℕ, ∀ j ≥ N, value (j + P) = value j + D := by
  have hmono (k : ℕ) : value N ≤ value (N + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_succ, value_succ]
      omega
  let D := value (N + P) - value N
  refine ⟨D, ?_⟩
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    have hle := hmono P
    dsimp [D]
    omega
  | succ j hj ih =>
    rw [Nat.succ_add, value_succ, value_succ, hp j hj, ih]
    omega

-- Boundedness of the gap forces the increase over a period to equal twice its length.
private theorem gap_period {N P : ℕ} (hP : P % 2 = 0) (hpos : 0 < P)
    (hp : ∀ j ≥ N, jump (j + P) = jump j) :
    ∀ j ≥ N, gap (j + P) = gap j := by
  obtain ⟨D, hD⟩ := additive_period hp
  obtain ⟨M, hM⟩ := gap_bounded hP hpos hp
  have hmul (k : ℕ) : value (N + k * P) = value N + k * D := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, hD _ (by omega), ih, Nat.succ_mul]
      omega
  have hbound (k : ℕ) : k * (2 * P) ≤ gap N + k * D ∧
      gap N + k * D ≤ k * (2 * P) + M := by
    have hl := (invariant (N + k * P)).1
    have hu := hM (N + k * P) (by omega)
    have hv := value_eq (N + k * P)
    rw [hmul, value_eq N] at hv
    have he : 2 * (N + k * P) = 2 * N + k * (2 * P) := by ring
    rw [he] at hv
    omega
  have heq : D = 2 * P := by
    rcases lt_trichotomy D (2 * P) with hl | he | hg
    · have h := Nat.mul_le_mul_left (gap N + 1) (show D + 1 ≤ 2 * P by omega)
      rw [Nat.mul_add, Nat.mul_one] at h
      have hb := (hbound (gap N + 1)).1
      omega
    · exact he
    · have h := Nat.mul_le_mul_left (M + 1) (show 2 * P + 1 ≤ D by omega)
      rw [Nat.mul_add, Nat.mul_one] at h
      have hb := (hbound (M + 1)).2
      omega
  intro j hj
  have h := hD j hj
  rw [heq, value_eq j, value_eq (j + P)] at h
  omega

-- The strengthened interval follows from the slack in Mathlib's
-- formalization of Erdős's proof of Bertrand's postulate.
open scoped BigOperators

private theorem small_factor_product (n : ℕ) (hn : 0 < n) :
    (∏ p ∈ Finset.range (2 * n / 3 + 1), p ^ n.centralBinom.factorization p) ≤
      (2 * n) ^ (2 * n).sqrt * 4 ^ (2 * n / 3) := by
  let S := (Finset.range (2 * n / 3 + 1)).filter Nat.Prime
  let f (p : ℕ) := p ^ n.centralBinom.factorization p
  have hfilter : ∏ p ∈ S, f p = ∏ p ∈ Finset.range (2 * n / 3 + 1), f p := by
    apply Finset.prod_filter_of_ne
    intro p _ h
    contrapose h
    simp [f, Nat.factorization_eq_zero_of_not_prime n.centralBinom h]
  rw [← hfilter, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ (2 * n).sqrt)]
  apply mul_le_mul'
  · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
    · exact Nat.pow_factorization_choose_le (by omega)
    have hcard : (Finset.Icc 1 (2 * n).sqrt).card = (2 * n).sqrt := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
    rw [Finset.prod_const]
    apply pow_right_mono₀ (show 1 ≤ 2 * n by omega)
    refine (Finset.card_le_card (t := Finset.Icc 1 (2 * n).sqrt) ?_).trans hcard.le
    intro p hp
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hp₁).2.one_lt.le, hp₂⟩
  · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
    refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨hp₁, hp₂⟩ := Finset.mem_filter.mp hp
      refine (pow_right_mono₀ (Finset.mem_filter.mp hp₁).2.one_lt.le ?_).trans (pow_one p).le
      exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp hp₂))
    · exact Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
        (fun p hp _ => (Finset.mem_filter.mp hp).2.one_lt.le)

private theorem central_binom_bound (n : ℕ) (hn : 2 < n)
    (h : ∀ p, p.Prime → n < p → ¬ p + 2 ≤ 2 * n) :
    n.centralBinom ≤ (2 * n) * ((2 * n) ^ (2 * n).sqrt * 4 ^ (2 * n / 3)) := by
  let f (p : ℕ) := p ^ n.centralBinom.factorization p
  have hex : 2 * n - 1 ∉ Finset.range (2 * n / 3 + 1) := by
    simp only [Finset.mem_range]
    omega
  have hprod : n.centralBinom =
      ∏ p ∈ insert (2 * n - 1) (Finset.range (2 * n / 3 + 1)), f p := by
    refine n.prod_pow_factorization_centralBinom.symm.trans ?_
    symm
    apply Finset.prod_subset
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_range] at hp ⊢
      omega
    · intro p hp hs
      simp only [Finset.mem_insert, Finset.mem_range, not_or] at hs
      simp only [Finset.mem_range] at hp
      have hzero : n.centralBinom.factorization p = 0 := by
        by_cases hprime : p.Prime
        · by_cases hpn : p ≤ n
          · exact Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hpn (by omega)
          · have hodd := hprime.eq_two_or_odd
            exact False.elim (by have := h p hprime (by omega); omega)
        · exact Nat.factorization_eq_zero_of_not_prime _ hprime
      simp [f, hzero]
  rw [hprod, Finset.prod_insert hex]
  exact mul_le_mul' (Nat.pow_factorization_choose_le (by omega))
    (small_factor_product n (by omega))

private theorem strengthened_bertrand_bound {n : ℕ} (hn : 2048 ≤ n) :
    n * (2 * n) * ((2 * n) ^ (2 * n).sqrt * 4 ^ (2 * n / 3)) ≤ 4 ^ n := by
  let x : ℝ := n
  have hx : 2048 ≤ x := by dsimp [x]; exact_mod_cast hn
  have hpow : x * (2 * x) * ((2 * x) ^ Real.sqrt (2 * x) * (4 : ℝ) ^ (2 * x / 3))
      ≤ (4 : ℝ) ^ x := by
    let s := Real.sqrt (2 * x)
    have h₀ := Bertrand.real_main_inequality (x := x / 4) (by linarith)
    have hsq : Real.sqrt (2 * (x / 4)) = s / 2 := by
      rw [show 2 * (x / 4) = (2 * x) / 4 by ring, Real.sqrt_div (by positivity)]
      norm_num [s]
    rw [hsq, show 2 * (x / 4) = x / 2 by ring, show x / 2 / 3 = x / 6 by ring] at h₀
    have h₁ := pow_le_pow_left₀ (by positivity) h₀ 4
    simp only [mul_pow] at h₁
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ x / 2),
      ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 4),
      ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 4)] at h₁
    norm_num only [Nat.cast_ofNat] at h₁
    rw [show s / 2 * 4 = (2 : ℕ) * s by push_cast; ring,
      Real.rpow_natCast_mul (by positivity : 0 ≤ x / 2),
      show x / 6 * 4 = 2 * x / 3 by ring, show x / 4 * 4 = x by ring] at h₁
    rw [mul_assoc ((x / 4) ^ (4 : ℕ))] at h₁
    refine le_trans ?_ h₁
    have hxs : 0 ≤ s := Real.sqrt_nonneg _
    have hbase : 2 * x ≤ (x / 2) ^ (2 : ℕ) := by nlinarith
    have hcoeff : x * (2 * x) ≤ (x / 4) ^ (4 : ℕ) := by
      have ha : 0 ≤ x := by linarith
      have hb : x ≤ (x / 4) ^ (2 : ℕ) / 2 := by nlinarith
      nlinarith [mul_le_mul hb hb ha (by positivity : 0 ≤ (x / 4) ^ (2 : ℕ) / 2)]
    have hpower := Real.rpow_le_rpow (by positivity) hbase hxs
    exact mul_le_mul hcoeff (mul_le_mul_of_nonneg_right hpower (by positivity))
      (by positivity) (by positivity)
  rw [← @Nat.cast_le ℝ]
  push_cast
  refine (le_trans ?_ hpow).trans_eq (Real.rpow_natCast (4 : ℝ) n)
  rw [← Real.rpow_natCast, ← Real.rpow_natCast]
  gcongr
  · linarith
  · simpa [x] using (Real.nat_sqrt_le_real_sqrt (a := 2 * n))
  · norm_num
  · simpa [x] using (Nat.cast_div_le : ((2 * n / 3 : ℕ) : ℝ) ≤ (↑(2 * n) : ℝ) / 3)

private theorem strengthened_bertrand (n : ℕ) (hn : 6 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p + 2 ≤ 2 * n := by
  by_cases hlarge : 2048 ≤ n
  · by_contra! h
    have hu := central_binom_bound n (by omega) (fun p hp hp' => not_le.mpr (h p hp hp'))
    have hl := Nat.four_pow_lt_mul_centralBinom n (by omega)
    have hm := Nat.mul_le_mul_left n hu
    rw [← Nat.mul_assoc] at hm
    exact (not_lt_of_ge (hm.trans (strengthened_bertrand_bound hlarge))) hl
  · have cover (k p : ℕ) (hp : p.Prime) (hk : p + 2 ≤ 2 * k)
        (hrest : n < k → ∃ q : ℕ, q.Prime ∧ n < q ∧ q + 2 ≤ 2 * n)
        (hnp : n < p) : ∃ q : ℕ, q.Prime ∧ n < q ∧ q + 2 ≤ 2 * n := by
      by_cases hnk : n < k
      · exact hrest hnk
      · exact ⟨p, hp, hnp, by omega⟩
    have hn' : n < 2053 := by omega
    refine cover 1028 2053 (by norm_num) (by decide) ?_ hn'
    intro h0
    refine cover 517 1031 (by norm_num) (by decide) ?_ (by omega)
    intro h1
    refine cover 263 523 (by norm_num) (by decide) ?_ (by omega)
    intro h2
    refine cover 133 263 (by norm_num) (by decide) ?_ (by omega)
    intro h3
    refine cover 70 137 (by norm_num) (by decide) ?_ (by omega)
    intro h4
    refine cover 37 71 (by norm_num) (by decide) ?_ (by omega)
    intro h5
    refine cover 20 37 (by norm_num) (by decide) ?_ (by omega)
    intro h6
    refine cover 13 23 (by norm_num) (by decide) ?_ (by omega)
    intro h7
    refine cover 8 13 (by norm_num) (by decide) ?_ (by omega)
    intro h8
    refine cover 7 11 (by norm_num) (by decide) ?_ (by omega)
    intro h9
    refine cover 5 7 (by norm_num) (by decide) ?_ (by omega)
    intro h10
    omega

private theorem gap_shift {N P : ℕ} (hP : ∀ j ≥ N, gap (j + P) = gap j)
    {j : ℕ} (hj : N ≤ j) (k : ℕ) : gap (j + k * P) = gap j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, hP _ (by omega), ih]

private theorem gap_positive {N P : ℕ} (hP : P % 2 = 0) (hpos : 0 < P)
    (hp : ∀ j ≥ N, jump (j + P) = jump j) {j : ℕ} (hj : N ≤ j) : 0 < gap j := by
  by_contra! hz
  let i := j + P
  have hgi : gap i = 0 := by
    change gap (j + P) = 0
    rw [gap_period hP hpos hp j hj]
    omega
  have hpar := gap_parity i
  have harg : argument i = i + 7 := if_pos (by omega)
  have hv := value_eq i
  have hdiv : i + 7 ∣ value i := ⟨2, by omega⟩
  have hbig := Nat.le_of_dvd (jump_pos i) (show i + 7 ∣ jump i from
    Nat.dvd_gcd (harg.symm ▸ dvd_rfl) hdiv)
  have hb := Nat.le_of_dvd hpos (jump_dvd_period hP hp (j := i) (by dsimp [i]; omega))
  change j + P + 7 ≤ jump (j + P) at hbig
  change jump (j + P) ≤ P at hb
  omega

private theorem even_gap_max {N M : ℕ} (hN : N % 2 = 0)
    (hbound : ∀ j ≥ N, gap j ≤ M) :
    ∃ G : ℕ, (∃ j ≥ N, j % 2 = 0 ∧ gap j = G) ∧
      ∀ j ≥ N, j % 2 = 0 → gap j ≤ G := by
  classical
  let S (g : ℕ) : Prop := ∃ j ≥ N, j % 2 = 0 ∧ gap j = g
  have hseed : S (gap N) := ⟨N, le_rfl, hN, rfl⟩
  refine ⟨Nat.findGreatest S M, Nat.findGreatest_spec (hbound N le_rfl) hseed, ?_⟩
  intro j hj hpar
  exact Nat.le_findGreatest (P := S) (hbound j hj) ⟨j, hj, hpar, rfl⟩

private theorem jump_bound_of_even_gap_bound {N G : ℕ}
    (hG : ∀ j ≥ N, j % 2 = 0 → gap j ≤ G)
    (hpos : ∀ j ≥ N, 0 < gap j) :
    ∀ j ≥ N, jump j ≤ G / 2 + 5 := by
  intro j hj
  have hd := jump_dvd_gap j
  have hpar := gap_parity j
  by_cases he : j % 2 = 0
  · simp only [if_pos he, Nat.add_zero] at hd
    have h := two_mul_le_of_odd_dvd_even (hpos j hj) (jump_odd j) (hpar.trans he) hd
    have hle := hG j hj he
    omega
  · rw [if_neg he] at hd
    have h := Nat.le_of_dvd (by omega) hd
    have hs := gap_succ j
    have hle := hG (j + 1) (by omega) (by omega)
    omega

private theorem period_from_equal_gap {N u R M : ℕ} (hu : N ≤ u) (hR : R % 2 = 0)
    (hMR : M ∣ R) (hdiv : ∀ j ≥ N, jump j ∣ M) (hstart : gap (u + R) = gap u) :
    ∀ j ≥ u, gap (j + R) = gap j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact hstart
  | succ j hj ih =>
    have ha : argument (j + R) = argument j + R := by
      unfold argument
      rw [show (j + R) % 2 = j % 2 by omega]
      split <;> omega
    have hv : value (j + R) = value j + 2 * R := by
      rw [value_eq (j + R), value_eq j, ih]
      omega
    have hj₀ : jump j ∣ R := (hdiv j (by omega)).trans hMR
    have hj₁ : jump (j + R) ∣ R := (hdiv (j + R) (by omega)).trans hMR
    have hEq : jump (j + R) = jump j := by
      apply Nat.dvd_antisymm
      · apply Nat.dvd_gcd
        · have hh := Nat.dvd_sub (jump_dvd_argument (j + R)) hj₁
          simpa [ha] using hh
        · have hh := Nat.dvd_sub (jump_dvd_value (j + R)) (dvd_mul_of_dvd_right hj₁ 2)
          simpa [hv] using hh
      · apply Nat.dvd_gcd
        · rw [ha]
          exact Nat.dvd_add (jump_dvd_argument j) hj₀
        · rw [hv]
          exact Nat.dvd_add (jump_dvd_value j) (dvd_mul_of_dvd_right hj₀ 2)
    have hs₀ := gap_succ j
    have hs₁ := gap_succ (j + R)
    rw [show j + 1 + R = j + R + 1 by omega]
    omega

-- Sample the even-indexed gaps at multiples of the modulus of the jumps.
private theorem period_with_small_factor {N G M : ℕ} (hN : N % 2 = 0) (hM : M % 2 = 0)
    (hG : ∀ j ≥ N, j % 2 = 0 → gap j ≤ G) (hpos : ∀ j ≥ N, 0 < gap j)
    (hdiv : ∀ j ≥ N, jump j ∣ M) :
    ∃ u q : ℕ, N ≤ u ∧ 0 < q ∧ q ≤ G / 2 ∧ ∀ j ≥ u, gap (j + q * M) = gap j := by
  have heven (k : ℕ) : (N + k * M) % 2 = 0 := by simp [Nat.add_mod, Nat.mul_mod, hN, hM]
  let f (k : Fin (G / 2 + 1)) : Fin (G / 2) :=
    ⟨gap (N + (k : ℕ) * M) / 2 - 1, by
      have hb := hG (N + (k : ℕ) * M) (by omega) (heven k)
      have hpar := (gap_parity (N + (k : ℕ) * M)).trans (heven k)
      have hp := hpos (N + (k : ℕ) * M) (by omega)
      omega⟩
  have hn := Fintype.not_injective_of_card_lt f (by simp)
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨i, j, heq, hne⟩ := hn
  have witness (i j : Fin (G / 2 + 1)) (hlt : i < j) (heq : f i = f j) :
      ∃ u q : ℕ, N ≤ u ∧ 0 < q ∧ q ≤ G / 2 ∧ ∀ j ≥ u, gap (j + q * M) = gap j := by
    have hi : (i : ℕ) < j := hlt
    have hj := j.isLt
    let u := N + (i : ℕ) * M
    let q := (j : ℕ) - (i : ℕ)
    have hq : 0 < q ∧ q ≤ G / 2 := by dsimp [q]; omega
    have huv : u + q * M = N + (j : ℕ) * M := by
      dsimp [u, q]
      rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le hi.le]
    have heq' := congrArg Fin.val heq
    change gap u / 2 - 1 = gap (N + (j : ℕ) * M) / 2 - 1 at heq'
    have hpar₀ := (gap_parity u).trans (heven i)
    have hpar₁ := (gap_parity (N + (j : ℕ) * M)).trans (heven j)
    have hpos₀ := hpos u (by dsimp [u]; omega)
    have hpos₁ := hpos (N + (j : ℕ) * M) (by omega)
    refine ⟨u, q, by dsimp [u]; omega, hq.1, hq.2, ?_⟩
    apply period_from_equal_gap (by dsimp [u]; omega) (by simp [Nat.mul_mod, hM])
      (dvd_mul_left _ _) hdiv
    rw [huv]
    omega
  rcases lt_or_gt_of_ne hne with h | h
  · exact witness i j h heq
  · exact witness j i h heq.symm

private theorem odd_gap_small {N G : ℕ} (hG : ∀ j ≥ N, j % 2 = 0 → gap j ≤ G)
    (hB : ∀ j ≥ N, jump j ≤ G / 2 + 5) (i : ℕ) (hi : N ≤ i) :
    ∃ j ≥ i, gap j + 8 ≤ G / 2 + 5 := by
  let M := (G + 9).factorial
  let j := (2 * M) * (i + 4) - 3
  have hM : 0 < M := Nat.factorial_pos _
  have ht : i + 4 ≤ (2 * M) * (i + 4) := Nat.le_mul_of_pos_left _ (by omega)
  have hj : i ≤ j := by dsimp [j]; omega
  have ha : j + 3 = 2 * M * (i + 4) := by dsimp [j]; omega
  have hpar : j % 2 = 1 := by
    have hp : (2 * M * (i + 4)) % 2 = 0 := by simp [Nat.mul_mod]
    omega
  have harg : argument j = j + 3 := if_neg (by omega)
  have hn := hG (j + 1) (by omega) (by omega)
  have hs := gap_succ j
  have hpos := jump_pos j
  have hdiv : (gap j + 8) ∣ M := Nat.dvd_factorial (by omega) (by omega)
  have hargdiv : (gap j + 8) ∣ argument j := by
    rw [harg, ha]
    exact hdiv.trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hv : value j = 2 * argument j + (gap j + 8) := by
    rw [value_eq j, harg]
    omega
  have hg : gap j + 8 ∣ jump j := by
    apply Nat.dvd_gcd hargdiv
    rw [hv]
    exact Nat.dvd_add (dvd_mul_of_dvd_right hargdiv 2) dvd_rfl
  exact ⟨j, hj, (Nat.le_of_dvd hpos hg).trans (hB j (by omega))⟩

private theorem gap_intermediate {i j g : ℕ} (hij : i ≤ j) (hi : g ≤ gap i)
    (hj : gap j ≤ g) : ∃ k, i ≤ k ∧ k ≤ j ∧ gap k = g := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨i, le_rfl, le_rfl, by omega⟩
  | succ j hij ih =>
    by_cases h : gap j ≤ g
    · obtain ⟨k, hk₀, hk₁, he⟩ := ih h
      exact ⟨k, hk₀, by omega, he⟩
    · have hs := gap_succ j
      have hp := jump_pos j
      exact ⟨j + 1, by omega, le_rfl, by omega⟩

private theorem prime_dvd_in_progression {p R b : ℕ} (hp : p.Prime) (hR : ¬ p ∣ R) :
    ∃ k : ℕ, p ∣ b + k * R := by
  let t := Nat.chineseRemainder (hp.coprime_iff_not_dvd.mpr hR).symm 0 (p - b % p)
  obtain ⟨k, hk⟩ := Nat.modEq_zero_iff_dvd.mp t.property.1
  have hm : (t : ℕ) % p = (p - b % p) % p := t.property.2
  refine ⟨k, Nat.dvd_of_mod_eq_zero ?_⟩
  rw [Nat.mul_comm k, ← hk, Nat.add_mod, hm]
  have hlt := Nat.mod_lt b hp.pos
  by_cases hz : b % p = 0
  · simp [hz]
  · rw [Nat.mod_eq_of_lt (show p - b % p < p by omega), show b % p + (p - b % p) = p by omega,
      Nat.mod_self]

private theorem no_jump_period {N P : ℕ} (hN : N % 2 = 0) (hP : P % 2 = 0) (hpos : 0 < P)
    (hp : ∀ j ≥ N, jump (j + P) = jump j) : False := by
  have hgap := gap_period hP hpos hp
  have hposg (j : ℕ) (hj : N ≤ j) := gap_positive hP hpos hp hj
  obtain ⟨C, hC⟩ := gap_bounded hP hpos hp
  obtain ⟨G, ⟨i, hi, hiEven, hiG⟩, hG⟩ := even_gap_max hN (M := C) (fun j hj =>
    (Nat.le_add_right (gap j) 4).trans (hC j hj))
  let B := G / 2 + 5
  have hB : ∀ j ≥ N, jump j ≤ B := jump_bound_of_even_gap_bound hG hposg
  have hGpar : G % 2 = 0 := hiG ▸ (gap_parity i).trans hiEven
  have hGpos : 0 < G := hiG ▸ hposg i hi
  let M := 2 * B.factorial
  have hM : M % 2 = 0 := by simp [M]
  have hdM (j : ℕ) (hj : N ≤ j) : jump j ∣ M :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial (jump_pos j) (hB j hj)) 2
  obtain ⟨u, q, hu, hq, hqG, hperiod⟩ := period_with_small_factor hN hM hG hposg hdM
  obtain ⟨p, hprime, hpB, hpG⟩ := strengthened_bertrand B (by dsimp [B]; omega)
  have hpOdd := hprime.eq_two_or_odd.resolve_left (by dsimp [B] at hpB; omega)
  let j := i + u * P
  have hj : u ≤ j := by
    have h₀ := Nat.le_mul_of_pos_right u hpos
    dsimp [j]
    omega
  have hjG : gap j = G := (gap_shift hgap hi u).trans hiG
  obtain ⟨k, hk, hkSmall⟩ := odd_gap_small hG hB j (by omega)
  have hple : p - 8 ≤ gap j := by
    dsimp [B] at hpG
    omega
  have hkGe : gap k ≤ p - 8 := by
    change gap k + 8 ≤ B at hkSmall
    omega
  -- The gap cannot decrease by more than one per step.
  obtain ⟨s, hsj, _, hs⟩ := gap_intermediate hk hple hkGe
  have hps : 8 ≤ p := by
    have hh := hposg k (by omega)
    omega
  have hsOdd : s % 2 = 1 := by have hh := gap_parity s; omega
  let R := q * M
  have hpR : ¬ p ∣ R := by
    apply hprime.not_dvd_mul
    · intro hd
      have h := Nat.le_of_dvd hq hd
      dsimp [B] at hpB
      omega
    · apply hprime.not_dvd_mul
      · intro hd
        have h := Nat.le_of_dvd (by decide : 0 < 2) hd
        dsimp [B] at hpB
        omega
      · exact fun hd => (not_le_of_gt hpB) (hprime.dvd_factorial.mp hd)
  -- Shift within the new gap period to make the gcd divisible by p.
  obtain ⟨t, ht⟩ := prime_dvd_in_progression hprime hpR (b := s + 3)
  let l := s + t * R
  have hl : N ≤ l := by dsimp [l]; omega
  have hlGap : gap l = p - 8 := (gap_shift hperiod (show u ≤ s by omega) t).trans hs
  have hR : R % 2 = 0 := by simp [R, Nat.mul_mod, hM]
  have hlOdd : l % 2 = 1 := by simp [l, Nat.add_mod, Nat.mul_mod, hsOdd, hR]
  have ha : argument l = l + 3 := if_neg (by omega)
  have hpArg : p ∣ argument l := by
    rw [ha, show l + 3 = s + 3 + t * R by dsimp [l]; omega]
    exact ht
  have hv : value l = 2 * argument l + p := by
    rw [value_eq l, ha, hlGap]
    omega
  have hpValue : p ∣ value l := by
    rw [hv]
    exact Nat.dvd_add (dvd_mul_of_dvd_right hpArg 2) dvd_rfl
  have hpJump : p ∣ jump l := Nat.dvd_gcd hpArg hpValue
  exact (not_le_of_gt hpB) ((Nat.le_of_dvd (jump_pos l) hpJump).trans (hB l hl))

end BenstockAperiodicity

-- Step oeis-a213536.R1.H2: hypothesis H2 of reduction oeis-a213536.R1
-- Credit: @Alewawa
theorem OMA.solution : OMA.R_oeis_a213536_R1.H2 := by
  intro h
  obtain ⟨N, T, hT, hp⟩ := h
  have hperiod (j : ℕ) (hj : N + N ≤ j) :
      BenstockAperiodicity.jump (j + T) = BenstockAperiodicity.jump j := by
    have he := hp (j + 2) (by omega)
    rw [show j + 2 + T = j + T + 2 by omega,
      BenstockAperiodicity.difference, BenstockAperiodicity.difference] at he
    exact he
  apply BenstockAperiodicity.no_jump_period (N := N + N) (P := T + T)
    (by omega) (by omega) (by omega)
  intro j hj
  rw [← Nat.add_assoc, hperiod (j + T) (by omega), hperiod j hj]
