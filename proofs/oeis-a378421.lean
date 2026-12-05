import OMAStatements.S_oeis_a378421

/-!
Adapted from the Apache-2.0 proof of A376446 by xor2k in
https://github.com/lefttosolve2/open-math-agents/pull/70002.
The classification preserves the even and constant cases and exposes
the parameters and output formula in the equal-valuation case.
-/

open OMA.S_oeis_a378421

namespace A378421Proof

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private lemma ten_pow (k : ℕ) : 10 ^ k = 2 ^ k * 5 ^ k := by
  rw [← mul_pow]; rfl

/-! ### Part 1: Elementary Lifting-The-Exponent (LTE) lemmas for p = 2, 5, and 10 -/

private lemma modEq_cancel_pow_mul {p k a b : ℕ} (hp : 0 < p)
    (h : 1 + p ^ k * a ≡ 1 + p ^ k * b [MOD p ^ (k + 1)]) :
    a ≡ b [MOD p] := by
  have h1 : p ^ k * a ≡ p ^ k * b [MOD p ^ (k + 1)] := Nat.ModEq.add_left_cancel' 1 h
  have hpk : 0 < p ^ k := pow_pos hp k
  rw [Nat.ModEq] at h1 ⊢
  rw [pow_succ, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h1
  exact Nat.eq_of_mul_eq_mul_left hpk h1

private lemma exists_one_add_pow_mul_of_modEq {p k x u : ℕ} (hp : 0 < p) (hx : 1 ≤ x)
    (h : x ≡ 1 + p ^ k * u [MOD p ^ (k + 1)]) :
    ∃ q, x = 1 + p ^ k * q ∧ q ≡ u [MOD p] := by
  have h1 : x ≡ 1 [MOD p ^ k] := by
    have hdvd : p ^ k ∣ p ^ (k + 1) := pow_dvd_pow p (Nat.le_succ k)
    exact (h.of_dvd hdvd).trans (by simp [Nat.ModEq])
  have hdvd : p ^ k ∣ x - 1 := (Nat.modEq_iff_dvd' hx).mp h1.symm
  rcases hdvd with ⟨q, hq⟩
  have hxeq : x = 1 + p ^ k * q := by omega
  refine ⟨q, hxeq, modEq_cancel_pow_mul hp (hxeq ▸ h)⟩

private lemma pow_coprime_mod {p c u : ℕ} (hc : 1 ≤ c) :
    ∀ w : ℕ, (1 + p ^ c * u) ^ w ≡ 1 + p ^ c * (u * w) [MOD p ^ (c + 1)] := by
  intro w
  induction w with
  | zero => simp [Nat.ModEq]
  | succ w ih =>
    have hmul : (1 + p ^ c * u) ^ (w + 1) ≡
        (1 + p ^ c * (u * w)) * (1 + p ^ c * u) [MOD p ^ (c + 1)] := by
      rw [pow_succ]
      exact ih.mul_right _
    refine hmul.trans ?_
    have hexp : (1 + p ^ c * (u * w)) * (1 + p ^ c * u) =
        1 + p ^ c * (u * (w + 1)) + p ^ (c + 1) * (p ^ (c - 1) * (u * u * w)) := by
      have hp : p ^ c * p ^ c = p ^ (c + 1) * p ^ (c - 1) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      calc (1 + p ^ c * (u * w)) * (1 + p ^ c * u)
          = 1 + p ^ c * (u * (w + 1)) + (p ^ c * p ^ c) * (u * u * w) := by ring
        _ = 1 + p ^ c * (u * (w + 1)) + p ^ (c + 1) * (p ^ (c - 1) * (u * u * w)) := by
          rw [hp]; ring
    rw [hexp]
    simp [Nat.ModEq]

private lemma pow_five_mod {c u : ℕ} (hc : 1 ≤ c) :
    (1 + 5 ^ c * u) ^ 5 ≡ 1 + 5 ^ (c + 1) * u [MOD 5 ^ (c + 2)] := by
  have hexp : (1 + 5 ^ c * u) ^ 5 =
      1 + 5 ^ (c + 1) * u +
        5 ^ (c + 2) * (2 * 5 ^ (c - 1) * u ^ 2 + 2 * 5 ^ (2 * c - 1) * u ^ 3 +
          5 ^ (3 * c - 1) * u ^ 4 + 5 ^ (4 * c - 2) * u ^ 5) := by
    have h1 : 5 * 5 ^ c = 5 ^ (c + 1) := by rw [pow_succ, mul_comm]
    have h2 : 10 * (5 ^ c) ^ 2 = 5 ^ (c + 2) * (2 * 5 ^ (c - 1)) := by
      have : 5 ^ (c + 2) * 5 ^ (c - 1) = 5 * (5 ^ c) ^ 2 := by
        rw [← pow_add, ← pow_mul, ← pow_succ']
        congr 1; omega
      linarith
    have h3 : 10 * (5 ^ c) ^ 3 = 5 ^ (c + 2) * (2 * 5 ^ (2 * c - 1)) := by
      have : 5 ^ (c + 2) * 5 ^ (2 * c - 1) = 5 * (5 ^ c) ^ 3 := by
        rw [← pow_add, ← pow_mul, ← pow_succ']
        congr 1; omega
      linarith
    have h4 : 5 * (5 ^ c) ^ 4 = 5 ^ (c + 2) * 5 ^ (3 * c - 1) := by
      rw [← pow_add, ← pow_mul, ← pow_succ']
      congr 1; omega
    have h5 : (5 ^ c) ^ 5 = 5 ^ (c + 2) * 5 ^ (4 * c - 2) := by
      rw [← pow_add, ← pow_mul]
      congr 1; omega
    calc (1 + 5 ^ c * u) ^ 5
        = 1 + (5 * 5 ^ c) * u + (10 * (5 ^ c) ^ 2) * u ^ 2 + (10 * (5 ^ c) ^ 3) * u ^ 3 +
            (5 * (5 ^ c) ^ 4) * u ^ 4 + (5 ^ c) ^ 5 * u ^ 5 := by ring
      _ = 1 + 5 ^ (c + 1) * u +
            5 ^ (c + 2) * (2 * 5 ^ (c - 1) * u ^ 2 + 2 * 5 ^ (2 * c - 1) * u ^ 3 +
              5 ^ (3 * c - 1) * u ^ 4 + 5 ^ (4 * c - 2) * u ^ 5) := by
          rw [h1, h2, h3, h4, h5]; ring
  rw [hexp]
  simp [Nat.ModEq]

private lemma pow_two_mod {c u : ℕ} (hc : 2 ≤ c) :
    (1 + 2 ^ c * u) ^ 2 ≡ 1 + 2 ^ (c + 1) * u [MOD 2 ^ (c + 2)] := by
  have hexp : (1 + 2 ^ c * u) ^ 2 =
      1 + 2 ^ (c + 1) * u + 2 ^ (c + 2) * (2 ^ (c - 2) * u ^ 2) := by
    have h1 : 2 * 2 ^ c = 2 ^ (c + 1) := by rw [pow_succ, mul_comm]
    have h2 : (2 ^ c) ^ 2 = 2 ^ (c + 2) * 2 ^ (c - 2) := by
      rw [← pow_add, ← pow_mul]; congr 1; omega
    calc (1 + 2 ^ c * u) ^ 2
        = 1 + (2 * 2 ^ c) * u + (2 ^ c) ^ 2 * u ^ 2 := by ring
      _ = 1 + 2 ^ (c + 1) * u + 2 ^ (c + 2) * (2 ^ (c - 2) * u ^ 2) := by rw [h1, h2]; ring
  rw [hexp]
  simp [Nat.ModEq]

private lemma lte_five_pow {c u : ℕ} (hc : 1 ≤ c) :
    ∀ t : ℕ, ∃ q, (1 + 5 ^ c * u) ^ (5 ^ t) = 1 + 5 ^ (c + t) * q ∧ q ≡ u [MOD 5] := by
  intro t
  induction t with
  | zero => exact ⟨u, by simp, Nat.ModEq.refl u⟩
  | succ t ih =>
    rcases ih with ⟨q, hq_eq, hq_mod⟩
    rw [pow_succ, pow_mul, hq_eq]
    have hmod := pow_five_mod (c := c + t) (u := q) (by omega)
    obtain ⟨q', hq'_eq, hq'_mod⟩ :=
      exists_one_add_pow_mul_of_modEq (p := 5) (k := c + t + 1) (by omega)
        (Nat.one_le_pow _ _ (by omega)) hmod
    refine ⟨q', ?_, hq'_mod.trans hq_mod⟩
    rw [show c + (t + 1) = c + t + 1 by omega]
    exact hq'_eq

private lemma lte_two_pow {c u : ℕ} (hc : 2 ≤ c) :
    ∀ t : ℕ, ∃ q, (1 + 2 ^ c * u) ^ (2 ^ t) = 1 + 2 ^ (c + t) * q ∧ q ≡ u [MOD 2] := by
  intro t
  induction t with
  | zero => exact ⟨u, by simp, Nat.ModEq.refl u⟩
  | succ t ih =>
    rcases ih with ⟨q, hq_eq, hq_mod⟩
    rw [pow_succ, pow_mul, hq_eq]
    have hmod := pow_two_mod (c := c + t) (u := q) (by omega)
    obtain ⟨q', hq'_eq, hq'_mod⟩ :=
      exists_one_add_pow_mul_of_modEq (p := 2) (k := c + t + 1) (by omega)
        (Nat.one_le_pow _ _ (by omega)) hmod
    refine ⟨q', ?_, hq'_mod.trans hq_mod⟩
    rw [show c + (t + 1) = c + t + 1 by omega]
    exact hq'_eq

private lemma lte_five_exists {c u : ℕ} (hc : 1 ≤ c) (t w : ℕ) :
    ∃ q, (1 + 5 ^ c * u) ^ (5 ^ t * w) = 1 + 5 ^ (c + t) * q ∧ q ≡ u * w [MOD 5] := by
  obtain ⟨q1, hq1_eq, hq1_mod⟩ := lte_five_pow hc t
  rw [pow_mul, hq1_eq]
  have hmod := pow_coprime_mod (p := 5) (c := c + t) (u := q1) (by omega) w
  obtain ⟨q2, hq2_eq, hq2_mod⟩ :=
    exists_one_add_pow_mul_of_modEq (p := 5) (k := c + t) (by omega)
      (Nat.one_le_pow _ _ (by omega)) hmod
  exact ⟨q2, hq2_eq, hq2_mod.trans (hq1_mod.mul_right w)⟩

private lemma lte_two_exists {c u : ℕ} (hc : 2 ≤ c) (t w : ℕ) :
    ∃ q, (1 + 2 ^ c * u) ^ (2 ^ t * w) = 1 + 2 ^ (c + t) * q ∧ q ≡ u * w [MOD 2] := by
  obtain ⟨q1, hq1_eq, hq1_mod⟩ := lte_two_pow hc t
  rw [pow_mul, hq1_eq]
  have hmod := pow_coprime_mod (p := 2) (c := c + t) (u := q1) (by omega) w
  obtain ⟨q2, hq2_eq, hq2_mod⟩ :=
    exists_one_add_pow_mul_of_modEq (p := 2) (k := c + t) (by omega)
      (Nat.one_le_pow _ _ (by omega)) hmod
  exact ⟨q2, hq2_eq, hq2_mod.trans (hq1_mod.mul_right w)⟩

private lemma padicValNat_eq_of_eq_mul_not_dvd {p k q x : ℕ} [Fact p.Prime]
    (hx : x = p ^ k * q) (hq : ¬ p ∣ q) : padicValNat p x = k := by
  have hq0 : q ≠ 0 := fun h => hq (h ▸ dvd_zero p)
  have hpk0 : p ^ k ≠ 0 := pow_ne_zero k (Fact.out : Nat.Prime p).ne_zero
  rw [hx, padicValNat.mul hpk0 hq0, padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hq, add_zero]

private lemma lte_five_val {c u : ℕ} (hc : 1 ≤ c) (hu : ¬ 5 ∣ u) {m : ℕ} (hm : 0 < m) :
    padicValNat 5 ((1 + 5 ^ c * u) ^ m - 1) = c + padicValNat 5 m := by
  let t := padicValNat 5 m
  have hdvd : 5 ^ t ∣ m := pow_padicValNat_dvd
  let w := m / 5 ^ t
  have hm_eq : m = 5 ^ t * w := (Nat.mul_div_cancel' hdvd).symm
  have hw : ¬ 5 ∣ w := by
    intro h5w
    have h1 : 5 ^ (t + 1) ∣ m := by
      rcases h5w with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      rw [hm_eq, hr, pow_succ]; ring
    exact pow_succ_padicValNat_not_dvd hm.ne' h1
  obtain ⟨q, hq_eq, hq_mod⟩ := lte_five_exists hc t w
  have hsub : (1 + 5 ^ c * u) ^ m - 1 = 5 ^ (c + t) * q := by
    rw [hm_eq, hq_eq]; omega
  have hq : ¬ 5 ∣ q := by
    intro h5q
    have h0 : u * w % 5 = 0 := by
      have := hq_mod.symm
      rw [Nat.ModEq, Nat.dvd_iff_mod_eq_zero.mp h5q] at this
      exact this
    have hd : 5 ∣ u * w := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.prime_five.dvd_mul).mp hd with h | h
    · exact hu h
    · exact hw h
  exact padicValNat_eq_of_eq_mul_not_dvd hsub hq

private lemma lte_two_val {c u : ℕ} (hc : 2 ≤ c) (hu : ¬ 2 ∣ u) {m : ℕ} (hm : 0 < m) :
    padicValNat 2 ((1 + 2 ^ c * u) ^ m - 1) = c + padicValNat 2 m := by
  let t := padicValNat 2 m
  have hdvd : 2 ^ t ∣ m := pow_padicValNat_dvd
  let w := m / 2 ^ t
  have hm_eq : m = 2 ^ t * w := (Nat.mul_div_cancel' hdvd).symm
  have hw : ¬ 2 ∣ w := by
    intro h2w
    have h1 : 2 ^ (t + 1) ∣ m := by
      rcases h2w with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      rw [hm_eq, hr, pow_succ]; ring
    exact pow_succ_padicValNat_not_dvd hm.ne' h1
  obtain ⟨q, hq_eq, hq_mod⟩ := lte_two_exists hc t w
  have hsub : (1 + 2 ^ c * u) ^ m - 1 = 2 ^ (c + t) * q := by
    rw [hm_eq, hq_eq]; omega
  have hq : ¬ 2 ∣ q := by
    intro h2q
    have h0 : u * w % 2 = 0 := by
      have := hq_mod.symm
      rw [Nat.ModEq, Nat.dvd_iff_mod_eq_zero.mp h2q] at this
      exact this
    have hd : 2 ∣ u * w := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.prime_two.dvd_mul).mp hd with h | h
    · exact hu h
    · exact hw h
  exact padicValNat_eq_of_eq_mul_not_dvd hsub hq

private lemma lte_ten_exists {a m : ℕ} (ha : 2 ≤ a) (r w : ℕ) :
    ∃ q, (1 + 10 ^ a * m) ^ (10 ^ r * w) = 1 + 10 ^ (a + r) * q ∧ q ≡ m * w [MOD 10] := by
  have h10a := ten_pow a
  have h10r := ten_pow r
  have h10ar := ten_pow (a + r)
  obtain ⟨q2, hq2_eq, hq2_mod⟩ :=
    lte_two_exists (c := a) (u := 5 ^ a * m) ha r (5 ^ r * w)
  obtain ⟨q5, hq5_eq, hq5_mod⟩ :=
    lte_five_exists (c := a) (u := 2 ^ a * m) (by omega) r (2 ^ r * w)
  have hbase2 : 1 + 10 ^ a * m = 1 + 2 ^ a * (5 ^ a * m) := by rw [h10a]; ring
  have hbase5 : 1 + 10 ^ a * m = 1 + 5 ^ a * (2 ^ a * m) := by rw [h10a]; ring
  have hexp2 : 10 ^ r * w = 2 ^ r * (5 ^ r * w) := by rw [h10r]; ring
  have hexp5 : 10 ^ r * w = 5 ^ r * (2 ^ r * w) := by rw [h10r]; ring
  have hx2 : (1 + 10 ^ a * m) ^ (10 ^ r * w) = 1 + 2 ^ (a + r) * q2 := by
    rw [hbase2, hexp2]; exact hq2_eq
  have hx5 : (1 + 10 ^ a * m) ^ (10 ^ r * w) = 1 + 5 ^ (a + r) * q5 := by
    rw [hbase5, hexp5]; exact hq5_eq
  have hd2 : 2 ^ (a + r) ∣ (1 + 10 ^ a * m) ^ (10 ^ r * w) - 1 := ⟨q2, by omega⟩
  have hd5 : 5 ^ (a + r) ∣ (1 + 10 ^ a * m) ^ (10 ^ r * w) - 1 := ⟨q5, by omega⟩
  have hcop : Nat.Coprime (2 ^ (a + r)) (5 ^ (a + r)) :=
    (by decide : Nat.Coprime 2 5).pow _ _
  have hd10 : 10 ^ (a + r) ∣ (1 + 10 ^ a * m) ^ (10 ^ r * w) - 1 := by
    rw [h10ar]
    exact hcop.mul_dvd_of_dvd_of_dvd hd2 hd5
  rcases hd10 with ⟨q, hq⟩
  have h1le : 1 ≤ (1 + 10 ^ a * m) ^ (10 ^ r * w) := Nat.one_le_pow _ _ (by omega)
  have hxeq : (1 + 10 ^ a * m) ^ (10 ^ r * w) = 1 + 10 ^ (a + r) * q := by omega
  have hq2_val : q2 = 5 ^ (a + r) * q := by
    have : 2 ^ (a + r) * q2 = 2 ^ (a + r) * (5 ^ (a + r) * q) := by
      have : 1 + 2 ^ (a + r) * q2 = 1 + 2 ^ (a + r) * (5 ^ (a + r) * q) := by
        rw [← hx2, hxeq, h10ar]; ring
      omega
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  have hq5_val : q5 = 2 ^ (a + r) * q := by
    have : 5 ^ (a + r) * q5 = 5 ^ (a + r) * (2 ^ (a + r) * q) := by
      have : 1 + 5 ^ (a + r) * q5 = 1 + 5 ^ (a + r) * (2 ^ (a + r) * q) := by
        rw [← hx5, hxeq, h10ar]; ring
      omega
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  have hmod2 : q ≡ m * w [MOD 2] := by
    have h5mod : 5 ^ (a + r) ≡ 1 [MOD 2] := by
      have : 5 ≡ 1 [MOD 2] := by decide
      simpa using this.pow (a + r)
    have h1 : 5 ^ (a + r) * q ≡ 5 ^ (a + r) * (m * w) [MOD 2] := by
      rw [← hq2_val]
      refine hq2_mod.trans ?_
      rw [show 5 ^ a * m * (5 ^ r * w) = 5 ^ (a + r) * (m * w) by rw [pow_add]; ring]
    simpa using (h5mod.mul_right q).symm.trans (h1.trans (h5mod.mul_right (m * w)))
  have hmod5 : q ≡ m * w [MOD 5] := by
    have h1 : 2 ^ (a + r) * q ≡ 2 ^ (a + r) * (m * w) [MOD 5] := by
      rw [← hq5_val]
      refine hq5_mod.trans ?_
      rw [show 2 ^ a * m * (2 ^ r * w) = 2 ^ (a + r) * (m * w) by rw [pow_add]; ring]
    exact Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 5 2).pow_right _) h1
  have hmod10 : q ≡ m * w [MOD 10] := by
    rw [Nat.ModEq] at hmod2 hmod5 ⊢
    omega
  exact ⟨q, hxeq, hmod10⟩

/-! ### Part 2: Basic properties of tetration `tet n k` and `P n k := tet n (k + 1) - tet n k` -/

private def P (n k : ℕ) : ℕ := tet n (k + 1) - tet n k

private lemma tet_pos {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : 0 < tet n k := by
  induction k with
  | zero => simp [tet]
  | succ k _ =>
    simp only [tet]
    exact pow_pos (by omega) _

private lemma tet_lt_succ {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : tet n k < tet n (k + 1) := by
  induction k with
  | zero => simp [tet]; omega
  | succ k ih =>
    simp only [tet]
    exact Nat.pow_lt_pow_right (by omega) ih

private lemma tet_ge_succ {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : k + 1 ≤ tet n k := by
  induction k with
  | zero => simp [tet]
  | succ k ih =>
    have hlt := tet_lt_succ hn k
    omega

private lemma P_pos {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : 0 < P n k := by
  unfold P
  have := tet_lt_succ hn k
  omega

private lemma P_succ_eq {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    P n (k + 1) = tet n (k + 1) * (n ^ P n k - 1) := by
  unfold P
  have hle : tet n k ≤ tet n (k + 1) := (tet_lt_succ hn k).le
  have hadd : tet n (k + 1) = tet n k + (tet n (k + 1) - tet n k) := (Nat.add_sub_of_le hle).symm
  change n ^ tet n (k + 1) - n ^ tet n k = n ^ tet n k * (n ^ (tet n (k + 1) - tet n k) - 1)
  conv_lhs => rw [hadd, pow_add]
  rw [Nat.mul_sub_left_distrib, mul_one]

private lemma tet_mod_two {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k) :
    tet n k % 2 = n % 2 := by
  cases k with
  | zero => omega
  | succ k' =>
    change n ^ tet n k' % 2 = n % 2
    have hpos : 0 < tet n k' := tet_pos hn k'
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have h2 : 2 ∣ n ^ tet n k' := dvd_pow ⟨m, by omega⟩ hpos.ne'
      omega
    · have hodd : Odd (n ^ tet n k') := Odd.pow ⟨m, hm⟩
      rcases hodd with ⟨r, hr⟩
      omega

private lemma two_dvd_P {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k) : 2 ∣ P n k := by
  unfold P
  have h1 := tet_mod_two hn hk
  have h2 := tet_mod_two hn (show 1 ≤ k + 1 by omega)
  have hle := (tet_lt_succ hn k).le
  omega

private lemma tet_mod_four_of_odd {n : ℕ} (hn : 2 ≤ n) (hodd : n % 2 = 1) {k : ℕ} (hk : 1 ≤ k) :
    tet n k % 4 = n % 4 := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [tet]
    | succ k' =>
      have ht_odd : tet n (k' + 1) % 2 = 1 := by
        rw [tet_mod_two hn (by omega), hodd]
      rcases Nat.odd_iff.mpr ht_odd with ⟨m, hm⟩
      change n ^ tet n (k' + 1) % 4 = n % 4
      rw [hm, pow_add, pow_one, pow_mul]
      have hsq : n ^ 2 % 4 = 1 := by
        have h : n % 4 = 1 ∨ n % 4 = 3 := by omega
        rcases h with h | h <;> simp [pow_two, Nat.mul_mod, h]
      rw [Nat.mul_mod, Nat.pow_mod, hsq]
      simp

private lemma four_dvd_tet_of_even {n : ℕ} (hn : 2 ≤ n) (heven : n % 2 = 0) {k : ℕ} (hk : 2 ≤ k) :
    4 ∣ tet n k := by
  cases k with
  | zero => omega
  | succ k' =>
    have hge : 2 ≤ tet n k' := by have := tet_ge_succ hn k'; omega
    change 4 ∣ n ^ tet n k'
    have h2n : 2 ∣ n := Nat.dvd_of_mod_eq_zero heven
    have h4 : 2 ^ 2 ∣ n ^ tet n k' := (pow_dvd_pow_of_dvd h2n 2).trans (pow_dvd_pow n hge)
    simpa using h4

private lemma four_dvd_P_of_odd {n : ℕ} (hn : 2 ≤ n) (hodd : n % 2 = 1) {k : ℕ} (hk : 1 ≤ k) :
    4 ∣ P n k := by
  unfold P
  have h1 := tet_mod_four_of_odd hn hodd hk
  have h2 := tet_mod_four_of_odd hn hodd (show 1 ≤ k + 1 by omega)
  have hle := (tet_lt_succ hn k).le
  omega

private lemma four_dvd_P_of_even {n : ℕ} (hn : 2 ≤ n) (heven : n % 2 = 0) {k : ℕ} (hk : 2 ≤ k) :
    4 ∣ P n k := by
  unfold P
  have h1 := four_dvd_tet_of_even hn heven hk
  have h2 := four_dvd_tet_of_even hn heven (show 2 ≤ k + 1 by omega)
  exact Nat.dvd_sub h2 h1

private lemma four_dvd_P {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk : 2 ≤ k) : 4 ∣ P n k := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · exact four_dvd_P_of_even hn h hk
  · exact four_dvd_P_of_odd hn h (by omega)

private lemma tet_mod_five_const {n : ℕ} (hn : 2 ≤ n) (h5 : n % 5 ≠ 0) {k : ℕ} (hk : 2 ≤ k) :
    tet n (k + 1) % 5 = tet n 3 % 5 := by
  have hmod4 : tet n k % 4 = tet n 2 % 4 := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have h1 := four_dvd_tet_of_even hn h hk
      have h2 := four_dvd_tet_of_even hn h (le_refl 2)
      omega
    · rw [tet_mod_four_of_odd hn h (by omega), tet_mod_four_of_odd hn h (by omega)]
  have hpow4 : n ^ 4 % 5 = 1 := by
    have h : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases h with h | h | h | h <;> simp [Nat.pow_mod, h]
  have hpow_eq : ∀ a : ℕ, n ^ a % 5 = n ^ (a % 4) % 5 := by
    intro a
    conv_lhs => rw [← Nat.div_add_mod a 4]
    rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hpow4]
    simp
  change n ^ tet n k % 5 = n ^ tet n 2 % 5
  rw [hpow_eq (tet n k), hpow_eq (tet n 2), hmod4]

/-! ### Part 3: Exact 2-adic and 5-adic valuations of `P n k` -/

private lemma v2_P_odd_one_mod4 {n : ℕ} (hn : 2 ≤ n) (h4 : n % 4 = 1) :
    ∀ k : ℕ, 1 ≤ k → padicValNat 2 (P n k) = (k + 1) * padicValNat 2 (n - 1) := by
  let a := padicValNat 2 (n - 1)
  have ha : 2 ≤ a := by
    have hd4 : 2 ^ 2 ∣ n - 1 := by omega
    exact (padicValNat_dvd_iff_le (by omega : n - 1 ≠ 0)).mp hd4
  have hdvd : 2 ^ a ∣ n - 1 := pow_padicValNat_dvd
  let u := (n - 1) / 2 ^ a
  have hdiv : 2 ^ a * u = n - 1 := Nat.mul_div_cancel' hdvd
  have hn_eq : n = 1 + 2 ^ a * u := by omega
  have hu : ¬ 2 ∣ u := by
    intro h2u
    have h1 : 2 ^ (a + 1) ∣ n - 1 := by
      rcases h2u with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      rw [← hdiv, hr, pow_succ]; ring
    exact pow_succ_padicValNat_not_dvd (by omega : n - 1 ≠ 0) h1
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have hP1 : P n 1 = n * (n ^ (n - 1) - 1) := by
        have h := P_succ_eq hn 0
        simpa [P, tet] using h
      rw [hP1, padicValNat.mul (by omega) (by
        have : 1 < n ^ (n - 1) := Nat.one_lt_pow (by omega) (by omega)
        omega)]
      have h2n : padicValNat 2 n = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
      rw [h2n, zero_add, hn_eq, lte_two_val ha hu (by omega)]
      have : padicValNat 2 (1 + 2 ^ a * u - 1) = a := by rw [← hn_eq]
      rw [this]
      ring
    | succ k' =>
      rw [P_succ_eq hn (k' + 1)]
      have htet_odd : ¬ 2 ∣ tet n (k' + 1 + 1) := by
        have := tet_mod_two hn (show 1 ≤ k' + 1 + 1 by omega)
        omega
      have hP_pos := P_pos hn (k' + 1)
      have hpow_pos : n ^ P n (k' + 1) - 1 ≠ 0 := by
        have : 1 < n ^ P n (k' + 1) := Nat.one_lt_pow hP_pos.ne' (by omega)
        omega
      rw [padicValNat.mul (tet_pos hn _).ne' hpow_pos,
        padicValNat.eq_zero_of_not_dvd htet_odd, zero_add]
      have hstep := lte_two_val ha hu hP_pos
      rw [← hn_eq] at hstep
      rw [hstep, ih (by omega)]
      ring

private lemma v2_P_odd_three_mod4 {n : ℕ} (hn : 2 ≤ n) (h4 : n % 4 = 3) :
    ∀ k : ℕ, 1 ≤ k → padicValNat 2 (P n k) = k * padicValNat 2 (n + 1) + 1 := by
  let a := padicValNat 2 (n + 1)
  have ha : 2 ≤ a := by
    have hd4 : 2 ^ 2 ∣ n + 1 := by omega
    exact (padicValNat_dvd_iff_le (by omega : n + 1 ≠ 0)).mp hd4
  have hnsq_ge4 : 4 ≤ n ^ 2 := by nlinarith
  have hsq_val : padicValNat 2 (n ^ 2 - 1) = a + 1 := by
    have hfac : n ^ 2 - 1 = (n - 1) * (n + 1) := by
      zify [show 1 ≤ n by omega, show 1 ≤ n ^ 2 by omega]; ring
    rw [hfac, padicValNat.mul (by omega) (by omega)]
    have hv1 : padicValNat 2 (n - 1) = 1 := by
      apply padicValNat_eq_of_eq_mul_not_dvd (q := (n - 1) / 2) <;> omega
    omega
  have hdvd : 2 ^ (a + 1) ∣ n ^ 2 - 1 := by
    rw [← hsq_val]; exact pow_padicValNat_dvd
  let u := (n ^ 2 - 1) / 2 ^ (a + 1)
  have hdiv : 2 ^ (a + 1) * u = n ^ 2 - 1 := Nat.mul_div_cancel' hdvd
  have hnsq_eq : n ^ 2 = 1 + 2 ^ (a + 1) * u := by omega
  have hu : ¬ 2 ∣ u := by
    intro h2u
    have h1 : 2 ^ (a + 1 + 1) ∣ n ^ 2 - 1 := by
      rcases h2u with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      rw [← hdiv, hr, pow_succ]; ring
    rw [← hsq_val] at h1
    exact pow_succ_padicValNat_not_dvd (by omega : n ^ 2 - 1 ≠ 0) h1
  have hv2_even_pow : ∀ {m : ℕ}, 0 < m → 2 ∣ m →
      padicValNat 2 (n ^ m - 1) = a + padicValNat 2 m := by
    intro m hm h2m
    rcases h2m with ⟨q, rfl⟩
    have hq_pos : 0 < q := by omega
    rw [pow_mul, hnsq_eq, lte_two_val (by omega) hu hq_pos,
      padicValNat.mul (by omega) hq_pos.ne', padicValNat_self]
    omega
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have hP1 : P n 1 = n * (n ^ (n - 1) - 1) := by
        have h := P_succ_eq hn 0
        simpa [P, tet] using h
      rw [hP1, padicValNat.mul (by omega) (by
        have : 1 < n ^ (n - 1) := Nat.one_lt_pow (by omega) (by omega)
        omega), padicValNat.eq_zero_of_not_dvd (by omega), zero_add]
      rw [hv2_even_pow (by omega) (by omega)]
      have hv1 : padicValNat 2 (n - 1) = 1 := by
        apply padicValNat_eq_of_eq_mul_not_dvd (q := (n - 1) / 2) <;> omega
      rw [hv1]
      ring
    | succ k' =>
      rw [P_succ_eq hn (k' + 1)]
      have htet_odd : ¬ 2 ∣ tet n (k' + 1 + 1) := by
        have := tet_mod_two hn (show 1 ≤ k' + 1 + 1 by omega)
        omega
      have hP_pos := P_pos hn (k' + 1)
      have hpow_pos : n ^ P n (k' + 1) - 1 ≠ 0 := by
        have : 1 < n ^ P n (k' + 1) := Nat.one_lt_pow hP_pos.ne' (by omega)
        omega
      rw [padicValNat.mul (tet_pos hn _).ne' hpow_pos,
        padicValNat.eq_zero_of_not_dvd htet_odd, zero_add]
      rw [hv2_even_pow hP_pos (two_dvd_P hn (by omega)), ih (by omega)]
      ring

private lemma v2_P_even {n : ℕ} (hn : 2 ≤ n) (heven : n % 2 = 0) {k : ℕ} (hk : 1 ≤ k) :
    padicValNat 2 (P n k) = padicValNat 2 n * tet n (k - 1) := by
  cases k with
  | zero => omega
  | succ k' =>
    rw [P_succ_eq hn k']
    have hP_pos := P_pos hn k'
    have hpow_odd : ¬ 2 ∣ (n ^ P n k' - 1) := by
      have h2 : 2 ∣ n ^ P n k' := dvd_pow (Nat.dvd_of_mod_eq_zero heven) hP_pos.ne'
      have h1 : 1 ≤ n ^ P n k' := Nat.one_le_pow _ _ (by omega)
      omega
    have hpow_ne : n ^ P n k' - 1 ≠ 0 := by
      have : 1 < n ^ P n k' := Nat.one_lt_pow hP_pos.ne' (by omega)
      omega
    rw [padicValNat.mul (tet_pos hn _).ne' hpow_ne,
      padicValNat.eq_zero_of_not_dvd hpow_odd, add_zero]
    simp only [tet, Nat.add_sub_cancel, padicValNat.pow, mul_comm]

private lemma v5_P_div5 {n : ℕ} (hn : 2 ≤ n) (h5 : n % 5 = 0) {k : ℕ} (hk : 1 ≤ k) :
    padicValNat 5 (P n k) = padicValNat 5 n * tet n (k - 1) := by
  cases k with
  | zero => omega
  | succ k' =>
    rw [P_succ_eq hn k']
    have hP_pos := P_pos hn k'
    have hpow_ndvd : ¬ 5 ∣ (n ^ P n k' - 1) := by
      have h5d : 5 ∣ n ^ P n k' := dvd_pow (Nat.dvd_of_mod_eq_zero h5) hP_pos.ne'
      have h1 : 1 ≤ n ^ P n k' := Nat.one_le_pow _ _ (by omega)
      omega
    have hpow_ne : n ^ P n k' - 1 ≠ 0 := by
      have : 1 < n ^ P n k' := Nat.one_lt_pow hP_pos.ne' (by omega)
      omega
    rw [padicValNat.mul (tet_pos hn _).ne' hpow_ne,
      padicValNat.eq_zero_of_not_dvd hpow_ndvd, add_zero]
    simp only [tet, Nat.add_sub_cancel, padicValNat.pow, mul_comm]

private def ord5 (n : ℕ) : ℕ :=
  if n % 5 = 1 then 1 else if n % 5 = 4 then 2 else 4

private lemma ord5_dvd_four (n : ℕ) : ord5 n ∣ 4 := by
  unfold ord5; split_ifs <;> decide

private lemma ord5_not_dvd_five (n : ℕ) : ¬ 5 ∣ ord5 n := by
  unfold ord5; split_ifs <;> decide

private lemma ord5_pos (n : ℕ) : 0 < ord5 n := by
  unfold ord5; split_ifs <;> omega

private lemma five_dvd_pow_ord5_sub_one {n : ℕ} (hn : 2 ≤ n) (h5 : n % 5 ≠ 0) :
    5 ∣ n ^ ord5 n - 1 := by
  have h : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  have h1 : 1 ≤ n ^ ord5 n := Nat.one_le_pow _ _ (by omega)
  have hmod : n ^ ord5 n % 5 = 1 := by
    rcases h with h | h | h | h <;> simp [ord5, h, Nat.pow_mod]
  omega

private lemma initHeight_eq_v5_add_two {n : ℕ} (hn : 2 ≤ n) (h5 : n % 5 ≠ 0) :
    initHeight n = padicValNat 5 (n ^ ord5 n - 1) + 2 := by
  unfold initHeight ord5
  have hnsq : 4 ≤ n ^ 2 := by nlinarith
  have hn4 : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ (by omega)
  have h : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases h with h | h | h | h
  · simp [h]
  · simp only [h, show ¬ (2 = 1) by omega, show ¬ (2 = 4) by omega, ↓reduceIte, true_or]
    have hfac : n ^ 4 - 1 = (n ^ 2 - 1) * (n ^ 2 + 1) := by
      zify [show 1 ≤ n ^ 2 by omega, hn4]; ring
    have hnd : ¬ 5 ∣ (n ^ 2 - 1) := by
      have : n ^ 2 % 5 = 4 := by simp [Nat.pow_mod, h]
      omega
    rw [hfac, padicValNat.mul (by omega) (by omega),
      padicValNat.eq_zero_of_not_dvd hnd, zero_add]
  · simp only [h, show ¬ (3 = 1) by omega, show ¬ (3 = 2) by omega, show ¬ (3 = 4) by omega,
      ↓reduceIte, or_true]
    have hfac : n ^ 4 - 1 = (n ^ 2 - 1) * (n ^ 2 + 1) := by
      zify [show 1 ≤ n ^ 2 by omega, hn4]; ring
    have hnd : ¬ 5 ∣ (n ^ 2 - 1) := by
      have : n ^ 2 % 5 = 4 := by simp [Nat.pow_mod, h]
      omega
    rw [hfac, padicValNat.mul (by omega) (by omega),
      padicValNat.eq_zero_of_not_dvd hnd, zero_add]
  · simp only [h, show ¬ (4 = 1) by omega, show ¬ (4 = 2) by omega, show ¬ (4 = 3) by omega,
      or_self, ↓reduceIte]
    have hfac : n ^ 2 - 1 = (n - 1) * (n + 1) := by
      zify [show 1 ≤ n by omega, show 1 ≤ n ^ 2 by omega]; ring
    have hnd : ¬ 5 ∣ (n - 1) := by omega
    rw [hfac, padicValNat.mul (by omega) (by omega),
      padicValNat.eq_zero_of_not_dvd hnd, zero_add]

private lemma v5_P_step {n : ℕ} (hn : 2 ≤ n) (h5 : n % 5 ≠ 0) {k : ℕ}
    (he : ord5 n ∣ P n k) :
    padicValNat 5 (P n (k + 1)) = padicValNat 5 (n ^ ord5 n - 1) + padicValNat 5 (P n k) := by
  let e := ord5 n
  let c := padicValNat 5 (n ^ e - 1)
  have h1lt : 1 < n ^ e := Nat.one_lt_pow (ord5_pos n).ne' (by omega)
  have hc : 1 ≤ c := one_le_padicValNat_of_dvd (by omega) (five_dvd_pow_ord5_sub_one hn h5)
  have hdvd : 5 ^ c ∣ n ^ e - 1 := pow_padicValNat_dvd
  let u := (n ^ e - 1) / 5 ^ c
  have hdiv : 5 ^ c * u = n ^ e - 1 := Nat.mul_div_cancel' hdvd
  have hne_eq : n ^ e = 1 + 5 ^ c * u := by omega
  have hu : ¬ 5 ∣ u := by
    intro h5u
    have h1 : 5 ^ (c + 1) ∣ n ^ e - 1 := by
      rcases h5u with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      rw [← hdiv, hr, pow_succ]; ring
    exact pow_succ_padicValNat_not_dvd (by omega : n ^ e - 1 ≠ 0) h1
  rw [P_succ_eq hn k]
  have htet_ndvd : ¬ 5 ∣ tet n (k + 1) := by
    simp only [tet]
    exact fun hd => h5 (Nat.dvd_iff_mod_eq_zero.mp (Nat.prime_five.dvd_of_dvd_pow hd))
  have hP_pos := P_pos hn k
  have hpow_ne : n ^ P n k - 1 ≠ 0 := by
    have : 1 < n ^ P n k := Nat.one_lt_pow hP_pos.ne' (by omega)
    omega
  rw [padicValNat.mul (tet_pos hn _).ne' hpow_ne,
    padicValNat.eq_zero_of_not_dvd htet_ndvd, zero_add]
  rcases he with ⟨q, hq⟩
  have hq_pos : 0 < q := by
    by_contra h0
    have : q = 0 := by omega
    rw [this, mul_zero] at hq
    omega
  rw [hq, pow_mul, hne_eq, lte_five_val hc hu hq_pos,
    padicValNat.mul (ord5_pos n).ne' hq_pos.ne',
    padicValNat.eq_zero_of_not_dvd (ord5_not_dvd_five n), zero_add, ← hne_eq]

private lemma v5_P_one_cases {n : ℕ} (hn : 2 ≤ n) (h5 : n % 5 ≠ 0) :
    let c := padicValNat 5 (n ^ ord5 n - 1)
    (n % 5 = 1 → padicValNat 5 (P n 1) = 2 * c) ∧
    (n % 5 = 4 → n % 2 = 1 → padicValNat 5 (P n 1) = c) ∧
    ((n % 5 = 2 ∨ n % 5 = 3) → n % 4 = 1 → padicValNat 5 (P n 1) = c) ∧
    ((n % 5 = 2 ∨ n % 5 = 3) → n % 4 = 3 → padicValNat 5 (P n 1) = 0) ∧
    (n % 2 = 0 → n % 5 ≠ 1 → padicValNat 5 (P n 1) = 0) := by
  intro c
  have hP1 : P n 1 = n * (n ^ (n - 1) - 1) := by
    have h := P_succ_eq hn 0
    simpa [P, tet] using h
  have hnd5 : ¬ 5 ∣ n := fun hd => h5 (Nat.dvd_iff_mod_eq_zero.mp hd)
  have hpow_ne : n ^ (n - 1) - 1 ≠ 0 := by
    have : 1 < n ^ (n - 1) := Nat.one_lt_pow (by omega) (by omega)
    omega
  have hred : padicValNat 5 (P n 1) = padicValNat 5 (n ^ (n - 1) - 1) := by
    rw [hP1, padicValNat.mul (by omega) hpow_ne, padicValNat.eq_zero_of_not_dvd hnd5, zero_add]
  have hv_of_dvd : ord5 n ∣ n - 1 → padicValNat 5 (P n 1) = c + padicValNat 5 (n - 1) := by
    intro hd
    have h1 := v5_P_step hn h5 (k := 0) (by simpa [P, tet] using hd)
    simpa [P, tet] using h1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hm1
    have he1 : ord5 n = 1 := by simp [ord5, hm1]
    have h := hv_of_dvd (by rw [he1]; exact one_dvd _)
    have hc_eq : c = padicValNat 5 (n - 1) := by simp [c, he1]
    omega
  · intro hm4 hodd
    have he2 : ord5 n = 2 := by simp [ord5, hm4]
    have h := hv_of_dvd (by rw [he2]; omega)
    have hv0 : padicValNat 5 (n - 1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
    omega
  · intro hm23 h41
    have he4 : ord5 n = 4 := by rcases hm23 with h | h <;> simp [ord5, h]
    have h := hv_of_dvd (by rw [he4]; omega)
    have hv0 : padicValNat 5 (n - 1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
    omega
  · intro hm23 h43
    rw [hred]
    apply padicValNat.eq_zero_of_not_dvd
    have hmod : n ^ (n - 1) % 5 = 4 := by
      have h1 : n - 1 = 4 * ((n - 1) / 4) + 2 := by omega
      rw [h1, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
      rcases hm23 with h | h <;> simp [Nat.pow_mod, h]
    have h1 : 1 ≤ n ^ (n - 1) := Nat.one_le_pow _ _ (by omega)
    omega
  · intro hev hne1
    rw [hred]
    apply padicValNat.eq_zero_of_not_dvd
    have h1 : 1 ≤ n ^ (n - 1) := Nat.one_le_pow _ _ (by omega)
    have hmod_ne1 : n ^ (n - 1) % 5 ≠ 1 := by
      have h1' : n - 1 = 4 * ((n - 1) / 4) + (n - 1) % 4 := (Nat.div_add_mod _ _).symm
      have hr : (n - 1) % 4 = 1 ∨ (n - 1) % 4 = 3 := by omega
      rw [h1', pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
      have hm : n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
      rcases hm with hm | hm | hm <;> rcases hr with hr | hr <;> simp [Nat.pow_mod, hm, hr]
    omega

/-! ### Part 4: Growth bounds (for `2 ∣ n` and `5 ∣ n`) -/

private lemma two_mul_lt_two_pow : ∀ m : ℕ, 4 ≤ m → 2 * m < 2 ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ihm =>
    by_cases hm3 : m = 3
    · subst hm3; norm_num
    · have := ihm (by omega); rw [pow_succ]; omega

private lemma tet_ge_four_of_ge4 {n : ℕ} (hn : 4 ≤ n) {j : ℕ} (hj : 1 ≤ j) : 4 ≤ tet n j := by
  cases j with
  | zero => omega
  | succ j' =>
    change 4 ≤ n ^ tet n j'
    have h1 : n ≤ n ^ tet n j' := Nat.le_self_pow (tet_pos (by omega) j').ne' n
    omega

private lemma tet_gt_lin_even {n c : ℕ} (hn : 4 ≤ n) (hc : 5 ^ c ≤ n ^ 2 + 1) :
    ∀ k : ℕ, 3 ≤ k → (k + 1) * c < tet n (k - 1) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk2 : k = 2
    · subst hk2
      have h5c : 4 * c < 4 * 5 ^ c := by
        have : c < 5 ^ c := Nat.lt_pow_self (by norm_num)
        omega
      have hsq : 4 * (n ^ 2 + 1) ≤ n ^ 4 := by
        have h16 : 16 ≤ n ^ 2 := by nlinarith
        have h1 : 4 * n ^ 2 + 4 ≤ n ^ 2 * n ^ 2 := by nlinarith
        calc 4 * (n ^ 2 + 1) = 4 * n ^ 2 + 4 := by ring
          _ ≤ n ^ 2 * n ^ 2 := h1
          _ = n ^ 4 := by ring
      have hpow : n ^ 4 ≤ n ^ n := Nat.pow_le_pow_right (by omega) hn
      have htet2 : tet n 2 = n ^ n := by simp [tet]
      rw [show 2 + 1 - 1 = 2 by omega, htet2]
      omega
    · have hk3 : 3 ≤ k := by omega
      have hprev := ih hk3
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub]
      have htet_step : tet n (k - 1) + c < tet n k := by
        have hk_eq : k = (k - 1) + 1 := by omega
        conv_rhs => rw [hk_eq, tet]
        have hge4 : 4 ≤ tet n (k - 1) := tet_ge_four_of_ge4 hn (by omega)
        have h2pow := two_mul_lt_two_pow (tet n (k - 1)) hge4
        have hnpow : 2 ^ tet n (k - 1) ≤ n ^ tet n (k - 1) := Nat.pow_le_pow_left (by omega) _
        have hc_lt : c < tet n (k - 1) := by nlinarith
        omega
      nlinarith

private lemma tet_gt_lin_two : ∀ k : ℕ, 3 ≤ k → k - 2 < tet 2 (k - 1) := by
  intro k hk
  have := tet_ge_succ (n := 2) (by omega) (k - 1)
  omega

private lemma tet_gt_lin_div5 {n c : ℕ} (hn : 5 ≤ n) (hc : 2 ^ c ≤ n ^ 2 - 1) :
    ∀ k : ℕ, 3 ≤ k → (k + 1) * c < tet n (k - 1) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk2 : k = 2
    · subst hk2
      have h2c : 4 * c < 4 * 2 ^ c := by
        have : c < 2 ^ c := Nat.lt_pow_self (by norm_num)
        omega
      have hsq : 4 * (n ^ 2 - 1) ≤ n ^ 4 := by
        have h25 : 25 ≤ n ^ 2 := by nlinarith
        have h1 : 4 * n ^ 2 ≤ n ^ 2 * n ^ 2 := by nlinarith
        calc 4 * (n ^ 2 - 1) ≤ 4 * n ^ 2 := by omega
          _ ≤ n ^ 2 * n ^ 2 := h1
          _ = n ^ 4 := by ring
      have hpow : n ^ 4 ≤ n ^ n := Nat.pow_le_pow_right (by omega) (by omega)
      have htet2 : tet n 2 = n ^ n := by simp [tet]
      rw [show 2 + 1 - 1 = 2 by omega, htet2]
      omega
    · have hk3 : 3 ≤ k := by omega
      have hprev := ih hk3
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub]
      have htet_step : tet n (k - 1) + c < tet n k := by
        have hk_eq : k = (k - 1) + 1 := by omega
        conv_rhs => rw [hk_eq, tet]
        have hge4 : 4 ≤ tet n (k - 1) := tet_ge_four_of_ge4 (by omega) (by omega)
        have h2pow := two_mul_lt_two_pow (tet n (k - 1)) hge4
        have hnpow : 2 ^ tet n (k - 1) ≤ n ^ tet n (k - 1) := Nat.pow_le_pow_left (by omega) _
        have hc_lt : c < tet n (k - 1) := by nlinarith
        omega
      nlinarith

/-! ### Part 5: Phase digit characterization and finite `decide` membership lemmas -/

private lemma phaseDigit_eq_five_of_v2_lt_v5 {n k : ℕ} (hn : 2 ≤ n)
    (hlt : padicValNat 2 (P n k) < padicValNat 5 (P n k)) :
    phaseDigit n k = 5 := by
  unfold phaseDigit
  change (10 - (P n k / 10 ^ min (padicValNat 2 (P n k)) (padicValNat 5 (P n k))) % 10) % 10 = 5
  have hmin : min (padicValNat 2 (P n k)) (padicValNat 5 (P n k)) = padicValNat 2 (P n k) :=
    Nat.min_eq_left hlt.le
  rw [hmin]
  set d := padicValNat 2 (P n k)
  have hP0 : P n k ≠ 0 := (P_pos hn k).ne'
  have hd2 : 2 ^ d ∣ P n k := pow_padicValNat_dvd
  have hd5 : 5 ^ (d + 1) ∣ P n k := (padicValNat_dvd_iff_le hP0).mpr hlt
  have hcop : Nat.Coprime (2 ^ d) (5 ^ d) := (by decide : Nat.Coprime 2 5).pow _ _
  have hd10 : 10 ^ d ∣ P n k := by
    rw [ten_pow d]
    exact hcop.mul_dvd_of_dvd_of_dvd hd2 ((pow_dvd_pow 5 (Nat.le_succ d)).trans hd5)
  let q := P n k / 10 ^ d
  have hPeq : P n k = 10 ^ d * q := (Nat.mul_div_cancel' hd10).symm
  have h2nd : ¬ 2 ∣ q := by
    intro h2q
    have h2succ : 2 ^ (d + 1) ∣ P n k := by
      rcases h2q with ⟨r, hr⟩
      refine ⟨5 ^ d * r, ?_⟩
      rw [hPeq, hr, ten_pow d, pow_succ]
      ring
    exact pow_succ_padicValNat_not_dvd hP0 h2succ
  have h5d : 5 ∣ q := by
    have h1 : 5 ^ (d + 1) ∣ 2 ^ d * (5 ^ d * q) := by
      rwa [show 2 ^ d * (5 ^ d * q) = P n k by rw [hPeq, ten_pow d]; ring]
    have hcop' : Nat.Coprime (5 ^ (d + 1)) (2 ^ d) := (by decide : Nat.Coprime 5 2).pow _ _
    have h2 : 5 ^ (d + 1) ∣ 5 ^ d * q := hcop'.dvd_of_dvd_mul_left h1
    rcases h2 with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    have : 5 ^ d * q = 5 ^ d * (5 * r) := by rw [hr, pow_succ]; ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  have hqmod : q % 10 = 5 := by omega
  change (10 - q % 10) % 10 = 5
  rw [hqmod]

private lemma phaseDigit_even_of_v5_lt_v2 {n k : ℕ} (hn : 2 ≤ n)
    (hlt : padicValNat 5 (P n k) < padicValNat 2 (P n k)) :
    let d := padicValNat 5 (P n k)
    phaseDigit n k % 2 = 0 ∧ phaseDigit n k % 5 ≠ 0 ∧
      phaseDigit n k < 10 ∧
      (phaseDigit n k + (P n k / 10 ^ d)) % 5 = 0 := by
  intro d
  have hmin : min (padicValNat 2 (P n k)) (padicValNat 5 (P n k)) = d :=
    Nat.min_eq_right hlt.le
  have hP0 : P n k ≠ 0 := (P_pos hn k).ne'
  have hd5 : 5 ^ d ∣ P n k := pow_padicValNat_dvd
  have hd2 : 2 ^ (d + 1) ∣ P n k := (padicValNat_dvd_iff_le hP0).mpr hlt
  have hcop : Nat.Coprime (2 ^ d) (5 ^ d) := (by decide : Nat.Coprime 2 5).pow _ _
  have hd10 : 10 ^ d ∣ P n k := by
    rw [ten_pow d]
    exact hcop.mul_dvd_of_dvd_of_dvd ((pow_dvd_pow 2 (Nat.le_succ d)).trans hd2) hd5
  let q := P n k / 10 ^ d
  have hPeq : P n k = 10 ^ d * q := (Nat.mul_div_cancel' hd10).symm
  have h5nd : ¬ 5 ∣ q := by
    intro h5q
    have h5succ : 5 ^ (d + 1) ∣ P n k := by
      rcases h5q with ⟨r, hr⟩
      refine ⟨2 ^ d * r, ?_⟩
      rw [hPeq, hr, ten_pow d, pow_succ]
      ring
    exact pow_succ_padicValNat_not_dvd hP0 h5succ
  have h2d : 2 ∣ q := by
    have h1 : 2 ^ (d + 1) ∣ 5 ^ d * (2 ^ d * q) := by
      rwa [show 5 ^ d * (2 ^ d * q) = P n k by rw [hPeq, ten_pow d]; ring]
    have hcop' : Nat.Coprime (2 ^ (d + 1)) (5 ^ d) := (by decide : Nat.Coprime 2 5).pow _ _
    have h2 : 2 ^ (d + 1) ∣ 2 ^ d * q := hcop'.dvd_of_dvd_mul_left h1
    rcases h2 with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    have : 2 ^ d * q = 2 ^ d * (2 * r) := by rw [hr, pow_succ]; ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  have hph : phaseDigit n k = (10 - q % 10) % 10 := by
    unfold phaseDigit
    change (10 - (P n k / 10 ^ min (padicValNat 2 (P n k)) (padicValNat 5 (P n k))) % 10) % 10 = _
    rw [hmin]
  rw [hph]
  omega

private lemma phaseDigit_even_geom_step {n : ℕ} (hn : 2 ≤ n) (h5 : n % 5 ≠ 0) :
    ∃ r : ℕ, r % 5 ≠ 0 ∧ ∀ k : ℕ, 2 ≤ k →
      padicValNat 5 (P n k) < padicValNat 2 (P n k) →
      padicValNat 5 (P n (k + 1)) < padicValNat 2 (P n (k + 1)) →
      phaseDigit n (k + 1) ≡ r * phaseDigit n k [MOD 5] := by
  let e := ord5 n
  let c := padicValNat 5 (n ^ e - 1)
  have h1lt : 1 < n ^ e := Nat.one_lt_pow (ord5_pos n).ne' (by omega)
  have hc : 1 ≤ c := one_le_padicValNat_of_dvd (by omega) (five_dvd_pow_ord5_sub_one hn h5)
  have hdvd : 5 ^ c ∣ n ^ e - 1 := pow_padicValNat_dvd
  let u := (n ^ e - 1) / 5 ^ c
  have hdiv : 5 ^ c * u = n ^ e - 1 := Nat.mul_div_cancel' hdvd
  have hne_eq : n ^ e = 1 + 5 ^ c * u := by omega
  have hu : ¬ 5 ∣ u := by
    intro h5u
    have h1 : 5 ^ (c + 1) ∣ n ^ e - 1 := by
      rcases h5u with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      rw [← hdiv, hr, pow_succ]; ring
    exact pow_succ_padicValNat_not_dvd (by omega : n ^ e - 1 ≠ 0) h1
  have hcop_e2 : Nat.Coprime (e * 2 ^ c) 5 := by
    have he5 : Nat.Coprime e 5 := by
      have := ord5_dvd_four n
      have h45 : Nat.Coprime 4 5 := by decide
      exact h45.coprime_dvd_left this
    exact he5.mul_left ((by decide : Nat.Coprime 2 5).pow_left c)
  have hinv_ex : ∃ inv : ℕ, (e * 2 ^ c) * inv ≡ 1 [MOD 5] := by
    refine ⟨(e * 2 ^ c) ^ 3, ?_⟩
    have hnd : ¬ 5 ∣ e * 2 ^ c := fun hd => by
      have := Nat.dvd_gcd hd (dvd_refl 5)
      rw [hcop_e2.gcd_eq_one] at this
      omega
    have hm : (e * 2 ^ c) % 5 = 1 ∨ (e * 2 ^ c) % 5 = 2 ∨ (e * 2 ^ c) % 5 = 3 ∨ (e * 2 ^ c) % 5 = 4 := by
      omega
    rcases hm with hm | hm | hm | hm <;>
      simp [Nat.ModEq, Nat.mul_mod, Nat.pow_mod, hm]
  rcases hinv_ex with ⟨inv, hinv⟩
  let r := tet n 3 * u * inv
  have hr_ne : r % 5 ≠ 0 := by
    have htet3 : ¬ 5 ∣ tet n 3 := by
      simp only [tet]
      exact fun hd => h5 (Nat.dvd_iff_mod_eq_zero.mp (Nat.prime_five.dvd_of_dvd_pow hd))
    have hinv_nd : ¬ 5 ∣ inv := by
      intro h5i
      rw [Nat.ModEq, Nat.mul_mod, Nat.dvd_iff_mod_eq_zero.mp h5i] at hinv
      simp at hinv
    intro hr0
    have hd : 5 ∣ tet n 3 * u * inv := Nat.dvd_of_mod_eq_zero hr0
    rcases Nat.prime_five.dvd_mul.mp hd with h1 | h1
    · rcases Nat.prime_five.dvd_mul.mp h1 with h2 | h2
      · exact htet3 h2
      · exact hu h2
    · exact hinv_nd h1
  refine ⟨r, hr_ne, fun k hk hlt1 hlt2 => ?_⟩
  have he_dvd : e ∣ P n k := (ord5_dvd_four n).trans (four_dvd_P hn hk)
  let t := padicValNat 5 (P n k)
  have hv5_next : padicValNat 5 (P n (k + 1)) = c + t := v5_P_step hn h5 he_dvd
  have hP_pos := P_pos hn k
  have hP1_pos := P_pos hn (k + 1)
  have hd10_k : 10 ^ t ∣ P n k := by
    rw [ten_pow t]
    exact ((by decide : Nat.Coprime 2 5).pow _ _).mul_dvd_of_dvd_of_dvd
      ((padicValNat_dvd_iff_le hP_pos.ne').mpr hlt1.le) pow_padicValNat_dvd
  have hd10_k1 : 10 ^ (c + t) ∣ P n (k + 1) := by
    rw [ten_pow (c + t)]
    have hlt2' : c + t ≤ padicValNat 2 (P n (k + 1)) := by omega
    exact ((by decide : Nat.Coprime 2 5).pow _ _).mul_dvd_of_dvd_of_dvd
      ((padicValNat_dvd_iff_le hP1_pos.ne').mpr hlt2')
      (by rw [← hv5_next]; exact pow_padicValNat_dvd)
  let Qk := P n k / 10 ^ t
  let Qk1 := P n (k + 1) / 10 ^ (c + t)
  have hPk_eq : P n k = 10 ^ t * Qk := (Nat.mul_div_cancel' hd10_k).symm
  have hPk1_eq : P n (k + 1) = 10 ^ (c + t) * Qk1 := (Nat.mul_div_cancel' hd10_k1).symm
  rcases he_dvd with ⟨m, hm⟩
  have hd5m : 5 ^ t ∣ m := by
    have h1 : 5 ^ t ∣ e * m := by rw [← hm]; exact pow_padicValNat_dvd
    have hcop : Nat.Coprime (5 ^ t) e :=
      ((by decide : Nat.Coprime 5 4).coprime_dvd_right (ord5_dvd_four n)).pow_left t
    exact hcop.dvd_of_dvd_mul_left h1
  let w := m / 5 ^ t
  have hm_eq : m = 5 ^ t * w := (Nat.mul_div_cancel' hd5m).symm
  have hew_eq : e * w = 2 ^ t * Qk := by
    have : 5 ^ t * (e * w) = 5 ^ t * (2 ^ t * Qk) := by
      calc 5 ^ t * (e * w) = e * (5 ^ t * w) := by ring
        _ = P n k := by rw [← hm_eq, ← hm]
        _ = 5 ^ t * (2 ^ t * Qk) := by rw [hPk_eq, ten_pow t]; ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  obtain ⟨q, hq_eq, hq_mod⟩ := lte_five_exists hc t w
  have hpow_sub : n ^ P n k - 1 = 5 ^ (c + t) * q := by
    rw [hm, hm_eq, pow_mul, hne_eq, hq_eq]
    omega
  have hPk1_eq2 : P n (k + 1) = 5 ^ (c + t) * (tet n (k + 1) * q) := by
    rw [P_succ_eq hn k, hpow_sub]
    ring
  have hrel : 2 ^ (c + t) * Qk1 = tet n (k + 1) * q := by
    have : 5 ^ (c + t) * (2 ^ (c + t) * Qk1) = 5 ^ (c + t) * (tet n (k + 1) * q) := by
      calc 5 ^ (c + t) * (2 ^ (c + t) * Qk1)
          = 10 ^ (c + t) * Qk1 := by rw [ten_pow (c + t)]; ring
        _ = P n (k + 1) := hPk1_eq.symm
        _ = 5 ^ (c + t) * (tet n (k + 1) * q) := hPk1_eq2
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  have hQ_mod : Qk1 ≡ r * Qk [MOD 5] := by
    have hstep1 : e * 2 ^ (c + t) * Qk1 ≡ e * (tet n (k + 1) * (u * w)) [MOD 5] := by
      rw [mul_assoc, hrel]
      exact (hq_mod.mul_left (tet n (k + 1))).mul_left e
    have hstep2 : e * (tet n (k + 1) * (u * w)) ≡ tet n 3 * u * (2 ^ t * Qk) [MOD 5] := by
      have hconst : tet n (k + 1) ≡ tet n 3 [MOD 5] := tet_mod_five_const hn h5 hk
      have hre : e * (tet n (k + 1) * (u * w)) = tet n (k + 1) * u * (e * w) := by ring
      rw [hre, hew_eq]
      exact (hconst.mul_right u).mul_right (2 ^ t * Qk)
    have hstep3 : 2 ^ t * ((e * 2 ^ c) * Qk1) ≡ 2 ^ t * (tet n 3 * u * Qk) [MOD 5] := by
      have h1 : 2 ^ t * ((e * 2 ^ c) * Qk1) = e * 2 ^ (c + t) * Qk1 := by rw [pow_add]; ring
      have h2 : 2 ^ t * (tet n 3 * u * Qk) = tet n 3 * u * (2 ^ t * Qk) := by ring
      rw [h1, h2]
      exact hstep1.trans hstep2
    have hstep4 : (e * 2 ^ c) * Qk1 ≡ tet n 3 * u * Qk [MOD 5] :=
      Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 5 2).pow_right t) hstep3
    have hstep5 : (e * 2 ^ c) * inv * Qk1 ≡ r * Qk [MOD 5] := by
      have h1 : (e * 2 ^ c) * inv * Qk1 = inv * ((e * 2 ^ c) * Qk1) := by ring
      have h2 : r * Qk = inv * (tet n 3 * u * Qk) := by dsimp [r]; ring
      rw [h1, h2]
      exact hstep4.mul_left inv
    have hstep6 : Qk1 ≡ (e * 2 ^ c) * inv * Qk1 [MOD 5] := by
      simpa using (hinv.symm.mul_right Qk1)
    exact hstep6.trans hstep5
  have hph1 := (phaseDigit_even_of_v5_lt_v2 hn hlt1).2.2.2
  have hph2 := (phaseDigit_even_of_v5_lt_v2 hn hlt2).2.2.2
  rw [hv5_next] at hph2
  change (phaseDigit n k + Qk) % 5 = 0 at hph1
  change (phaseDigit n (k + 1) + Qk1) % 5 = 0 at hph2
  rw [Nat.ModEq] at hQ_mod ⊢
  have hmul : (r * (phaseDigit n k + Qk)) % 5 = 0 := by rw [Nat.mul_mod, hph1]; simp
  rw [mul_add, Nat.add_mod] at hmul
  omega

private def evenStep (r x : ℕ) : ℕ :=
  let y := (r * x) % 5
  if y % 2 = 0 then y else y + 5

private lemma eq_evenStep_of_even_mod5 {r x z : ℕ}
    (hz2 : z % 2 = 0) (hzlt : z < 10) (hmod : z % 5 = (r * x) % 5) :
    z = evenStep r x := by
  unfold evenStep
  dsimp only
  split_ifs <;> omega

def evenOutputs : Finset ℤ :=
  {2, 4, 6, 8, 28, 46, 64, 82, 2486, 2684, 4268, 4862, 6248, 6842, 8426, 8624}

def oddOutput (m r : ℕ) : ℤ :=
  compressDigits
    ((10 - m ^ r % 10) % 10)
    ((10 - m ^ (r + 1) % 10) % 10)
    ((10 - m ^ (r + 2) % 10) % 10)
    ((10 - m ^ (r + 3) % 10) % 10)

def EqualValuationOutput (n : ℕ) (x : ℤ) : Prop :=
  ∃ a m : ℕ, 2 ≤ a ∧ m % 2 = 1 ∧ m % 5 ≠ 0 ∧
    n = 1 + 10 ^ a * m ∧ x = oddOutput (m % 10) ((a + 3) % 4)

private lemma compressDigits_even_geom_mem :
    ∀ (s1 : Fin 10) (r : Fin 5),
      s1.val % 2 = 0 → s1.val % 5 ≠ 0 → r.val ≠ 0 →
      (compressDigits s1.val (evenStep r.val s1.val)
        (evenStep r.val (evenStep r.val s1.val))
        (evenStep r.val (evenStep r.val (evenStep r.val s1.val))) : ℤ) ∈ evenOutputs := by
  decide

private lemma case_all_five {n : ℕ} (hn : 2 ≤ n) (h10 : n % 10 ≠ 0)
    (hlt : ∀ j : ℕ, j < 4 → padicValNat 2 (P n (initHeight n + j)) < padicValNat 5 (P n (initHeight n + j))) :
    a376446 n = 5 := by
  unfold a376446
  rw [if_neg h10]
  have h0 : phaseDigit n (initHeight n) = 5 := phaseDigit_eq_five_of_v2_lt_v5 hn (hlt 0 (by omega))
  have h1 : phaseDigit n (initHeight n + 1) = 5 := phaseDigit_eq_five_of_v2_lt_v5 hn (hlt 1 (by omega))
  have h2 : phaseDigit n (initHeight n + 2) = 5 := phaseDigit_eq_five_of_v2_lt_v5 hn (hlt 2 (by omega))
  have h3 : phaseDigit n (initHeight n + 3) = 5 := phaseDigit_eq_five_of_v2_lt_v5 hn (hlt 3 (by omega))
  simp only [h0, h1, h2, h3]
  decide

private lemma case_all_even {n : ℕ} (hn : 2 ≤ n) (h10 : n % 10 ≠ 0) (h5 : n % 5 ≠ 0)
    (hb : 2 ≤ initHeight n)
    (hlt : ∀ j : ℕ, j < 4 → padicValNat 5 (P n (initHeight n + j)) < padicValNat 2 (P n (initHeight n + j))) :
    a376446 n ∈ evenOutputs := by
  unfold a376446
  rw [if_neg h10]
  dsimp only
  obtain ⟨r, hr_ne, hgeom⟩ := phaseDigit_even_geom_step hn h5
  have h0 := phaseDigit_even_of_v5_lt_v2 hn (hlt 0 (by omega))
  have h1 := phaseDigit_even_of_v5_lt_v2 hn (hlt 1 (by omega))
  have h2 := phaseDigit_even_of_v5_lt_v2 hn (hlt 2 (by omega))
  have h3 := phaseDigit_even_of_v5_lt_v2 hn (hlt 3 (by omega))
  have hg01 := hgeom (initHeight n) hb (hlt 0 (by omega)) (hlt 1 (by omega))
  have hg12 := hgeom (initHeight n + 1) (by omega) (hlt 1 (by omega)) (hlt 2 (by omega))
  have hg23 := hgeom (initHeight n + 2) (by omega) (hlt 2 (by omega)) (hlt 3 (by omega))
  dsimp only at h0 h1 h2 h3
  let r5 : Fin 5 := ⟨r % 5, Nat.mod_lt r (by omega)⟩
  have hmod_r : ∀ x : ℕ, (r * x) % 5 = (r5.val * x) % 5 := fun x => by
    dsimp only [r5]
    simp [Nat.mul_mod]
  have hs1 : phaseDigit n (initHeight n + 1) = evenStep r5.val (phaseDigit n (initHeight n)) :=
    eq_evenStep_of_even_mod5 h1.1 h1.2.2.1 (by rw [Nat.ModEq] at hg01; rw [hg01, hmod_r])
  have hs2 : phaseDigit n (initHeight n + 2) =
      evenStep r5.val (evenStep r5.val (phaseDigit n (initHeight n))) := by
    rw [← hs1]
    exact eq_evenStep_of_even_mod5 h2.1 h2.2.2.1 (by rw [Nat.ModEq] at hg12; rw [hg12, hmod_r])
  have hs3 : phaseDigit n (initHeight n + 3) =
      evenStep r5.val (evenStep r5.val (evenStep r5.val (phaseDigit n (initHeight n)))) := by
    rw [← hs2]
    exact eq_evenStep_of_even_mod5 h3.1 h3.2.2.1 (by rw [Nat.ModEq] at hg23; rw [hg23, hmod_r])
  rw [hs1, hs2, hs3]
  exact compressDigits_even_geom_mem
    ⟨phaseDigit n (initHeight n), h0.2.2.1⟩ r5 h0.1 h0.2.1 hr_ne

private lemma case_odd_eq {n : ℕ} (hn : 2 ≤ n) (h4 : n % 4 = 1) (h5 : n % 5 = 1)
    (heq_val : padicValNat 2 (n - 1) = padicValNat 5 (n - 1)) :
    EqualValuationOutput n (a376446 n) := by
  have h10 : n % 10 ≠ 0 := by omega
  let a := padicValNat 2 (n - 1)
  have ha : 2 ≤ a := by
    have hd4 : 2 ^ 2 ∣ n - 1 := by omega
    exact (padicValNat_dvd_iff_le (by omega : n - 1 ≠ 0)).mp hd4
  have hd2 : 2 ^ a ∣ n - 1 := pow_padicValNat_dvd
  have hd5 : 5 ^ a ∣ n - 1 := by rw [show a = padicValNat 5 (n - 1) from heq_val]; exact pow_padicValNat_dvd
  have hd10 : 10 ^ a ∣ n - 1 := by
    rw [ten_pow a]
    exact ((by decide : Nat.Coprime 2 5).pow _ _).mul_dvd_of_dvd_of_dvd hd2 hd5
  let m := (n - 1) / 10 ^ a
  have hdiv : 10 ^ a * m = n - 1 := Nat.mul_div_cancel' hd10
  have hn_eq : n = 1 + 10 ^ a * m := by omega
  have hm2 : m % 2 = 1 := by
    by_contra h2
    have h2m : 2 ∣ m := by omega
    rcases h2m with ⟨r, hr⟩
    have h1 : 2 ^ (a + 1) ∣ n - 1 := by
      refine ⟨5 ^ a * r, ?_⟩
      rw [← hdiv, hr, ten_pow a, pow_succ]
      ring
    exact pow_succ_padicValNat_not_dvd (by omega : n - 1 ≠ 0) h1
  have hm5 : m % 5 ≠ 0 := by
    intro h5m
    have h5d : 5 ∣ m := Nat.dvd_of_mod_eq_zero h5m
    rcases h5d with ⟨r, hr⟩
    have h1 : 5 ^ (a + 1) ∣ n - 1 := by
      refine ⟨2 ^ a * r, ?_⟩
      rw [← hdiv, hr, ten_pow a, pow_succ]
      ring
    rw [show a = padicValNat 5 (n - 1) from heq_val] at h1
    exact pow_succ_padicValNat_not_dvd (by omega : n - 1 ≠ 0) h1
  have hP_ten : ∀ k : ℕ, 1 ≤ k →
      ∃ q, P n k = 10 ^ ((k + 1) * a) * q ∧ q ≡ m ^ (k + 1) [MOD 10] := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero =>
        have hP1 : P n 1 = n * (n ^ (n - 1) - 1) := by
          have h := P_succ_eq hn 0
          simpa [P, tet] using h
        obtain ⟨q, hq_eq, hq_mod⟩ := lte_ten_exists ha a m
        have hpow_sub : n ^ (n - 1) - 1 = 10 ^ (a + a) * q := by
          rw [← hdiv]; conv_lhs => rw [hn_eq]
          rw [hq_eq]; omega
        refine ⟨n * q, ?_, ?_⟩
        · rw [hP1, hpow_sub, show (1 + 1) * a = a + a by ring]; ring
        · have hn10 : n ≡ 1 [MOD 10] := by
            have : 10 ∣ 10 ^ a := dvd_pow_self 10 (by omega)
            rw [hn_eq]; rcases this with ⟨r, hr⟩; rw [hr]; simp [Nat.ModEq, Nat.mul_assoc]
          have h1 : n * q ≡ 1 * (m * m) [MOD 10] := hn10.mul hq_mod
          simpa [pow_two] using h1
      | succ k' =>
        rcases ih (by omega) with ⟨q, hq_eq, hq_mod⟩
        obtain ⟨q', hq'_eq, hq'_mod⟩ := lte_ten_exists ha ((k' + 2) * a) q
        have hpow_sub : n ^ P n (k' + 1) - 1 = 10 ^ (a + (k' + 2) * a) * q' := by
          rw [hq_eq]; conv_lhs => rw [hn_eq]
          rw [hq'_eq]; omega
        refine ⟨tet n (k' + 2) * q', ?_, ?_⟩
        · rw [P_succ_eq hn (k' + 1), hpow_sub, show (k' + 1 + 1 + 1) * a = a + (k' + 2) * a by ring]
          ring
        · have htet10 : tet n (k' + 2) ≡ 1 [MOD 10] := by
            change n ^ tet n (k' + 1) ≡ 1 [MOD 10]
            have hn10 : n ≡ 1 [MOD 10] := by
              have : 10 ∣ 10 ^ a := dvd_pow_self 10 (by omega)
              rw [hn_eq]; rcases this with ⟨r, hr⟩; rw [hr]; simp [Nat.ModEq, Nat.mul_assoc]
            simpa using hn10.pow (tet n (k' + 1))
          have h1 : tet n (k' + 2) * q' ≡ 1 * (m * q) [MOD 10] := htet10.mul hq'_mod
          have h2 : m * q ≡ m * m ^ (k' + 2) [MOD 10] := hq_mod.mul_left m
          have h3 : m * m ^ (k' + 2) = m ^ (k' + 1 + 1 + 1) := by
            rw [← pow_succ']
          rw [h3] at h2
          simpa using h1.trans (by simpa using h2)
  have hph : ∀ k : ℕ, 1 ≤ k → phaseDigit n k = (10 - (m ^ (k + 1)) % 10) % 10 := by
    intro k hk
    rcases hP_ten k hk with ⟨q, hq_eq, hq_mod⟩
    have hv2 : padicValNat 2 (P n k) = (k + 1) * a := v2_P_odd_one_mod4 hn h4 k hk
    have hv5 : padicValNat 5 (P n k) = (k + 1) * a := by
      have hq5 : ¬ 5 ∣ q := by
        intro h5q
        have h0 : m ^ (k + 1) % 5 = 0 := by
          have := hq_mod.symm
          rw [Nat.ModEq] at this
          omega
        have : 5 ∣ m ^ (k + 1) := Nat.dvd_of_mod_eq_zero h0
        exact hm5 (Nat.dvd_iff_mod_eq_zero.mp (Nat.prime_five.dvd_of_dvd_pow this))
      rw [hq_eq, ten_pow ((k + 1) * a)]
      have hne1 : 2 ^ ((k + 1) * a) ≠ 0 := by positivity
      have hne2 : 5 ^ ((k + 1) * a) ≠ 0 := by positivity
      have hq0 : q ≠ 0 := fun h0 => hq5 (h0 ▸ dvd_zero 5)
      rw [mul_assoc, padicValNat.mul hne1 (mul_ne_zero hne2 hq0),
        padicValNat.mul hne2 hq0, padicValNat.pow,
        padicValNat.eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 2), mul_zero, zero_add,
        padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hq5, add_zero]
    unfold phaseDigit
    change (10 - (P n k / 10 ^ min (padicValNat 2 (P n k)) (padicValNat 5 (P n k))) % 10) % 10 = _
    rw [hv2, hv5, min_self, hq_eq, Nat.mul_div_cancel_left q (by positivity)]
    rw [Nat.ModEq] at hq_mod
    rw [hq_mod]
  have hm_pow4 : ∀ t : ℕ, m ^ t % 10 = (m % 10) ^ (t % 4) % 10 := by
    intro t
    have h4m : (m % 10) ^ 4 % 10 = 1 := by
      have hm_cases : m % 10 = 1 ∨ m % 10 = 3 ∨ m % 10 = 7 ∨ m % 10 = 9 := by omega
      rcases hm_cases with h | h | h | h <;> simp [h]
    rw [Nat.pow_mod]
    conv_lhs => rw [← Nat.div_add_mod t 4]
    rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, h4m]
    simp
  have hm_shift : ∀ (b j : ℕ), m ^ (b + 1 + j) % 10 = (m % 10) ^ ((b + 1) % 4 + j) % 10 := by
    intro b j
    rw [hm_pow4 (b + 1 + j)]
    have hpow_red : ∀ x : ℕ, (m % 10) ^ x % 10 = (m % 10) ^ (x % 4) % 10 := by
      intro x
      have h4m : (m % 10) ^ 4 % 10 = 1 := by
        have hm_cases : m % 10 = 1 ∨ m % 10 = 3 ∨ m % 10 = 7 ∨ m % 10 = 9 := by omega
        rcases hm_cases with h | h | h | h <;> simp [h]
      conv_lhs => rw [← Nat.div_add_mod x 4]
      rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, h4m]
      simp
    rw [hpow_red ((b + 1) % 4 + j)]
    congr 2
    omega
  refine ⟨a, m, ha, hm2, hm5, hn_eq, ?_⟩
  unfold a376446
  rw [if_neg h10]
  dsimp only
  have hb : 1 ≤ initHeight n := by
    rw [initHeight_eq_v5_add_two hn (by omega)]; omega
  have h0 := hph (initHeight n) hb
  have h1 := hph (initHeight n + 1) (by omega)
  have h2 := hph (initHeight n + 2) (by omega)
  have h3 := hph (initHeight n + 3) (by omega)
  rw [h0, h1, h2, h3]
  rw [show initHeight n + 1 = initHeight n + 1 + 0 by omega, hm_shift (initHeight n) 0,
      show initHeight n + 1 + 1 = initHeight n + 1 + 1 by rfl, hm_shift (initHeight n) 1,
      show initHeight n + 2 + 1 = initHeight n + 1 + 2 by omega, hm_shift (initHeight n) 2,
      show initHeight n + 3 + 1 = initHeight n + 1 + 3 by omega, hm_shift (initHeight n) 3]
  have hheight : initHeight n + 1 = a + 3 := by
    simp [initHeight, h5, a, heq_val, Nat.add_assoc]
  rw [hheight]
  rfl

/-! ### Part 6: Assemble all cases for `n >= 2`, `n % 10 ≠ 0` -/

theorem classify (n : ℕ) (hn : 2 ≤ n) (h10 : n % 10 ≠ 0) :
    a376446 n ∈ evenOutputs ∨ a376446 n = 5 ∨ EqualValuationOutput n (a376446 n) := by
  by_cases h5 : n % 5 = 0
  · have hodd : n % 2 = 1 := by omega
    have hn5 : 5 ≤ n := by omega
    have hnsq_ge25 : 25 ≤ n ^ 2 := by nlinarith
    have hb_eq : initHeight n = padicValNat 2 (n ^ 2 - 1) + 1 := by
      unfold initHeight
      simp [h5]
    have hv2_ge3 : 3 ≤ padicValNat 2 (n ^ 2 - 1) := by
      have hd8 : 2 ^ 3 ∣ n ^ 2 - 1 := by
        have h8 : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
        rcases h8 with h | h | h | h
        · have : n ^ 2 % 8 = 1 := by simp [Nat.pow_mod, h]
          omega
        · have : n ^ 2 % 8 = 1 := by simp [Nat.pow_mod, h]
          omega
        · have : n ^ 2 % 8 = 1 := by simp [Nat.pow_mod, h]
          omega
        · have : n ^ 2 % 8 = 1 := by simp [Nat.pow_mod, h]
          omega
      exact (padicValNat_dvd_iff_le (by omega : n ^ 2 - 1 ≠ 0)).mp hd8
    have hc_le : 2 ^ padicValNat 2 (n ^ 2 - 1) ≤ n ^ 2 - 1 :=
      Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    have hv5_n : 1 ≤ padicValNat 5 n :=
      one_le_padicValNat_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h5)
    refine Or.inr (Or.inl (case_all_five hn h10 fun j hj => ?_))
    have hk : 3 ≤ initHeight n + j := by omega
    rw [v5_P_div5 hn h5 (by omega)]
    have hgt := tet_gt_lin_div5 hn5 hc_le (initHeight n + j) hk
    have hv2_le : padicValNat 2 (P n (initHeight n + j)) ≤
        (initHeight n + j + 1) * padicValNat 2 (n ^ 2 - 1) := by
      have hfac : n ^ 2 - 1 = (n - 1) * (n + 1) := by
        zify [show 1 ≤ n by omega, show 1 ≤ n ^ 2 by omega]; ring
      have hsum : padicValNat 2 (n ^ 2 - 1) = padicValNat 2 (n - 1) + padicValNat 2 (n + 1) := by
        rw [hfac, padicValNat.mul (by omega) (by omega)]
      have h4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
      rcases h4 with h4 | h4
      · rw [v2_P_odd_one_mod4 hn h4 _ (by omega)]
        exact Nat.mul_le_mul_left _ (by omega)
      · rw [v2_P_odd_three_mod4 hn h4 _ (by omega)]
        have hv1 : 1 ≤ padicValNat 2 (n - 1) :=
          one_le_padicValNat_of_dvd (by omega) (by omega)
        nlinarith
    have hmul : tet n (initHeight n + j - 1) ≤ padicValNat 5 n * tet n (initHeight n + j - 1) :=
      Nat.le_mul_of_pos_left _ hv5_n
    omega
  · set c := padicValNat 5 (n ^ ord5 n - 1)
    have hc : 1 ≤ c := one_le_padicValNat_of_dvd (by
      have : 1 < n ^ ord5 n := Nat.one_lt_pow (ord5_pos n).ne' (by omega)
      omega) (five_dvd_pow_ord5_sub_one hn h5)
    have hb_eq : initHeight n = c + 2 := initHeight_eq_v5_add_two hn h5
    by_cases heven : n % 2 = 0
    · refine Or.inl (case_all_even hn h10 h5 (by omega) fun j hj => ?_)
      have hk : 3 ≤ initHeight n + j := by omega
      rw [v2_P_even hn heven (by omega)]
      have hv2_n : 1 ≤ padicValNat 2 n :=
        one_le_padicValNat_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero heven)
      have hmul : tet n (initHeight n + j - 1) ≤ padicValNat 2 n * tet n (initHeight n + j - 1) :=
        Nat.le_mul_of_pos_left _ hv2_n
      by_cases hn2 : n = 2
      · subst hn2
        have hc1 : c = 1 := by
          have : ord5 2 = 4 := by decide
          simp [c, this]
          apply padicValNat_eq_of_eq_mul_not_dvd (q := 3) <;> decide
        have hv5_2 : ∀ k : ℕ, 3 ≤ k → padicValNat 5 (P 2 k) = k - 2 := by
          intro k hk'
          induction k with
          | zero => omega
          | succ k ih =>
            by_cases hk2 : k = 2
            · subst hk2
              have hP3 : P 2 3 = 65520 := by decide
              rw [hP3]
              apply padicValNat_eq_of_eq_mul_not_dvd (q := 13104) <;> decide
            · rw [v5_P_step (by omega) (by omega)
                ((ord5_dvd_four 2).trans (four_dvd_P (by omega) (by omega)))]
              rw [show padicValNat 5 (2 ^ ord5 2 - 1) = c from rfl, hc1, ih (by omega)]
              omega
        rw [hv5_2 _ hk]
        have := tet_gt_lin_two (initHeight 2 + j) hk
        omega
      · have hn4 : 4 ≤ n := by omega
        have h5c_le : 5 ^ c ≤ n ^ 2 + 1 := by
          have h : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
          have h1 : initHeight n = c + 2 := hb_eq
          unfold initHeight at h1
          have hnsq_ge : n ≤ n ^ 2 := by nlinarith
          rcases h with h | h | h | h
          · simp only [h, ↓reduceIte] at h1
            have hc_eq : c = padicValNat 5 (n - 1) := by omega
            have : 5 ^ c ≤ n - 1 := by rw [hc_eq]; exact Nat.le_of_dvd (by omega) pow_padicValNat_dvd
            omega
          · simp only [h, show ¬ (2 = 1) by omega, true_or, ↓reduceIte] at h1
            have hc_eq : c = padicValNat 5 (n ^ 2 + 1) := by omega
            rw [hc_eq]; exact Nat.le_of_dvd (by omega) pow_padicValNat_dvd
          · simp only [h, show ¬ (3 = 1) by omega, or_true, ↓reduceIte] at h1
            have hc_eq : c = padicValNat 5 (n ^ 2 + 1) := by omega
            rw [hc_eq]; exact Nat.le_of_dvd (by omega) pow_padicValNat_dvd
          · simp only [h, show ¬ (4 = 1) by omega, show ¬ (4 = 2) by omega,
              show ¬ (4 = 3) by omega, or_self, ↓reduceIte] at h1
            have hc_eq : c = padicValNat 5 (n + 1) := by omega
            have : 5 ^ c ≤ n + 1 := by rw [hc_eq]; exact Nat.le_of_dvd (by omega) pow_padicValNat_dvd
            omega
        have hv5_le : ∀ k : ℕ, 2 ≤ k → padicValNat 5 (P n k) ≤ (k + 1) * c := by
          intro k hk'
          induction k with
          | zero => omega
          | succ k ih =>
            by_cases hk1 : k = 1
            · subst hk1
              by_cases hm1 : n % 5 = 1
              · have he1 : ord5 n = 1 := by simp [ord5, hm1]
                rw [v5_P_step hn h5 (by rw [he1]; exact one_dvd _),
                  (v5_P_one_cases hn h5).1 hm1]
                change c + 2 * c ≤ 3 * c
                omega
              · have hv1 : padicValNat 5 (P n 1) = 0 := (v5_P_one_cases hn h5).2.2.2.2 heven hm1
                by_cases hd1 : ord5 n ∣ P n 1
                · rw [v5_P_step hn h5 hd1, hv1]
                  change c + 0 ≤ 3 * c
                  omega
                · have hP2_0 : padicValNat 5 (P n 2) = 0 := by
                    rw [P_succ_eq hn 1]
                    have htet_nd : ¬ 5 ∣ tet n 2 := by
                      simp only [tet]
                      exact fun hd => h5 (Nat.dvd_iff_mod_eq_zero.mp (Nat.prime_five.dvd_of_dvd_pow hd))
                    have hpow_ne : n ^ P n 1 - 1 ≠ 0 := by
                      have : 1 < n ^ P n 1 := Nat.one_lt_pow (P_pos hn 1).ne' (by omega)
                      omega
                    rw [padicValNat.mul (tet_pos hn 2).ne' hpow_ne,
                      padicValNat.eq_zero_of_not_dvd htet_nd, zero_add]
                    apply padicValNat.eq_zero_of_not_dvd
                    have h1le : 1 ≤ n ^ P n 1 := Nat.one_le_pow _ _ (by omega)
                    have h2P1 : 2 ∣ P n 1 := two_dvd_P hn (le_refl 1)
                    have hne4 : n % 5 ≠ 4 := by
                      intro h4; apply hd1; simp only [ord5, h4, show ¬ (4 = 1) by omega, ↓reduceIte]
                      exact h2P1
                    have hm23 : n % 5 = 2 ∨ n % 5 = 3 := by omega
                    have he4 : ord5 n = 4 := by rcases hm23 with h | h <;> simp [ord5, h]
                    rw [he4] at hd1
                    have hmod4 : P n 1 % 4 = 2 := by omega
                    have hpow_mod : n ^ P n 1 % 5 = 4 := by
                      have hdiv : P n 1 = 4 * (P n 1 / 4) + 2 := by omega
                      rw [hdiv, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
                      rcases hm23 with h | h <;> simp [Nat.pow_mod, h]
                    omega
                  rw [hP2_0]; omega
            · rw [v5_P_step hn h5 ((ord5_dvd_four n).trans (four_dvd_P hn (by omega)))]
              have := ih (by omega)
              change c + padicValNat 5 (P n k) ≤ (k + 1 + 1) * c
              nlinarith
        have hgt := tet_gt_lin_even hn4 h5c_le (initHeight n + j) hk
        have hle := hv5_le (initHeight n + j) (by omega)
        omega
    · have hodd : n % 2 = 1 := by omega
      have h4_all : ∀ k : ℕ, 1 ≤ k → ord5 n ∣ P n k := fun k hk =>
        (ord5_dvd_four n).trans (four_dvd_P_of_odd hn hodd hk)
      have hv5_lin : ∀ k : ℕ, 1 ≤ k → padicValNat 5 (P n k) = (k - 1) * c + padicValNat 5 (P n 1) := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ih =>
          cases k with
          | zero => simp
          | succ k' =>
            rw [v5_P_step hn h5 (h4_all (k' + 1) (by omega)), ih (by omega)]
            change c + (k' * c + padicValNat 5 (P n 1)) = (k' + 1) * c + padicValNat 5 (P n 1)
            ring
      have h4_cases : n % 4 = 1 ∨ n % 4 = 3 := by omega
      rcases h4_cases with h41 | h43
      · let a := padicValNat 2 (n - 1)
        have ha : 2 ≤ a :=
          (padicValNat_dvd_iff_le (by omega : n - 1 ≠ 0)).mp (by omega : 2 ^ 2 ∣ n - 1)
        by_cases hm1 : n % 5 = 1
        · have hv5_eq : ∀ k, 1 ≤ k → padicValNat 5 (P n k) = (k + 1) * c := fun k hk => by
            rw [hv5_lin k hk, (v5_P_one_cases hn h5).1 hm1]
            cases k with
            | zero => omega
            | succ m => change m * c + 2 * c = (m + 1 + 1) * c; ring
          have hc_eq : c = padicValNat 5 (n - 1) := by simp [c, ord5, hm1]
          rcases lt_trichotomy a c with hlt | heq | hgt
          · refine Or.inr (Or.inl (case_all_five hn h10 fun j _ => ?_))
            rw [v2_P_odd_one_mod4 hn h41 _ (by omega), hv5_eq _ (by omega)]
            exact Nat.mul_lt_mul_of_pos_left hlt (by omega)
          · exact Or.inr (Or.inr (case_odd_eq hn h41 hm1 (by omega)))
          · refine Or.inl (case_all_even hn h10 h5 (by omega) fun j _ => ?_)
            rw [v2_P_odd_one_mod4 hn h41 _ (by omega), hv5_eq _ (by omega)]
            exact Nat.mul_lt_mul_of_pos_left hgt (by omega)
        · have hv5_eq : ∀ k, 1 ≤ k → padicValNat 5 (P n k) = k * c := fun k hk => by
            rw [hv5_lin k hk]
            have hP1 : padicValNat 5 (P n 1) = c := by
              have hm : n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
              rcases hm with h | h | h
              · exact (v5_P_one_cases hn h5).2.2.1 (Or.inl h) h41
              · exact (v5_P_one_cases hn h5).2.2.1 (Or.inr h) h41
              · exact (v5_P_one_cases hn h5).2.1 h hodd
            rw [hP1]
            cases k with
            | zero => omega
            | succ m => change m * c + c = (m + 1) * c; ring
          by_cases hca : c ≤ a
          · refine Or.inl (case_all_even hn h10 h5 (by omega) fun j _ => ?_)
            rw [v2_P_odd_one_mod4 hn h41 _ (by omega), hv5_eq _ (by omega)]
            change (initHeight n + j) * c < (initHeight n + j + 1) * a
            nlinarith
          · refine Or.inr (Or.inl (case_all_five hn h10 fun j _ => ?_))
            rw [v2_P_odd_one_mod4 hn h41 _ (by omega), hv5_eq _ (by omega)]
            change (initHeight n + j + 1) * a < (initHeight n + j) * c
            nlinarith
      · let a := padicValNat 2 (n + 1)
        have ha : 2 ≤ a :=
          (padicValNat_dvd_iff_le (by omega : n + 1 ≠ 0)).mp (by omega : 2 ^ 2 ∣ n + 1)
        have hm : n % 5 = 1 ∨ n % 5 = 4 ∨ (n % 5 = 2 ∨ n % 5 = 3) := by omega
        rcases hm with hm1 | hm4 | hm23
        · have hv5_eq : ∀ k, 1 ≤ k → padicValNat 5 (P n k) = (k + 1) * c := fun k hk => by
            rw [hv5_lin k hk, (v5_P_one_cases hn h5).1 hm1]
            cases k with
            | zero => omega
            | succ m => change m * c + 2 * c = (m + 1 + 1) * c; ring
          by_cases hac : a ≤ c
          · refine Or.inr (Or.inl (case_all_five hn h10 fun j _ => ?_))
            rw [v2_P_odd_three_mod4 hn h43 _ (by omega), hv5_eq _ (by omega)]
            change (initHeight n + j) * a + 1 < (initHeight n + j + 1) * c
            nlinarith
          · refine Or.inl (case_all_even hn h10 h5 (by omega) fun j _ => ?_)
            rw [v2_P_odd_three_mod4 hn h43 _ (by omega), hv5_eq _ (by omega)]
            change (initHeight n + j + 1) * c < (initHeight n + j) * a + 1
            nlinarith
        · have hv5_eq : ∀ k, 1 ≤ k → padicValNat 5 (P n k) = k * c := fun k hk => by
            rw [hv5_lin k hk, (v5_P_one_cases hn h5).2.1 hm4 hodd]
            cases k with
            | zero => omega
            | succ m => change m * c + c = (m + 1) * c; ring
          by_cases hca : c ≤ a
          · refine Or.inl (case_all_even hn h10 h5 (by omega) fun j _ => ?_)
            rw [v2_P_odd_three_mod4 hn h43 _ (by omega), hv5_eq _ (by omega)]
            change (initHeight n + j) * c < (initHeight n + j) * a + 1
            nlinarith
          · refine Or.inr (Or.inl (case_all_five hn h10 fun j _ => ?_))
            rw [v2_P_odd_three_mod4 hn h43 _ (by omega), hv5_eq _ (by omega)]
            change (initHeight n + j) * a + 1 < (initHeight n + j) * c
            nlinarith
        · have hv5_eq : ∀ k, 1 ≤ k → padicValNat 5 (P n k) = (k - 1) * c := fun k hk => by
            rw [hv5_lin k hk, (v5_P_one_cases hn h5).2.2.2.1 hm23 h43, add_zero]
          by_cases hca : c ≤ a
          · refine Or.inl (case_all_even hn h10 h5 (by omega) fun j _ => ?_)
            rw [v2_P_odd_three_mod4 hn h43 _ (by omega), hv5_eq _ (by omega)]
            change (initHeight n + j - 1) * c < (initHeight n + j) * a + 1
            have hle_sub : (initHeight n + j - 1) * c ≤ (initHeight n + j) * c :=
              Nat.mul_le_mul_right c (by omega)
            nlinarith
          · refine Or.inr (Or.inl (case_all_five hn h10 fun j _ => ?_))
            rw [v2_P_odd_three_mod4 hn h43 _ (by omega), hv5_eq _ (by omega)]
            change (initHeight n + j) * a + 1 < (initHeight n + j - 1) * c
            have hge : c + 2 ≤ initHeight n + j := by omega
            have hsub : (initHeight n + j - 1) * c + c = (initHeight n + j) * c := by
              cases h : initHeight n + j with
              | zero => omega
              | succ m => simp [add_mul]
            nlinarith

end A378421Proof

namespace A378421Proof

open OMA.S_oeis_a378421

/-- The least base representative for an odd output in the residue table. -/
def oddFirst : Finset (ℕ × ℤ) :=
  {(101, 9), (301, 7139), (701, 3179), (901, 19), (3001, 1397),
   (7001, 1793), (9001, 91), (30001, 3971), (70001, 7931),
   (300001, 9713), (700001, 9317)}

private theorem residue_table :
    ∀ (a : Fin 4) (m : Fin 10), m.val % 2 = 1 → m.val % 5 ≠ 0 →
      ∃ p ∈ oddFirst,
        p.2 = oddOutput m.val ((a.val + 3) % 4) ∧
        p.1 ≤ 1 + 10 ^ ((a.val + 2) % 4 + 2) * m.val := by
  decide +kernel

theorem equalValuation_lower {n : ℕ} {x : ℤ} (h : EqualValuationOutput n x) :
    ∃ p ∈ oddFirst, p.2 = x ∧ p.1 ≤ n := by
  rcases h with ⟨a, m, ha, hm2, hm5, hn, hx⟩
  let a4 : Fin 4 := ⟨a % 4, Nat.mod_lt a (by decide)⟩
  let m10 : Fin 10 := ⟨m % 10, Nat.mod_lt m (by decide)⟩
  obtain ⟨p, hp, hpval, hpbase⟩ := residue_table a4 m10 (by dsimp [m10]; omega)
    (by dsimp [m10]; omega)
  refine ⟨p, hp, ?_, ?_⟩
  · rw [hx, hpval]
    have h : ((a4.val + 3) % 4) = (a + 3) % 4 := by dsimp [a4]; omega
    rw [h]
  · have hsmall : (a4.val + 2) % 4 + 2 ≤ a := by dsimp [a4]; omega
    have hpow : 10 ^ ((a4.val + 2) % 4 + 2) ≤ 10 ^ a :=
      Nat.pow_le_pow_right (by decide) hsmall
    exact hpbase.trans (hn ▸ Nat.add_le_add_left (Nat.mul_le_mul hpow (Nat.mod_le _ _)) 1)

end A378421Proof

namespace A378421Proof

open OMA.S_oeis_a378421

/-- Modular exponentiation by repeated squaring. -/
def powerMod (n e m : ℕ) : ℕ :=
  if e = 0 then 1 % m
  else
    let r := powerMod n (e / 2) m
    (r * r * (if e % 2 = 0 then 1 else n)) % m
termination_by e
decreasing_by omega

theorem powerMod_correct (n e m : ℕ) : powerMod n e m = n ^ e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [powerMod]
    split
    · rename_i he
      simp [he]
    · rename_i he
      rw [ih (e / 2) (by omega)]
      have hpow : n ^ e = n ^ (e / 2) * n ^ (e / 2) * (if e % 2 = 0 then 1 else n) := by
        have hd : e = e / 2 + e / 2 + e % 2 := by omega
        conv_lhs => rw [hd, pow_add, pow_add]
        have hdigit : e % 2 = 0 ∨ e % 2 = 1 := by omega
        rcases hdigit with h | h
        · simp [h]
        · simp [h]
      rw [hpow]
      exact (Nat.ModEq.mul (Nat.ModEq.mul (Nat.mod_modEq _ _) (Nat.mod_modEq _ _))
        (Nat.ModEq.refl _))

/-- Evaluate a power tower up to a cutoff, without computing enormous powers. -/
def cappedTower (n limit : ℕ) : ℕ → ℕ
  | 0 => min limit 1
  | h + 1 => min limit (n ^ cappedTower n limit h)

theorem cappedTower_correct (n limit h : ℕ) (hn : 2 ≤ n) :
    cappedTower n limit h = min limit (tet n h) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [cappedTower, ih, tet]
    by_cases ht : tet n h ≤ limit
    · rw [min_eq_right ht]
    · have hpow : limit ≤ n ^ limit := by
        have h2 : limit < 2 ^ limit := Nat.lt_two_pow_self
        exact h2.le.trans (Nat.pow_le_pow_left (by omega) _)
      rw [min_eq_left (by omega : limit ≤ tet n h), min_eq_left hpow,
        min_eq_left (hpow.trans (Nat.pow_le_pow_right (by omega) (by omega)))]

private theorem nonunit_power_mod {n e p k : ℕ} (hp : p ∣ n) :
    n ^ min k e % p ^ k = n ^ e % p ^ k := by
  by_cases h : e ≤ k
  · rw [min_eq_right h]
  · rw [min_eq_left (by omega : k ≤ e), Nat.mod_eq_zero_of_dvd (pow_dvd_pow_of_dvd hp k),
      Nat.mod_eq_zero_of_dvd ((pow_dvd_pow_of_dvd hp k).trans (pow_dvd_pow n (by omega)))]

/-- Tower residues modulo powers of two. -/
def towerTwo (n : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | 0, k + 1 => 1 % 2 ^ (k + 1)
  | h + 1, k + 1 =>
    let e := if n % 2 = 0 then cappedTower n (k + 1) h else towerTwo n h k
    powerMod n e (2 ^ (k + 1))

theorem towerTwo_correct (n h k : ℕ) (hn : 2 ≤ n) :
    towerTwo n h k = tet n h % 2 ^ k := by
  induction h generalizing k with
  | zero => cases k <;> simp [towerTwo, tet]
  | succ h ih =>
    cases k with
    | zero => simp [towerTwo, Nat.mod_one]
    | succ k =>
      rw [towerTwo, powerMod_correct, tet]
      split
      · rename_i hp
        rw [cappedTower_correct n (k + 1) h hn]
        exact nonunit_power_mod (Nat.dvd_of_mod_eq_zero hp)
      · rename_i hp
        rw [ih k]
        have hcop : n.Coprime (2 ^ (k + 1)) :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => hp
            (Nat.mod_eq_zero_of_dvd h))).symm.pow_right _
        have hphi : (2 ^ (k + 1)).totient = 2 ^ k := by
          simp [Nat.totient_prime_pow_succ Nat.prime_two]
        rw [← hphi]
        have hm : 1 < 2 ^ (k + 1) := by
          rw [pow_succ]
          have : 0 < 2 ^ k := by positivity
          omega
        exact (Nat.pow_totient_mod hm hcop).symm

/-- Combine the exponent residues needed for Euler reduction modulo a power of five. -/
def exponentResidue (two five k : ℕ) : ℕ :=
  five + 5 ^ k * ((two + 4 - five % 4) % 4)

private theorem exponentResidue_correct (x k : ℕ) :
    exponentResidue (x % 4) (x % 5 ^ k) k ≡ x [MOD 4 * 5 ^ k] := by
  apply (Nat.modEq_and_modEq_iff_modEq_mul ((by decide : Nat.Coprime 4 5).pow_right _)).mp
  constructor
  · unfold Nat.ModEq exponentResidue
    have hp : 5 ^ k % 4 = 1 := by
      have he : 5 ≡ 1 [MOD 4] := by decide
      simpa [Nat.ModEq] using he.pow k
    rw [Nat.add_mod, Nat.mul_mod, hp, one_mul, Nat.mod_mod]
    omega
  · unfold Nat.ModEq exponentResidue
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_self, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod,
      Nat.mod_mod]

/-- Tower residues modulo powers of five. -/
def towerFive (n : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | 0, k + 1 => 1 % 5 ^ (k + 1)
  | h + 1, k + 1 =>
    let e := if n % 5 = 0 then cappedTower n (k + 1) h
      else exponentResidue (towerTwo n h 2) (towerFive n h k) k
    powerMod n e (5 ^ (k + 1))

theorem towerFive_correct (n h k : ℕ) (hn : 2 ≤ n) :
    towerFive n h k = tet n h % 5 ^ k := by
  induction h generalizing k with
  | zero => cases k <;> simp [towerFive, tet]
  | succ h ih =>
    cases k with
    | zero => simp [towerFive, Nat.mod_one]
    | succ k =>
      rw [towerFive, powerMod_correct, tet]
      split
      · rename_i hp
        rw [cappedTower_correct n (k + 1) h hn]
        exact nonunit_power_mod (Nat.dvd_of_mod_eq_zero hp)
      · rename_i hp
        rw [ih k, towerTwo_correct n h 2 hn]
        have hcop : n.Coprime (5 ^ (k + 1)) :=
          (Nat.prime_five.coprime_iff_not_dvd.mpr (fun h => hp
            (Nat.mod_eq_zero_of_dvd h))).symm.pow_right _
        have hphi : (5 ^ (k + 1)).totient = 4 * 5 ^ k := by
          rw [Nat.totient_prime_pow_succ Nat.prime_five, Nat.mul_comm]
        have hm : 1 < 5 ^ (k + 1) := by
          rw [pow_succ]
          have : 0 < 5 ^ k := by positivity
          omega
        have he := exponentResidue_correct (tet n h) k
        change exponentResidue (tet n h % 4) (tet n h % 5 ^ k) k % (4 * 5 ^ k) =
          tet n h % (4 * 5 ^ k) at he
        change n ^ exponentResidue (tet n h % 4) (tet n h % 5 ^ k) k % 5 ^ (k + 1) =
          n ^ tet n h % 5 ^ (k + 1)
        calc
          _ = n ^ (exponentResidue (tet n h % 4) (tet n h % 5 ^ k) k % (4 * 5 ^ k)) %
              5 ^ (k + 1) := by
                conv_lhs => rw [Nat.pow_totient_mod hm hcop, hphi]
          _ = _ := by
            rw [he]
            conv_rhs => rw [Nat.pow_totient_mod hm hcop, hphi]

end A378421Proof

namespace A378421Proof

open OMA.S_oeis_a378421

private theorem tet_le_succ (n h : ℕ) (hn : 2 ≤ n) : tet n h ≤ tet n (h + 1) := by
  induction h with
  | zero => simpa [tet] using (show 1 ≤ n by omega)
  | succ h ih => exact Nat.pow_le_pow_right (by omega) ih

/-- Check the low digits of the positive tower difference in its two prime-power components. -/
def checksDigit (n h k t : ℕ) : Prop :=
  (towerTwo n h (k + 1) + 10 ^ k * t) % 2 ^ (k + 1) =
    towerTwo n (h + 1) (k + 1) ∧
  (towerFive n h (k + 1) + 10 ^ k * t) % 5 ^ (k + 1) =
    towerFive n (h + 1) (k + 1)

instance (n h k t : ℕ) : Decidable (checksDigit n h k t) := by
  unfold checksDigit
  infer_instance

theorem checksDigit_sound {n h k t : ℕ} (hn : 2 ≤ n)
    (ht : 0 < t) (ht' : t < 10) (hc : checksDigit n h k t) :
    phaseDigit n h = (10 - t) % 10 := by
  let d := tet n (h + 1) - tet n h
  let r := 10 ^ k * t
  have hsum : tet n h + d = tet n (h + 1) := Nat.add_sub_of_le (tet_le_succ n h hn)
  rcases hc with ⟨h2, h5⟩
  rw [towerTwo_correct n h (k + 1) hn, towerTwo_correct n (h + 1) (k + 1) hn,
    Nat.mod_add_mod] at h2
  rw [towerFive_correct n h (k + 1) hn, towerFive_correct n (h + 1) (k + 1) hn,
    Nat.mod_add_mod] at h5
  have hmod2 : r ≡ d [MOD 2 ^ (k + 1)] := by
    apply Nat.ModEq.add_left_cancel' (tet n h)
    simpa only [hsum] using (show tet n h + r ≡ tet n (h + 1) [MOD 2 ^ (k + 1)] from h2)
  have hmod5 : r ≡ d [MOD 5 ^ (k + 1)] := by
    apply Nat.ModEq.add_left_cancel' (tet n h)
    simpa only [hsum] using (show tet n h + r ≡ tet n (h + 1) [MOD 5 ^ (k + 1)] from h5)
  have hmod : d ≡ r [MOD 10 ^ (k + 1)] := by
    rw [show 10 = 2 * 5 by decide, mul_pow]
    exact ((Nat.modEq_and_modEq_iff_modEq_mul
      (((by decide : Nat.Coprime 2 5).pow_left _).pow_right _)).mp ⟨hmod2, hmod5⟩).symm
  have hkpos : 0 < (10 : ℕ) ^ k := by positivity
  have hr : r < 10 ^ (k + 1) := by
    rw [pow_succ]
    exact Nat.mul_lt_mul_of_pos_left ht' hkpos
  have hdmod : d % 10 ^ (k + 1) = r := (show d % 10 ^ (k + 1) = r % 10 ^ (k + 1) from hmod).trans (Nat.mod_eq_of_lt hr)
  have hrpos : 0 < r := Nat.mul_pos hkpos ht
  have hd : d ≠ 0 := by
    intro he
    simp [he] at hdmod
    omega
  have hdk : 10 ^ k ∣ d := (hmod.dvd_iff (pow_dvd_pow 10 (by omega))).mpr (dvd_mul_right _ _)
  have hdk' : ¬10 ^ (k + 1) ∣ d := by
    intro hh
    rw [Nat.mod_eq_zero_of_dvd hh] at hdmod
    omega
  have hval (p : ℕ) [Fact p.Prime] (hp : p ∣ 10) : k ≤ padicValNat p d :=
    (padicValNat_dvd_iff_le hd).mp ((pow_dvd_pow_of_dvd hp _).trans hdk)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hk : min (padicValNat 2 d) (padicValNat 5 d) = k := by
    have h2k := hval 2 (by decide)
    have h5k := hval 5 (by decide)
    by_contra he
    have hh2 : 2 ^ (k + 1) ∣ d := (padicValNat_dvd_iff_le hd).mpr (by omega)
    have hh5 : 5 ^ (k + 1) ∣ d := (padicValNat_dvd_iff_le hd).mpr (by omega)
    apply hdk'
    rw [show 10 = 2 * 5 by decide, mul_pow]
    exact ((by decide : Nat.Coprime 2 5).pow _ _).mul_dvd_of_dvd_of_dvd hh2 hh5
  have hquot : d / 10 ^ k % 10 = t := by
    have he := Nat.mod_add_div d (10 ^ (k + 1))
    rw [hdmod, pow_succ] at he
    have hh : d = 10 ^ k * (t + 10 * (d / (10 ^ k * 10))) := by
      simpa only [r, Nat.mul_add, ← Nat.mul_assoc] using he.symm
    conv_lhs => rw [hh, Nat.mul_div_cancel_left _ hkpos]
    omega
  unfold phaseDigit
  change (10 - d / 10 ^ min (padicValNat 2 d) (padicValNat 5 d) % 10) % 10 = _
  rw [hk, hquot]

end A378421Proof

namespace A378421Proof

open OMA.S_oeis_a378421

theorem checked_phase {n b k0 t0 k1 t1 k2 t2 k3 t3 : ℕ}
    (hn : 2 ≤ n) (h10 : n % 10 ≠ 0) (hb : initHeight n = b)
    (ht0 : 0 < t0 ∧ t0 < 10 ∧ checksDigit n b k0 t0)
    (ht1 : 0 < t1 ∧ t1 < 10 ∧ checksDigit n (b + 1) k1 t1)
    (ht2 : 0 < t2 ∧ t2 < 10 ∧ checksDigit n (b + 2) k2 t2)
    (ht3 : 0 < t3 ∧ t3 < 10 ∧ checksDigit n (b + 3) k3 t3) :
    a376446 n = compressDigits ((10 - t0) % 10) ((10 - t1) % 10)
      ((10 - t2) % 10) ((10 - t3) % 10) := by
  unfold a376446
  rw [if_neg h10, hb]
  dsimp only
  rw [
    (checksDigit_sound hn ht0.1 ht0.2.1 ht0.2.2),
    (checksDigit_sound hn ht1.1 ht1.2.1 ht1.2.2),
    (checksDigit_sound hn ht2.1 ht2.2.1 ht2.2.2),
    (checksDigit_sound hn ht3.1 ht3.2.1 ht3.2.2)]

end A378421Proof

namespace A378421Proof

open OMA.S_oeis_a378421

theorem phase_2 : a376446 2 = 8 := by
  exact checked_phase (n := 2) (b := 3) (k0 := 1) (t0 := 2) (k1 := 2) (t1 := 2) (k2 := 3) (t2 := 2) (k3 := 4) (t3 := 2)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_3 : a376446 3 = 64 := by
  exact checked_phase (n := 3) (b := 3) (k0 := 2) (t0 := 4) (k1 := 3) (t1 := 6) (k2 := 4) (t2 := 4) (k3 := 5) (t3 := 6)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_4 : a376446 4 = 2486 := by
  exact checked_phase (n := 4) (b := 3) (k0 := 2) (t0 := 8) (k1 := 3) (t1 := 6) (k2 := 4) (t2 := 2) (k3 := 5) (t3 := 4)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_5 : a376446 5 = 5 := by
  exact checked_phase (n := 5) (b := 4) (k0 := 10) (t0 := 5) (k1 := 12) (t1 := 5) (k2 := 14) (t2 := 5) (k3 := 16) (t3 := 5)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_6 : a376446 6 = 4268 := by
  exact checked_phase (n := 6) (b := 3) (k0 := 4) (t0 := 6) (k1 := 5) (t1 := 8) (k2 := 6) (t2 := 4) (k3 := 7) (t3 := 2)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_7 : a376446 7 = 8426 := by
  exact checked_phase (n := 7) (b := 4) (k0 := 6) (t0 := 2) (k1 := 8) (t1 := 6) (k2 := 10) (t2 := 8) (k3 := 12) (t3 := 4)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_8 : a376446 8 = 8426 := by
  exact checked_phase (n := 8) (b := 3) (k0 := 2) (t0 := 2) (k1 := 3) (t1 := 6) (k2 := 4) (t2 := 8) (k3 := 5) (t3 := 4)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_9 : a376446 9 = 2 := by
  exact checked_phase (n := 9) (b := 3) (k0 := 3) (t0 := 8) (k1 := 4) (t1 := 8) (k2 := 5) (t2 := 8) (k3 := 6) (t3 := 8)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_10 : a376446 10 = -1 := by
  rw [a376446, if_pos (by decide)]

theorem phase_11 : a376446 11 = 4 := by
  exact checked_phase (n := 11) (b := 3) (k0 := 4) (t0 := 6) (k1 := 5) (t1 := 6) (k2 := 6) (t2 := 6) (k3 := 7) (t3 := 6)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_12 : a376446 12 = 64 := by
  exact checked_phase (n := 12) (b := 3) (k0 := 2) (t0 := 4) (k1 := 3) (t1 := 6) (k2 := 4) (t2 := 4) (k3 := 5) (t3 := 6)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_13 : a376446 13 = 4862 := by
  exact checked_phase (n := 13) (b := 3) (k0 := 3) (t0 := 6) (k1 := 4) (t1 := 2) (k2 := 5) (t2 := 4) (k3 := 6) (t3 := 8)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_14 : a376446 14 = 8 := by
  exact checked_phase (n := 14) (b := 3) (k0 := 2) (t0 := 2) (k1 := 3) (t1 := 2) (k2 := 4) (t2 := 2) (k3 := 5) (t3 := 2)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_15 : a376446 15 = 5 := by
  exact checked_phase (n := 15) (b := 6) (k0 := 25) (t0 := 5) (k1 := 29) (t1 := 5) (k2 := 33) (t2 := 5) (k3 := 37) (t3 := 5)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_16 : a376446 16 = 46 := by
  exact checked_phase (n := 16) (b := 3) (k0 := 4) (t0 := 6) (k1 := 5) (t1 := 4) (k2 := 6) (t2 := 6) (k3 := 7) (t3 := 4)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_17 : a376446 17 = 4 := by
  exact checked_phase (n := 17) (b := 3) (k0 := 3) (t0 := 6) (k1 := 4) (t1 := 6) (k2 := 5) (t2 := 6) (k3 := 6) (t3 := 6)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_18 : a376446 18 = 82 := by
  exact checked_phase (n := 18) (b := 4) (k0 := 4) (t0 := 2) (k1 := 6) (t1 := 8) (k2 := 8) (t2 := 2) (k3 := 10) (t3 := 8)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_19 : a376446 19 = 6248 := by
  exact checked_phase (n := 19) (b := 3) (k0 := 3) (t0 := 4) (k1 := 4) (t1 := 8) (k2 := 5) (t2 := 6) (k3 := 6) (t3 := 2)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_20 : a376446 20 = -1 := by
  rw [a376446, if_pos (by decide)]

theorem phase_21 : a376446 21 = 4862 := by
  exact checked_phase (n := 21) (b := 3) (k0 := 4) (t0 := 6) (k1 := 5) (t1 := 2) (k2 := 6) (t2 := 4) (k3 := 7) (t3 := 8)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_22 : a376446 22 = 6248 := by
  exact checked_phase (n := 22) (b := 3) (k0 := 1) (t0 := 4) (k1 := 2) (t1 := 8) (k2 := 3) (t2 := 6) (k3 := 4) (t3 := 2)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_23 : a376446 23 = 4862 := by
  exact checked_phase (n := 23) (b := 3) (k0 := 2) (t0 := 6) (k1 := 3) (t1 := 2) (k2 := 4) (t2 := 4) (k3 := 5) (t3 := 8)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_24 : a376446 24 = 8 := by
  exact checked_phase (n := 24) (b := 4) (k0 := 6) (t0 := 2) (k1 := 8) (t1 := 2) (k2 := 10) (t2 := 2) (k3 := 12) (t3 := 2)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_25 : a376446 25 = 5 := by
  exact checked_phase (n := 25) (b := 5) (k0 := 18) (t0 := 5) (k1 := 21) (t1 := 5) (k2 := 24) (t2 := 5) (k3 := 27) (t3 := 5)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_26 : a376446 26 = 64 := by
  exact checked_phase (n := 26) (b := 4) (k0 := 10) (t0 := 4) (k1 := 12) (t1 := 6) (k2 := 14) (t2 := 4) (k3 := 16) (t3 := 6)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_27 : a376446 27 = 6842 := by
  exact checked_phase (n := 27) (b := 3) (k0 := 2) (t0 := 4) (k1 := 3) (t1 := 2) (k2 := 4) (t2 := 6) (k3 := 5) (t3 := 8)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_28 : a376446 28 = 8624 := by
  exact checked_phase (n := 28) (b := 3) (k0 := 2) (t0 := 2) (k1 := 3) (t1 := 4) (k2 := 4) (t2 := 8) (k3 := 5) (t3 := 6)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_29 : a376446 29 = 4268 := by
  exact checked_phase (n := 29) (b := 3) (k0 := 3) (t0 := 6) (k1 := 4) (t1 := 8) (k2 := 5) (t2 := 4) (k3 := 6) (t3 := 2)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_30 : a376446 30 = -1 := by
  rw [a376446, if_pos (by decide)]

theorem phase_31 : a376446 31 = 4268 := by
  exact checked_phase (n := 31) (b := 3) (k0 := 4) (t0 := 6) (k1 := 5) (t1 := 8) (k2 := 6) (t2 := 4) (k3 := 7) (t3 := 2)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_32 : a376446 32 = 2684 := by
  exact checked_phase (n := 32) (b := 4) (k0 := 6) (t0 := 8) (k1 := 8) (t1 := 4) (k2 := 10) (t2 := 2) (k3 := 12) (t3 := 6)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_33 : a376446 33 = 28 := by
  exact checked_phase (n := 33) (b := 3) (k0 := 3) (t0 := 8) (k1 := 4) (t1 := 2) (k2 := 5) (t2 := 8) (k3 := 6) (t3 := 2)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_34 : a376446 34 = 82 := by
  exact checked_phase (n := 34) (b := 3) (k0 := 2) (t0 := 2) (k1 := 3) (t1 := 8) (k2 := 4) (t2 := 2) (k3 := 5) (t3 := 8)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_35 : a376446 35 = 5 := by
  exact checked_phase (n := 35) (b := 4) (k0 := 9) (t0 := 5) (k1 := 11) (t1 := 5) (k2 := 13) (t2 := 5) (k3 := 15) (t3 := 5)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_36 : a376446 36 = 4 := by
  exact checked_phase (n := 36) (b := 3) (k0 := 4) (t0 := 6) (k1 := 5) (t1 := 6) (k2 := 6) (t2 := 6) (k3 := 7) (t3 := 6)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_37 : a376446 37 = 8426 := by
  exact checked_phase (n := 37) (b := 3) (k0 := 3) (t0 := 2) (k1 := 4) (t1 := 6) (k2 := 5) (t2 := 8) (k3 := 6) (t3 := 4)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_38 : a376446 38 = 28 := by
  exact checked_phase (n := 38) (b := 3) (k0 := 1) (t0 := 8) (k1 := 2) (t1 := 2) (k2 := 3) (t2 := 8) (k3 := 4) (t3 := 2)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_39 : a376446 39 = 82 := by
  exact checked_phase (n := 39) (b := 3) (k0 := 3) (t0 := 2) (k1 := 4) (t1 := 8) (k2 := 5) (t2 := 2) (k3 := 6) (t3 := 8)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_40 : a376446 40 = -1 := by
  rw [a376446, if_pos (by decide)]

theorem phase_41 : a376446 41 = 46 := by
  exact checked_phase (n := 41) (b := 3) (k0 := 4) (t0 := 6) (k1 := 5) (t1 := 4) (k2 := 6) (t2 := 6) (k3 := 7) (t3 := 4)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_42 : a376446 42 = 4268 := by
  exact checked_phase (n := 42) (b := 3) (k0 := 1) (t0 := 6) (k1 := 2) (t1 := 8) (k2 := 3) (t2 := 4) (k3 := 4) (t3 := 2)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_43 : a376446 43 = 46 := by
  exact checked_phase (n := 43) (b := 4) (k0 := 6) (t0 := 6) (k1 := 8) (t1 := 4) (k2 := 10) (t2 := 6) (k3 := 12) (t3 := 4)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_44 : a376446 44 = 2684 := by
  exact checked_phase (n := 44) (b := 3) (k0 := 2) (t0 := 8) (k1 := 3) (t1 := 4) (k2 := 4) (t2 := 2) (k3 := 5) (t3 := 6)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_45 : a376446 45 = 5 := by
  exact checked_phase (n := 45) (b := 4) (k0 := 10) (t0 := 5) (k1 := 12) (t1 := 5) (k2 := 14) (t2 := 5) (k3 := 16) (t3 := 5)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_46 : a376446 46 = 4862 := by
  exact checked_phase (n := 46) (b := 3) (k0 := 4) (t0 := 6) (k1 := 5) (t1 := 2) (k2 := 6) (t2 := 4) (k3 := 7) (t3 := 8)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_47 : a376446 47 = 4 := by
  exact checked_phase (n := 47) (b := 3) (k0 := 2) (t0 := 6) (k1 := 3) (t1 := 6) (k2 := 4) (t2 := 6) (k3 := 5) (t3 := 6)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_48 : a376446 48 = 2 := by
  exact checked_phase (n := 48) (b := 3) (k0 := 2) (t0 := 8) (k1 := 3) (t1 := 8) (k2 := 4) (t2 := 8) (k3 := 5) (t3 := 8)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_49 : a376446 49 = 2684 := by
  exact checked_phase (n := 49) (b := 4) (k0 := 8) (t0 := 8) (k1 := 10) (t1 := 4) (k2 := 12) (t2 := 2) (k3 := 14) (t3 := 6)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_50 : a376446 50 = -1 := by
  rw [a376446, if_pos (by decide)]

theorem phase_51 : a376446 51 = 5 := by
  exact checked_phase (n := 51) (b := 4) (k0 := 9) (t0 := 5) (k1 := 11) (t1 := 5) (k2 := 13) (t2 := 5) (k3 := 15) (t3 := 5)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_52 : a376446 52 = 6 := by
  exact checked_phase (n := 52) (b := 3) (k0 := 2) (t0 := 4) (k1 := 3) (t1 := 4) (k2 := 4) (t2 := 4) (k3 := 5) (t3 := 4)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_101 : a376446 101 = 9 := by
  exact checked_phase (n := 101) (b := 4) (k0 := 10) (t0 := 1) (k1 := 12) (t1 := 1) (k2 := 14) (t2 := 1) (k3 := 16) (t3 := 1)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_301 : a376446 301 = 7139 := by
  exact checked_phase (n := 301) (b := 4) (k0 := 10) (t0 := 3) (k1 := 12) (t1 := 9) (k2 := 14) (t2 := 7) (k3 := 16) (t3 := 1)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_701 : a376446 701 = 3179 := by
  exact checked_phase (n := 701) (b := 4) (k0 := 10) (t0 := 7) (k1 := 12) (t1 := 9) (k2 := 14) (t2 := 3) (k3 := 16) (t3 := 1)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_901 : a376446 901 = 19 := by
  exact checked_phase (n := 901) (b := 4) (k0 := 10) (t0 := 9) (k1 := 12) (t1 := 1) (k2 := 14) (t2 := 9) (k3 := 16) (t3 := 1)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_3001 : a376446 3001 = 1397 := by
  exact checked_phase (n := 3001) (b := 5) (k0 := 18) (t0 := 9) (k1 := 21) (t1 := 7) (k2 := 24) (t2 := 1) (k3 := 27) (t3 := 3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_7001 : a376446 7001 = 1793 := by
  exact checked_phase (n := 7001) (b := 5) (k0 := 18) (t0 := 9) (k1 := 21) (t1 := 3) (k2 := 24) (t2 := 1) (k3 := 27) (t3 := 7)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_9001 : a376446 9001 = 91 := by
  exact checked_phase (n := 9001) (b := 5) (k0 := 18) (t0 := 1) (k1 := 21) (t1 := 9) (k2 := 24) (t2 := 1) (k3 := 27) (t3 := 9)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_30001 : a376446 30001 = 3971 := by
  exact checked_phase (n := 30001) (b := 6) (k0 := 28) (t0 := 7) (k1 := 32) (t1 := 1) (k2 := 36) (t2 := 3) (k3 := 40) (t3 := 9)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_70001 : a376446 70001 = 7931 := by
  exact checked_phase (n := 70001) (b := 6) (k0 := 28) (t0 := 3) (k1 := 32) (t1 := 1) (k2 := 36) (t2 := 7) (k3 := 40) (t3 := 9)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_300001 : a376446 300001 = 9713 := by
  exact checked_phase (n := 300001) (b := 7) (k0 := 40) (t0 := 1) (k1 := 45) (t1 := 3) (k2 := 50) (t2 := 9) (k3 := 55) (t3 := 7)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem phase_700001 : a376446 700001 = 9317 := by
  exact checked_phase (n := 700001) (b := 7) (k0 := 40) (t0 := 1) (k1 := 45) (t1 := 7) (k2 := 50) (t2 := 9) (k3 := 55) (t3 := 3)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem small_outputs (n : ℕ) (hn : 2 ≤ n) (hsmall : n ≤ 52) (hx : 0 < a376446 n) :
    ∃ p ∈ primaryFirst.toFinset, p.2 = a376446 n ∧ p.1 ≤ n := by
  interval_cases n <;>
    (simp only [phase_2, phase_3, phase_4, phase_5, phase_6, phase_7, phase_8, phase_9, phase_10, phase_11, phase_12, phase_13, phase_14, phase_15, phase_16, phase_17, phase_18, phase_19, phase_20, phase_21, phase_22, phase_23, phase_24, phase_25, phase_26, phase_27, phase_28, phase_29, phase_30, phase_31, phase_32, phase_33, phase_34, phase_35, phase_36, phase_37, phase_38, phase_39, phase_40, phase_41, phase_42, phase_43, phase_44, phase_45, phase_46, phase_47, phase_48, phase_49, phase_50, phase_51, phase_52] at hx ⊢) <;>
    (try contradiction) <;> first | contradiction | omega | decide +kernel

end A378421Proof

namespace A378421Proof

open OMA.S_oeis_a378421

private theorem first_at_iff (f : ℕ → ℤ) (rows : List (ℕ × ℤ))
    (hunique : (rows.map Prod.snd).Nodup)
    (hwitness : ∀ p ∈ rows, 2 ≤ p.1 ∧ 0 < p.2 ∧ f p.1 = p.2)
    (hcover : ∀ n, 2 ≤ n → 0 < f n → ∃ p ∈ rows, p.2 = f n ∧ p.1 ≤ n)
    (n : ℕ) (x : ℤ) : FirstAt f n x ↔ (n, x) ∈ rows := by
  constructor
  · rintro ⟨hn, hx, hval, hmin⟩
    obtain ⟨p, hp, hpval, hpbase⟩ := hcover n hn (hval ▸ hx)
    obtain ⟨hp2, _, hpf⟩ := hwitness p hp
    have heq : p.1 = n := by
      by_contra h
      exact hmin p.1 hp2 (by omega) (hpf.trans (hpval.trans hval))
    have hx' : p.2 = x := hpval.trans hval
    rwa [← heq, ← hx', Prod.eta]
  · intro hp
    obtain ⟨hn, hx, hval⟩ := hwitness (n, x) hp
    refine ⟨hn, hx, hval, ?_⟩
    intro k hk hkn hval'
    obtain ⟨p, hp', hpval, hpbase⟩ := hcover k hk (hval' ▸ hx)
    have hpair : p = (n, x) := List.inj_on_of_nodup_map hunique hp' hp (hpval.trans hval')
    rw [hpair] at hpbase
    exact (Nat.not_lt_of_ge hpbase) hkn

private theorem earlier_even :
    ∀ x ∈ evenOutputs, ∃ p ∈ primaryFirst.toFinset, p.2 = x ∧ p.1 ≤ 52 := by
  decide +kernel

private theorem earlier_primary (n : ℕ) (hn : 2 ≤ n) (hx : 0 < a376446 n) :
    ∃ p ∈ primaryFirst, p.2 = a376446 n ∧ p.1 ≤ n := by
  by_cases hn52 : n ≤ 52
  · obtain ⟨p, hp, hval, hindex⟩ := small_outputs n hn hn52 hx
    exact ⟨p, List.mem_toFinset.mp hp, hval, hindex⟩
  have h10 : n % 10 ≠ 0 := by
    intro h
    rw [a376446, if_pos h] at hx
    omega
  obtain h | h | h := classify n hn h10
  · obtain ⟨p, hp, hval, hindex⟩ := earlier_even _ h
    exact ⟨p, List.mem_toFinset.mp hp, hval, by omega⟩
  · exact ⟨(5, 5), by decide, h.symm, by omega⟩
  · obtain ⟨p, hp, hval, hindex⟩ := equalValuation_lower h
    have hsub : oddFirst ⊆ primaryFirst.toFinset := by decide +kernel
    exact ⟨p, List.mem_toFinset.mp (hsub hp), hval, hindex⟩

private theorem primary_to_combined :
    ∀ p ∈ primaryFirst.toFinset, ∃ q ∈ combinedFirst.toFinset,
      q.2 = p.2 ∧ q.1 ≤ p.1 := by
  decide +kernel

private theorem earlier_combined (n : ℕ) (hn : 2 ≤ n) (hx : 0 < combined n) :
    ∃ p ∈ combinedFirst, p.2 = combined n ∧ p.1 ≤ n := by
  by_cases h10 : n % 10 = 0
  · rw [combined, if_pos h10]
    by_cases he : n = 10
    · subst n
      exact ⟨(10, 1), by decide, by decide +kernel, by decide⟩
    · have hh : 20 ≤ n := by omega
      unfold a377124
      dsimp only
      split
      · exact ⟨(5, 5), by decide, rfl, by omega⟩
      · split
        · exact ⟨(20, 6), by decide, rfl, hh⟩
        · exact ⟨(10, 1), by decide, rfl, by omega⟩
  · rw [combined, if_neg h10] at hx ⊢
    obtain ⟨p, hp, hval, hbase⟩ := earlier_primary n hn hx
    obtain ⟨q, hq, hqval, hqbase⟩ := primary_to_combined p (List.mem_toFinset.mpr hp)
    exact ⟨q, List.mem_toFinset.mp hq, hqval.trans hval, hqbase.trans hbase⟩

private theorem primary_witness :
    ∀ p ∈ primaryFirst, 2 ≤ p.1 ∧ 0 < p.2 ∧ a376446 p.1 = p.2 := by
  intro p hp
  simp only [primaryFirst, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst p

  · exact ⟨by decide, by decide, phase_2⟩

  · exact ⟨by decide, by decide, phase_3⟩

  · exact ⟨by decide, by decide, phase_4⟩

  · exact ⟨by decide, by decide, phase_5⟩

  · exact ⟨by decide, by decide, phase_6⟩

  · exact ⟨by decide, by decide, phase_7⟩

  · exact ⟨by decide, by decide, phase_9⟩

  · exact ⟨by decide, by decide, phase_11⟩

  · exact ⟨by decide, by decide, phase_13⟩

  · exact ⟨by decide, by decide, phase_16⟩

  · exact ⟨by decide, by decide, phase_18⟩

  · exact ⟨by decide, by decide, phase_19⟩

  · exact ⟨by decide, by decide, phase_27⟩

  · exact ⟨by decide, by decide, phase_28⟩

  · exact ⟨by decide, by decide, phase_32⟩

  · exact ⟨by decide, by decide, phase_33⟩

  · exact ⟨by decide, by decide, phase_52⟩

  · exact ⟨by decide, by decide, phase_101⟩

  · exact ⟨by decide, by decide, phase_301⟩

  · exact ⟨by decide, by decide, phase_701⟩

  · exact ⟨by decide, by decide, phase_901⟩

  · exact ⟨by decide, by decide, phase_3001⟩

  · exact ⟨by decide, by decide, phase_7001⟩

  · exact ⟨by decide, by decide, phase_9001⟩

  · exact ⟨by decide, by decide, phase_30001⟩

  · exact ⟨by decide, by decide, phase_70001⟩

  · exact ⟨by decide, by decide, phase_300001⟩

  · exact ⟨by decide, by decide, phase_700001⟩

private theorem combined_witness :
    ∀ p ∈ combinedFirst, 2 ≤ p.1 ∧ 0 < p.2 ∧ combined p.1 = p.2 := by
  intro p hp
  simp only [combinedFirst, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst p

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_2⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_3⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_4⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_5⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_6⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_7⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_9⟩

  · exact ⟨by decide, by decide, by decide +kernel⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_11⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_13⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_16⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_18⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_19⟩

  · exact ⟨by decide, by decide, by decide +kernel⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_27⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_28⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_32⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_33⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_101⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_301⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_701⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_901⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_3001⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_7001⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_9001⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_30001⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_70001⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_300001⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_700001⟩

theorem solution :
    (∀ n x, FirstAt a376446 n x ↔ (n, x) ∈ primaryFirst) ∧
    (∀ n x, FirstAt combined n x ↔ (n, x) ∈ combinedFirst) := by
  exact ⟨first_at_iff _ _ (by decide) primary_witness earlier_primary,
    first_at_iff _ _ (by decide) combined_witness earlier_combined⟩

end A378421Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a378421.main := A378421Proof.solution
