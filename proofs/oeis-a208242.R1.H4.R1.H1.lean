import OMAReductions.R_oeis_a208242_R1_H4_R1

/-!
# Ljunggren's 1943 theorem on square repunits (`oeis-a208242.R1.H4.R1.H1`)

Every square repunit `(b^m - 1)/(b - 1) = y^2` with `b > 1`, `m > 2`, `y > 1` is either
`11111_3 = 121` or `1111_7 = 400`.
-/

namespace A208242.H4Square

open OMA.S_oeis_a208242 Finset

/-! ## Section 1: Fermat's right triangle descent (`x^4 = y^4 + z^2`) -/

private lemma exists_sq_of_mul_eq_sq {a b c : ℕ} (hcop : Nat.Coprime a b) (heq : a * b = c ^ 2) :
    (∃ u : ℕ, a = u ^ 2) ∧ (∃ v : ℕ, b = v ^ 2) := by
  have hu : ∃ u : ℕ, a = u ^ 2 := by
    obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow (by
      change IsUnit (a.gcd b); rw [hcop.gcd_eq_one]; exact isUnit_one) heq
    exact ⟨u, hu⟩
  have hv : ∃ v : ℕ, b = v ^ 2 := by
    obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow (by
      change IsUnit (b.gcd a); rw [hcop.symm.gcd_eq_one]; exact isUnit_one) (mul_comm a b ▸ heq)
    exact ⟨v, hv⟩
  exact ⟨hu, hv⟩

private lemma prim_pyth_even_nat {x y z : ℕ} (hpyth : x ^ 2 + y ^ 2 = z ^ 2)
    (hxpos : 0 < x) (hx : x % 2 = 0) (hy : y % 2 = 1) (hcop : Nat.Coprime x y) :
    ∃ m n : ℕ, 0 < n ∧ n < m ∧ x = 2 * m * n ∧ y = m ^ 2 - n ^ 2 ∧ z = m ^ 2 + n ^ 2 ∧
      Nat.Coprime m n ∧ (m % 2 = 0 ∧ n % 2 = 1 ∨ m % 2 = 1 ∧ n % 2 = 0) := by
  have hpt : PythagoreanTriple (x : ℤ) (y : ℤ) (z : ℤ) := by
    change (x : ℤ) * x + (y : ℤ) * y = (z : ℤ) * z
    exact_mod_cast (by simpa only [sq] using hpyth)
  have hgcd : (x : ℤ).gcd (y : ℤ) = 1 := by
    simpa [Int.gcd_natCast_natCast] using hcop.gcd_eq_one
  obtain ⟨m, n, hform, hmn_gcd, hpar⟩ := hpt.isPrimitiveClassified_of_coprime hgcd
  have hcase : (x : ℤ) = 2 * m * n ∧ (y : ℤ) = m ^ 2 - n ^ 2 := by
    rcases hform with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exfalso
      have hodd : (m ^ 2 - n ^ 2) % 2 = 1 := by
        rcases hpar with ⟨hm, hn⟩ | ⟨hm, hn⟩
        · have hm2 : m ^ 2 % 2 = 0 := by rw [sq, Int.mul_emod, hm]; norm_num
          have hn2 : n ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, hn]; norm_num
          omega
        · have hm2 : m ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, hm]; norm_num
          have hn2 : n ^ 2 % 2 = 0 := by rw [sq, Int.mul_emod, hn]; norm_num
          omega
      omega
    · exact ⟨h1, h2⟩
  let M := m.natAbs
  let N := n.natAbs
  have hM2 : (M : ℤ) ^ 2 = m ^ 2 := Int.natAbs_sq m
  have hN2 : (N : ℤ) ^ 2 = n ^ 2 := Int.natAbs_sq n
  have hcopMN : Nat.Coprime M N := by
    change M.gcd N = 1
    simpa [M, N, Int.gcd] using hmn_gcd
  have hparMN : M % 2 = 0 ∧ N % 2 = 1 ∨ M % 2 = 1 ∧ N % 2 = 0 := by
    have hmabs : (M : ℤ) % 2 = m % 2 := by rcases Int.natAbs_eq m with h | h <;> omega
    have hnabs : (N : ℤ) % 2 = n % 2 := by rcases Int.natAbs_eq n with h | h <;> omega
    rcases hpar with ⟨hm, hn⟩ | ⟨hm, hn⟩
    · left; omega
    · right; omega
  have hxMN : x = 2 * M * N := by
    have h1 := congrArg Int.natAbs hcase.1
    simpa [M, N, Int.natAbs_mul, mul_assoc] using h1
  have hNpos : 0 < N := by
    by_contra! h0
    have hN0 : N = 0 := by omega
    rw [hN0, mul_zero] at hxMN
    omega
  have hNM : N < M := by
    have hy0 : (0 : ℤ) < y := by omega
    have : (N : ℤ) ^ 2 < (M : ℤ) ^ 2 := by linarith [hcase.2, hM2, hN2]
    nlinarith
  have hyMN : y = M ^ 2 - N ^ 2 := by
    have h2 : (y : ℤ) = (M : ℤ) ^ 2 - (N : ℤ) ^ 2 := by rw [hM2, hN2]; exact hcase.2
    have hNle : N ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hNM.le 2
    zify [hNle]
    exact h2
  have hzMN : z = M ^ 2 + N ^ 2 := by
    have hz2 : z ^ 2 = (M ^ 2 + N ^ 2) ^ 2 := by
      have hNle : N ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hNM.le 2
      zify [hNle] at hyMN ⊢
      have hpy : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 = (z : ℤ) ^ 2 := by exact_mod_cast hpyth
      have hxZ : (x : ℤ) = 2 * M * N := by exact_mod_cast hxMN
      nlinarith
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) hz2
  exact ⟨M, N, hNpos, hNM, hxMN, hyMN, hzMN, hcopMN, hparMN⟩

private theorem fermat_diff_fourth :
    ∀ x : ℕ, ∀ y z : ℕ, x % 2 = 1 → y % 2 = 0 → 0 < y → 0 < z →
      Nat.Coprime x y → x ^ 4 ≠ y ^ 4 + z ^ 2 := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro y z hxodd hyeven hypos hzpos hcop heq
    have hzodd : z % 2 = 1 := by
      have hx4 : x ^ 4 % 2 = 1 := by
        rw [show x ^ 4 = (x * x) * (x * x) by ring]
        simp [Nat.mul_mod, hxodd]
      have hy4 : y ^ 4 % 2 = 0 := by
        rw [show y ^ 4 = (y * y) * (y * y) by ring]
        simp [Nat.mul_mod, hyeven]
      have hz2 : z ^ 2 % 2 = 1 := by omega
      rcases Nat.mod_two_eq_zero_or_one z with h | h
      · have : z ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, h]
        omega
      · exact h
    have hpy1 : (y ^ 2) ^ 2 + z ^ 2 = (x ^ 2) ^ 2 := by linarith [heq]
    have hcop1 : Nat.Coprime (y ^ 2) z := by
      by_contra h
      obtain ⟨p, hp, dp1, dp2⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      have dpy : p ∣ y := hp.dvd_of_dvd_pow dp1
      have dpx4 : p ∣ x ^ 4 := heq ▸ dvd_add (dvd_pow dpy (by decide)) (dvd_pow dp2 (by decide))
      have dpx : p ∣ x := hp.dvd_of_dvd_pow dpx4
      exact hp.ne_one (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd dpx dpy))
    have hy2even : y ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, hyeven]
    obtain ⟨m, n, hnpos, hnm, hy2mn, hzmn, hx2mn, hcopmn, hparmn⟩ :=
      prim_pyth_even_nat hpy1 (by positivity) hy2even hzodd hcop1
    obtain ⟨u, v, hupos, hvpos, hueven, hvodd, hy2uv, hx2uv, hcopuv⟩ :
        ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u % 2 = 0 ∧ v % 2 = 1 ∧
          y ^ 2 = 2 * u * v ∧ x ^ 2 = u ^ 2 + v ^ 2 ∧ Nat.Coprime u v := by
      rcases hparmn with ⟨hm, hn⟩ | ⟨hm, hn⟩
      · exact ⟨m, n, by omega, hnpos, hm, hn, hy2mn, hx2mn, hcopmn⟩
      · exact ⟨n, m, hnpos, by omega, hn, hm, by linarith, by linarith, hcopmn.symm⟩
    have hcop2uv : Nat.Coprime (2 * u) v := by
      have h2v : Nat.Coprime 2 v := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      exact h2v.mul_left hcopuv
    obtain ⟨⟨p2, hp2⟩, ⟨q, hq⟩⟩ := exists_sq_of_mul_eq_sq hcop2uv hy2uv.symm
    have hp2even : p2 % 2 = 0 := by
      have : p2 ^ 2 % 2 = 0 := by omega
      rcases Nat.mod_two_eq_zero_or_one p2 with h | h
      · exact h
      · have : p2 ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, h]
        omega
    let p := p2 / 2
    have hu2p : u = 2 * p ^ 2 := by
      have hp2eq : p2 = 2 * p := by omega
      rw [hp2eq] at hp2
      linarith
    have hppos : 0 < p := by
      by_contra! h0
      have : p = 0 := by omega
      rw [this] at hu2p
      omega
    have hqpos : 0 < q := by
      by_contra! h0
      have : q = 0 := by omega
      rw [this] at hq
      omega
    obtain ⟨a, b, hbpos, hba, hu2ab, hvab, hxab, hcopab, hparab⟩ :=
      prim_pyth_even_nat hx2uv.symm hupos hueven hvodd hcopuv
    have habp : a * b = p ^ 2 := by linarith [hu2ab, hu2p]
    obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := exists_sq_of_mul_eq_sq hcopab habp
    have hspos : 0 < s := by
      by_contra! h0
      have : s = 0 := by omega
      rw [this] at hs
      omega
    have hcoprs : Nat.Coprime r s := by
      have h1 : Nat.Coprime (r ^ 2) (s ^ 2) := hr ▸ hs ▸ hcopab
      exact (Nat.coprime_pow_left_iff (by decide : 0 < 2) _ _).mp
        ((Nat.coprime_pow_right_iff (by decide : 0 < 2) _ _).mp h1)
    have hr4 : r ^ 4 = s ^ 4 + q ^ 2 := by
      have hble : b ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left hba.le 2
      have hq2 : q ^ 2 = a ^ 2 - b ^ 2 := hq.symm.trans hvab
      have h1 : a ^ 2 = b ^ 2 + q ^ 2 := by omega
      rw [hr, hs] at h1
      linarith
    have hparrs : r % 2 = 0 ∧ s % 2 = 1 ∨ r % 2 = 1 ∧ s % 2 = 0 := by
      have hr2 : r ^ 2 % 2 = r % 2 := by rcases Nat.mod_two_eq_zero_or_one r with h | h <;> simp [sq, Nat.mul_mod, h]
      have hs2 : s ^ 2 % 2 = s % 2 := by rcases Nat.mod_two_eq_zero_or_one s with h | h <;> simp [sq, Nat.mul_mod, h]
      rw [hr, hs] at hparab
      omega
    have hrodd : r % 2 = 1 ∧ s % 2 = 0 := by
      rcases hparrs with ⟨hre, hso⟩ | h
      · exfalso
        have hr4m : r ^ 4 % 4 = 0 := by
          obtain ⟨k, hk⟩ : ∃ k, r = 2 * k := ⟨r / 2, by omega⟩
          rw [hk, show (2 * k) ^ 4 = 4 * (4 * k ^ 4) by ring]
          omega
        have hs4m : s ^ 4 % 4 = 1 := by
          obtain ⟨k, hk⟩ : ∃ k, s = 2 * k + 1 := ⟨s / 2, by omega⟩
          rw [hk, show (2 * k + 1) ^ 4 = 4 * (4 * k ^ 4 + 8 * k ^ 3 + 6 * k ^ 2 + 2 * k) + 1 by ring]
          omega
        have hq2m : q ^ 2 % 4 = 0 ∨ q ^ 2 % 4 = 1 := by
          have : q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 := by omega
          rcases this with h | h | h | h <;> simp [sq, Nat.mul_mod, h]
        omega
      · exact h
    have hrltx : r < x := by
      have ha1 : r ≤ a := by rw [hr]; exact Nat.le_self_pow (by decide) r
      have ha2 : a ≤ a ^ 2 := Nat.le_self_pow (by decide) a
      have hb2 : 0 < b ^ 2 := pow_pos hbpos 2
      omega
    exact ih r hrltx s q hrodd.1 hrodd.2 hspos hqpos hcoprs hr4

private theorem no_fourth_plus_one_eq_two_sq {X u : ℕ} (hX : 1 < X) (hXodd : X % 2 = 1)
    (heq : X ^ 4 + 1 = 2 * u ^ 2) : False := by
  have hX2mod : X ^ 2 % 8 = 1 := by
    have : X % 8 = 1 ∨ X % 8 = 3 ∨ X % 8 = 5 ∨ X % 8 = 7 := by omega
    rcases this with h | h | h | h <;> simp [sq, Nat.mul_mod, h]
  let A := (X ^ 2 + 1) / 2
  let B := (X ^ 2 - 1) / 2
  have hA2 : 2 * A = X ^ 2 + 1 := by dsimp [A]; omega
  have hB2 : 2 * B = X ^ 2 - 1 := by dsimp [B]; omega
  have hAodd : A % 2 = 1 := by dsimp [A]; omega
  have hBeven : B % 2 = 0 := by dsimp [B]; omega
  have hBpos : 0 < B := by
    have hX2ge : 4 ≤ X ^ 2 := by nlinarith
    omega
  have hupos : 0 < u := by nlinarith
  have hABdiff : A = B + 1 := by omega
  have hcopAB : Nat.Coprime A B := by
    rw [hABdiff]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left B)
  have hsum : A ^ 2 + B ^ 2 = u ^ 2 := by
    have h1 : (2 * A) ^ 2 + (2 * B) ^ 2 = 2 * (X ^ 4 + 1) := by
      rw [hA2, hB2]
      have hX2ge : 1 ≤ X ^ 2 := by nlinarith
      zify [hX2ge]
      ring
    nlinarith [h1, heq]
  have hdiff : B ^ 2 + X ^ 2 = A ^ 2 := by
    have h1 : (2 * B) ^ 2 + 4 * X ^ 2 = (2 * A) ^ 2 := by
      rw [hA2, hB2]
      have hX2ge : 1 ≤ X ^ 2 := by nlinarith
      zify [hX2ge]
      ring
    nlinarith [h1]
  have h4 : A ^ 4 = B ^ 4 + (X * u) ^ 2 := by
    zify at hsum hdiff ⊢
    linear_combination (A ^ 2 + B ^ 2) * (-hdiff) + X ^ 2 * hsum
  exact fermat_diff_fourth A B (X * u) hAodd hBeven hBpos (mul_pos (by omega) hupos) hcopAB h4

/-! ## Section 2: Pell-2 sequence and `B^2 + 1 = 2 u^2, B + 1 = 2 v^2 → B = 7` -/

private def pell2 : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n + 1 => ((pell2 n).1 + 2 * (pell2 n).2, (pell2 n).1 + (pell2 n).2)

private abbrev Q2 (n : ℕ) : ℕ := (pell2 n).1
private abbrev P2 (n : ℕ) : ℕ := (pell2 n).2

private lemma pell2_norm (n : ℕ) :
    ((Q2 n : ℤ) ^ 2 - 2 * (P2 n : ℤ) ^ 2) = (-1 : ℤ) ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    change ((Q2 n + 2 * P2 n : ℕ) : ℤ) ^ 2 - 2 * ((Q2 n + P2 n : ℕ) : ℤ) ^ 2 = (-1) ^ (n + 1)
    push_cast
    rw [pow_succ]
    linear_combination -ih

private lemma Q2_odd (n : ℕ) : Q2 n % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change (Q2 n + 2 * P2 n) % 2 = 1
    omega

private lemma P2_parity (n : ℕ) : P2 n % 2 = n % 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change (Q2 n + P2 n) % 2 = (n + 1) % 2
    have := Q2_odd n
    omega

private lemma coprime_Q2_P2 (n : ℕ) : Nat.Coprime (Q2 n) (P2 n) := by
  by_contra h
  obtain ⟨p, hp, dq, dp⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have h1 : (p : ℤ) ∣ (-1 : ℤ) ^ n := by
    rw [← pell2_norm n]
    have dq' : (p : ℤ) ∣ (Q2 n : ℤ) := Int.natCast_dvd_natCast.mpr dq
    have dp' : (p : ℤ) ∣ (P2 n : ℤ) := Int.natCast_dvd_natCast.mpr dp
    exact dvd_sub (dvd_pow dq' (by decide)) (dvd_mul_of_dvd_right (dvd_pow dp' (by decide)) 2)
  have h2 : p ∣ 1 := by
    have := Int.natAbs_dvd_natAbs.mpr h1
    simpa using this
  exact hp.ne_one (Nat.dvd_one.mp h2)

private lemma coprime_Q2_succ (n : ℕ) : Nat.Coprime (Q2 n) (Q2 (n + 1)) := by
  by_contra h
  obtain ⟨p, hp, dq0, dq1⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have h2p : p ∣ 2 * P2 n := by
    change p ∣ Q2 n + 2 * P2 n at dq1
    exact (Nat.dvd_add_right dq0).mp dq1
  have hp2 : p ≠ 2 := by
    intro he; subst he
    have := Q2_odd n
    obtain ⟨k, hk⟩ := dq0
    omega
  have dp : p ∣ P2 n := (hp.dvd_mul.mp h2p).resolve_left fun h2 =>
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
  exact hp.ne_one (Nat.dvd_one.mp ((coprime_Q2_P2 n).gcd_eq_one ▸ Nat.dvd_gcd dq0 dp))

private lemma coprime_P2_succ (n : ℕ) : Nat.Coprime (P2 n) (P2 (n + 1)) := by
  by_contra h
  obtain ⟨p, hp, dp0, dp1⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have dq : p ∣ Q2 n := by
    change p ∣ Q2 n + P2 n at dp1
    exact (Nat.dvd_add_left dp0).mp dp1
  exact hp.ne_one (Nat.dvd_one.mp ((coprime_Q2_P2 n).gcd_eq_one ▸ Nat.dvd_gcd dq dp0))

private lemma pell2_add (m k : ℕ) :
    Q2 (m + k) = Q2 m * Q2 k + 2 * P2 m * P2 k ∧
    P2 (m + k) = P2 m * Q2 k + Q2 m * P2 k := by
  induction k with
  | zero => simp [Q2, P2, pell2]
  | succ k ih =>
    rw [← Nat.add_assoc]
    change Q2 (m + k) + 2 * P2 (m + k) = Q2 m * (Q2 k + 2 * P2 k) + 2 * P2 m * (Q2 k + P2 k) ∧
      Q2 (m + k) + P2 (m + k) = P2 m * (Q2 k + 2 * P2 k) + Q2 m * (Q2 k + P2 k)
    rw [ih.1, ih.2]
    constructor <;> ring

private lemma pell2_two_mul_add_one (n : ℕ) :
    (Q2 (2 * n + 1) : ℤ) + (-1 : ℤ) ^ n = 2 * (Q2 n : ℤ) * (Q2 (n + 1) : ℤ) ∧
    (Q2 (2 * n + 1) : ℤ) - (-1 : ℤ) ^ n = 4 * (P2 n : ℤ) * (P2 (n + 1) : ℤ) := by
  have hadd := (pell2_add n (n + 1)).1
  rw [show n + (n + 1) = 2 * n + 1 by omega] at hadd
  have hnorm := pell2_norm n
  have h1 : (Q2 n : ℤ) * (Q2 (n + 1) : ℤ) - 2 * (P2 n : ℤ) * (P2 (n + 1) : ℤ) = (-1 : ℤ) ^ n := by
    change (Q2 n : ℤ) * ((Q2 n + 2 * P2 n : ℕ) : ℤ) - 2 * (P2 n : ℤ) * ((Q2 n + P2 n : ℕ) : ℤ) = _
    push_cast
    linear_combination hnorm
  have haddZ : (Q2 (2 * n + 1) : ℤ) = (Q2 n : ℤ) * (Q2 (n + 1) : ℤ) + 2 * (P2 n : ℤ) * (P2 (n + 1) : ℤ) := by
    exact_mod_cast hadd
  constructor <;> linarith

private lemma pell2_neg_classified :
    ∀ B u : ℕ, B ^ 2 + 1 = 2 * u ^ 2 → ∃ n : ℕ, B = Q2 (2 * n + 1) ∧ u = P2 (2 * n + 1) := by
  intro B
  induction B using Nat.strong_induction_on with
  | _ B ih =>
    intro u heq
    have hBpos : 0 < B := by
      by_contra! h0
      have hB0 : B = 0 := by omega
      rw [hB0] at heq
      omega
    by_cases hB1 : B = 1
    · subst hB1
      have hu1 : u = 1 := by nlinarith
      exact ⟨0, rfl, hu1⟩
    · have hBodd : B % 2 = 1 := by
        have : B ^ 2 % 2 = 1 := by omega
        rcases Nat.mod_two_eq_zero_or_one B with h | h
        · have : B ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, h]
          omega
        · exact h
      have hB3 : 3 ≤ B := by omega
      have hB2u : B < 2 * u := by nlinarith
      have h2B3u : 2 * B < 3 * u := by nlinarith
      have h4u3B : 4 * u < 3 * B := by nlinarith
      let B' := 3 * B - 4 * u
      let u' := 3 * u - 2 * B
      have heq' : B' ^ 2 + 1 = 2 * u' ^ 2 := by
        dsimp only [B', u']
        zify [h4u3B.le, h2B3u.le] at heq ⊢
        linear_combination heq
      have hBlt : B' < B := by dsimp [B']; omega
      obtain ⟨n, hBn, hun⟩ := ih B' hBlt u' heq'
      refine ⟨n + 1, ?_, ?_⟩
      · have hstep : Q2 (2 * (n + 1) + 1) = 3 * Q2 (2 * n + 1) + 4 * P2 (2 * n + 1) := by
          rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, (pell2_add (2 * n + 1) 2).1]
          have hq2 : Q2 2 = 3 := rfl
          have hp2 : P2 2 = 2 := rfl
          rw [hq2, hp2]; ring
        rw [hstep, ← hBn, ← hun]
        dsimp [B', u']
        omega
      · have hstep : P2 (2 * (n + 1) + 1) = 2 * Q2 (2 * n + 1) + 3 * P2 (2 * n + 1) := by
          rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, (pell2_add (2 * n + 1) 2).2]
          have hq2 : Q2 2 = 3 := rfl
          have hp2 : P2 2 = 2 := rfl
          rw [hq2, hp2]; ring
        rw [hstep, ← hBn, ← hun]
        dsimp [B', u']
        omega

private lemma Q2_sq_even_zero {m r : ℕ} (heven : Even m) (hsq : Q2 m = r ^ 2) : m = 0 := by
  have hnorm : (r : ℤ) ^ 4 - 2 * (P2 m : ℤ) ^ 2 = 1 := by
    have hn := pell2_norm m
    rw [heven.neg_one_pow, hsq] at hn
    push_cast at hn
    linarith
  have hrodd : r % 2 = 1 := by
    have : r ^ 2 % 2 = 1 := hsq ▸ Q2_odd m
    rcases Nat.mod_two_eq_zero_or_one r with h | h
    · have : r ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, h]
      omega
    · exact h
  have hr2mod : r ^ 2 % 4 = 1 := by
    obtain ⟨k, hk⟩ : ∃ k, r = 2 * k + 1 := ⟨r / 2, by omega⟩
    rw [hk, show (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 by ring]; omega
  have hP2even : P2 m % 2 = 0 := by
    rw [P2_parity]
    obtain ⟨t, rfl⟩ := heven
    omega
  let w := P2 m / 2
  have hPw : P2 m = 2 * w := by omega
  let A := (r ^ 2 - 1) / 4
  let B := (r ^ 2 + 1) / 2
  have hA4 : 4 * A = r ^ 2 - 1 := by dsimp [A]; omega
  have hB2 : 2 * B = r ^ 2 + 1 := by dsimp [B]; omega
  have hAB : A * B = w ^ 2 := by
    have h1 : (4 * A) * (2 * B) = 8 * w ^ 2 := by
      rw [hA4, hB2]
      have hr1 : 1 ≤ r ^ 2 := by nlinarith
      zify [hr1] at hnorm hPw ⊢
      nlinarith
    linarith
  have hcopAB : Nat.Coprime A B := by
    have h2AB : 1 + A * 2 = B := by omega
    rw [← h2AB]
    exact (Nat.coprime_add_mul_left_right A 1 2).mpr (Nat.coprime_one_right A)
  obtain ⟨⟨c, hc⟩, _⟩ := exists_sq_of_mul_eq_sq hcopAB hAB
  have hr2c : r ^ 2 = (2 * c) ^ 2 + 1 := by
    have hr1 : 1 ≤ r ^ 2 := by nlinarith
    rw [hc] at hA4
    rw [show (2 * c) ^ 2 = 4 * c ^ 2 by ring]
    omega
  have hc0 : c = 0 := by
    by_contra hcne
    have hc1 : 1 ≤ c := by omega
    have : (2 * c) ^ 2 < r ^ 2 := by omega
    have hlt : 2 * c < r := by nlinarith
    have hle : 2 * c + 1 ≤ r := by omega
    nlinarith
  have hr1 : r = 1 := by rw [hc0] at hr2c; nlinarith
  have hP0 : P2 m = 0 := by
    rw [hr1] at hnorm
    norm_num at hnorm
    exact hnorm
  cases m with
  | zero => rfl
  | succ k =>
    exfalso
    have hQpos : 0 < Q2 k := by
      have := Q2_odd k
      omega
    change Q2 k + P2 k = 0 at hP0
    omega

private lemma Q2_strict_mono_from_one : ∀ t : ℕ, 1 < t → 1 < Q2 t := by
  intro t ht
  induction t with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => omega
    | succ j =>
      cases j with
      | zero => decide
      | succ i =>
        have h1 := ih (by omega)
        change 1 < Q2 (i + 1 + 1) + 2 * P2 (i + 1 + 1)
        omega

private theorem pell2_system {B u v : ℕ} (hB : 1 < B)
    (h1 : B ^ 2 + 1 = 2 * u ^ 2) (h2 : B + 1 = 2 * v ^ 2) : B = 7 := by
  obtain ⟨n, hBn, _⟩ := pell2_neg_classified B u h1
  rcases Nat.even_or_odd n with heven | hodd
  · have hid := (pell2_two_mul_add_one n).1
    rw [heven.neg_one_pow, ← hBn] at hid
    have hmul : Q2 n * Q2 (n + 1) = v ^ 2 := by
      have h2Z : (B : ℤ) + 1 = 2 * (v : ℤ) ^ 2 := by exact_mod_cast h2
      have : (Q2 n : ℤ) * Q2 (n + 1) = v ^ 2 := by linarith
      exact_mod_cast this
    obtain ⟨⟨r, hr⟩, _⟩ := exists_sq_of_mul_eq_sq (coprime_Q2_succ n) hmul
    have hn0 : n = 0 := Q2_sq_even_zero heven hr
    rw [hn0] at hBn
    change B = 1 at hBn
    omega
  · have hid := (pell2_two_mul_add_one n).2
    rw [hodd.neg_one_pow, ← hBn] at hid
    have hv2 : P2 n * (2 * P2 (n + 1)) = v ^ 2 := by
      have h2Z : (B : ℤ) + 1 = 2 * (v : ℤ) ^ 2 := by exact_mod_cast h2
      have : (P2 n : ℤ) * (2 * P2 (n + 1)) = v ^ 2 := by linarith
      exact_mod_cast this
    have hP2n_odd : P2 n % 2 = 1 := by
      rw [P2_parity]
      obtain ⟨t, rfl⟩ := hodd
      omega
    have hcop_2 : Nat.Coprime (P2 n) (2 * P2 (n + 1)) := by
      have h2p : Nat.Coprime (P2 n) 2 :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
      exact h2p.mul_right (coprime_P2_succ n)
    obtain ⟨_, ⟨s2, hs2⟩⟩ := exists_sq_of_mul_eq_sq hcop_2 hv2
    have hs2even : s2 % 2 = 0 := by
      have : s2 ^ 2 % 2 = 0 := by omega
      rcases Nat.mod_two_eq_zero_or_one s2 with h | h
      · exact h
      · have : s2 ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, h]
        omega
    let s := s2 / 2
    have hPn1 : P2 (n + 1) = 2 * s ^ 2 := by
      have : s2 = 2 * s := by omega
      rw [this] at hs2
      linarith
    obtain ⟨t, ht⟩ : ∃ t, n + 1 = 2 * t := by
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k + 1, by omega⟩
    have htpos : 0 < t := by omega
    have hP2t : P2 (2 * t) = 2 * P2 t * Q2 t := by
      rw [two_mul, (pell2_add t t).2]
      ring
    rw [ht, hP2t] at hPn1
    have hPQ : P2 t * Q2 t = s ^ 2 := by linarith
    obtain ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ := exists_sq_of_mul_eq_sq (coprime_Q2_P2 t).symm hPQ
    rcases Nat.even_or_odd t with hteven | htodd
    · have ht0 := Q2_sq_even_zero hteven hc
      omega
    · have hnorm := pell2_norm t
      rw [htodd.neg_one_pow, ha, hc] at hnorm
      push_cast at hnorm
      have hc4 : c ^ 4 + 1 = 2 * (a ^ 2) ^ 2 := by
        have : (c : ℤ) ^ 4 + 1 = 2 * ((a ^ 2 : ℕ) : ℤ) ^ 2 := by push_cast; linarith
        exact_mod_cast this
      have hcodd : c % 2 = 1 := by
        have : c ^ 2 % 2 = 1 := hc ▸ Q2_odd t
        rcases Nat.mod_two_eq_zero_or_one c with h | h
        · have : c ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, h]
          omega
        · exact h
      have hc1 : c = 1 := by
        by_contra hcne
        exact no_fourth_plus_one_eq_two_sq (by omega) hcodd hc4
      have hQt1 : Q2 t = 1 := by rw [hc, hc1]; norm_num
      have ht1 : t = 1 := by
        by_contra htne
        have := Q2_strict_mono_from_one t (by omega)
        omega
      have hn1 : n = 1 := by omega
      rw [hn1] at hBn
      exact hBn

/-! ## Section 3: Generalized Pell equation `b * X^2 - (b - 1) * Y^2 = 1` and odd lengths -/

private def pellB (b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | j + 1 => ((2 * b - 1) * (pellB b j).1 + 2 * (b - 1) * (pellB b j).2,
              2 * b * (pellB b j).1 + (2 * b - 1) * (pellB b j).2)

private abbrev XB (b j : ℕ) : ℕ := (pellB b j).1
private abbrev YB (b j : ℕ) : ℕ := (pellB b j).2

private lemma pellB_inv {b : ℕ} (hb : 1 < b) (j : ℕ) :
    b * (XB b j) ^ 2 = (b - 1) * (YB b j) ^ 2 + 1 := by
  induction j with
  | zero =>
    change b * 1 ^ 2 = (b - 1) * 1 ^ 2 + 1
    omega
  | succ j ih =>
    change b * ((2 * b - 1) * XB b j + 2 * (b - 1) * YB b j) ^ 2 =
      (b - 1) * (2 * b * XB b j + (2 * b - 1) * YB b j) ^ 2 + 1
    zify [show 1 ≤ b by omega, show 1 ≤ 2 * b by omega] at ih ⊢
    linear_combination ih

private lemma XB_le_YB {b : ℕ} (hb : 1 < b) (j : ℕ) : XB b j ≤ YB b j := by
  have hinv := pellB_inv hb j
  have hXpos : 1 ≤ XB b j := by
    cases j with
    | zero => simp [XB, pellB]
    | succ k =>
      by_contra! h0
      have hX0 : XB b (k + 1) = 0 := by omega
      rw [hX0] at hinv
      omega
  by_contra! hlt
  have hsq : YB b j ^ 2 + 1 ≤ XB b j ^ 2 := by nlinarith
  have hmul : (b - 1) * (YB b j ^ 2 + 1) ≤ (b - 1) * XB b j ^ 2 := Nat.mul_le_mul_left _ hsq
  zify [show 1 ≤ b by omega] at hinv hmul hb hXpos ⊢
  nlinarith

private lemma XB_ge_pow {b : ℕ} (hb : 1 < b) (j : ℕ) : (4 * b - 3) ^ j ≤ XB b j := by
  induction j with
  | zero => simp [XB, pellB]
  | succ j ih =>
    change (4 * b - 3) ^ (j + 1) ≤ (2 * b - 1) * XB b j + 2 * (b - 1) * YB b j
    have hle := XB_le_YB hb j
    rw [pow_succ]
    calc
      (4 * b - 3) ^ j * (4 * b - 3) ≤ XB b j * (4 * b - 3) :=
        Nat.mul_le_mul_right _ ih
      _ = (2 * b - 1) * XB b j + 2 * (b - 1) * XB b j := by
        zify [show 1 ≤ b by omega, show 1 ≤ 2 * b by omega, show 3 ≤ 4 * b by omega]; ring
      _ ≤ (2 * b - 1) * XB b j + 2 * (b - 1) * YB b j := by gcongr

private lemma pellB_classified {b : ℕ} (hb : 1 < b) :
    ∀ X Y : ℕ, b * X ^ 2 = (b - 1) * Y ^ 2 + 1 → ∃ j : ℕ, X = XB b j ∧ Y = YB b j := by
  intro X
  induction X using Nat.strong_induction_on with
  | _ X ih =>
    intro Y heq
    have hXpos : 0 < X := by
      by_contra! h0
      have hX0 : X = 0 := by omega
      rw [hX0] at heq
      omega
    by_cases hX1 : X = 1
    · subst hX1
      have hY1 : Y = 1 := by
        have : (b - 1) * Y ^ 2 = (b - 1) * 1 := by omega
        have hY2 : Y ^ 2 = 1 := Nat.eq_of_mul_eq_mul_left (by omega) this
        nlinarith
      exact ⟨0, rfl, hY1⟩
    · have hXgt : 1 < X := by omega
      have hXY : X < Y := by
        by_contra! hle
        have hsq : Y ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hle 2
        have hmul : (b - 1) * Y ^ 2 ≤ (b - 1) * X ^ 2 := Nat.mul_le_mul_left _ hsq
        zify [show 1 ≤ b by omega] at heq hmul hXgt ⊢
        nlinarith
      have hX'pos : 2 * (b - 1) * Y < (2 * b - 1) * X := by
        have hsq : (2 * (b - 1) * Y) ^ 2 < ((2 * b - 1) * X) ^ 2 := by
          zify [show 1 ≤ b by omega, show 1 ≤ 2 * b by omega] at heq ⊢
          nlinarith
        exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq
      have hY'pos : 2 * b * X < (2 * b - 1) * Y := by
        by_contra! hle
        have h1 : ((2 * b - 1) * Y) ^ 2 ≤ (2 * b * X) ^ 2 := Nat.pow_le_pow_left hle 2
        have hY2 : Y ^ 2 ≤ 4 * b := by
          zify [show 1 ≤ b by omega, show 1 ≤ 2 * b by omega] at heq h1 ⊢
          have h4b : (4 * (b : ℤ)) * ((b : ℤ) * (X : ℤ) ^ 2) =
              (4 * (b : ℤ)) * (((b : ℤ) - 1) * (Y : ℤ) ^ 2 + 1) := congrArg _ heq
          linarith
        have hdiff : Y ^ 2 - 1 = b * (Y ^ 2 - X ^ 2) := by
          have hYX2 : X ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left hXY.le 2
          have hY1 : 1 ≤ Y ^ 2 := by nlinarith
          zify [hYX2, hY1, show 1 ≤ b by omega] at heq ⊢
          linarith
        let k := Y ^ 2 - X ^ 2
        have hkpos : 0 < k := by dsimp [k]; nlinarith
        have hklt : k < 4 := by
          by_contra! hk4
          have h4b : 4 * b ≤ b * k := by nlinarith
          dsimp only [k] at h4b
          omega
        have hk123 : k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hk123 with hk | hk | hk
        · dsimp [k] at hk
          have hYX2 : X ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left hXY.le 2
          have : (Y - X) * (Y + X) = 1 := by
            zify [hXY.le, hYX2] at hk ⊢
            linear_combination hk
          nlinarith
        · dsimp [k] at hk
          have hY4 : Y ^ 2 % 4 = 0 ∨ Y ^ 2 % 4 = 1 := by
            have : Y % 4 = 0 ∨ Y % 4 = 1 ∨ Y % 4 = 2 ∨ Y % 4 = 3 := by omega
            rcases this with h | h | h | h <;> simp [sq, Nat.mul_mod, h]
          have hX4 : X ^ 2 % 4 = 0 ∨ X ^ 2 % 4 = 1 := by
            have : X % 4 = 0 ∨ X % 4 = 1 ∨ X % 4 = 2 ∨ X % 4 = 3 := by omega
            rcases this with h | h | h | h <;> simp [sq, Nat.mul_mod, h]
          have : X ^ 2 + 2 = Y ^ 2 := by omega
          omega
        · dsimp [k] at hk
          have hYX2 : X ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left hXY.le 2
          have : (Y - X) * (Y + X) = 3 := by
            zify [hXY.le, hYX2] at hk ⊢
            linear_combination hk
          have hYX : Y + X ≤ 3 := by nlinarith
          omega
      let X' := (2 * b - 1) * X - 2 * (b - 1) * Y
      let Y' := (2 * b - 1) * Y - 2 * b * X
      have hX'lt : X' < X := by
        dsimp [X']
        zify [hX'pos.le, show 1 ≤ b by omega, show 1 ≤ 2 * b by omega]
        nlinarith
      have heq' : b * X' ^ 2 = (b - 1) * Y' ^ 2 + 1 := by
        dsimp [X', Y']
        zify [hX'pos.le, hY'pos.le, show 1 ≤ b by omega, show 1 ≤ 2 * b by omega] at heq ⊢
        linear_combination heq
      obtain ⟨j, hXj, hYj⟩ := ih X' hX'lt Y' heq'
      refine ⟨j + 1, ?_, ?_⟩
      · change X = (2 * b - 1) * XB b j + 2 * (b - 1) * YB b j
        rw [← hXj, ← hYj]
        dsimp [X', Y']
        zify [hX'pos.le, hY'pos.le, show 1 ≤ b by omega, show 1 ≤ 2 * b by omega]
        ring
      · change Y = 2 * b * XB b j + (2 * b - 1) * YB b j
        rw [← hXj, ← hYj]
        dsimp [X', Y']
        zify [hX'pos.le, hY'pos.le, show 1 ≤ b by omega, show 1 ≤ 2 * b by omega]
        ring

private def binomX (b A B r : ℕ) : ℕ :=
  ∑ s ∈ range (r + 1), (2 * r + 1).choose (2 * s + 1) * A ^ (2 * s + 1) * b ^ s *
    B ^ (2 * r - 2 * s) * (b - 1) ^ (r - s)

private def binomY (b A B r : ℕ) : ℕ :=
  ∑ s ∈ range (r + 1), (2 * r + 1).choose (2 * s) * A ^ (2 * s) * b ^ s *
    B ^ (2 * r + 1 - 2 * s) * (b - 1) ^ (r - s)

private lemma real_binom_split (r : ℕ) (u v : ℝ) :
    (∑ s ∈ range (r + 1), ((2 * r + 1).choose (2 * s + 1) : ℝ) * u ^ (2 * s + 1) * v ^ (2 * r - 2 * s)) =
      ((u + v) ^ (2 * r + 1) + (u - v) ^ (2 * r + 1)) / 2 ∧
    (∑ s ∈ range (r + 1), ((2 * r + 1).choose (2 * s) : ℝ) * u ^ (2 * s) * v ^ (2 * r + 1 - 2 * s)) =
      ((u + v) ^ (2 * r + 1) - (u - v) ^ (2 * r + 1)) / 2 := by
  have hsplit : ∀ m (f : ℕ → ℝ), ∑ k ∈ range (2 * m + 2), f k =
      (∑ s ∈ range (m + 1), f (2 * s)) + ∑ s ∈ range (m + 1), f (2 * s + 1) := by
    intro m f
    induction m with
    | zero => simp [Finset.sum_range_succ]
    | succ k ih =>
      rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ (f := fun s => f (2 * s)) (k + 1),
        Finset.sum_range_succ (f := fun s => f (2 * s + 1)) (k + 1),
        show 2 * (k + 1) = 2 * k + 2 by omega,
        show 2 * k + 2 + 1 = 2 * k + 3 by omega]
      ring
  have hadd := add_pow u v (2 * r + 1)
  have hsub : (u - v) ^ (2 * r + 1) =
      ∑ k ∈ range (2 * r + 2), u ^ k * (-v) ^ (2 * r + 1 - k) * ((2 * r + 1).choose k : ℝ) := by
    simpa [sub_eq_add_neg] using add_pow u (-v) (2 * r + 1)
  have h1 := hsplit r (fun k => u ^ k * v ^ (2 * r + 1 - k) * ((2 * r + 1).choose k : ℝ))
  have h2 := hsplit r (fun k => u ^ k * (-v) ^ (2 * r + 1 - k) * ((2 * r + 1).choose k : ℝ))
  have hev : ∀ s ∈ range (r + 1),
      u ^ (2 * s) * (-v) ^ (2 * r + 1 - 2 * s) * ((2 * r + 1).choose (2 * s) : ℝ) =
      -(u ^ (2 * s) * v ^ (2 * r + 1 - 2 * s) * ((2 * r + 1).choose (2 * s) : ℝ)) := by
    intro s hs
    have hsle : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rw [neg_pow, show 2 * r + 1 - 2 * s = 2 * (r - s) + 1 by omega, Odd.neg_one_pow ⟨r - s, rfl⟩]
    ring
  have hodd : ∀ s ∈ range (r + 1),
      u ^ (2 * s + 1) * (-v) ^ (2 * r + 1 - (2 * s + 1)) * ((2 * r + 1).choose (2 * s + 1) : ℝ) =
      u ^ (2 * s + 1) * v ^ (2 * r + 1 - (2 * s + 1)) * ((2 * r + 1).choose (2 * s + 1) : ℝ) := by
    intro s hs
    have hsle : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rw [neg_pow, show 2 * r + 1 - (2 * s + 1) = 2 * (r - s) by omega, Even.neg_one_pow ⟨r - s, by ring⟩]
    ring
  rw [Finset.sum_congr rfl hev, Finset.sum_neg_distrib, Finset.sum_congr rfl hodd] at h2
  have heq1 : ∑ s ∈ range (r + 1), ((2 * r + 1).choose (2 * s + 1) : ℝ) * u ^ (2 * s + 1) * v ^ (2 * r - 2 * s) =
      ∑ s ∈ range (r + 1), u ^ (2 * s + 1) * v ^ (2 * r + 1 - (2 * s + 1)) * ((2 * r + 1).choose (2 * s + 1) : ℝ) := by
    apply Finset.sum_congr rfl; intro s _; rw [show 2 * r + 1 - (2 * s + 1) = 2 * r - 2 * s by omega]; ring
  have heq2 : ∑ s ∈ range (r + 1), ((2 * r + 1).choose (2 * s) : ℝ) * u ^ (2 * s) * v ^ (2 * r + 1 - 2 * s) =
      ∑ s ∈ range (r + 1), u ^ (2 * s) * v ^ (2 * r + 1 - 2 * s) * ((2 * r + 1).choose (2 * s) : ℝ) := by
    apply Finset.sum_congr rfl; intro s _; ring
  constructor <;> linarith [hadd, hsub, h1, h2, heq1, heq2]

private lemma binomXY_real {b : ℕ} (hb : 1 < b) (A B r : ℕ) :
    let u : ℝ := (A : ℝ) * Real.sqrt b
    let v : ℝ := (B : ℝ) * Real.sqrt ((b - 1 : ℕ) : ℝ)
    (binomX b A B r : ℝ) * Real.sqrt b = ((u + v) ^ (2 * r + 1) + (u - v) ^ (2 * r + 1)) / 2 ∧
    (binomY b A B r : ℝ) * Real.sqrt ((b - 1 : ℕ) : ℝ) = ((u + v) ^ (2 * r + 1) - (u - v) ^ (2 * r + 1)) / 2 := by
  intro u v
  have hsp := real_binom_split r u v
  have hsqb : (Real.sqrt b) ^ 2 = (b : ℝ) := Real.sq_sqrt (by positivity)
  have hsqc : (Real.sqrt ((b - 1 : ℕ) : ℝ)) ^ 2 = ((b - 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  constructor
  · rw [← hsp.1]
    unfold binomX
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s hs
    have hsle : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    dsimp only [u, v]
    have hbpow : (Real.sqrt b) ^ (2 * s + 1) = (b : ℝ) ^ s * Real.sqrt b := by
      rw [pow_succ, pow_mul, hsqb]
    have hcpow : (Real.sqrt ((b - 1 : ℕ) : ℝ)) ^ (2 * r - 2 * s) = ((b - 1 : ℕ) : ℝ) ^ (r - s) := by
      rw [show 2 * r - 2 * s = 2 * (r - s) by omega, pow_mul, hsqc]
    rw [mul_pow, mul_pow, hbpow, hcpow]
    ring
  · rw [← hsp.2]
    unfold binomY
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s hs
    have hsle : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    dsimp only [u, v]
    have hbpow : (Real.sqrt b) ^ (2 * s) = (b : ℝ) ^ s := by
      rw [pow_mul, hsqb]
    have hcpow : (Real.sqrt ((b - 1 : ℕ) : ℝ)) ^ (2 * r + 1 - 2 * s) =
        ((b - 1 : ℕ) : ℝ) ^ (r - s) * Real.sqrt ((b - 1 : ℕ) : ℝ) := by
      rw [show 2 * r + 1 - 2 * s = 2 * (r - s) + 1 by omega, pow_succ, pow_mul, hsqc]
    rw [mul_pow, mul_pow, hbpow, hcpow]
    ring

private lemma binomXY_succ {b : ℕ} (hb : 1 < b) (A B r : ℕ) :
    binomX b A B (r + 1) = (A ^ 2 * b + B ^ 2 * (b - 1)) * binomX b A B r +
      2 * A * B * (b - 1) * binomY b A B r ∧
    binomY b A B (r + 1) = 2 * A * B * b * binomX b A B r +
      (A ^ 2 * b + B ^ 2 * (b - 1)) * binomY b A B r := by
  let u : ℝ := (A : ℝ) * Real.sqrt b
  let v : ℝ := (B : ℝ) * Real.sqrt ((b - 1 : ℕ) : ℝ)
  have h0 := binomXY_real hb A B r
  have h1 := binomXY_real hb A B (r + 1)
  have hsqb : (Real.sqrt b) ^ 2 = (b : ℝ) := Real.sq_sqrt (by positivity)
  have hsqc : (Real.sqrt ((b - 1 : ℕ) : ℝ)) ^ 2 = ((b - 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  have hsb_pos : (0 : ℝ) < Real.sqrt b := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < b))
  have hsc_pos : (0 : ℝ) < Real.sqrt ((b - 1 : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < b - 1))
  have hu2 : u ^ 2 = (A : ℝ) ^ 2 * b := by dsimp only [u]; rw [mul_pow, hsqb]
  have hv2 : v ^ 2 = (B : ℝ) ^ 2 * ((b - 1 : ℕ) : ℝ) := by dsimp only [v]; rw [mul_pow, hsqc]
  have hstep1 : ((u + v) ^ (2 * (r + 1) + 1) + (u - v) ^ (2 * (r + 1) + 1)) / 2 =
      (u ^ 2 + v ^ 2) * (((u + v) ^ (2 * r + 1) + (u - v) ^ (2 * r + 1)) / 2) +
      2 * u * v * (((u + v) ^ (2 * r + 1) - (u - v) ^ (2 * r + 1)) / 2) := by
    rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega, pow_add, pow_add]
    ring
  have hstep2 : ((u + v) ^ (2 * (r + 1) + 1) - (u - v) ^ (2 * (r + 1) + 1)) / 2 =
      2 * u * v * (((u + v) ^ (2 * r + 1) + (u - v) ^ (2 * r + 1)) / 2) +
      (u ^ 2 + v ^ 2) * (((u + v) ^ (2 * r + 1) - (u - v) ^ (2 * r + 1)) / 2) := by
    rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega, pow_add, pow_add]
    ring
  constructor
  · have hreal : (binomX b A B (r + 1) : ℝ) * Real.sqrt b =
        (((A ^ 2 * b + B ^ 2 * (b - 1)) * binomX b A B r +
          2 * A * B * (b - 1) * binomY b A B r : ℕ) : ℝ) * Real.sqrt b := by
      rw [h1.1, hstep1, ← h0.1, ← h0.2, hu2, hv2]
      push_cast
      dsimp only [u, v]
      linear_combination 2 * (A : ℝ) * B * (binomY b A B r : ℝ) * Real.sqrt b * hsqc
    exact_mod_cast mul_right_cancel₀ hsb_pos.ne' hreal
  · have hreal : (binomY b A B (r + 1) : ℝ) * Real.sqrt ((b - 1 : ℕ) : ℝ) =
        ((2 * A * B * b * binomX b A B r +
          (A ^ 2 * b + B ^ 2 * (b - 1)) * binomY b A B r : ℕ) : ℝ) *
          Real.sqrt ((b - 1 : ℕ) : ℝ) := by
      rw [h1.2, hstep2, ← h0.1, ← h0.2, hu2, hv2]
      push_cast
      dsimp only [u, v]
      linear_combination 2 * (A : ℝ) * B * (binomX b A B r : ℝ) * Real.sqrt ((b - 1 : ℕ) : ℝ) * hsqb
    exact_mod_cast mul_right_cancel₀ hsc_pos.ne' hreal

private lemma pellB_eq_binom {b : ℕ} (hb : 1 < b) (j : ℕ) :
    XB b j = binomX b 1 1 j ∧ YB b j = binomY b 1 1 j := by
  induction j with
  | zero =>
    simp [XB, YB, pellB, binomX, binomY]
  | succ j ih =>
    have hsucc := binomXY_succ hb 1 1 j
    change (2 * b - 1) * XB b j + 2 * (b - 1) * YB b j = _ ∧
      2 * b * XB b j + (2 * b - 1) * YB b j = _
    rw [ih.1, ih.2, hsucc.1, hsucc.2]
    have hcoeff : 1 ^ 2 * b + 1 ^ 2 * (b - 1) = 2 * b - 1 := by omega
    rw [hcoeff]
    constructor <;> ring

private lemma pell3_triple_eq_binom (r : ℕ) :
    XB 3 (3 * r + 1) = binomX 3 9 11 r ∧ YB 3 (3 * r + 1) = binomY 3 9 11 r := by
  induction r with
  | zero =>
    constructor <;> decide
  | succ r ih =>
    have hstep : XB 3 (3 * (r + 1) + 1) = 485 * XB 3 (3 * r + 1) + 396 * YB 3 (3 * r + 1) ∧
        YB 3 (3 * (r + 1) + 1) = 594 * XB 3 (3 * r + 1) + 485 * YB 3 (3 * r + 1) := by
      rw [show 3 * (r + 1) + 1 = ((3 * r + 1) + 1) + 1 + 1 by omega]
      change (5 * (5 * (5 * XB 3 (3 * r + 1) + 4 * YB 3 (3 * r + 1)) +
        4 * (6 * XB 3 (3 * r + 1) + 5 * YB 3 (3 * r + 1))) +
        4 * (6 * (5 * XB 3 (3 * r + 1) + 4 * YB 3 (3 * r + 1)) +
        5 * (6 * XB 3 (3 * r + 1) + 5 * YB 3 (3 * r + 1)))) = _ ∧
        (6 * (5 * (5 * XB 3 (3 * r + 1) + 4 * YB 3 (3 * r + 1)) +
        4 * (6 * XB 3 (3 * r + 1) + 5 * YB 3 (3 * r + 1))) +
        5 * (6 * (5 * XB 3 (3 * r + 1) + 4 * YB 3 (3 * r + 1)) +
        5 * (6 * XB 3 (3 * r + 1) + 5 * YB 3 (3 * r + 1)))) = _
      constructor <;> ring
    have hsucc := binomXY_succ (by decide : 1 < 3) 9 11 r
    rw [hstep.1, hstep.2, ih.1, ih.2, hsucc.1, hsucc.2]
    constructor <;> norm_num

/-- Divisibility helper for binomial coefficients: `p ^ (v_p(2r+1) + a) ∣ C(2r+1, 2s+1) * p ^ e`
whenever `e > v_p(2s+1)`. -/
private lemma pow_dvd_choose_mul {p : ℕ} [Fact p.Prime] {r s e : ℕ} (_hs : s ≤ r)
    (hgt : padicValNat p (2 * s + 1) < e) :
    p ^ (padicValNat p (2 * r + 1) + 1) ∣ (2 * r + 1).choose (2 * s + 1) * p ^ e := by
  have hp : p.Prime := Fact.out
  have hmul : (2 * s + 1) * (2 * r + 1).choose (2 * s + 1) = (2 * r + 1) * (2 * r).choose (2 * s) := by
    have h := Nat.add_one_mul_choose_eq (2 * r) (2 * s)
    linarith
  have hdvd_num : p ^ (padicValNat p (2 * r + 1) + e) ∣
      (2 * s + 1) * ((2 * r + 1).choose (2 * s + 1) * p ^ e) := by
    rw [← mul_assoc, hmul, pow_add]
    exact mul_dvd_mul (dvd_mul_of_dvd_left (pow_padicValNat_dvd) _) (dvd_refl _)
  have hcop : Nat.Coprime (p ^ (padicValNat p (2 * r + 1) + 1))
      ((2 * s + 1) / p ^ padicValNat p (2 * s + 1)) := by
    apply Nat.Coprime.pow_left
    apply hp.coprime_iff_not_dvd.mpr
    intro hdvd
    have h1 : p ^ (padicValNat p (2 * s + 1) + 1) ∣ 2 * s + 1 := by
      rw [pow_succ]
      have hfac := Nat.mul_div_cancel' (pow_padicValNat_dvd (p := p) (n := 2 * s + 1))
      calc
        p ^ padicValNat p (2 * s + 1) * p ∣
            p ^ padicValNat p (2 * s + 1) * ((2 * s + 1) / p ^ padicValNat p (2 * s + 1)) :=
          mul_dvd_mul_left _ hdvd
        _ = 2 * s + 1 := hfac
    have hle := padicValNat_dvd_iff_le (p := p) (a := 2 * s + 1) (by omega) |>.mp h1
    omega
  have hfac := Nat.mul_div_cancel' (pow_padicValNat_dvd (p := p) (n := 2 * s + 1))
  have hdvd_step : p ^ (padicValNat p (2 * s + 1)) * p ^ (padicValNat p (2 * r + 1) + 1) ∣
      p ^ (padicValNat p (2 * s + 1)) *
        (((2 * s + 1) / p ^ padicValNat p (2 * s + 1)) * ((2 * r + 1).choose (2 * s + 1) * p ^ e)) := by
    rw [← mul_assoc, hfac]
    refine dvd_trans ?_ hdvd_num
    rw [← pow_add]
    exact Nat.pow_dvd_pow p (by omega)
  have hdvd_cancel := (mul_dvd_mul_iff_left (pow_pos hp.pos _).ne').mp hdvd_step
  exact hcop.dvd_of_dvd_mul_left hdvd_cancel

private lemma padicVal_odd_lt_mul {p : ℕ} [Fact p.Prime] {s v : ℕ} (hs : 1 ≤ s)
    (hcond : (5 ≤ p ∧ 1 ≤ v) ∨ (p = 3 ∧ 2 ≤ v) ∨ (p = 3 ∧ 1 ≤ v ∧ 2 ≤ s)) :
    padicValNat p (2 * s + 1) < s * v := by
  have hp : p.Prime := Fact.out
  set r := padicValNat p (2 * s + 1)
  have hpow : p ^ r ≤ 2 * s + 1 := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  by_cases hr0 : r = 0
  · rw [hr0]
    rcases hcond with ⟨_, hv⟩ | ⟨_, hv⟩ | ⟨_, hv, _⟩ <;> nlinarith
  · have hr1 : 1 ≤ r := by omega
    rcases hcond with ⟨hp5, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv, hs2⟩
    · have h5 : ∀ t, 1 ≤ t → 4 * t + 1 ≤ 5 ^ t := by
        intro t ht
        induction t with
        | zero => omega
        | succ k ih =>
          cases k with
          | zero => decide
          | succ m =>
            have := ih (by omega)
            rw [pow_succ]; omega
      have h5r := h5 r hr1
      have hpr : 5 ^ r ≤ p ^ r := Nat.pow_le_pow_left hp5 r
      have : 2 * r ≤ s := by omega
      nlinarith
    · have h3 : ∀ t, 1 ≤ t → 2 * t + 1 ≤ 3 ^ t := by
        intro t ht
        induction t with
        | zero => omega
        | succ k ih =>
          cases k with
          | zero => decide
          | succ m =>
            have := ih (by omega)
            rw [pow_succ]; omega
      have h3r := h3 r hr1
      have : r ≤ s := by omega
      nlinarith
    · by_cases hr1' : r = 1
      · nlinarith
      · have hr2 : 2 ≤ r := by omega
        have h3 : ∀ t, 2 ≤ t → 4 * t + 1 ≤ 3 ^ t := by
          intro t ht
          induction t with
          | zero => omega
          | succ k ih =>
            cases k with
            | zero => omega
            | succ m =>
              cases m with
              | zero => decide
              | succ n =>
                have hih := ih (by omega)
                rw [pow_succ]; linarith
        have h3r := h3 r hr2
        have : 2 * r ≤ s := by omega
        nlinarith

private lemma padicVal_XB_eq {b j p : ℕ} [Fact p.Prime] (hb : 1 < b) (hpb : p ∣ b)
    (hgood : p = 2 ∨ 5 ≤ p ∨ (p = 3 ∧ b % 9 ≠ 3)) :
    padicValNat p (XB b j) = padicValNat p (2 * j + 1) := by
  have hp : p.Prime := Fact.out
  have hXeq : XB b j = ∑ s ∈ range (j + 1), (2 * j + 1).choose (2 * s + 1) * b ^ s * (b - 1) ^ (j - s) := by
    rw [(pellB_eq_binom hb j).1]
    unfold binomX
    apply Finset.sum_congr rfl
    intro s _
    simp
  have hXpos : 0 < XB b j := by
    have := XB_ge_pow hb j
    have h4 : 1 ≤ (4 * b - 3) ^ j := Nat.one_le_pow j _ (by omega)
    omega
  have hp_not_pred : ¬ p ∣ b - 1 := by
    intro hd
    have : p ∣ 1 := by
      have hsub : (b - 1) + 1 = b := by omega
      exact (Nat.dvd_add_right hd).mp (hsub.symm ▸ hpb)
    exact hp.ne_one (Nat.dvd_one.mp this)
  have hvp_b : 1 ≤ padicValNat p b := one_le_padicValNat_of_dvd (by omega) hpb
  let k := padicValNat p (2 * j + 1)
  suffices h : p ^ k ∣ XB b j ∧ ¬ p ^ (k + 1) ∣ XB b j by
    have h1 : k ≤ padicValNat p (XB b j) := (padicValNat_dvd_iff_le hXpos.ne').mp h.1
    have h2 : ¬ k + 1 ≤ padicValNat p (XB b j) := fun hle =>
      h.2 ((padicValNat_dvd_iff_le hXpos.ne').mpr hle)
    omega
  rw [hXeq]
  -- Split off `s = 0` (and for `p = 3, b % 9 = 6`, split off `s = 0` and `s = 1`)
  by_cases h36 : p = 3 ∧ b % 9 = 6
  · rcases h36 with ⟨rfl, hb6⟩
    cases j with
    | zero =>
      simp [k]
    | succ j' =>
      let j := j' + 1
      have hsplit : ∑ s ∈ range (j + 1), (2 * j + 1).choose (2 * s + 1) * b ^ s * (b - 1) ^ (j - s) =
          ((2 * j + 1) * (b - 1) ^ j + (2 * j + 1).choose 3 * b * (b - 1) ^ (j - 1)) +
          ∑ s ∈ Ico 2 (j + 1), (2 * j + 1).choose (2 * s + 1) * b ^ s * (b - 1) ^ (j - s) := by
        rw [show range (j + 1) = {0, 1} ∪ Ico 2 (j + 1) by
          ext s; simp only [mem_range, mem_union, mem_insert, mem_singleton, mem_Ico]; omega]
        rw [Finset.sum_union (by
          rw [Finset.disjoint_left]; intro s hs1 hs2
          simp only [mem_insert, mem_singleton] at hs1; simp only [mem_Ico] at hs2; omega)]
        rw [Finset.sum_pair (by decide)]
        simp [Nat.choose_one_right]
      have htail : 3 ^ (k + 1) ∣
          ∑ s ∈ Ico 2 (j + 1), (2 * j + 1).choose (2 * s + 1) * b ^ s * (b - 1) ^ (j - s) := by
        apply Finset.dvd_sum
        intro s hs
        have hs2 : 2 ≤ s := (mem_Ico.mp hs).1
        have hsj : s ≤ j := by have := (mem_Ico.mp hs).2; omega
        have hlt := padicVal_odd_lt_mul (p := 3) (s := s) (v := padicValNat 3 b)
          (by omega) (Or.inr (Or.inr ⟨rfl, hvp_b, hs2⟩))
        have hd1 := pow_dvd_choose_mul (p := 3) (r := j) (s := s) (e := s * padicValNat 3 b) hsj hlt
        have hpb_s : 3 ^ (s * padicValNat 3 b) ∣ b ^ s := by
          rw [mul_comm, pow_mul]
          exact pow_dvd_pow_of_dvd pow_padicValNat_dvd s
        have hd2 : 3 ^ (k + 1) ∣ (2 * j + 1).choose (2 * s + 1) * b ^ s :=
          dvd_trans hd1 (mul_dvd_mul_left _ hpb_s)
        exact dvd_mul_of_dvd_left hd2 _
      -- Analyze the `s = 0` and `s = 1` combined head:
      let u := b / 3
      have hbu : b = 3 * u := by omega
      have hu3 : u % 3 = 2 := by omega
      have hchoose3 : (2 * j + 1).choose 3 * 3 = (2 * j + 1) * (j * (2 * j - 1)) := by
        have h1 : (2 * j + 1).choose 3 * 6 = (2 * j + 1) * (2 * j) * (2 * j - 1) := by
          have h := Nat.choose_mul_factorial_mul_factorial (show 3 ≤ 2 * j + 1 by omega)
          have hfac : Nat.factorial (2 * j + 1) =
              (2 * j + 1) * (2 * j) * (2 * j - 1) * Nat.factorial (2 * j + 1 - 3) := by
            have h2j : 2 * j + 1 = 2 * j' + 3 := by dsimp [j]; omega
            have h2j' : 2 * j = 2 * j' + 2 := by dsimp [j]; omega
            have h2jm : 2 * j - 1 = 2 * j' + 1 := by dsimp [j]; omega
            have h2j3 : 2 * j + 1 - 3 = 2 * j' := by dsimp [j]; omega
            rw [h2j3, h2jm, h2j, h2j']
            simp only [Nat.factorial_succ]
            ring
          rw [hfac, show Nat.factorial 3 = 6 by decide] at h
          have hpos : 0 < Nat.factorial (2 * j + 1 - 3) := Nat.factorial_pos _
          nlinarith
        linarith
      have hhead : (2 * j + 1) * (b - 1) ^ j + (2 * j + 1).choose 3 * b * (b - 1) ^ (j - 1) =
          (2 * j + 1) * (b - 1) ^ (j - 1) * ((b - 1) + j * (2 * j - 1) * u) := by
        have hpow : (b - 1) ^ j = (b - 1) ^ (j - 1) * (b - 1) := by
          rw [← pow_succ, show j - 1 + 1 = j by omega]
        rw [hpow, hbu]
        have : (2 * j + 1).choose 3 * (3 * u) = (2 * j + 1) * (j * (2 * j - 1)) * u := by
          rw [← mul_assoc, hchoose3]
        rw [this]
        ring
      have hnot3 : ¬ 3 ∣ (b - 1) + j * (2 * j - 1) * u := by
        have hmod : ((b - 1) + j * (2 * j - 1) * u) % 3 ≠ 0 := by
          have hb1 : (b - 1) % 3 = 2 := by omega
          have hj3 : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
          rcases hj3 with h | h | h
          · have : (j * (2 * j - 1) * u) % 3 = 0 := by
              rw [Nat.mul_mod, Nat.mul_mod j, h]; norm_num
            omega
          · have h2j : (2 * j - 1) % 3 = 1 := by omega
            have : (j * (2 * j - 1) * u) % 3 = 2 := by
              rw [Nat.mul_mod, Nat.mul_mod j, h, h2j, hu3]
            omega
          · have h2j : (2 * j - 1) % 3 = 0 := by omega
            have : (j * (2 * j - 1) * u) % 3 = 0 := by
              rw [Nat.mul_mod, Nat.mul_mod j, h, h2j]; norm_num
            omega
        omega
      rw [hsplit, hhead]
      constructor
      · refine dvd_add ?_ (dvd_trans (Nat.pow_dvd_pow 3 (by omega)) htail)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left pow_padicValNat_dvd _) _
      · intro hd
        have hd_head := (Nat.dvd_add_left htail).mp hd
        have hcop_rest : Nat.Coprime (3 ^ (k + 1)) ((b - 1) ^ (j - 1) * ((b - 1) + j * (2 * j - 1) * u)) := by
          apply Nat.Coprime.pow_left
          exact (Nat.prime_three.coprime_iff_not_dvd.mpr hp_not_pred |>.pow_right _).mul_right
            (Nat.prime_three.coprime_iff_not_dvd.mpr hnot3)
        rw [mul_assoc] at hd_head
        have hd_2j1 := hcop_rest.dvd_of_dvd_mul_right hd_head
        have hle := (padicValNat_dvd_iff_le (by omega : 2 * j + 1 ≠ 0)).mp hd_2j1
        dsimp only [k, j] at hle ⊢
        omega
  · -- Remaining cases: `p = 2`, or `5 ≤ p`, or `(p = 3 ∧ 9 ∣ b)`!
    -- In all these cases, EVERY `s ≥ 1` term is divisible by `p ^ (k + 1)`.
    have hsplit : ∑ s ∈ range (j + 1), (2 * j + 1).choose (2 * s + 1) * b ^ s * (b - 1) ^ (j - s) =
        (2 * j + 1) * (b - 1) ^ j +
        ∑ s ∈ Ico 1 (j + 1), (2 * j + 1).choose (2 * s + 1) * b ^ s * (b - 1) ^ (j - s) := by
      rw [show range (j + 1) = {0} ∪ Ico 1 (j + 1) by
        ext s; simp only [mem_range, mem_union, mem_singleton, mem_Ico]; omega]
      rw [Finset.sum_union (by
        rw [Finset.disjoint_left]; intro s hs1 hs2
        simp only [mem_singleton] at hs1; simp only [mem_Ico] at hs2; omega)]
      simp [Nat.choose_one_right]
    have htail : p ^ (k + 1) ∣
        ∑ s ∈ Ico 1 (j + 1), (2 * j + 1).choose (2 * s + 1) * b ^ s * (b - 1) ^ (j - s) := by
      apply Finset.dvd_sum
      intro s hs
      have hs1 : 1 ≤ s := (mem_Ico.mp hs).1
      have hsj : s ≤ j := by have := (mem_Ico.mp hs).2; omega
      have hlt : padicValNat p (2 * s + 1) < s * padicValNat p b := by
        rcases hgood with rfl | hp5 | ⟨rfl, hb9⟩
        · have h0 : padicValNat 2 (2 * s + 1) = 0 :=
            padicValNat.eq_zero_of_not_dvd (by omega)
          rw [h0]; nlinarith
        · exact padicVal_odd_lt_mul hs1 (Or.inl ⟨hp5, hvp_b⟩)
        · have h9b : 9 ∣ b := by
            have : b % 3 = 0 := Nat.mod_eq_zero_of_dvd hpb
            have : b % 9 ≠ 6 := fun h6 => h36 ⟨rfl, h6⟩
            omega
          have hvp2 : 2 ≤ padicValNat 3 b :=
            (padicValNat_dvd_iff_le (by omega)).mp (by simpa using h9b)
          exact padicVal_odd_lt_mul hs1 (Or.inr (Or.inl ⟨rfl, hvp2⟩))
      have hd1 := pow_dvd_choose_mul (p := p) (r := j) (s := s) (e := s * padicValNat p b) hsj hlt
      have hpb_s : p ^ (s * padicValNat p b) ∣ b ^ s := by
        rw [mul_comm, pow_mul]
        exact pow_dvd_pow_of_dvd pow_padicValNat_dvd s
      exact dvd_mul_of_dvd_left (dvd_trans hd1 (mul_dvd_mul_left _ hpb_s)) _
    rw [hsplit]
    constructor
    · refine dvd_add ?_ (dvd_trans (Nat.pow_dvd_pow p (by omega)) htail)
      exact dvd_mul_of_dvd_left pow_padicValNat_dvd _
    · intro hd
      have hd_head := (Nat.dvd_add_left htail).mp hd
      have hcop_pred : Nat.Coprime (p ^ (k + 1)) ((b - 1) ^ j) :=
        ((hp.coprime_iff_not_dvd.mpr hp_not_pred).pow_right j).pow_left (k + 1)
      have hd_2j1 := hcop_pred.dvd_of_dvd_mul_right hd_head
      have hle := (padicValNat_dvd_iff_le (by omega : 2 * j + 1 ≠ 0)).mp hd_2j1
      omega

private lemma padicVal_XB3_triple (r : ℕ) :
    padicValNat 3 (XB 3 (3 * r + 1)) = padicValNat 3 (2 * (3 * r + 1) + 1) + 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hXeq := (pell3_triple_eq_binom r).1
  have hXpos : 0 < XB 3 (3 * r + 1) := by
    have := XB_ge_pow (by decide : 1 < 3) (3 * r + 1)
    have h1 : 1 ≤ (4 * 3 - 3) ^ (3 * r + 1) := Nat.one_le_pow _ _ (by decide)
    omega
  have hval_idx : padicValNat 3 (2 * (3 * r + 1) + 1) = padicValNat 3 (2 * r + 1) + 1 := by
    rw [show 2 * (3 * r + 1) + 1 = 3 * (2 * r + 1) by omega,
      padicValNat.mul (by decide) (by omega), padicValNat.self (by decide)]
    omega
  rw [hval_idx]
  let k := padicValNat 3 (2 * r + 1)
  suffices h : 3 ^ (k + 2) ∣ XB 3 (3 * r + 1) ∧ ¬ 3 ^ (k + 3) ∣ XB 3 (3 * r + 1) by
    have h1 : k + 2 ≤ padicValNat 3 (XB 3 (3 * r + 1)) :=
      (padicValNat_dvd_iff_le hXpos.ne').mp h.1
    have h2 : ¬ k + 3 ≤ padicValNat 3 (XB 3 (3 * r + 1)) := fun hle =>
      h.2 ((padicValNat_dvd_iff_le hXpos.ne').mpr hle)
    omega
  rw [hXeq]
  unfold binomX
  have hsplit : ∑ s ∈ range (r + 1), (2 * r + 1).choose (2 * s + 1) * 9 ^ (2 * s + 1) * 3 ^ s *
        11 ^ (2 * r - 2 * s) * (3 - 1) ^ (r - s) =
      (2 * r + 1) * 9 * (11 ^ (2 * r) * 2 ^ r) +
      ∑ s ∈ Ico 1 (r + 1), (2 * r + 1).choose (2 * s + 1) * 9 ^ (2 * s + 1) * 3 ^ s *
        11 ^ (2 * r - 2 * s) * 2 ^ (r - s) := by
    rw [show range (r + 1) = {0} ∪ Ico 1 (r + 1) by
      ext s; simp only [mem_range, mem_union, mem_singleton, mem_Ico]; omega]
    rw [Finset.sum_union (by
      rw [Finset.disjoint_left]; intro s hs1 hs2
      simp only [mem_singleton] at hs1; simp only [mem_Ico] at hs2; omega)]
    simp [Nat.choose_one_right, mul_assoc]
  have htail : 3 ^ (k + 3) ∣
      ∑ s ∈ Ico 1 (r + 1), (2 * r + 1).choose (2 * s + 1) * 9 ^ (2 * s + 1) * 3 ^ s *
        11 ^ (2 * r - 2 * s) * 2 ^ (r - s) := by
    apply Finset.dvd_sum
    intro s hs
    have hs1 : 1 ≤ s := (mem_Ico.mp hs).1
    have hsr : s ≤ r := by have := (mem_Ico.mp hs).2; omega
    have hpow3 : 9 ^ (2 * s + 1) * 3 ^ s = 3 ^ 2 * 3 ^ (5 * s) := by
      rw [show (9 : ℕ) = 3 ^ 2 by decide, ← pow_mul, ← pow_add, ← pow_add]
      congr 1; omega
    have hlt : padicValNat 3 (2 * s + 1) < 5 * s := by
      have h2 := padicVal_odd_lt_mul (p := 3) (s := s) (v := 2) hs1 (Or.inr (Or.inl ⟨rfl, le_refl 2⟩))
      omega
    have hd1 := pow_dvd_choose_mul (p := 3) (r := r) (s := s) (e := 5 * s) hsr hlt
    have hd2 : 3 ^ (k + 3) ∣ (2 * r + 1).choose (2 * s + 1) * (3 ^ 2 * 3 ^ (5 * s)) := by
      rw [show k + 3 = 2 + (k + 1) by omega, pow_add]
      rw [show (2 * r + 1).choose (2 * s + 1) * (3 ^ 2 * 3 ^ (5 * s)) =
        3 ^ 2 * ((2 * r + 1).choose (2 * s + 1) * 3 ^ (5 * s)) by ring]
      exact mul_dvd_mul_left _ hd1
    rw [show (2 * r + 1).choose (2 * s + 1) * 9 ^ (2 * s + 1) * 3 ^ s * 11 ^ (2 * r - 2 * s) * 2 ^ (r - s) =
      ((2 * r + 1).choose (2 * s + 1) * (9 ^ (2 * s + 1) * 3 ^ s)) * (11 ^ (2 * r - 2 * s) * 2 ^ (r - s)) by ring,
      hpow3]
    exact dvd_mul_of_dvd_left hd2 _
  rw [hsplit]
  constructor
  · refine dvd_add ?_ (dvd_trans (Nat.pow_dvd_pow 3 (by omega)) htail)
    rw [show (9 : ℕ) = 3 ^ 2 by decide, pow_add]
    exact dvd_mul_of_dvd_left (mul_dvd_mul pow_padicValNat_dvd (dvd_refl _)) _
  · intro hd
    have hd_head := (Nat.dvd_add_left htail).mp hd
    rw [show (9 : ℕ) = 3 ^ 2 by decide, show k + 3 = (k + 1) + 2 by omega, pow_add] at hd_head
    rw [show (2 * r + 1) * 3 ^ 2 * (11 ^ (2 * r) * 2 ^ r) =
      ((2 * r + 1) * (11 ^ (2 * r) * 2 ^ r)) * 3 ^ 2 by ring] at hd_head
    have hd_cancel := (mul_dvd_mul_iff_right (by decide : 3 ^ 2 ≠ 0)).mp hd_head
    have hcop_rest : Nat.Coprime (3 ^ (k + 1)) (11 ^ (2 * r) * 2 ^ r) := by
      apply Nat.Coprime.pow_left
      exact (Nat.Coprime.pow_right _ (by decide)).mul_right (Nat.Coprime.pow_right _ (by decide))
    have hd_2r1 := hcop_rest.dvd_of_dvd_mul_right hd_cancel
    have hle := (padicValNat_dvd_iff_le (by omega : 2 * r + 1 ≠ 0)).mp hd_2r1
    omega

private lemma repunit_mul_pred_add_one {b : ℕ} (hb : 1 < b) (m : ℕ) :
    repunit b m * (b - 1) + 1 = b ^ m := by
  simpa only [repunit, show b - 1 + 1 = b by omega] using geom_sum_mul_add (b - 1) m

private theorem odd_repunit_square {b k y : ℕ} (hb : 1 < b) (hk : 0 < k)
    (heq : repunit b (2 * k + 1) = y ^ 2) : b = 3 ∧ k = 2 ∧ y = 11 := by
  have hpell : b * (b ^ k) ^ 2 = (b - 1) * y ^ 2 + 1 := by
    have hid := repunit_mul_pred_add_one hb (2 * k + 1)
    rw [heq] at hid
    calc
      b * (b ^ k) ^ 2 = b ^ (2 * k + 1) := by rw [← pow_mul, mul_comm k 2, pow_succ, mul_comm]
      _ = (b - 1) * y ^ 2 + 1 := by linarith
  obtain ⟨j, hXj, hYj⟩ := pellB_classified hb (b ^ k) y hpell
  have hjpos : 1 ≤ j := by
    by_contra! h0
    have hj0 : j = 0 := by omega
    rw [hj0] at hXj
    change b ^ k = 1 at hXj
    have : 1 < b ^ k := one_lt_pow₀ hb hk.ne'
    omega
  -- First, `b` must be odd.
  have hb_odd : b % 2 = 1 := by
    by_contra h
    have h2b : 2 ∣ b := by omega
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hv := padicVal_XB_eq (j := j) (p := 2) hb h2b (Or.inl rfl)
    rw [← hXj, padicValNat.pow b k] at hv
    have hv0 : padicValNat 2 (2 * j + 1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
    have hvb : 1 ≤ padicValNat 2 b := one_le_padicValNat_of_dvd (by omega) h2b
    nlinarith
  have hXge := XB_ge_pow hb j
  by_cases hb39 : b % 9 ≠ 3
  · exfalso
    -- Every prime `p ∣ b` satisfies `v_p(b^k) = v_p(2j + 1)`, hence `b^k ∣ 2j + 1`.
    have hdvd : b ^ k ∣ 2 * j + 1 := by
      rw [← Nat.factorization_le_iff_dvd (pow_pos (by omega) k).ne' (by omega)]
      intro p
      by_cases hp : p.Prime
      · have : Fact p.Prime := ⟨hp⟩
        by_cases hpb : p ∣ b
        · have hgood : p = 2 ∨ 5 ≤ p ∨ (p = 3 ∧ b % 9 ≠ 3) := by
            have := hp.two_le
            by_cases hp2 : p = 2
            · exact Or.inl hp2
            · by_cases hp3 : p = 3
              · exact Or.inr (Or.inr ⟨hp3, hb39⟩)
              · have hp4 : p ≠ 4 := fun h4 => by rw [h4] at hp; exact absurd hp (by decide)
                exact Or.inr (Or.inl (by omega))
          have hv := padicVal_XB_eq (j := j) (p := p) hb hpb hgood
          rw [← hXj] at hv
          simp only [Nat.factorization_def _ hp, hv, le_refl]
        · have h0 : (b ^ k).factorization p = 0 := by
            rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.factorization_eq_zero_of_not_dvd hpb, smul_zero]
          rw [h0]; exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _
    have hle : XB b j ≤ 2 * j + 1 := hXj ▸ Nat.le_of_dvd (by omega) hdvd
    have hgt : 2 * j + 1 < (4 * b - 3) ^ j := by
      have h5 : 5 ≤ 4 * b - 3 := by omega
      have h5j : ∀ t, 1 ≤ t → 2 * t + 1 < 5 ^ t := by
        intro t ht
        induction t with
        | zero => omega
        | succ m ih =>
          cases m with
          | zero => decide
          | succ n =>
            have := ih (by omega)
            rw [pow_succ]; omega
      exact lt_of_lt_of_le (h5j j hjpos) (Nat.pow_le_pow_left h5 j)
    omega
  · push Not at hb39
    by_cases hb3 : b = 3
    · subst hb3
      -- `3 ∣ XB 3 j`, so `3 ∣ 2*j + 1`.
      have h3_dvd_idx : 3 ∣ 2 * j + 1 := by
        have hXmod : XB 3 j % 3 = ((2 * j + 1) * 2 ^ j) % 3 := by
          rw [(pellB_eq_binom (by decide : 1 < 3) j).1]
          unfold binomX
          have hsplit : ∑ s ∈ range (j + 1), (2 * j + 1).choose (2 * s + 1) * 1 ^ (2 * s + 1) * 3 ^ s *
                1 ^ (2 * j - 2 * s) * (3 - 1) ^ (j - s) =
              (2 * j + 1) * 2 ^ j +
              ∑ s ∈ Ico 1 (j + 1), (2 * j + 1).choose (2 * s + 1) * 3 ^ s * 2 ^ (j - s) := by
            rw [show range (j + 1) = {0} ∪ Ico 1 (j + 1) by
              ext s; simp only [mem_range, mem_union, mem_singleton, mem_Ico]; omega]
            rw [Finset.sum_union (by
              rw [Finset.disjoint_left]; intro s hs1 hs2
              simp only [mem_singleton] at hs1; simp only [mem_Ico] at hs2; omega)]
            simp [Nat.choose_one_right]
          rw [hsplit]
          have h3t : 3 ∣ ∑ s ∈ Ico 1 (j + 1), (2 * j + 1).choose (2 * s + 1) * 3 ^ s * 2 ^ (j - s) := by
            apply Finset.dvd_sum
            intro s hs
            have hs1 : 1 ≤ s := (mem_Ico.mp hs).1
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _) _
          obtain ⟨t, ht⟩ := h3t
          rw [ht]; omega
        have h3X : 3 ∣ XB 3 j := hXj ▸ dvd_pow_self 3 hk.ne'
        have h3mul : 3 ∣ (2 * j + 1) * 2 ^ j := by
          have : XB 3 j % 3 = 0 := Nat.mod_eq_zero_of_dvd h3X
          omega
        exact ((by decide : Nat.Coprime 3 2).pow_right j).dvd_of_dvd_mul_right h3mul
      obtain ⟨r, hr⟩ : ∃ r, j = 3 * r + 1 := ⟨j / 3, by omega⟩
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have hv3 := padicVal_XB3_triple r
      rw [← hr, ← hXj, padicValNat.pow 3 k, padicValNat.self (by decide), mul_one] at hv3
      have hdvd : 3 ^ (k - 1) ∣ 2 * j + 1 := by
        rw [padicValNat_dvd_iff_le (by omega : 2 * j + 1 ≠ 0)]
        omega
      have hle : 3 ^ (k - 1) ≤ 2 * j + 1 := Nat.le_of_dvd (by omega) hdvd
      have hXle : XB 3 j ≤ 3 * (2 * j + 1) := by
        rw [← hXj]
        calc
          3 ^ k = 3 * 3 ^ (k - 1) := by rw [← pow_succ', show k - 1 + 1 = k by omega]
          _ ≤ 3 * (2 * j + 1) := Nat.mul_le_mul_left 3 hle
      have hj1 : j = 1 := by
        by_contra hjne
        have hj2 : 2 ≤ j := by omega
        have h9j : ∀ t, 2 ≤ t → 3 * (2 * t + 1) < 9 ^ t := by
          intro t ht
          induction t with
          | zero => omega
          | succ m ih =>
            cases m with
            | zero => omega
            | succ n =>
              cases n with
              | zero => decide
              | succ l =>
                have hih := ih (by omega)
                rw [pow_succ]; linarith
        have h9le : 9 ^ j ≤ XB 3 j := hXge
        have := h9j j hj2
        omega
      rw [hj1] at hXj hYj
      have hk2 : k = 2 := by
        change 3 ^ k = 9 at hXj
        have : 3 ^ k = 3 ^ 2 := hXj
        exact Nat.pow_right_injective (by decide : 1 < 3) this
      exact ⟨rfl, hk2, hYj⟩
    · exfalso
      -- `b = 3 * M` with `M` odd, `M ≡ 1 (mod 3)`, `M ≠ 1`, so `7 ≤ M`.
      let M := b / 3
      have hbM : b = 3 * M := by omega
      have hM7 : 7 ≤ M := by omega
      have hdvd : M ^ k ∣ 2 * j + 1 := by
        rw [← Nat.factorization_le_iff_dvd (pow_pos (by omega) k).ne' (by omega)]
        intro p
        by_cases hp : p.Prime
        · have : Fact p.Prime := ⟨hp⟩
          by_cases hpM : p ∣ M
          · have hp5 : 5 ≤ p := by
              have hp2 : p ≠ 2 := by intro h; subst h; omega
              have hp3 : p ≠ 3 := by intro h; subst h; omega
              have hp4 : p ≠ 4 := fun h4 => by rw [h4] at hp; exact absurd hp (by decide)
              have := hp.two_le
              omega
            have hpb : p ∣ b := hbM ▸ dvd_mul_of_dvd_right hpM 3
            have hv := padicVal_XB_eq (j := j) (p := p) hb hpb (Or.inr (Or.inl hp5))
            rw [← hXj] at hv
            have hvM : padicValNat p (M ^ k) = padicValNat p (b ^ k) := by
              have h30 : padicValNat p (3 ^ k) = 0 := padicValNat.eq_zero_of_not_dvd (by
                intro hd
                have : p ∣ 3 := hp.dvd_of_dvd_pow hd
                have := Nat.le_of_dvd (by decide) this
                omega)
              rw [hbM, mul_pow,
                padicValNat.mul (pow_pos (by decide : 0 < 3) k).ne' (pow_pos (by omega) k).ne',
                h30, zero_add]
            simp only [Nat.factorization_def _ hp, hvM, hv, le_refl]
          · have h0 : (M ^ k).factorization p = 0 := by
              rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.factorization_eq_zero_of_not_dvd hpM, smul_zero]
            rw [h0]; exact Nat.zero_le _
        · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _
      have hMle : M ^ k ≤ 2 * j + 1 := Nat.le_of_dvd (by omega) hdvd
      have h6k : ∀ t, 1 ≤ t → 6 * t + 1 ≤ M ^ t := by
        intro t ht
        induction t with
        | zero => omega
        | succ m ih =>
          cases m with
          | zero => rw [pow_one]; omega
          | succ n =>
            have hprev := ih (by omega)
            rw [pow_succ]
            nlinarith
      have h6k' := h6k k hk
      have h3kj : 3 * k ≤ j := by omega
      have hbig : b ^ k < XB b j := calc
        b ^ k < b ^ (3 * k) := Nat.pow_lt_pow_right hb (by omega)
        _ ≤ b ^ j := Nat.pow_le_pow_right (by omega) h3kj
        _ ≤ (4 * b - 3) ^ j := Nat.pow_le_pow_left (by omega) j
        _ ≤ XB b j := hXge
      omega

/-! ## Section 4: Full Ljunggren 1943 classification and `OMA.solution` -/

private lemma repunit_append (b m n : ℕ) :
    repunit b (m + n) = repunit b m + b ^ m * repunit b n := by
  simp [repunit, Finset.sum_range_add, pow_add, Finset.mul_sum]

private lemma repunit_two_mul (b k : ℕ) :
    repunit b (2 * k) = repunit b k * (b ^ k + 1) := by
  rw [two_mul, repunit_append]
  ring

private lemma repunit_odd_of_odd (b : ℕ) {k : ℕ} (hk : Odd k) : Odd (repunit b k) := by
  obtain ⟨t, rfl⟩ := hk
  induction t with
  | zero => simp [repunit]
  | succ t ih =>
    rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by omega, repunit_append]
    have h2 : Even (b ^ (2 * t + 1) * repunit b 2) := by
      have hpair : repunit b 2 = 1 + b := by simp [repunit, Finset.sum_range_succ]
      rw [hpair, pow_succ]
      have hbb : Even (b * (1 + b)) := by
        rcases Nat.even_or_odd b with ⟨u, rfl⟩ | ⟨u, rfl⟩
        · exact ⟨u * (1 + (u + u)), by ring⟩
        · exact ⟨(2 * u + 1) * (u + 1), by ring⟩
      obtain ⟨c, hc⟩ := hbb
      refine ⟨b ^ (2 * t) * c, ?_⟩
      calc
        b ^ (2 * t) * b * (1 + b) = b ^ (2 * t) * (b * (1 + b)) := by ring
        _ = b ^ (2 * t) * (c + c) := by rw [hc]
        _ = b ^ (2 * t) * c + b ^ (2 * t) * c := by ring
    exact ih.add_even h2

private lemma coprime_repunit_add_one_odd {b k : ℕ} (hb : 1 < b) (hk : Odd k) :
    Nat.Coprime (repunit b k) (b ^ k + 1) := by
  by_contra h
  obtain ⟨p, hp, dp1, dp2⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hid : repunit b k * (b - 1) + 2 = b ^ k + 1 := by
    have := repunit_mul_pred_add_one hb k
    omega
  have dp_two : p ∣ 2 := (Nat.dvd_add_right (dvd_mul_of_dvd_left dp1 _)).mp (hid ▸ dp2)
  have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp dp_two
  subst hp2
  obtain ⟨u, hu⟩ := dp1
  obtain ⟨v, hv⟩ := repunit_odd_of_odd b hk
  omega

private theorem four_mul_repunit_square {b s y : ℕ} (hb : 1 < b) (hspos : 0 < s)
    (heq : repunit b (4 * s) = y ^ 2) : b = 7 ∧ s = 1 ∧ y = 20 := by
  have hfac : repunit b (2 * s) * (b ^ (2 * s) + 1) = y ^ 2 := by
    rw [← repunit_two_mul, show 2 * (2 * s) = 4 * s by omega]
    exact heq
  rcases Nat.even_or_odd b with ⟨u0, hu0⟩ | hbodd
  · exfalso
    have hcop : Nat.Coprime (repunit b (2 * s)) (b ^ (2 * s) + 1) := by
      by_contra h
      obtain ⟨p, hp, dp1, dp2⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      have hid : repunit b (2 * s) * (b - 1) + 2 = b ^ (2 * s) + 1 := by
        have := repunit_mul_pred_add_one hb (2 * s); omega
      have dp2' : p ∣ 2 := (Nat.dvd_add_right (dvd_mul_of_dvd_left dp1 _)).mp (hid ▸ dp2)
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp dp2'
      subst hp2
      have hbeven : 2 ∣ b ^ (2 * s) := dvd_pow (⟨u0, by omega⟩) (by omega)
      obtain ⟨a, ha⟩ := hbeven
      obtain ⟨c, hc⟩ := dp2
      omega
    obtain ⟨_, ⟨u, hu⟩⟩ := exists_sq_of_mul_eq_sq hcop hfac
    have h1 : (b ^ s) ^ 2 + 1 = u ^ 2 := by
      rw [← pow_mul, mul_comm s 2]; exact hu
    have hbs : 0 < b ^ s := pow_pos (by omega) s
    have hlt : b ^ s < u := by nlinarith
    have hle : b ^ s + 1 ≤ u := by omega
    nlinarith
  · have hbeven2 : 2 ∣ b ^ (2 * s) + 1 := by
      obtain ⟨u0, rfl⟩ := hbodd
      obtain ⟨w, hw⟩ := Odd.pow (n := 2 * s) ⟨u0, rfl⟩
      exact ⟨w + 1, by omega⟩
    have hrepeven : 2 ∣ repunit b (2 * s) := by
      rw [repunit_two_mul]
      obtain ⟨u0, rfl⟩ := hbodd
      obtain ⟨w, hw⟩ := Odd.pow (n := s) ⟨u0, rfl⟩
      exact dvd_mul_of_dvd_right ⟨w + 1, by omega⟩ _
    let A := repunit b (2 * s) / 2
    let B := (b ^ (2 * s) + 1) / 2
    have hA2 : 2 * A = repunit b (2 * s) := Nat.mul_div_cancel' hrepeven
    have hB2 : 2 * B = b ^ (2 * s) + 1 := Nat.mul_div_cancel' hbeven2
    have hcopAB : Nat.Coprime A B := by
      by_contra h
      obtain ⟨p, hp, dpA, dpB⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      have hid : 2 * A * (b - 1) + 2 = 2 * B := by
        rw [hA2, hB2]
        have := repunit_mul_pred_add_one hb (2 * s); omega
      have hid' : A * (b - 1) + 1 = B := by linarith
      have dp1 : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_left dpA _)).mp (hid' ▸ dpB)
      exact hp.ne_one (Nat.dvd_one.mp dp1)
    have hy_even : 2 ∣ y := by
      have h4 : 4 ∣ y ^ 2 := by
        rw [← hfac, ← hA2, ← hB2]
        exact ⟨A * B, by ring⟩
      exact Nat.prime_two.dvd_of_dvd_pow (dvd_trans (by decide : 2 ∣ 4) h4)
    let y' := y / 2
    have hy2 : y = 2 * y' := (Nat.mul_div_cancel' hy_even).symm
    have hABeq : A * B = y' ^ 2 := by
      have : 4 * (A * B) = 4 * y' ^ 2 := by
        calc
          4 * (A * B) = (2 * A) * (2 * B) := by ring
          _ = repunit b (2 * s) * (b ^ (2 * s) + 1) := by rw [hA2, hB2]
          _ = y ^ 2 := hfac
          _ = 4 * y' ^ 2 := by rw [hy2]; ring
      linarith
    obtain ⟨⟨v, hv⟩, ⟨u, hu⟩⟩ := exists_sq_of_mul_eq_sq hcopAB hABeq
    have hrep2s : repunit b (2 * s) = 2 * v ^ 2 := by rw [← hA2, hv]
    have hpow2s : b ^ (2 * s) + 1 = 2 * u ^ 2 := by rw [← hB2, hu]
    rcases Nat.even_or_odd s with ⟨r, hr⟩ | hsodd
    · exfalso
      have hrpos : 0 < r := by omega
      have hX4 : (b ^ r) ^ 4 + 1 = 2 * u ^ 2 := by
        rw [← pow_mul, show r * 4 = 2 * s by omega]; exact hpow2s
      have hXgt : 1 < b ^ r := one_lt_pow₀ hb hrpos.ne'
      have hXodd : (b ^ r) % 2 = 1 := by
        obtain ⟨u0, rfl⟩ := hbodd
        obtain ⟨w, hw⟩ := Odd.pow (n := r) ⟨u0, rfl⟩
        omega
      exact no_fourth_plus_one_eq_two_sq hXgt hXodd hX4
    · have hfac2 : repunit b s * (b ^ s + 1) = 2 * v ^ 2 := by
        rw [← repunit_two_mul]; exact hrep2s
      have hcop2 := coprime_repunit_add_one_odd hb hsodd
      have h2bs : 2 ∣ b ^ s + 1 := by
        obtain ⟨u0, rfl⟩ := hbodd
        obtain ⟨w, hw⟩ := Odd.pow (n := s) ⟨u0, rfl⟩
        exact ⟨w + 1, by omega⟩
      let C := (b ^ s + 1) / 2
      have hC2 : 2 * C = b ^ s + 1 := Nat.mul_div_cancel' h2bs
      have hcopC : Nat.Coprime (repunit b s) C :=
        hcop2.coprime_dvd_right ⟨2, by linarith⟩
      have hmulC : repunit b s * C = v ^ 2 := by
        have : 2 * (repunit b s * C) = 2 * v ^ 2 := by
          rw [show 2 * (repunit b s * C) = repunit b s * (2 * C) by ring, hC2]
          exact hfac2
        linarith
      obtain ⟨_, ⟨v2, hv2⟩⟩ := exists_sq_of_mul_eq_sq hcopC hmulC
      have hbs1 : b ^ s + 1 = 2 * v2 ^ 2 := by rw [← hC2, hv2]
      have hbs2 : (b ^ s) ^ 2 + 1 = 2 * u ^ 2 := by
        rw [← pow_mul, mul_comm s 2]; exact hpow2s
      have hbs7 : b ^ s = 7 :=
        pell2_system (one_lt_pow₀ hb hspos.ne') hbs2 hbs1
      have hs1 : s = 1 := by
        by_contra hsne
        have hs3 : 3 ≤ s := by obtain ⟨j, hj⟩ := hsodd; omega
        have h8 : 8 ≤ b ^ s := calc
          8 = 2 ^ 3 := by decide
          _ ≤ b ^ 3 := Nat.pow_le_pow_left hb 3
          _ ≤ b ^ s := Nat.pow_le_pow_right (by omega) hs3
        omega
      have hb7 : b = 7 := by rw [hs1, pow_one] at hbs7; exact hbs7
      have hy20 : y = 20 := by
        have hy2eq : y ^ 2 = 20 ^ 2 := by
          rw [← heq, hb7, hs1]
          decide
        exact Nat.pow_left_injective (by decide : 2 ≠ 0) hy2eq
      exact ⟨hb7, hs1, hy20⟩

theorem ljunggren_square {b m y : ℕ} (hb : 1 < b) (hm : 2 < m) (_hy : 1 < y)
    (heq : repunit b m = y ^ 2) : (b = 3 ∧ m = 5 ∧ y = 11) ∨ (b = 7 ∧ m = 4 ∧ y = 20) := by
  rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨k, rfl⟩
  · have hm2 : m = 2 * t := by omega
    rcases Nat.even_or_odd t with ⟨s, hs⟩ | htodd
    · have hm4 : m = 4 * s := by omega
      have hspos : 0 < s := by omega
      obtain ⟨hb7, hs1, hy20⟩ := four_mul_repunit_square hb hspos (hm4 ▸ heq)
      exact Or.inr ⟨hb7, by omega, hy20⟩
    · exfalso
      have ht3 : 3 ≤ t := by obtain ⟨j, hj⟩ := htodd; omega
      have hfac : repunit b t * (b ^ t + 1) = y ^ 2 := by
        rw [← repunit_two_mul, ← hm2]; exact heq
      obtain ⟨⟨v1, hv1⟩, ⟨v2, hv2⟩⟩ := exists_sq_of_mul_eq_sq (coprime_repunit_add_one_odd hb htodd) hfac
      obtain ⟨k, hk⟩ := htodd
      have hkpos : 0 < k := by omega
      have ⟨hb3, hk2, _⟩ := odd_repunit_square hb hkpos (hk ▸ hv1)
      rw [hb3, hk, hk2] at hv2
      have h244 : 244 = v2 ^ 2 := by norm_num at hv2; exact hv2
      have hv15 : 15 < v2 := by nlinarith
      have hv16 : v2 < 16 := by nlinarith
      omega
  · have hkpos : 0 < k := by omega
    obtain ⟨hb3, hk2, hy11⟩ := odd_repunit_square hb hkpos heq
    exact Or.inl ⟨hb3, by omega, hy11⟩

end A208242.H4Square

theorem OMA.solution : OMA.R_oeis_a208242_R1_H4_R1.H1 := by
  intro b m y hb hm _ hy heq
  rcases A208242.H4Square.ljunggren_square hb hm hy heq with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    decide
