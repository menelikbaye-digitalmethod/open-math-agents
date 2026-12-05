import OMAReductions.R_oeis_a208242_R1_H4_R1

/-!
# Nagell–Lebesgue theorem on fourfold-length repunits (`oeis-a208242.R1.H4.R1.H2`)

For every `b > 1`, `r > 0`, `y > 1`, and odd prime `e ≥ 3`, the repunit `repunit b (4 * r)` is
never an `e`-th power `y ^ e`.

* For even `b`, this reduces to Lebesgue's theorem (1850): `X ^ 2 + 1 ≠ u ^ e` for even `X > 0`.
* For odd `b`, this reduces to Nagell's theorem (1920): `X ^ 2 + 1 ≠ 2 * u ^ e` with
  `2 ^ (e - 1) ∣ X + 1` and `|X| ≥ 2`.
-/

namespace A208242.H4FourDiv

open OMA.S_oeis_a208242 Finset

private abbrev GI := GaussianInt

private def giI : GI := ⟨0, 1⟩

/-! ## Section 1: Basic Gaussian integer helpers -/

private lemma gi_mk_eq (a b : ℤ) : (⟨a, b⟩ : GI) = (a : GI) + (b : GI) * giI := by
  ext <;> simp [giI]

private lemma giI_sq : giI ^ 2 = (-1 : GI) := by
  ext <;> decide

private lemma giI_pow_even (j : ℕ) : giI ^ (2 * j) = (((-1 : ℤ) ^ j : ℤ) : GI) := by
  rw [pow_mul, giI_sq]
  push_cast
  rfl

private lemma giI_pow_odd (j : ℕ) : giI ^ (2 * j + 1) = (((-1 : ℤ) ^ j : ℤ) : GI) * giI := by
  rw [pow_succ, giI_pow_even]

private lemma sum_range_even_odd {R : Type*} [CommRing R] (m : ℕ) (f : ℕ → R) :
    ∑ k ∈ range (2 * m + 2), f k =
      (∑ j ∈ range (m + 1), f (2 * j)) + ∑ j ∈ range (m + 1), f (2 * j + 1) := by
  induction m with
  | zero => simp [Finset.sum_range_succ]
  | succ k ih =>
    rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ (f := fun j => f (2 * j)) (k + 1),
      Finset.sum_range_succ (f := fun j => f (2 * j + 1)) (k + 1),
      show 2 * (k + 1) = 2 * k + 2 by omega,
      show 2 * k + 2 + 1 = 2 * k + 3 by omega]
    ring

private def giRePow (s t : ℤ) (m : ℕ) : ℤ :=
  ∑ j ∈ range (m + 1),
    ((2 * m + 1).choose (2 * j) : ℤ) * (-1) ^ j * s ^ (2 * m + 1 - 2 * j) * t ^ (2 * j)

private def giImPow (s t : ℤ) (m : ℕ) : ℤ :=
  ∑ j ∈ range (m + 1),
    ((2 * m + 1).choose (2 * j + 1) : ℤ) * (-1) ^ j * s ^ (2 * m - 2 * j) * t ^ (2 * j + 1)

private lemma gi_pow_odd (s t : ℤ) (m : ℕ) :
    (⟨s, t⟩ : GI) ^ (2 * m + 1) = ⟨giRePow s t m, giImPow s t m⟩ := by
  rw [gi_mk_eq s t, add_comm, add_pow]
  rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega, sum_range_even_odd]
  have hev : ∑ j ∈ range (m + 1),
      ((t : GI) * giI) ^ (2 * j) * (s : GI) ^ (2 * m + 1 - 2 * j) * ((2 * m + 1).choose (2 * j) : GI) =
      ((giRePow s t m : ℤ) : GI) := by
    unfold giRePow
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_pow, giI_pow_even]
    push_cast
    ring
  have hodd : ∑ j ∈ range (m + 1),
      ((t : GI) * giI) ^ (2 * j + 1) * (s : GI) ^ (2 * m + 1 - (2 * j + 1)) *
        ((2 * m + 1).choose (2 * j + 1) : GI) =
      ((giImPow s t m : ℤ) : GI) * giI := by
    unfold giImPow
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_pow, giI_pow_odd]
    push_cast
    ring
  rw [hev, hodd, gi_mk_eq]

private lemma gi_mul_re (a b : GI) : (a * b).re = a.re * b.re - a.im * b.im := by simp; ring
private lemma gi_mul_im (a b : GI) : (a * b).im = a.re * b.im + a.im * b.re := by simp
private lemma gi_intCast_re (n : ℤ) : ((n : GI)).re = n := by simp
private lemma gi_intCast_im (n : ℤ) : ((n : GI)).im = 0 := by simp

private lemma gi_norm_pow (z : GI) (n : ℕ) : (z ^ n).norm = z.norm ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Zsqrtd.norm_mul, ih]

private lemma int_dvd_one_iff {a : ℤ} (h : a ∣ 1) : a = 1 ∨ a = -1 :=
  Int.isUnit_iff.mp (isUnit_of_dvd_one h)

private lemma gi_unit_eq_pow (u : GIˣ) {e : ℕ} (he : Odd e) : ∃ v : GI, v ^ e = (u : GI) := by
  have hnorm_unit : IsUnit (u : GI).norm := (Zsqrtd.isUnit_iff_norm_isUnit _).mp u.isUnit
  have hnorm_nonneg : 0 ≤ (u : GI).norm := Zsqrtd.norm_nonneg (by omega) _
  have hnorm1 : (u : GI).norm = 1 := by
    rcases Int.isUnit_iff.mp hnorm_unit with h | h
    · exact h
    · omega
  have hsq : (u : GI).re ^ 2 + (u : GI).im ^ 2 = 1 := by
    rw [Zsqrtd.norm_def] at hnorm1
    linarith
  have hcases : (u : GI) = ⟨1, 0⟩ ∨ (u : GI) = ⟨-1, 0⟩ ∨ (u : GI) = ⟨0, 1⟩ ∨ (u : GI) = ⟨0, -1⟩ := by
    have ha : (u : GI).re = -1 ∨ (u : GI).re = 0 ∨ (u : GI).re = 1 := by
      have : (u : GI).re ^ 2 ≤ 1 := by nlinarith
      have : -1 ≤ (u : GI).re ∧ (u : GI).re ≤ 1 := by constructor <;> nlinarith
      omega
    have hb : (u : GI).im = -1 ∨ (u : GI).im = 0 ∨ (u : GI).im = 1 := by
      have : (u : GI).im ^ 2 ≤ 1 := by nlinarith
      have : -1 ≤ (u : GI).im ∧ (u : GI).im ≤ 1 := by constructor <;> nlinarith
      omega
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
    · exfalso; rw [ha, hb] at hsq; norm_num at hsq
    · right; left; exact Zsqrtd.ext ha hb
    · exfalso; rw [ha, hb] at hsq; norm_num at hsq
    · right; right; right; exact Zsqrtd.ext ha hb
    · exfalso; rw [ha, hb] at hsq; norm_num at hsq
    · right; right; left; exact Zsqrtd.ext ha hb
    · exfalso; rw [ha, hb] at hsq; norm_num at hsq
    · left; exact Zsqrtd.ext ha hb
    · exfalso; rw [ha, hb] at hsq; norm_num at hsq
  have hI4 : (⟨0, 1⟩ : GI) ^ 4 = 1 := by ext <;> decide
  have hI3 : (⟨0, 1⟩ : GI) ^ 3 = ⟨0, -1⟩ := by ext <;> decide
  have hmI4 : (⟨0, -1⟩ : GI) ^ 4 = 1 := by ext <;> decide
  have hmI3 : (⟨0, -1⟩ : GI) ^ 3 = ⟨0, 1⟩ := by ext <;> decide
  rcases hcases with hu | hu | hu | hu
  · refine ⟨⟨1, 0⟩, ?_⟩
    rw [hu]; exact one_pow e
  · refine ⟨⟨-1, 0⟩, ?_⟩
    rw [hu]
    change (-1 : GI) ^ e = -1
    exact he.neg_one_pow
  · rw [hu]
    obtain ⟨m, rfl⟩ := he
    rcases Nat.even_or_odd m with ⟨d, hd⟩ | ⟨d, hd⟩
    · refine ⟨⟨0, 1⟩, ?_⟩
      rw [show 2 * m + 1 = 4 * d + 1 by omega, pow_add, pow_mul, hI4, one_pow, one_mul, pow_one]
    · refine ⟨⟨0, -1⟩, ?_⟩
      rw [show 2 * m + 1 = 4 * d + 3 by omega, pow_add, pow_mul, hmI4, one_pow, one_mul, hmI3]
  · rw [hu]
    obtain ⟨m, rfl⟩ := he
    rcases Nat.even_or_odd m with ⟨d, hd⟩ | ⟨d, hd⟩
    · refine ⟨⟨0, -1⟩, ?_⟩
      rw [show 2 * m + 1 = 4 * d + 1 by omega, pow_add, pow_mul, hmI4, one_pow, one_mul, pow_one]
    · refine ⟨⟨0, 1⟩, ?_⟩
      rw [show 2 * m + 1 = 4 * d + 3 by omega, pow_add, pow_mul, hI4, one_pow, one_mul, hI3]

private lemma gi_pow_sub_dvd (d : ℤ) (z₁ z₂ : GI) (hre : d ∣ z₁.re - z₂.re)
    (him : d ∣ z₁.im - z₂.im) (n : ℕ) :
    d ∣ (z₁ ^ n).re - (z₂ ^ n).re ∧ d ∣ (z₁ ^ n).im - (z₂ ^ n).im := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    obtain ⟨a, ha⟩ := ih.1
    obtain ⟨b, hb⟩ := ih.2
    obtain ⟨c, hc⟩ := hre
    obtain ⟨e, he⟩ := him
    have hr1 : (z₁ ^ k).re = (z₂ ^ k).re + d * a := by linarith
    have hi1 : (z₁ ^ k).im = (z₂ ^ k).im + d * b := by linarith
    have hr2 : z₁.re = z₂.re + d * c := by linarith
    have hi2 : z₁.im = z₂.im + d * e := by linarith
    constructor
    · simp only [gi_mul_re]
      rw [hr1, hi1, hr2, hi2]
      refine ⟨a * z₂.re + (z₂ ^ k).re * c + d * a * c -
        (b * z₂.im + (z₂ ^ k).im * e + d * b * e), ?_⟩
      ring
    · simp only [gi_mul_im]
      rw [hr1, hi1, hr2, hi2]
      refine ⟨a * z₂.im + (z₂ ^ k).re * e + d * a * e +
        (b * z₂.re + (z₂ ^ k).im * c + d * b * c), ?_⟩
      ring

private lemma exists_pow_of_mul_eq_pow_nat {a b c e : ℕ} (hcop : Nat.Coprime a b)
    (heq : a * b = c ^ e) : (∃ u : ℕ, a = u ^ e) ∧ (∃ v : ℕ, b = v ^ e) := by
  have hu : ∃ u : ℕ, a = u ^ e := exists_eq_pow_of_mul_eq_pow (by
    change IsUnit (a.gcd b); rw [hcop.gcd_eq_one]; exact isUnit_one) heq
  have hv : ∃ v : ℕ, b = v ^ e := exists_eq_pow_of_mul_eq_pow (by
    change IsUnit (b.gcd a); rw [hcop.symm.gcd_eq_one]; exact isUnit_one) (mul_comm a b ▸ heq)
  exact ⟨hu, hv⟩

/-! ## Section 2: Lebesgue's 1850 theorem (`X ^ 2 + 1 ≠ u ^ e` for even `X > 0`, odd `e ≥ 3`) -/

private lemma choose_two_mul_identity {e k : ℕ} (hk : 1 ≤ k) (hke : 2 * k ≤ e) :
    2 * k * (2 * k - 1) * e.choose (2 * k) = e * (e - 1) * (e - 2).choose (2 * k - 2) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial hke
  have h2 := Nat.choose_mul_factorial_mul_factorial (show 2 * k - 2 ≤ e - 2 by omega)
  have hfac_e : e.factorial = e * (e - 1) * (e - 2).factorial := by
    have he2 : e = (e - 2) + 2 := by omega
    conv_lhs => rw [he2]
    simp only [Nat.factorial_succ]
    have h1' : e - 2 + 1 = e - 1 := by omega
    have h2' : e - 1 + 1 = e := by omega
    rw [h1', h2']
    ring
  have hfac_k : (2 * k).factorial = 2 * k * (2 * k - 1) * (2 * k - 2).factorial := by
    have hk2 : 2 * k = (2 * k - 2) + 2 := by omega
    conv_lhs => rw [hk2]
    simp only [Nat.factorial_succ]
    have h1' : 2 * k - 2 + 1 = 2 * k - 1 := by omega
    have h2' : 2 * k - 1 + 1 = 2 * k := by omega
    rw [h1', h2']
    ring
  have hsub : e - 2 - (2 * k - 2) = e - 2 * k := by omega
  rw [hsub] at h2
  have hpos : 0 < (2 * k - 2).factorial * (e - 2 * k).factorial :=
    mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hmul : 2 * k * (2 * k - 1) * e.choose (2 * k) * ((2 * k - 2).factorial * (e - 2 * k).factorial) =
      e * (e - 1) * (e - 2).choose (2 * k - 2) * ((2 * k - 2).factorial * (e - 2 * k).factorial) := by
    calc
      2 * k * (2 * k - 1) * e.choose (2 * k) * ((2 * k - 2).factorial * (e - 2 * k).factorial)
          = e.choose (2 * k) * (2 * k * (2 * k - 1) * (2 * k - 2).factorial) * (e - 2 * k).factorial := by ring
      _ = e.choose (2 * k) * (2 * k).factorial * (e - 2 * k).factorial := by rw [← hfac_k]
      _ = e.factorial := h1
      _ = e * (e - 1) * (e - 2).factorial := hfac_e
      _ = e * (e - 1) * ((e - 2).choose (2 * k - 2) * (2 * k - 2).factorial * (e - 2 * k).factorial) := by rw [← h2]
      _ = e * (e - 1) * (e - 2).choose (2 * k - 2) * ((2 * k - 2).factorial * (e - 2 * k).factorial) := by ring
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

private lemma padicVal_two_add_one_le (k : ℕ) (hk : 1 ≤ k) :
    padicValNat 2 k + 1 ≤ k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set v := padicValNat 2 k
  have hpow : 2 ^ v ≤ k := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  have hlin : ∀ t, t + 1 ≤ 2 ^ t := by
    intro t
    induction t with
    | zero => decide
    | succ n ih =>
      rw [pow_succ]
      omega
  exact le_trans (hlin v) hpow

private theorem lebesgue_even {X u e : ℕ} (hXpos : 0 < X) (hXeven : X % 2 = 0)
    (he3 : 3 ≤ e) (heodd : Odd e) (heq : X ^ 2 + 1 = u ^ e) : False := by
  obtain ⟨x, hx⟩ : ∃ x : ℤ, (X : ℤ) = 2 * x := ⟨(X / 2 : ℕ), by omega⟩
  obtain ⟨m, rfl⟩ := heodd
  have hm1 : 1 ≤ m := by omega
  let z : GI := ⟨(X : ℤ), 1⟩
  let zbar : GI := ⟨(X : ℤ), -1⟩
  have hcop : IsCoprime z zbar := by
    refine ⟨⟨x, -1⟩, ⟨-x, 0⟩, ?_⟩
    ext
    · simp [z, zbar, hx]
    · simp [z, zbar, hx]; ring
  have hmul : z * zbar = ((u : ℤ) : GI) ^ (2 * m + 1) := by
    have hZ : (X : ℤ) ^ 2 + 1 = (u : ℤ) ^ (2 * m + 1) := by exact_mod_cast heq
    have hmul' : z * zbar = (((X : ℤ) ^ 2 + 1 : ℤ) : GI) := by
      ext <;> simp only [gi_mul_re, gi_mul_im, gi_intCast_re, gi_intCast_im, z, zbar] <;> ring
    rw [hmul', hZ]
    push_cast
    rfl
  obtain ⟨w, eps, hweps⟩ := exists_associated_pow_of_mul_eq_pow' hcop hmul
  obtain ⟨v, hv⟩ := gi_unit_eq_pow eps ⟨m, rfl⟩
  let q : GI := w * v
  have hqe : q ^ (2 * m + 1) = z := by
    dsimp only [q]
    rw [mul_pow, hv, hweps]
  let s : ℤ := q.re
  let t : ℤ := q.im
  have hqmk : q = ⟨s, t⟩ := rfl
  rw [hqmk, gi_pow_odd] at hqe
  have hRe : giRePow s t m = (X : ℤ) := congrArg Zsqrtd.re hqe
  have hIm : giImPow s t m = 1 := congrArg Zsqrtd.im hqe
  -- `t ∣ 1`, so `t = ±1` and `t ^ 2 = 1`.
  have ht_dvd : t ∣ 1 := by
    rw [← hIm]
    unfold giImPow
    apply Finset.dvd_sum
    intro j _
    rw [pow_succ]
    exact dvd_mul_of_dvd_right (dvd_mul_left t _) _
  have ht2 : t ^ 2 = 1 := by
    rcases int_dvd_one_iff ht_dvd with h | h <;> simp [h]
  -- `s ^ 2 + t ^ 2 = u` is odd, hence `2 ∣ s`.
  have huodd : u % 2 = 1 := by
    have hu_pow_odd : u ^ (2 * m + 1) % 2 = 1 := by
      rw [← heq]
      have : X ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, hXeven]
      omega
    rcases Nat.mod_two_eq_zero_or_one u with h | h
    · exfalso
      have h2u : 2 ∣ u := by omega
      have : 2 ∣ u ^ (2 * m + 1) := dvd_pow h2u (by omega)
      omega
    · exact h
  have hnorm_eq : (s ^ 2 + t ^ 2) ^ (2 * m + 1) = (u : ℤ) ^ (2 * m + 1) := by
    have h1 : (q ^ (2 * m + 1)).norm = z.norm := congrArg Zsqrtd.norm (by rw [hqmk, gi_pow_odd]; exact hqe)
    rw [gi_norm_pow] at h1
    have hqn : q.norm = s ^ 2 + t ^ 2 := by
      dsimp only [s, t]
      rw [Zsqrtd.norm_def]
      ring
    have hzn : z.norm = (u : ℤ) ^ (2 * m + 1) := by
      dsimp only [z]
      rw [Zsqrtd.norm_def]
      have hZ : (X : ℤ) ^ 2 + 1 = (u : ℤ) ^ (2 * m + 1) := by exact_mod_cast heq
      linarith
    rw [hqn, hzn] at h1
    exact h1
  have hst_u : s ^ 2 + t ^ 2 = (u : ℤ) := by
    have hpos1 : (0 : ℤ) ≤ s ^ 2 + t ^ 2 := by positivity
    have hpos2 : (0 : ℤ) ≤ (u : ℤ) := by positivity
    have hnat : (s ^ 2 + t ^ 2).natAbs ^ (2 * m + 1) = u ^ (2 * m + 1) := by
      have h := congrArg Int.natAbs hnorm_eq
      simpa only [Int.natAbs_pow, Int.natAbs_natCast] using h
    have habs : (s ^ 2 + t ^ 2).natAbs = u := Nat.pow_left_injective (by omega) hnat
    omega
  have h2s : (2 : ℤ) ∣ s := by
    have hs2_even : s ^ 2 % 2 = 0 := by omega
    have hs_even : s % 2 = 0 := by
      rcases Int.emod_two_eq_zero_or_one s with h | h
      · exact h
      · exfalso
        have : s ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, h]; norm_num
        omega
    exact Int.dvd_of_emod_eq_zero hs_even
  -- `s ≠ 0` (otherwise `X = giRePow 0 t m = 0`).
  have hsne : s ≠ 0 := by
    intro hs0
    have hX0 : giRePow 0 t m = 0 := by
      unfold giRePow
      apply Finset.sum_eq_zero
      intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [zero_pow (by omega : 2 * m + 1 - 2 * j ≠ 0)]
      ring
    rw [hs0, hX0] at hRe
    omega
  -- Mod 4 gives `t = (-1) ^ m`.
  have hIm_split :
      giImPow s t m = t * (-1) ^ m +
        ∑ j ∈ range m, ((2 * m + 1).choose (2 * j + 1) : ℤ) * (-1) ^ j * s ^ (2 * m - 2 * j) * t ^ (2 * j + 1) := by
    unfold giImPow
    rw [Finset.sum_range_succ, add_comm]
    have hlast : ((2 * m + 1).choose (2 * m + 1) : ℤ) * (-1) ^ m * s ^ (2 * m - 2 * m) * t ^ (2 * m + 1) =
        t * (-1) ^ m := by
      rw [Nat.choose_self, Nat.sub_self, pow_zero, pow_succ, pow_mul, ht2, one_pow]
      ring
    rw [hlast]
  have h4_sum : (4 : ℤ) ∣ ∑ j ∈ range m,
      ((2 * m + 1).choose (2 * j + 1) : ℤ) * (-1) ^ j * s ^ (2 * m - 2 * j) * t ^ (2 * j + 1) := by
    apply Finset.dvd_sum
    intro j hj
    have hjm : j < m := mem_range.mp hj
    have h4s : (4 : ℤ) ∣ s ^ (2 * m - 2 * j) := by
      have h22 : (2 : ℤ) ^ 2 ∣ s ^ 2 := pow_dvd_pow_of_dvd h2s 2
      have hpow : s ^ 2 ∣ s ^ (2 * m - 2 * j) := pow_dvd_pow s (by omega)
      exact dvd_trans (by norm_num : (4 : ℤ) ∣ 2 ^ 2) (dvd_trans h22 hpow)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h4s _) _
  have ht_sign : t * (-1 : ℤ) ^ m = 1 := by
    have h4 : (4 : ℤ) ∣ 1 - t * (-1 : ℤ) ^ m := by
      have : 1 - t * (-1 : ℤ) ^ m = ∑ j ∈ range m,
          ((2 * m + 1).choose (2 * j + 1) : ℤ) * (-1) ^ j * s ^ (2 * m - 2 * j) * t ^ (2 * j + 1) := by
        linarith [hIm, hIm_split]
      rw [this]
      exact h4_sum
    have hpm : t * (-1 : ℤ) ^ m = 1 ∨ t * (-1 : ℤ) ^ m = -1 := by
      have h1 : (t * (-1 : ℤ) ^ m) ^ 2 = 1 := by
        rw [mul_pow, ht2, one_mul, ← pow_mul, mul_comm m 2, pow_mul]
        norm_num
      exact sq_eq_one_iff.mp h1
    rcases hpm with h | h
    · exact h
    · exfalso
      rw [h] at h4
      omega
  -- Subtract `1 = t * (-1) ^ m` and reindex by `k = m - j` (`1 ≤ k ≤ m`):
  have hzero_j : ∑ j ∈ range m,
      ((2 * m + 1).choose (2 * j + 1) : ℤ) * (-1) ^ j * s ^ (2 * m - 2 * j) = 0 := by
    have h1 : ∑ j ∈ range m,
        ((2 * m + 1).choose (2 * j + 1) : ℤ) * (-1) ^ j * s ^ (2 * m - 2 * j) * t ^ (2 * j + 1) = 0 := by
      linarith [hIm, hIm_split, ht_sign]
    have h2 : ∑ j ∈ range m,
        ((2 * m + 1).choose (2 * j + 1) : ℤ) * (-1) ^ j * s ^ (2 * m - 2 * j) * t ^ (2 * j + 1) =
        (∑ j ∈ range m, ((2 * m + 1).choose (2 * j + 1) : ℤ) * (-1) ^ j * s ^ (2 * m - 2 * j)) * t := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_succ, pow_mul, ht2, one_pow, one_mul]
    rw [h2] at h1
    have htne : t ≠ 0 := by intro h0; rw [h0] at ht2; norm_num at ht2
    exact (mul_eq_zero.mp h1).resolve_right htne
  -- Reindex `k = m - j`: `∑ k ∈ Ico 1 (m + 1), C(2m+1, 2k) * (-1)^k * s^(2k) = 0`.
  have hzero_k : ∑ k ∈ Ico 1 (m + 1),
      ((2 * m + 1).choose (2 * k) : ℤ) * (-1) ^ k * s ^ (2 * k) = 0 := by
    have hbij : ∑ k ∈ Ico 1 (m + 1),
        ((2 * m + 1).choose (2 * k) : ℤ) * (-1) ^ k * s ^ (2 * k) =
        (-1 : ℤ) ^ m * ∑ j ∈ range m,
          ((2 * m + 1).choose (2 * j + 1) : ℤ) * (-1) ^ j * s ^ (2 * m - 2 * j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => m - k) ?_ ?_ ?_ ?_
      · intro k hk
        have := mem_Ico.mp hk
        exact mem_range.mpr (by omega)
      · intro k₁ hk₁ k₂ hk₂ heq_k
        have := mem_Ico.mp hk₁; have := mem_Ico.mp hk₂; omega
      · intro j hj
        have := mem_range.mp hj
        exact ⟨m - j, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        have hkm : 1 ≤ k ∧ k ≤ m := by have := mem_Ico.mp hk; omega
        have hch : (2 * m + 1).choose (2 * k) = (2 * m + 1).choose (2 * (m - k) + 1) := by
          rw [← Nat.choose_symm (show 2 * k ≤ 2 * m + 1 by omega)]
          congr 1; omega
        have hexp : 2 * m - 2 * (m - k) = 2 * k := by omega
        have hsign : (-1 : ℤ) ^ m * (-1 : ℤ) ^ (m - k) = (-1 : ℤ) ^ k := by
          rw [← pow_add, show m + (m - k) = 2 * (m - k) + k by omega, pow_add, pow_mul]
          norm_num
        rw [hch, hexp]
        calc
          ((2 * m + 1).choose (2 * (m - k) + 1) : ℤ) * (-1) ^ k * s ^ (2 * k)
              = ((2 * m + 1).choose (2 * (m - k) + 1) : ℤ) * ((-1) ^ m * (-1) ^ (m - k)) * s ^ (2 * k) := by
                rw [hsign]
          _ = (-1) ^ m * (((2 * m + 1).choose (2 * (m - k) + 1) : ℤ) * (-1) ^ (m - k) * s ^ (2 * k)) := by ring
    rw [hbij, hzero_j, mul_zero]
  -- 2-adic valuation finish on `hzero_k`:
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set e := 2 * m + 1
  set a := padicValNat 2 s.natAbs
  set c := padicValNat 2 (e - 1)
  have ha1 : 1 ≤ a := by
    have h2nat : 2 ∣ s.natAbs := Int.natCast_dvd.mp h2s
    exact one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.mpr hsne) h2nat
  have hc1 : 1 ≤ c := by
    have h2e : 2 ∣ e - 1 := by omega
    exact one_le_padicValNat_of_dvd (by omega) h2e
  -- Split `k = 1` from `k ∈ Ico 2 (m + 1)`.
  have hsplit_k : ∑ k ∈ Ico 1 (m + 1), ((e.choose (2 * k) : ℤ) * (-1) ^ k * s ^ (2 * k)) =
      -((e.choose 2 : ℤ) * s ^ 2) +
        ∑ k ∈ Ico 2 (m + 1), ((e.choose (2 * k) : ℤ) * (-1) ^ k * s ^ (2 * k)) := by
    rw [show Ico 1 (m + 1) = {1} ∪ Ico 2 (m + 1) by
      ext k; simp only [mem_Ico, mem_union, mem_singleton]; omega]
    rw [Finset.sum_union (by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [mem_singleton] at hk1; simp only [mem_Ico] at hk2; omega)]
    simp
  -- Every `k ≥ 2` term is divisible by `2 ^ (c + 2 * a)`.
  have htail_dvd : ((2 : ℤ) ^ (c + 2 * a)) ∣
      ∑ k ∈ Ico 2 (m + 1), ((e.choose (2 * k) : ℤ) * (-1) ^ k * s ^ (2 * k)) := by
    apply Finset.dvd_sum
    intro k hk
    have hk2 : 2 ≤ k := (mem_Ico.mp hk).1
    have hkm : k ≤ m := by have := (mem_Ico.mp hk).2; omega
    suffices hnat : 2 ^ (c + 2 * a) ∣ e.choose (2 * k) * s.natAbs ^ (2 * k) by
      have hZ : ((2 : ℤ) ^ (c + 2 * a)) ∣ ((e.choose (2 * k) * s.natAbs ^ (2 * k) : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr hnat
      push_cast at hZ
      have hsabs : |s| ^ (2 * k) = s ^ (2 * k) := by
        rw [pow_mul, pow_mul, sq_abs]
      rw [hsabs] at hZ
      exact dvd_trans hZ ⟨(-1) ^ k, by ring⟩
    have hid := choose_two_mul_identity (e := e) (k := k) (by omega) (by omega)
    set vk := padicValNat 2 k
    have hvk_le : 1 + vk ≤ 2 * (k - 1) * a := by
      have h1 := padicVal_two_add_one_le k (by omega)
      have h2 : k ≤ 2 * (k - 1) := by omega
      have h3 : 2 * (k - 1) ≤ 2 * (k - 1) * a := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hd_num : 2 ^ (c + 2 * k * a) ∣
        (2 * k * (2 * k - 1)) * (e.choose (2 * k) * s.natAbs ^ (2 * k)) := by
      rw [show (2 * k * (2 * k - 1)) * (e.choose (2 * k) * s.natAbs ^ (2 * k)) =
        (2 * k * (2 * k - 1) * e.choose (2 * k)) * s.natAbs ^ (2 * k) by ring, hid, pow_add]
      have hd1 : 2 ^ c ∣ e * (e - 1) * (e - 2).choose (2 * k - 2) :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_right pow_padicValNat_dvd _) _
      have hd2 : 2 ^ (2 * k * a) ∣ s.natAbs ^ (2 * k) := by
        rw [mul_comm (2 * k) a, pow_mul]
        exact pow_dvd_pow_of_dvd pow_padicValNat_dvd (2 * k)
      exact mul_dvd_mul hd1 hd2
    have hmul_eq : 2 * k * a = 2 * a + 2 * (k - 1) * a := by
      zify [show 1 ≤ k by omega]; ring
    have hpow_le : 2 ^ ((1 + vk) + (c + 2 * a)) ∣ 2 ^ (c + 2 * k * a) :=
      Nat.pow_dvd_pow 2 (by omega)
    have hd_step : 2 ^ (1 + vk) * 2 ^ (c + 2 * a) ∣
        (2 * k * (2 * k - 1)) * (e.choose (2 * k) * s.natAbs ^ (2 * k)) := by
      rw [← pow_add]
      exact dvd_trans hpow_le hd_num
    let qk := k / 2 ^ vk
    have hkq : 2 ^ vk * qk = k := Nat.mul_div_cancel' pow_padicValNat_dvd
    have hqodd : qk % 2 = 1 := by
      by_contra h
      have h2q : 2 ∣ qk := by omega
      have hdv : 2 ^ (vk + 1) ∣ k := by
        rw [pow_succ, ← hkq]
        exact mul_dvd_mul_left _ h2q
      have hle := (padicValNat_dvd_iff_le (by omega : k ≠ 0)).mp hdv
      omega
    have hfac2k : 2 * k * (2 * k - 1) = 2 ^ (1 + vk) * (qk * (2 * k - 1)) := by
      rw [pow_add, pow_one, ← hkq]; ring
    rw [hfac2k, mul_assoc] at hd_step
    have hd_cancel := (mul_dvd_mul_iff_left (pow_pos (by decide : 0 < 2) _).ne').mp hd_step
    have hcop_odd : Nat.Coprime (2 ^ (c + 2 * a)) (qk * (2 * k - 1)) := by
      apply Nat.Coprime.pow_left
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).mul_right
        (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))
    exact hcop_odd.dvd_of_dvd_mul_left hd_cancel
  -- Therefore `2 ^ (c + 2 * a)` divides the `k = 1` term `e.choose 2 * s ^ 2`!
  have hk1_dvd : ((2 : ℤ) ^ (c + 2 * a)) ∣ (e.choose 2 : ℤ) * s ^ 2 := by
    have hsum0 : (e.choose 2 : ℤ) * s ^ 2 =
        ∑ k ∈ Ico 2 (m + 1), ((e.choose (2 * k) : ℤ) * (-1) ^ k * s ^ (2 * k)) := by
      linarith [hzero_k, hsplit_k]
    rw [hsum0]
    exact htail_dvd
  have hk1_nat : 2 ^ (c + 2 * a) ∣ e.choose 2 * s.natAbs ^ 2 := by
    have h := Int.natAbs_dvd_natAbs.mpr hk1_dvd
    simpa only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast,
      show (2 : ℤ).natAbs = 2 by decide] using h
  -- Compute `padicValNat 2 (e.choose 2 * s.natAbs ^ 2) = c - 1 + 2 * a < c + 2 * a`, contradiction!
  have hch2 : 2 * e.choose 2 = e * (e - 1) := by
    have h := choose_two_mul_identity (e := e) (k := 1) (by decide) (by omega)
    simpa using h
  have hch2_pos : e.choose 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hch2
    have hpos : 0 < e * (e - 1) := mul_pos (by omega) (by omega)
    omega
  have hv_ch2 : padicValNat 2 (e.choose 2) = c - 1 := by
    have h1 := congrArg (padicValNat 2) hch2
    rw [padicValNat.mul (by decide) hch2_pos, padicValNat.self (by decide),
      padicValNat.mul (by omega) (by omega),
      padicValNat.eq_zero_of_not_dvd (by omega : ¬ 2 ∣ e), zero_add] at h1
    omega
  have hval_prod : padicValNat 2 (e.choose 2 * s.natAbs ^ 2) = c - 1 + 2 * a := by
    rw [padicValNat.mul hch2_pos (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hsne)),
      hv_ch2, padicValNat.pow s.natAbs 2]
  have hle := (padicValNat_dvd_iff_le (mul_ne_zero hch2_pos (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hsne)))).mp hk1_nat
  omega

/-! ## Section 3: Nagell's 1920 theorem (`X ^ 2 + 1 ≠ 2 * u ^ e` with `2 ^ (e - 1) ∣ X + 1`) -/

private lemma binom_mod_sq (s η : ℤ) (n : ℕ) (hn : 1 ≤ n) :
    s ^ 2 ∣ (s + η) ^ n - (η ^ n + (n : ℤ) * η ^ (n - 1) * s) := by
  rw [add_pow]
  have hsplit : ∑ k ∈ range (n + 1), s ^ k * η ^ (n - k) * (n.choose k : ℤ) =
      η ^ n + (n : ℤ) * η ^ (n - 1) * s +
      ∑ k ∈ Ico 2 (n + 1), s ^ k * η ^ (n - k) * (n.choose k : ℤ) := by
    rw [show range (n + 1) = {0, 1} ∪ Ico 2 (n + 1) by
      ext k; simp only [mem_range, mem_union, mem_insert, mem_singleton, mem_Ico]; omega]
    rw [Finset.sum_union (by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [mem_insert, mem_singleton] at hk1; simp only [mem_Ico] at hk2; omega)]
    rw [Finset.sum_pair (by decide)]
    simp [Nat.choose_one_right]
    ring
  rw [hsplit, add_sub_cancel_left]
  apply Finset.dvd_sum
  intro k hk
  have hk2 : 2 ≤ k := (mem_Ico.mp hk).1
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow s hk2) _) _

private lemma binom_mod_cube (s η : ℤ) (n : ℕ) (hn : 2 ≤ n) :
    s ^ 3 ∣ (η - s) ^ n - (η ^ n - (n : ℤ) * η ^ (n - 1) * s + (n.choose 2 : ℤ) * η ^ (n - 2) * s ^ 2) := by
  rw [show η - s = (-s) + η by ring, add_pow]
  have hsplit : ∑ k ∈ range (n + 1), (-s) ^ k * η ^ (n - k) * (n.choose k : ℤ) =
      (η ^ n - (n : ℤ) * η ^ (n - 1) * s + (n.choose 2 : ℤ) * η ^ (n - 2) * s ^ 2) +
      ∑ k ∈ Ico 3 (n + 1), (-s) ^ k * η ^ (n - k) * (n.choose k : ℤ) := by
    rw [show range (n + 1) = {0, 1, 2} ∪ Ico 3 (n + 1) by
      ext k; simp only [mem_range, mem_union, mem_insert, mem_singleton, mem_Ico]; omega]
    rw [Finset.sum_union (by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [mem_insert, mem_singleton] at hk1; simp only [mem_Ico] at hk2; omega)]
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp [Nat.choose_one_right]
    ring
  rw [hsplit, add_sub_cancel_left]
  apply Finset.dvd_sum
  intro k hk
  have hk3 : 3 ≤ k := (mem_Ico.mp hk).1
  have hpow : s ^ 3 ∣ (-s) ^ k := by
    rw [neg_pow]
    exact dvd_mul_of_dvd_right (pow_dvd_pow s hk3) _
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpow _) _

private lemma binom_mod_one (s η : ℤ) (n : ℕ) : s ∣ (s + η) ^ n - η ^ n := by
  rw [add_pow]
  have hsplit : ∑ k ∈ range (n + 1), s ^ k * η ^ (n - k) * (n.choose k : ℤ) =
      η ^ n + ∑ k ∈ Ico 1 (n + 1), s ^ k * η ^ (n - k) * (n.choose k : ℤ) := by
    rw [show range (n + 1) = {0} ∪ Ico 1 (n + 1) by
      ext k; simp only [mem_range, mem_union, mem_singleton, mem_Ico]; omega]
    rw [Finset.sum_union (by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [mem_singleton] at hk1; simp only [mem_Ico] at hk2; omega)]
    simp
  rw [hsplit, add_sub_cancel_left]
  apply Finset.dvd_sum
  intro k hk
  have hk1 : 1 ≤ k := (mem_Ico.mp hk).1
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self s (by omega)) _) _

private lemma gi_one_one_pow_three_mod_four (d : ℕ) :
    ((⟨1, 1⟩ : GI) ^ (4 * d + 3)).re + ((⟨1, 1⟩ : GI) ^ (4 * d + 3)).im = 0 := by
  have h4 : (⟨1, 1⟩ : GI) ^ 4 = ((-4 : ℤ) : GI) := by ext <;> decide
  have h3 : (⟨1, 1⟩ : GI) ^ 3 = ⟨-2, 2⟩ := by ext <;> decide
  rw [pow_add, pow_mul, h4, h3]
  have hpow : (((-4 : ℤ) : GI) ^ d) = ((((-4 : ℤ) ^ d : ℤ) : GI)) := by push_cast; rfl
  rw [hpow]
  change ((-4 : ℤ) ^ d * (-2) + (-1) * (0 * 2)) + ((-4 : ℤ) ^ d * 2 + 0 * (-2)) = 0
  ring

private lemma gi_one_neg_one_pow_one_mod_four (d : ℕ) :
    ((⟨1, -1⟩ : GI) ^ (4 * d + 1)).re + ((⟨1, -1⟩ : GI) ^ (4 * d + 1)).im = 0 := by
  have h4 : (⟨1, -1⟩ : GI) ^ 4 = ((-4 : ℤ) : GI) := by ext <;> decide
  rw [pow_add, pow_mul, h4, pow_one]
  have hpow : (((-4 : ℤ) : GI) ^ d) = ((((-4 : ℤ) ^ d : ℤ) : GI)) := by push_cast; rfl
  rw [hpow]
  change ((-4 : ℤ) ^ d * 1 + (-1) * (0 * (-1))) + ((-4 : ℤ) ^ d * (-1) + 0 * 1) = 0
  ring

private theorem nagell_odd {X : ℤ} {u e : ℕ} (hXabs : 2 ≤ X.natAbs) (hXodd : X % 2 = 1)
    (huodd : u % 2 = 1) (he3 : 3 ≤ e) (heodd : Odd e)
    (heq : X ^ 2 + 1 = 2 * (u : ℤ) ^ e) (hdvdX : (2 : ℤ) ^ (e - 1) ∣ X + 1) : False := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, X = 2 * k + 1 := ⟨(X - 1) / 2, by omega⟩
  obtain ⟨m, rfl⟩ := heodd
  have hm1 : 1 ≤ m := by omega
  let α : GI := ⟨k + 1, -k⟩
  let β : GI := ⟨k + 1, k⟩
  have hcop : IsCoprime α β := by
    refine ⟨⟨-k, 0⟩, ⟨1, -k⟩, ?_⟩
    ext <;> simp [α, β] <;> ring
  have hmul : α * β = ((u : ℤ) : GI) ^ (2 * m + 1) := by
    have hnorm : (k + 1) ^ 2 + k ^ 2 = (u : ℤ) ^ (2 * m + 1) := by
      rw [hk] at heq; linarith
    have hmul' : α * β = ((((k + 1) ^ 2 + k ^ 2 : ℤ)) : GI) := by
      ext <;> simp only [gi_mul_re, gi_mul_im, gi_intCast_re, gi_intCast_im, α, β] <;> ring
    rw [hmul', hnorm]
    push_cast
    rfl
  obtain ⟨w, eps, hweps⟩ := exists_associated_pow_of_mul_eq_pow' hcop hmul
  obtain ⟨v, hv⟩ := gi_unit_eq_pow eps ⟨m, rfl⟩
  let q : GI := w * v
  have hqe : q ^ (2 * m + 1) = α := by
    dsimp only [q]
    rw [mul_pow, hv, hweps]
  let s : ℤ := q.re
  let t : ℤ := q.im
  have hqmk : q = ⟨s, t⟩ := rfl
  have hqe' : (⟨s, t⟩ : GI) ^ (2 * m + 1) = α := hqe
  rw [gi_pow_odd] at hqe'
  let A : ℤ := giRePow s t m
  let B : ℤ := giImPow s t m
  have hA : A = k + 1 := congrArg Zsqrtd.re hqe'
  have hB : B = -k := congrArg Zsqrtd.im hqe'
  have hAB1 : A + B = 1 := by linarith
  have hABX : A - B = X := by linarith [hk]
  have h2A : 2 * A = X + 1 := by linarith [hk]
  -- Case `m = 1` (`e = 3`):
  by_cases hm1eq : m = 1
  · subst hm1eq
    have hA3 : A = s ^ 3 - 3 * s * t ^ 2 := by
      dsimp only [A, giRePow]
      simp [Finset.sum_range_succ]
      ring
    have hB3 : B = 3 * s ^ 2 * t - t ^ 3 := by
      dsimp only [B, giImPow]
      simp [Finset.sum_range_succ]
      ring
    have hfac : (s - t) * ((s - t) ^ 2 + 6 * s * t) = 1 := by
      linarith [hAB1, hA3, hB3, show (s - t) * ((s - t) ^ 2 + 6 * s * t) =
        (s ^ 3 - 3 * s * t ^ 2) + (3 * s ^ 2 * t - t ^ 3) by ring]
    have hst_dvd : (s - t) ∣ 1 := ⟨(s - t) ^ 2 + 6 * s * t, hfac.symm⟩
    rcases int_dvd_one_iff hst_dvd with hst | hst
    · rw [hst] at hfac
      have hst0 : s * t = 0 := by linarith
      rcases mul_eq_zero.mp hst0 with hs0 | ht0
      · have ht1 : t = -1 := by omega
        rw [hs0, ht1] at hA3 hB3
        have hXval : X = -1 := by linarith
        rw [hXval] at hXabs
        norm_num at hXabs
      · have hs1 : s = 1 := by omega
        rw [hs1, ht0] at hA3 hB3
        have hXval : X = 1 := by linarith
        rw [hXval] at hXabs
        norm_num at hXabs
    · rw [hst] at hfac
      have : 6 * (s * t) = -2 := by linarith
      omega
  · -- Case `m ≥ 2` (`e = 2 * m + 1 ≥ 5`):
    have hm2 : 2 ≤ m := by omega
    -- `2 ^ (2 * m - 1) ∣ A`
    have hdvdA : (2 : ℤ) ^ (2 * m - 1) ∣ A := by
      have h1 : (2 : ℤ) ^ (2 * m) ∣ 2 * A := by
        rw [h2A]
        simpa [show 2 * m + 1 - 1 = 2 * m by omega] using hdvdX
      rw [show (2 : ℤ) ^ (2 * m) = 2 * 2 ^ (2 * m - 1) by
        rw [← pow_succ', show 2 * m - 1 + 1 = 2 * m by omega]] at h1
      exact (mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp h1
    have h2A_dvd : (2 : ℤ) ∣ A := dvd_trans (dvd_pow_self 2 (by omega)) hdvdA
    -- `s ^ 2 + t ^ 2 = u` is odd.
    have hst_u : s ^ 2 + t ^ 2 = (u : ℤ) := by
      have hnorm_eq : (s ^ 2 + t ^ 2) ^ (2 * m + 1) = (u : ℤ) ^ (2 * m + 1) := by
        have h1 : (q ^ (2 * m + 1)).norm = α.norm := congrArg Zsqrtd.norm hqe
        rw [gi_norm_pow] at h1
        have hqn : q.norm = s ^ 2 + t ^ 2 := by dsimp only [s, t]; rw [Zsqrtd.norm_def]; ring
        have hαn : α.norm = (u : ℤ) ^ (2 * m + 1) := by
          dsimp only [α]; rw [Zsqrtd.norm_def]; rw [hk] at heq; linarith
        rw [hqn, hαn] at h1; exact h1
      have hnat : (s ^ 2 + t ^ 2).natAbs ^ (2 * m + 1) = u ^ (2 * m + 1) := by
        have h := congrArg Int.natAbs hnorm_eq
        simpa only [Int.natAbs_pow, Int.natAbs_natCast] using h
      have habs : (s ^ 2 + t ^ 2).natAbs = u := Nat.pow_left_injective (by omega) hnat
      have hnonneg : (0 : ℤ) ≤ s ^ 2 + t ^ 2 := by positivity
      omega
    -- Factor `A = s * Q`.
    let Q : ℤ := ∑ j ∈ range (m + 1),
      ((2 * m + 1).choose (2 * j) : ℤ) * (-1) ^ j * s ^ (2 * m - 2 * j) * t ^ (2 * j)
    have hAsQ : A = s * Q := by
      dsimp only [A, giRePow, Q]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [show 2 * m + 1 - 2 * j = (2 * m - 2 * j) + 1 by omega, pow_succ]
      ring
    -- `2 ∣ s` and `t % 2 = 1`:
    have h2s : (2 : ℤ) ∣ s := by
      by_contra hns
      have hsodd : s % 2 = 1 := by omega
      have hteven : (2 : ℤ) ∣ t := by
        have hs2 : s ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, hsodd]; norm_num
        have ht2 : t ^ 2 % 2 = 0 := by omega
        rcases Int.emod_two_eq_zero_or_one t with h | h
        · exact Int.dvd_of_emod_eq_zero h
        · exfalso
          have : t ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, h]; norm_num
          omega
      have hAodd : A % 2 = 1 := by
        have hsplit : A = s ^ (2 * m + 1) +
            ∑ j ∈ Ico 1 (m + 1),
              ((2 * m + 1).choose (2 * j) : ℤ) * (-1) ^ j * s ^ (2 * m + 1 - 2 * j) * t ^ (2 * j) := by
          dsimp only [A, giRePow]
          rw [show range (m + 1) = {0} ∪ Ico 1 (m + 1) by
            ext j; simp only [mem_range, mem_union, mem_singleton, mem_Ico]; omega]
          rw [Finset.sum_union (by
            rw [Finset.disjoint_left]; intro j hj1 hj2
            simp only [mem_singleton] at hj1; simp only [mem_Ico] at hj2; omega)]
          simp
        have h2tail : (2 : ℤ) ∣ ∑ j ∈ Ico 1 (m + 1),
            ((2 * m + 1).choose (2 * j) : ℤ) * (-1) ^ j * s ^ (2 * m + 1 - 2 * j) * t ^ (2 * j) := by
          apply Finset.dvd_sum
          intro j hj
          have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
          exact dvd_mul_of_dvd_right (dvd_pow hteven (by omega)) _
        have hs_pow_odd : s ^ (2 * m + 1) % 2 = 1 := by
          have : Odd s := Int.odd_iff.mpr hsodd
          exact Int.odd_iff.mp (this.pow)
        obtain ⟨c, hc⟩ := h2tail
        rw [hsplit, hc]
        omega
      obtain ⟨c, hc⟩ := h2A_dvd
      omega
    have htodd : t % 2 = 1 := by
      have hs2 : s ^ 2 % 2 = 0 := by
        obtain ⟨c, hc⟩ := h2s
        rw [hc, show (2 * c) ^ 2 = 2 * (2 * c ^ 2) by ring]
        omega
      have ht2 : t ^ 2 % 2 = 1 := by omega
      rcases Int.emod_two_eq_zero_or_one t with h | h
      · exfalso
        have : t ^ 2 % 2 = 0 := by rw [sq, Int.mul_emod, h]; norm_num
        omega
      · exact h
    -- `Q` is odd!
    have hQodd : Q % 2 = 1 := by
      have hsplit : Q = ((2 * m + 1) : ℤ) * (-1) ^ m * t ^ (2 * m) +
          ∑ j ∈ range m, ((2 * m + 1).choose (2 * j) : ℤ) * (-1) ^ j * s ^ (2 * m - 2 * j) * t ^ (2 * j) := by
        dsimp only [Q]
        rw [Finset.sum_range_succ, add_comm]
        have hch : (2 * m + 1).choose (2 * m) = 2 * m + 1 := by
          rw [← Nat.choose_symm (by omega), show 2 * m + 1 - 2 * m = 1 by omega, Nat.choose_one_right]
        rw [hch, Nat.sub_self, pow_zero]
        push_cast
        ring
      have h2sum : (2 : ℤ) ∣ ∑ j ∈ range m,
          ((2 * m + 1).choose (2 * j) : ℤ) * (-1) ^ j * s ^ (2 * m - 2 * j) * t ^ (2 * j) := by
        apply Finset.dvd_sum
        intro j hj
        have hjm : j < m := mem_range.mp hj
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow h2s (by omega)) _) _
      have hlead_odd : Odd (((2 * m + 1) : ℤ) * (-1) ^ m * t ^ (2 * m)) := by
        have h1 : Odd ((2 * m + 1) : ℤ) := ⟨(m : ℤ), by ring⟩
        have h2 : Odd ((-1 : ℤ) ^ m) := by
          rcases Nat.even_or_odd m with hm' | hm'
          · rw [hm'.neg_one_pow]; exact ⟨0, by norm_num⟩
          · rw [hm'.neg_one_pow]; exact ⟨-1, by norm_num⟩
        have h3 : Odd (t ^ (2 * m)) := (Int.odd_iff.mpr htodd).pow
        exact (h1.mul h2).mul h3
      obtain ⟨c, hc⟩ := h2sum
      rw [hsplit, hc]
      have := Int.odd_iff.mp hlead_odd
      omega
    -- Hence `2 ^ (2 * m - 1) ∣ s`!
    have hdvds : (2 : ℤ) ^ (2 * m - 1) ∣ s := by
      have hnat : 2 ^ (2 * m - 1) ∣ s.natAbs * Q.natAbs := by
        have h := Int.natAbs_dvd_natAbs.mpr (hAsQ ▸ hdvdA)
        simpa only [Int.natAbs_pow, Int.natAbs_mul, show (2 : ℤ).natAbs = 2 by decide] using h
      have hQabs_odd : Q.natAbs % 2 = 1 := by
        rcases Int.natAbs_eq Q with h | h <;> omega
      have hcopQ : Nat.Coprime (2 ^ (2 * m - 1)) Q.natAbs :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left _
      have hnat_s : 2 ^ (2 * m - 1) ∣ s.natAbs := hcopQ.dvd_of_dvd_mul_right hnat
      exact Int.natCast_dvd.mpr hnat_s
    have hsne : s ≠ 0 := by
      intro hs0
      rw [hs0, zero_mul] at hAsQ
      have hX1 : X = -1 := by linarith
      rw [hX1] at hXabs
      norm_num at hXabs
    have hs_ge8 : 8 ≤ s.natAbs := by
      have hnat : 2 ^ (2 * m - 1) ∣ s.natAbs := Int.natCast_dvd.mp hdvds
      have hle : 2 ^ (2 * m - 1) ≤ s.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hsne) hnat
      have h8 : 8 ≤ 2 ^ (2 * m - 1) := by
        calc
          8 = 2 ^ 3 := by decide
          _ ≤ 2 ^ (2 * m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    -- Split on `m` odd (`e ≡ 3 mod 4`) vs `m` even (`e ≡ 1 mod 4`):
    rcases Nat.even_or_odd m with ⟨d, hd⟩ | ⟨d, hd⟩
    · -- Case B: `m = 2 * d` (`d ≥ 1`, `e = 4 * d + 1`).
      have hd1 : 1 ≤ d := by omega
      -- First: `(s + t) ∣ A + B = 1`, so `t = η - s` with `η = ±1`.
      have hst_dvd : (s + t) ∣ 1 := by
        have hcong := gi_pow_sub_dvd (s + t) ⟨s, t⟩ ⟨s, -s⟩ (by simp)
          (by change s + t ∣ t - (-s); rw [show t - -s = s + t by ring]) (2 * m + 1)
        have hss : (⟨s, -s⟩ : GI) = (s : GI) * ⟨1, -1⟩ := by ext <;> simp
        have hzero : ((⟨s, -s⟩ : GI) ^ (2 * m + 1)).re + ((⟨s, -s⟩ : GI) ^ (2 * m + 1)).im = 0 := by
          rw [hss, mul_pow, show 2 * m + 1 = 4 * d + 1 by omega]
          have hpow : (s : GI) ^ (4 * d + 1) = ((s ^ (4 * d + 1) : ℤ) : GI) := by push_cast; rfl
          rw [hpow]
          have h0 := gi_one_neg_one_pow_one_mod_four d
          simp only [gi_mul_re, gi_mul_im, gi_intCast_re, gi_intCast_im]
          linear_combination s ^ (4 * d + 1) * h0
        have hsum_dvd : (s + t) ∣ (((⟨s, t⟩ : GI) ^ (2 * m + 1)).re - ((⟨s, -s⟩ : GI) ^ (2 * m + 1)).re) +
            (((⟨s, t⟩ : GI) ^ (2 * m + 1)).im - ((⟨s, -s⟩ : GI) ^ (2 * m + 1)).im) :=
          dvd_add hcong.1 hcong.2
        have heq_val : (((⟨s, t⟩ : GI) ^ (2 * m + 1)).re - ((⟨s, -s⟩ : GI) ^ (2 * m + 1)).re) +
            (((⟨s, t⟩ : GI) ^ (2 * m + 1)).im - ((⟨s, -s⟩ : GI) ^ (2 * m + 1)).im) = 1 := by
          have hre : ((⟨s, t⟩ : GI) ^ (2 * m + 1)).re = A := by rw [gi_pow_odd]
          have him : ((⟨s, t⟩ : GI) ^ (2 * m + 1)).im = B := by rw [gi_pow_odd]
          linarith [hAB1, hzero, hre, him]
        rwa [heq_val] at hsum_dvd
      let η : ℤ := s + t
      have hη1 : η = 1 ∨ η = -1 := int_dvd_one_iff hst_dvd
      have hη2 : η ^ 2 = 1 := by rcases hη1 with h | h <;> simp [h]
      have ht_eq : t = η - s := by dsimp only [η]; ring
      -- Expand `A` and `B` mod `s ^ 3`:
      have hA_mod3 : s ^ 3 ∣ A - ((2 * m + 1 : ℤ) * s * t ^ (2 * m)) := by
        dsimp only [A, giRePow]
        rw [Finset.sum_range_succ, add_comm]
        have hch : (2 * m + 1).choose (2 * m) = 2 * m + 1 := by
          rw [← Nat.choose_symm (by omega), show 2 * m + 1 - 2 * m = 1 by omega, Nat.choose_one_right]
        have hsign : (-1 : ℤ) ^ m = 1 := Even.neg_one_pow ⟨d, hd⟩
        have hlast : ((2 * m + 1).choose (2 * m) : ℤ) * (-1) ^ m * s ^ (2 * m + 1 - 2 * m) * t ^ (2 * m) =
            (2 * m + 1 : ℤ) * s * t ^ (2 * m) := by
          rw [hch, hsign, show 2 * m + 1 - 2 * m = 1 by omega, pow_one]
          push_cast
          ring
        rw [hlast, add_sub_cancel_left]
        apply Finset.dvd_sum
        intro j hj
        have hjm : j < m := mem_range.mp hj
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow s (by omega)) _) _
      have hB_mod3 : s ^ 3 ∣ B - (t ^ (2 * m + 1) - ((2 * m + 1).choose 2 : ℤ) * s ^ 2 * t ^ (2 * m - 1)) := by
        dsimp only [B, giImPow]
        rw [show range (m + 1) = range (m - 1) ∪ {m - 1, m} by
          ext j; simp only [mem_range, mem_union, mem_insert, mem_singleton]; omega]
        rw [Finset.sum_union (by
          rw [Finset.disjoint_left]; intro j hj1 hj2
          simp only [mem_range] at hj1; simp only [mem_insert, mem_singleton] at hj2; omega)]
        rw [Finset.sum_pair (by omega : m - 1 ≠ m)]
        have hsign_m : (-1 : ℤ) ^ m = 1 := Even.neg_one_pow ⟨d, hd⟩
        have hsign_m1 : (-1 : ℤ) ^ (m - 1) = -1 := Odd.neg_one_pow ⟨d - 1, by omega⟩
        have hch_m1 : (2 * m + 1).choose (2 * (m - 1) + 1) = (2 * m + 1).choose 2 := by
          rw [← Nat.choose_symm (by omega)]
          congr 1; omega
        have hlast : ((2 * m + 1).choose (2 * (m - 1) + 1) : ℤ) * (-1) ^ (m - 1) *
              s ^ (2 * m - 2 * (m - 1)) * t ^ (2 * (m - 1) + 1) +
            ((2 * m + 1).choose (2 * m + 1) : ℤ) * (-1) ^ m * s ^ (2 * m - 2 * m) * t ^ (2 * m + 1) =
            t ^ (2 * m + 1) - ((2 * m + 1).choose 2 : ℤ) * s ^ 2 * t ^ (2 * m - 1) := by
          rw [hch_m1, hsign_m1, hsign_m, Nat.choose_self, Nat.sub_self, pow_zero,
            show 2 * m - 2 * (m - 1) = 2 by omega, show 2 * (m - 1) + 1 = 2 * m - 1 by omega]
          ring
        rw [hlast, add_sub_cancel_right]
        apply Finset.dvd_sum
        intro j hj
        have hjm : j < m - 1 := mem_range.mp hj
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow s (by omega)) _) _
      -- Expand `t = η - s` in the three leading terms mod `s ^ 3`:
      have hη_even : η ^ (2 * m) = 1 := by rw [pow_mul, hη2, one_pow]
      have hη_odd : η ^ (2 * m + 1) = η := by rw [pow_succ, hη_even, one_mul]
      have hη_odd1 : η ^ (2 * m - 1) = η := by
        rw [show 2 * m - 1 = 2 * (m - 1) + 1 by omega, pow_succ, pow_mul, hη2, one_pow, one_mul]
      have hη_even2 : η ^ (2 * m - 2) = 1 := by
        rw [show 2 * m - 2 = 2 * (m - 1) by omega, pow_mul, hη2, one_pow]
      have ht_e : s ^ 3 ∣ t ^ (2 * m + 1) -
          (η - (2 * m + 1 : ℤ) * s + ((2 * m + 1).choose 2 : ℤ) * η * s ^ 2) := by
        rw [ht_eq]
        have h := binom_mod_cube s η (2 * m + 1) (by omega)
        simpa only [show 2 * m + 1 - 1 = 2 * m by omega, show 2 * m + 1 - 2 = 2 * m - 1 by omega,
          hη_odd, hη_even, hη_odd1, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h
      have ht_e1 : s ^ 3 ∣ (2 * m + 1 : ℤ) * s * t ^ (2 * m) -
          ((2 * m + 1 : ℤ) * s - (2 * m + 1 : ℤ) * (2 * m : ℤ) * η * s ^ 2) := by
        rw [ht_eq]
        have h := binom_mod_sq (-s) η (2 * m) (by omega)
        rw [neg_sq, show (-s) + η = η - s by ring, hη_even, hη_odd1] at h
        have hmul_s : s ^ 3 ∣ ((2 * m + 1 : ℤ) * s) *
            ((η - s) ^ (2 * m) - (1 + ((2 * m : ℕ) : ℤ) * η * (-s))) := by
          rw [show s ^ 3 = s * s ^ 2 by ring]
          exact mul_dvd_mul (dvd_mul_left s _) h
        convert hmul_s using 1
        push_cast
        ring
      have ht_e2 : s ^ 3 ∣ ((2 * m + 1).choose 2 : ℤ) * s ^ 2 * t ^ (2 * m - 1) -
          ((2 * m + 1).choose 2 : ℤ) * η * s ^ 2 := by
        rw [ht_eq]
        have h := binom_mod_one (-s) η (2 * m - 1)
        rw [show (-s) + η = η - s by ring, hη_odd1] at h
        have h1 : s ∣ (η - s) ^ (2 * m - 1) - η := neg_dvd.mp h
        have hmul_s2 : s ^ 3 ∣ (((2 * m + 1).choose 2 : ℤ) * s ^ 2) * ((η - s) ^ (2 * m - 1) - η) := by
          rw [show s ^ 3 = s ^ 2 * s by ring]
          exact mul_dvd_mul (dvd_mul_left (s ^ 2) _) h1
        convert hmul_s2 using 1
        ring
      -- Combine: `s ^ 3 ∣ 1 - (η - (2m+1)(2m) η s^2)`!
      have hcomb : s ^ 3 ∣ 1 - (η - (2 * m + 1 : ℤ) * (2 * m : ℤ) * η * s ^ 2) := by
        have h1 := dvd_add (dvd_add hA_mod3 hB_mod3) (dvd_add ht_e (dvd_sub ht_e1 ht_e2))
        have hid : A - (2 * m + 1 : ℤ) * s * t ^ (2 * m) +
            (B - (t ^ (2 * m + 1) - ((2 * m + 1).choose 2 : ℤ) * s ^ 2 * t ^ (2 * m - 1))) +
            (t ^ (2 * m + 1) - (η - (2 * m + 1 : ℤ) * s + ((2 * m + 1).choose 2 : ℤ) * η * s ^ 2) +
              ((2 * m + 1 : ℤ) * s * t ^ (2 * m) - ((2 * m + 1 : ℤ) * s - (2 * m + 1 : ℤ) * (2 * m : ℤ) * η * s ^ 2) -
                (((2 * m + 1).choose 2 : ℤ) * s ^ 2 * t ^ (2 * m - 1) - ((2 * m + 1).choose 2 : ℤ) * η * s ^ 2))) =
            1 - (η - (2 * m + 1 : ℤ) * (2 * m : ℤ) * η * s ^ 2) := by
          linear_combination hAB1
        rwa [hid] at h1
      -- First mod `s` forces `η = 1`:
      have hη_eq1 : η = 1 := by
        have hs1 : s ∣ 1 - η := by
          have h1 : s ∣ 1 - (η - (2 * m + 1 : ℤ) * (2 * m : ℤ) * η * s ^ 2) :=
            dvd_trans (dvd_pow_self s (by decide)) hcomb
          have h2 : s ∣ (2 * m + 1 : ℤ) * (2 * m : ℤ) * η * s ^ 2 :=
            dvd_mul_of_dvd_right (dvd_pow_self s (by decide)) _
          have h3 := dvd_sub h1 h2
          have hid : 1 - (η - (2 * m + 1 : ℤ) * (2 * m : ℤ) * η * s ^ 2) -
              (2 * m + 1 : ℤ) * (2 * m : ℤ) * η * s ^ 2 = 1 - η := by ring
          rwa [hid] at h3
        rcases hη1 with h | h
        · exact h
        · exfalso
          rw [h] at hs1
          have hle : s.natAbs ≤ 2 := Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.mpr hs1)
          omega
      rw [hη_eq1] at hcomb
      have hs3_dvd : s ^ 3 ∣ (2 * m + 1 : ℤ) * (2 * m : ℤ) * s ^ 2 := by
        have hid : 1 - (1 - (2 * m + 1 : ℤ) * (2 * m : ℤ) * 1 * s ^ 2) =
            (2 * m + 1 : ℤ) * (2 * m : ℤ) * s ^ 2 := by ring
        rwa [hid] at hcomb
      have hs_dvd_prod : s ∣ (2 * m + 1 : ℤ) * (2 * m : ℤ) := by
        rw [show s ^ 3 = s * s ^ 2 by ring] at hs3_dvd
        exact (mul_dvd_mul_iff_right (pow_ne_zero 2 hsne)).mp hs3_dvd
      have hpow2_dvd : 2 ^ (2 * m - 1) ∣ (2 * m + 1) * (2 * m) := by
        have h1 := dvd_trans hdvds hs_dvd_prod
        have h2 := Int.natAbs_dvd_natAbs.mpr h1
        simpa only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast,
          show (2 : ℤ).natAbs = 2 by decide,
          show ((2 * m + 1 : ℤ)).natAbs = 2 * m + 1 by omega,
          show ((2 * m : ℤ)).natAbs = 2 * m by omega] using h2
      have hcop_e : Nat.Coprime (2 ^ (2 * m - 1)) (2 * m + 1) :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left _
      have hpow2_2m : 2 ^ (2 * m - 1) ∣ 2 * m := hcop_e.dvd_of_dvd_mul_left hpow2_dvd
      have hle_2m : 2 ^ (2 * m - 1) ≤ 2 * m := Nat.le_of_dvd (by omega) hpow2_2m
      have hgt_2m : ∀ t, 2 ≤ t → 2 * t < 2 ^ (2 * t - 1) := by
        intro t ht
        induction t with
        | zero => omega
        | succ n ih =>
          cases n with
          | zero => omega
          | succ l =>
            cases l with
            | zero => decide
            | succ p =>
              have hih := ih (by omega)
              rw [show 2 * (p + 1 + 1 + 1) - 1 = (2 * (p + 1 + 1) - 1) + 2 by omega, pow_add]
              omega
      have := hgt_2m m hm2
      omega
    · -- Case A: `m = 2 * d + 1` (`d ≥ 1`, `e = 4 * d + 3`).
      have hd1 : 1 ≤ d := by omega
      -- First: `(s - t) ∣ A + B = 1`, so `t = s + η` with `η = ±1`.
      have hst_dvd : (s - t) ∣ 1 := by
        have hcong := gi_pow_sub_dvd (s - t) ⟨s, t⟩ ⟨s, s⟩ (by simp)
          (by change s - t ∣ t - s; exact ⟨-1, by ring⟩) (2 * m + 1)
        have hss : (⟨s, s⟩ : GI) = (s : GI) * ⟨1, 1⟩ := by ext <;> simp
        have hzero : ((⟨s, s⟩ : GI) ^ (2 * m + 1)).re + ((⟨s, s⟩ : GI) ^ (2 * m + 1)).im = 0 := by
          rw [hss, mul_pow, show 2 * m + 1 = 4 * d + 3 by omega]
          have hpow : (s : GI) ^ (4 * d + 3) = ((s ^ (4 * d + 3) : ℤ) : GI) := by push_cast; rfl
          rw [hpow]
          have h0 := gi_one_one_pow_three_mod_four d
          simp only [gi_mul_re, gi_mul_im, gi_intCast_re, gi_intCast_im]
          linear_combination s ^ (4 * d + 3) * h0
        have hsum_dvd : (s - t) ∣ (((⟨s, t⟩ : GI) ^ (2 * m + 1)).re - ((⟨s, s⟩ : GI) ^ (2 * m + 1)).re) +
            (((⟨s, t⟩ : GI) ^ (2 * m + 1)).im - ((⟨s, s⟩ : GI) ^ (2 * m + 1)).im) :=
          dvd_add hcong.1 hcong.2
        have heq_val : (((⟨s, t⟩ : GI) ^ (2 * m + 1)).re - ((⟨s, s⟩ : GI) ^ (2 * m + 1)).re) +
            (((⟨s, t⟩ : GI) ^ (2 * m + 1)).im - ((⟨s, s⟩ : GI) ^ (2 * m + 1)).im) = 1 := by
          have hre : ((⟨s, t⟩ : GI) ^ (2 * m + 1)).re = A := by rw [gi_pow_odd]
          have him : ((⟨s, t⟩ : GI) ^ (2 * m + 1)).im = B := by rw [gi_pow_odd]
          linarith [hAB1, hzero, hre, him]
        rwa [heq_val] at hsum_dvd
      let η : ℤ := t - s
      have hη1 : η = 1 ∨ η = -1 := by
        have : η ∣ 1 := by
          have hneg : η = -(s - t) := by dsimp only [η]; ring
          rw [hneg]; exact neg_dvd.mpr hst_dvd
        exact int_dvd_one_iff this
      have hη2 : η ^ 2 = 1 := by rcases hη1 with h | h <;> simp [h]
      have ht_eq : t = s + η := by dsimp only [η]; ring
      -- Expand `A` and `B` mod `s ^ 2`:
      have hsign_m : (-1 : ℤ) ^ m = -1 := Odd.neg_one_pow ⟨d, hd⟩
      have hA_mod2 : s ^ 2 ∣ A - (-((2 * m + 1 : ℤ) * s * t ^ (2 * m))) := by
        dsimp only [A, giRePow]
        rw [Finset.sum_range_succ, add_comm]
        have hch : (2 * m + 1).choose (2 * m) = 2 * m + 1 := by
          rw [← Nat.choose_symm (by omega), show 2 * m + 1 - 2 * m = 1 by omega, Nat.choose_one_right]
        have hlast : ((2 * m + 1).choose (2 * m) : ℤ) * (-1) ^ m * s ^ (2 * m + 1 - 2 * m) * t ^ (2 * m) =
            -((2 * m + 1 : ℤ) * s * t ^ (2 * m)) := by
          rw [hch, hsign_m, show 2 * m + 1 - 2 * m = 1 by omega, pow_one]
          push_cast
          ring
        rw [hlast, add_sub_cancel_left]
        apply Finset.dvd_sum
        intro j hj
        have hjm : j < m := mem_range.mp hj
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow s (by omega)) _) _
      have hB_mod2 : s ^ 2 ∣ B - (-t ^ (2 * m + 1)) := by
        dsimp only [B, giImPow]
        rw [Finset.sum_range_succ, add_comm]
        have hlast : ((2 * m + 1).choose (2 * m + 1) : ℤ) * (-1) ^ m * s ^ (2 * m - 2 * m) * t ^ (2 * m + 1) =
            -t ^ (2 * m + 1) := by
          rw [Nat.choose_self, hsign_m, Nat.sub_self, pow_zero]; ring
        rw [hlast, add_sub_cancel_left]
        apply Finset.dvd_sum
        intro j hj
        have hjm : j < m := mem_range.mp hj
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow s (by omega)) _) _
      have hη_even : η ^ (2 * m) = 1 := by rw [pow_mul, hη2, one_pow]
      have hη_odd : η ^ (2 * m + 1) = η := by rw [pow_succ, hη_even, one_mul]
      have ht_e : s ^ 2 ∣ t ^ (2 * m + 1) - (η + (2 * m + 1 : ℤ) * s) := by
        rw [ht_eq]
        have h := binom_mod_sq s η (2 * m + 1) (by omega)
        simpa only [show 2 * m + 1 - 1 = 2 * m by omega, hη_odd, hη_even, mul_one,
          Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h
      have ht_e1 : s ^ 2 ∣ (2 * m + 1 : ℤ) * s * t ^ (2 * m) - (2 * m + 1 : ℤ) * s := by
        rw [ht_eq]
        have h := binom_mod_one s η (2 * m)
        rw [hη_even] at h
        have hmul_s : s ^ 2 ∣ ((2 * m + 1 : ℤ) * s) * ((s + η) ^ (2 * m) - 1) := by
          rw [sq]
          exact mul_dvd_mul (dvd_mul_left s _) h
        convert hmul_s using 1
        ring
      -- Combine: `s ^ 2 ∣ 1 - (-η - 2 * (2m + 1) * s)`!
      have hcomb : s ^ 2 ∣ 1 + η + 2 * (2 * m + 1 : ℤ) * s := by
        have h1 := dvd_sub (dvd_add hA_mod2 hB_mod2) (dvd_add ht_e ht_e1)
        have hid : A - -((2 * m + 1 : ℤ) * s * t ^ (2 * m)) + (B - -t ^ (2 * m + 1)) -
            (t ^ (2 * m + 1) - (η + (2 * m + 1 : ℤ) * s) +
              ((2 * m + 1 : ℤ) * s * t ^ (2 * m) - (2 * m + 1 : ℤ) * s)) =
            1 + η + 2 * (2 * m + 1 : ℤ) * s := by
          linear_combination hAB1
        rwa [hid] at h1
      -- Mod `s` forces `η = -1`:
      have hη_neg1 : η = -1 := by
        have hs1 : s ∣ 1 + η := by
          have h1 : s ∣ 1 + η + 2 * (2 * m + 1 : ℤ) * s :=
            dvd_trans (dvd_pow_self s (by decide)) hcomb
          have h2 : s ∣ 2 * (2 * m + 1 : ℤ) * s := dvd_mul_left s _
          have h3 := dvd_sub h1 h2
          have hid : 1 + η + 2 * (2 * m + 1 : ℤ) * s - 2 * (2 * m + 1 : ℤ) * s = 1 + η := by ring
          rwa [hid] at h3
        rcases hη1 with h | h
        · exfalso
          rw [h] at hs1
          have hle : s.natAbs ≤ 2 := Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.mpr hs1)
          omega
        · exact h
      rw [hη_neg1] at hcomb
      have hs2_dvd : s ^ 2 ∣ 2 * (2 * m + 1 : ℤ) * s := by
        simpa only [add_neg_cancel, zero_add] using hcomb
      have hs_dvd : s ∣ 2 * (2 * m + 1 : ℤ) := by
        rw [sq] at hs2_dvd
        exact (mul_dvd_mul_iff_right hsne).mp hs2_dvd
      have hpow2_dvd : 2 ^ (2 * m - 1) ∣ 2 * (2 * m + 1) := by
        have h1 := dvd_trans hdvds hs_dvd
        have h2 := Int.natAbs_dvd_natAbs.mpr h1
        simpa only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast,
          show (2 : ℤ).natAbs = 2 by decide,
          show ((2 * m + 1 : ℤ)).natAbs = 2 * m + 1 by omega] using h2
      have h4_dvd : 4 ∣ 2 * (2 * m + 1) :=
        dvd_trans (Nat.pow_dvd_pow 2 (show 2 ≤ 2 * m - 1 by omega)) hpow2_dvd
      omega

/-! ## Section 4: Fourfold repunits and `OMA.solution` -/

private lemma repunit_append (b m n : ℕ) :
    repunit b (m + n) = repunit b m + b ^ m * repunit b n := by
  simp [repunit, Finset.sum_range_add, pow_add, Finset.mul_sum]

private lemma repunit_two_mul (b k : ℕ) :
    repunit b (2 * k) = repunit b k * (b ^ k + 1) := by
  rw [two_mul, repunit_append]
  ring

private lemma repunit_mul_pred_add_one {b : ℕ} (hb : 1 < b) (m : ℕ) :
    repunit b m * (b - 1) + 1 = b ^ m := by
  simpa only [repunit, show b - 1 + 1 = b by omega] using geom_sum_mul_add (b - 1) m

theorem four_div_repunit_ne_pow {b r y e : ℕ} (hb : 1 < b) (hr : 0 < r) (_hy : 1 < y)
    (he : e.Prime) (he3 : 3 ≤ e) : repunit b (4 * r) ≠ y ^ e := by
  intro heq
  have heodd : Odd e := he.odd_of_ne_two (by omega)
  have hfac : repunit b (2 * r) * (b ^ (2 * r) + 1) = y ^ e := by
    rw [← repunit_two_mul, show 2 * (2 * r) = 4 * r by omega]
    exact heq
  rcases Nat.even_or_odd b with ⟨u0, hu0⟩ | hbodd
  · -- Even `b`: `repunit b (2r)` and `b^(2r) + 1` are coprime, so `(b^r)^2 + 1 = u^e`.
    have hcop : Nat.Coprime (repunit b (2 * r)) (b ^ (2 * r) + 1) := by
      by_contra h
      obtain ⟨p, hp, dp1, dp2⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      have hid : repunit b (2 * r) * (b - 1) + 2 = b ^ (2 * r) + 1 := by
        have := repunit_mul_pred_add_one hb (2 * r); omega
      have dp2' : p ∣ 2 := (Nat.dvd_add_right (dvd_mul_of_dvd_left dp1 _)).mp (hid ▸ dp2)
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp dp2'
      subst hp2
      have hbeven : 2 ∣ b ^ (2 * r) := dvd_pow ⟨u0, by omega⟩ (by omega)
      obtain ⟨a, ha⟩ := hbeven
      obtain ⟨c, hc⟩ := dp2
      omega
    obtain ⟨_, ⟨u, hu⟩⟩ := exists_pow_of_mul_eq_pow_nat hcop hfac
    have hXeven : b ^ r % 2 = 0 := by
      have : 2 ∣ b ^ r := dvd_pow ⟨u0, by omega⟩ hr.ne'
      omega
    have hXeq : (b ^ r) ^ 2 + 1 = u ^ e := by
      rw [← pow_mul, mul_comm r 2]; exact hu
    exact lebesgue_even (pow_pos (by omega) r) hXeven he3 heodd hXeq
  · -- Odd `b`: `b^(2r) + 1 = 2 * u^e` and `2^(e-1) ∣ repunit b (2r)`.
    have hbeven2 : 2 ∣ b ^ (2 * r) + 1 := by
      obtain ⟨u0, rfl⟩ := hbodd
      obtain ⟨w, hw⟩ := Odd.pow (n := 2 * r) ⟨u0, rfl⟩
      exact ⟨w + 1, by omega⟩
    have hrepeven : 2 ∣ repunit b (2 * r) := by
      rw [repunit_two_mul]
      obtain ⟨u0, rfl⟩ := hbodd
      obtain ⟨w, hw⟩ := Odd.pow (n := r) ⟨u0, rfl⟩
      exact dvd_mul_of_dvd_right ⟨w + 1, by omega⟩ _
    let A := repunit b (2 * r) / 2
    let B := (b ^ (2 * r) + 1) / 2
    have hA2 : 2 * A = repunit b (2 * r) := Nat.mul_div_cancel' hrepeven
    have hB2 : 2 * B = b ^ (2 * r) + 1 := Nat.mul_div_cancel' hbeven2
    have hBodd : B % 2 = 1 := by
      have hbr_odd : b ^ r % 2 = 1 := by
        obtain ⟨u0, rfl⟩ := hbodd
        obtain ⟨w, hw⟩ := Odd.pow (n := r) ⟨u0, rfl⟩
        omega
      have hsq4 : (b ^ r) ^ 2 % 4 = 1 := by
        have : b ^ r % 4 = 1 ∨ b ^ r % 4 = 3 := by omega
        rcases this with h | h <;> simp [sq, Nat.mul_mod, h]
      rw [mul_comm 2 r, pow_mul] at hB2
      omega
    have hcopAB : Nat.Coprime A B := by
      by_contra h
      obtain ⟨p, hp, dpA, dpB⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      have hid : 2 * A * (b - 1) + 2 = 2 * B := by
        rw [hA2, hB2]
        have := repunit_mul_pred_add_one hb (2 * r); omega
      have hid' : A * (b - 1) + 1 = B := by linarith
      have dp1 : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_left dpA _)).mp (hid' ▸ dpB)
      exact hp.ne_one (Nat.dvd_one.mp dp1)
    have h2y : 2 ∣ y := by
      have h2ye : 2 ∣ y ^ e := by
        rw [← hfac, ← hB2]
        exact dvd_mul_of_dvd_right ⟨B, rfl⟩ _
      exact Nat.prime_two.dvd_of_dvd_pow h2ye
    let y' := y / 2
    have hy2 : y = 2 * y' := (Nat.mul_div_cancel' h2y).symm
    have hrep_eq : repunit b (2 * r) * B = 2 ^ (e - 1) * y' ^ e := by
      have h2mul : 2 * (repunit b (2 * r) * B) = 2 * (2 ^ (e - 1) * y' ^ e) := by
        calc
          2 * (repunit b (2 * r) * B) = repunit b (2 * r) * (2 * B) := by ring
          _ = repunit b (2 * r) * (b ^ (2 * r) + 1) := by rw [hB2]
          _ = y ^ e := hfac
          _ = (2 * y') ^ e := by rw [hy2]
          _ = 2 ^ e * y' ^ e := mul_pow 2 y' e
          _ = 2 * (2 ^ (e - 1) * y' ^ e) := by
            rw [← mul_assoc, ← pow_succ', show e - 1 + 1 = e by omega]
      linarith
    have hcop2B : Nat.Coprime (2 ^ (e - 1)) B :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left _
    have h2e1_rep : 2 ^ (e - 1) ∣ repunit b (2 * r) :=
      hcop2B.dvd_of_dvd_mul_right ⟨y' ^ e, hrep_eq⟩
    let C := repunit b (2 * r) / 2 ^ (e - 1)
    have hC2 : 2 ^ (e - 1) * C = repunit b (2 * r) := Nat.mul_div_cancel' h2e1_rep
    have hCB : C * B = y' ^ e := by
      have h1 : 2 ^ (e - 1) * (C * B) = 2 ^ (e - 1) * y' ^ e := by
        rw [← mul_assoc, hC2]; exact hrep_eq
      exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) _) h1
    have hcopCB : Nat.Coprime C B := by
      have hcop_repB : Nat.Coprime (repunit b (2 * r)) B := by
        rw [← hA2]
        exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).mul_left hcopAB
      exact hcop_repB.coprime_dvd_left ⟨2 ^ (e - 1), by linarith⟩
    obtain ⟨_, ⟨u, hu⟩⟩ := exists_pow_of_mul_eq_pow_nat hcopCB hCB
    have huodd : u % 2 = 1 := by
      have hue_odd : u ^ e % 2 = 1 := hu ▸ hBodd
      rcases Nat.mod_two_eq_zero_or_one u with h | h
      · exfalso
        have : 2 ∣ u ^ e := dvd_pow (by omega : 2 ∣ u) (by omega)
        omega
      · exact h
    -- Show `2 ^ e ∣ (b ^ r - 1) * (b ^ r + 1)`, hence `2 ^ (e - 1)` divides one of `b ^ r ± 1`.
    have h2e_diff : 2 ^ e ∣ b ^ (2 * r) - 1 := by
      have hid : b ^ (2 * r) - 1 = repunit b (2 * r) * (b - 1) := by
        have := repunit_mul_pred_add_one hb (2 * r); omega
      rw [hid, show 2 ^ e = 2 ^ (e - 1) * 2 by rw [← pow_succ, show e - 1 + 1 = e by omega]]
      have h2pred : 2 ∣ b - 1 := by obtain ⟨u0, rfl⟩ := hbodd; exact ⟨u0, by omega⟩
      exact mul_dvd_mul h2e1_rep h2pred
    let X0 := b ^ r
    have hX0_gt : 1 < X0 := one_lt_pow₀ hb hr.ne'
    have hX0_odd : X0 % 2 = 1 := by
      obtain ⟨u0, rfl⟩ := hbodd
      obtain ⟨w, hw⟩ := Odd.pow (n := r) ⟨u0, rfl⟩
      omega
    have hX0_diff : (X0 - 1) * (X0 + 1) = b ^ (2 * r) - 1 := by
      have hX0_2 : X0 ^ 2 = b ^ (2 * r) := by dsimp only [X0]; rw [← pow_mul, mul_comm r 2]
      have h1 : 1 ≤ X0 := by omega
      have h2 : 1 ≤ b ^ (2 * r) := by rw [← hX0_2]; nlinarith
      have hX0_2Z : (X0 : ℤ) ^ 2 = (b : ℤ) ^ (2 * r) := by exact_mod_cast hX0_2
      zify [h1, h2]
      rw [← hX0_2Z]; ring
    have h2e_prod : 2 ^ e ∣ (X0 - 1) * (X0 + 1) := hX0_diff.symm ▸ h2e_diff
    have hX0_eq : (X0 : ℤ) ^ 2 + 1 = 2 * (u : ℤ) ^ e := by
      have h1 : X0 ^ 2 + 1 = 2 * u ^ e := by
        dsimp only [X0]; rw [← pow_mul, mul_comm r 2, ← hB2, hu]
      exact_mod_cast h1
    by_cases hmod4 : X0 % 4 = 1
    · -- `X0 + 1 ≡ 2 (mod 4)`, so `2 ^ (e - 1) ∣ X0 - 1`; use `X = -X0`.
      have h2_plus : (X0 + 1) / 2 % 2 = 1 := by omega
      have hfac2 : 2 ^ e = 2 ^ (e - 1) * 2 := by rw [← pow_succ, show e - 1 + 1 = e by omega]
      have hdvd_minus : 2 ^ (e - 1) ∣ X0 - 1 := by
        have h1 : 2 * (2 ^ (e - 1)) ∣ 2 * ((X0 - 1) * ((X0 + 1) / 2)) := by
          have : (X0 - 1) * (X0 + 1) = 2 * ((X0 - 1) * ((X0 + 1) / 2)) := by
            have h2 : 2 * ((X0 + 1) / 2) = X0 + 1 := by omega
            linarith [show (X0 - 1) * (X0 + 1) = (X0 - 1) * (2 * ((X0 + 1) / 2)) by rw [h2]]
          rw [← this, mul_comm, ← hfac2]
          exact h2e_prod
        have h2 := (mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp h1
        have hcop : Nat.Coprime (2 ^ (e - 1)) ((X0 + 1) / 2) :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left _
        exact hcop.dvd_of_dvd_mul_right h2
      have hZ_dvd : (2 : ℤ) ^ (e - 1) ∣ (-(X0 : ℤ)) + 1 := by
        have h1 : ((2 : ℤ) ^ (e - 1)) ∣ ((X0 - 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hdvd_minus
        have h2 : ((X0 - 1 : ℕ) : ℤ) = (X0 : ℤ) - 1 := by omega
        rw [h2] at h1
        rw [show -(X0 : ℤ) + 1 = -((X0 : ℤ) - 1) by ring]
        exact dvd_neg.mpr h1
      exact nagell_odd (X := -(X0 : ℤ)) (by simp; omega) (by omega) huodd he3 heodd
        (by simpa only [neg_sq] using hX0_eq) hZ_dvd
    · -- `X0 % 4 = 3`, so `X0 - 1 ≡ 2 (mod 4)`, hence `2 ^ (e - 1) ∣ X0 + 1`; use `X = X0`.
      have h2_minus : (X0 - 1) / 2 % 2 = 1 := by omega
      have hfac2 : 2 ^ e = 2 ^ (e - 1) * 2 := by rw [← pow_succ, show e - 1 + 1 = e by omega]
      have hdvd_plus : 2 ^ (e - 1) ∣ X0 + 1 := by
        have h1 : 2 * (2 ^ (e - 1)) ∣ 2 * (((X0 - 1) / 2) * (X0 + 1)) := by
          have : (X0 - 1) * (X0 + 1) = 2 * (((X0 - 1) / 2) * (X0 + 1)) := by
            have h2 : 2 * ((X0 - 1) / 2) = X0 - 1 := by omega
            linarith [show (X0 - 1) * (X0 + 1) = (2 * ((X0 - 1) / 2)) * (X0 + 1) by rw [h2]]
          rw [← this, mul_comm, ← hfac2]
          exact h2e_prod
        have h2 := (mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp h1
        have hcop : Nat.Coprime (2 ^ (e - 1)) ((X0 - 1) / 2) :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left _
        exact hcop.dvd_of_dvd_mul_left h2
      have hZ_dvd : (2 : ℤ) ^ (e - 1) ∣ (X0 : ℤ) + 1 := by
        exact_mod_cast hdvd_plus
      exact nagell_odd (X := (X0 : ℤ)) (by simp; omega) (by omega) huodd he3 heodd
        hX0_eq hZ_dvd

end A208242.H4FourDiv

theorem OMA.solution : OMA.R_oeis_a208242_R1_H4_R1.H2 :=
  fun _ _ _ _ hb hr hy he he3 => A208242.H4FourDiv.four_div_repunit_ne_pow hb hr hy he he3
