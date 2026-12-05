import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R1
import Mathlib

/-!
# Gap reduction for Goormaghtigh repunits of length at least four

Order the bases as `x < y`, which forces the lengths to satisfy `n < m`.
For coprime bases the gap divides the repunit of length `m - n`, and the
consecutive-length case is impossible. For noncoprime bases the gap is the
`n`th power of the gcd times a divisor of the repunit of length `m - n`
that is coprime to the smaller base.
-/

namespace OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R2

open Goormaghtigh

/-- Coprime bases `x` and `x + d`, with a positive gap `d` dividing the repunit
of length `t` and with lengths `n + t` and `n`, where `t ≥ 2`. -/
def H1 : Prop :=
  ∀ x d n t : ℕ, 2 ≤ x → 4 ≤ n → 2 ≤ t → 0 < d → x.Coprime d →
    d ∣ repunit x t → repunit x (n + t) = repunit (x + d) n →
      repunit x (n + t) = 31 ∨ repunit x (n + t) = 8191

/-- Noncoprime bases `x` and `x + g ^ n * c` with different prime supports.
Here `g` is their gcd and `c` is a positive divisor of `repunit x (m - n)`
coprime to `x`. When `m = n + 1`, this forces `c = 1`. -/
def H2 : Prop :=
  ∀ x g c m n : ℕ, 2 ≤ x → 4 ≤ n → n < m → 1 < g → 0 < c →
    x.gcd (x + g ^ n * c) = g → c.Coprime x → c ∣ repunit x (m - n) →
    x.primeFactors ≠ (x + g ^ n * c).primeFactors →
    repunit x m = repunit (x + g ^ n * c) n →
      repunit x m = 31 ∨ repunit x m = 8191

theorem repunit_shift (b k : ℕ) :
    repunit b (k + 1) = 1 + b * repunit b k := by
  rw [repunit, Finset.sum_range_succ']
  simp only [pow_zero, pow_succ', ← Finset.mul_sum, repunit, add_comm]

private theorem repunit_head (b : ℕ) {k : ℕ} (hk : 0 < k) :
    repunit b k = 1 + b * repunit b (k - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simpa using repunit_shift b k

private theorem repunit_ne_zero_of_pos (b : ℕ) {k : ℕ} (hk : 0 < k) :
    repunit b k ≠ 0 := by
  rw [repunit_head b hk]
  omega

/-- A nonempty repunit is coprime to its base. -/
private theorem coprime_repunit_of_pos (b : ℕ) {k : ℕ} (hk : 0 < k) :
    b.Coprime (repunit b k) := by
  rw [repunit_head b hk, Nat.coprime_add_mul_left_right]
  exact Nat.coprime_one_right b

/-- At every prime dividing both bases, equal repunits with at least two digits
give equal exponents in the bases. -/
private theorem repunit_eq_factorization_of_common_prime {x y m n p : ℕ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (h : repunit x m = repunit y n) (hp : p.Prime) (hpx : p ∣ x) (hpy : p ∣ y) :
    x.factorization p = y.factorization p := by
  rw [repunit_head x (by omega), repunit_head y (by omega)] at h
  have hmul := Nat.add_left_cancel h
  have hxm := repunit_ne_zero_of_pos x (show 0 < m - 1 by omega)
  have hyn := repunit_ne_zero_of_pos y (show 0 < n - 1 by omega)
  have hpxm : ¬p ∣ repunit x (m - 1) :=
    hp.coprime_iff_not_dvd.mp (Nat.Coprime.coprime_dvd_left hpx
      (coprime_repunit_of_pos x (by omega)))
  have hpyn : ¬p ∣ repunit y (n - 1) :=
    hp.coprime_iff_not_dvd.mp (Nat.Coprime.coprime_dvd_left hpy
      (coprime_repunit_of_pos y (by omega)))
  simpa only [Nat.factorization_mul hx hxm, Nat.factorization_mul hy hyn, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hpxm, Nat.factorization_eq_zero_of_not_dvd hpyn,
    Nat.add_zero] using congrArg (fun a : ℕ => a.factorization p) hmul

private theorem repunit_mul_pred_add_one {b : ℕ} (hb : 1 ≤ b) (k : ℕ) :
    repunit b k * (b - 1) + 1 = b ^ k := by
  simpa only [repunit, Nat.sub_add_cancel hb] using geom_sum_mul_add (b - 1) k

/-- The difference of the endpoint powers is the common repunit times the base gap. -/
private theorem repunit_eq_pow_add_gap {x y m n : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y)
    (h : repunit x m = repunit y n) :
    repunit x m * (y - x) + x ^ m = y ^ n := by
  have hyx : y - 1 = (y - x) + (x - 1) := by omega
  rw [← repunit_mul_pred_add_one hx m, ← repunit_mul_pred_add_one (hx.trans hxy) n,
    ← h, hyx, Nat.mul_add, Nat.add_assoc]

private theorem factorization_left_of_add_of_lt {p a b c : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hadd : a + b = c)
    (h : c.factorization p < b.factorization p) :
    a.factorization p = c.factorization p := by
  apply le_antisymm
  · apply Nat.le_of_not_gt
    intro hlt
    have ha' : p ^ (c.factorization p + 1) ∣ a :=
      (hp.pow_dvd_iff_le_factorization ha).2 hlt
    have hb' : p ^ (c.factorization p + 1) ∣ b :=
      (hp.pow_dvd_iff_le_factorization hb).2 h
    have hab : p ^ (c.factorization p + 1) ∣ a + b := Nat.dvd_add ha' hb'
    rw [hadd] at hab
    exact Nat.pow_succ_factorization_not_dvd hc hp hab
  · have hb' : p ^ c.factorization p ∣ b :=
      (hp.pow_dvd_iff_le_factorization hb).2 h.le
    apply (hp.pow_dvd_iff_le_factorization ha).1
    apply (Nat.dvd_add_iff_left hb').2
    rw [hadd]
    exact Nat.ordProj_dvd c p

/-- For a prime dividing the gcd of the two bases, the exponent in the base gap is
the shorter repunit length times the common exponent in the bases. -/
private theorem repunit_eq_gap_factorization {x y m n p : ℕ}
    (hx : 2 ≤ x) (hxy : x < y) (hn : 2 ≤ n) (hnm : n < m)
    (h : repunit x m = repunit y n) (hp : p.Prime) (hpg : p ∣ x.gcd y) :
    (y - x).factorization p = n * (x.gcd y).factorization p := by
  have hx0 : x ≠ 0 := by omega
  have hy0 : y ≠ 0 := by omega
  have hgap0 : y - x ≠ 0 := by omega
  have hm : 2 ≤ m := by omega
  obtain ⟨hpx, hpy⟩ := Nat.dvd_gcd_iff.mp hpg
  have he := repunit_eq_factorization_of_common_prime hx0 hy0 hm hn h hp hpx hpy
  have hepos := hp.factorization_pos_of_dvd hx0 hpx
  have hr0 := repunit_ne_zero_of_pos x (show 0 < m by omega)
  have hpr : ¬p ∣ repunit x m :=
    hp.coprime_iff_not_dvd.mp (Nat.Coprime.coprime_dvd_left hpx
      (coprime_repunit_of_pos x (by omega)))
  have hval : (y ^ n).factorization p < (x ^ m).factorization p := by
    simpa only [Nat.factorization_pow, Finsupp.nsmul_apply, nsmul_eq_mul, Nat.cast_id, ← he] using
      Nat.mul_lt_mul_of_pos_right hnm hepos
  have hdiff := factorization_left_of_add_of_lt hp (mul_ne_zero hr0 hgap0)
    (pow_ne_zero _ hx0) (pow_ne_zero _ hy0) (repunit_eq_pow_add_gap (by omega) hxy.le h) hval
  rw [Nat.factorization_mul hr0 hgap0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hpr, zero_add, Nat.factorization_pow,
    Finsupp.nsmul_apply, nsmul_eq_mul] at hdiff
  simpa [Nat.factorization_gcd hx0 hy0, ← he] using hdiff

/-- The gcd of the bases raised to the shorter length divides the base gap. -/
private theorem repunit_eq_gcd_pow_dvd_gap {x y m n : ℕ}
    (hx : 2 ≤ x) (hxy : x < y) (hn : 2 ≤ n) (hnm : n < m)
    (h : repunit x m = repunit y n) :
    (x.gcd y) ^ n ∣ y - x := by
  have hg0 : x.gcd y ≠ 0 := Nat.gcd_ne_zero_left (by omega)
  apply (Nat.factorization_prime_le_iff_dvd (pow_ne_zero _ hg0) (by omega)).1
  intro p hp
  rw [Nat.factorization_pow, Finsupp.nsmul_apply, nsmul_eq_mul]
  by_cases hpg : p ∣ x.gcd y
  · exact (repunit_eq_gap_factorization hx hxy hn hnm h hp hpg).ge
  · simp [Nat.factorization_eq_zero_of_not_dvd hpg]

/-- Distinct bases of equal repunits with at least two digits have different prime supports. -/
private theorem repunit_eq_primeFactors_ne {x y m n : ℕ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (h : repunit x m = repunit y n) :
    x.primeFactors ≠ y.primeFactors := by
  intro hsupport
  apply hxy (Nat.factorization_inj hx hy ?_)
  ext p
  by_cases hp : p ∈ x.primeFactors
  · obtain ⟨hprime, hpx, _⟩ := Nat.mem_primeFactors.mp hp
    have hpy := (Nat.mem_primeFactors.mp (hsupport ▸ hp)).2.1
    exact repunit_eq_factorization_of_common_prime hx hy hm hn h hprime hpx hpy
  · have hpy : p ∉ y.primeFactors := by rwa [← hsupport]
    rw [← Nat.support_factorization] at hp hpy
    rw [Finsupp.notMem_support_iff.mp hp, Finsupp.notMem_support_iff.mp hpy]

private theorem repunit_congr {x y d : ℕ} (h : x ≡ y [MOD d]) (n : ℕ) :
    repunit x n ≡ repunit y n [MOD d] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [repunit, Finset.sum_range_succ] at ih ⊢
    exact ih.add (h.pow n)

private theorem repunit_add (x n t : ℕ) :
    repunit x (n + t) = repunit x n + x ^ n * repunit x t := by
  simp [repunit, Finset.sum_range_add, pow_add, Finset.mul_sum]

private theorem gap_dvd {x y n t : ℕ} (hxy : x ≤ y)
    (h : repunit x (n + t) = repunit y n) :
    y - x ∣ x ^ n * repunit x t := by
  have hc : x ≡ y [MOD y - x] := (Nat.modEq_iff_dvd' hxy).mpr dvd_rfl
  have hh := repunit_congr hc n
  rw [repunit_add] at h
  rw [← h] at hh
  exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' (repunit x n)
    (by simpa only [add_zero] using hh.symm))

private theorem coprime_gap_dvd {x y n t : ℕ} (hxy : x ≤ y) (hcop : x.Coprime y)
    (h : repunit x (n + t) = repunit y n) : y - x ∣ repunit x t := by
  have hc := (Nat.coprime_sub_self_left hxy).mpr hcop.symm
  exact (hc.pow_right n).dvd_of_dvd_mul_left (gap_dvd hxy h)

private theorem consecutive_lengths {x y n : ℕ} (hxy : x < y) (hcop : x.Coprime y)
    (h : repunit x (n + 1) = repunit y n) : y = x + 1 := by
  have hd := coprime_gap_dvd hxy.le hcop h
  simp [repunit] at hd
  omega

private theorem first_terms (x k : ℕ) :
    x ^ (k+1) + (k+1)*x^k ≤ (x+1) ^ (k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc x^(k+1+1) + (k+1+1)*x^(k+1)
          ≤ x^(k+1+1) + (k+1+1)*x^(k+1) + (k+1)*x^k := Nat.le_add_right _ _
      _ = (x^(k+1) + (k+1)*x^k) * (x+1) := by simp only [pow_succ]; ring
      _ ≤ _ := by rw [pow_succ (x+1) (k+1)]; exact Nat.mul_le_mul_right _ ih

private theorem block (x : ℕ) (hx : 0 < x) : 2*x^x ≤ (x+1)^x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
  calc 2*(k+1)^(k+1) = (k+1)^(k+1) + (k+1)*(k+1)^k := by rw [pow_succ]; ring
       _ ≤ _ := first_terms (k+1) k

private theorem upper (x : ℕ) (hx : 2 ≤ x) (n : ℕ) : repunit x (n+1) ≤ 2*x^n := by
  induction n with
  | zero => simp [repunit]
  | succ n ih =>
    have he : repunit x (n+1+1) = repunit x (n+1) + x^(n+1) := Finset.sum_range_succ _ _
    rw [he, pow_succ]
    nlinarith [Nat.mul_le_mul_right (x^n) hx]

private theorem impossible_of_length_bound {x n : ℕ} (hx : 2 ≤ x) (hn : x*(x+1) ≤ n-1) :
    repunit x (n+1) < repunit (x+1) n := by
  have hnpos : n ≠ 0 := by intro h; subst n; simp at hn; omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hnpos
  simp only [Nat.succ_sub_one] at hn
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hn
  have hblock : 2^(x+1)*x^d ≤ (x+1)^d := by
    have h := Nat.pow_le_pow_left (block x (by omega)) (x+1)
    rw [mul_pow, ← pow_mul, ← pow_mul] at h
    rw [hr,pow_add x (x*(x+1)) r,pow_add (x+1) (x*(x+1)) r,← mul_assoc]
    exact Nat.mul_le_mul h (Nat.pow_le_pow_left (show x ≤ x+1 by omega) r)
  have hc : 2*x < 2^(x+1) := by
    have : x < 2^x := Nat.lt_two_pow_self
    rw [pow_succ]; omega
  calc repunit x (d+1+1) ≤ 2*x^(d+1) := upper x hx (d+1)
       _ = (2*x)*x^d := by rw [pow_succ]; ring
       _ < 2^(x+1)*x^d := Nat.mul_lt_mul_of_pos_right hc (pow_pos (by omega) d)
       _ ≤ (x+1)^d := hblock
       _ ≤ repunit (x+1) (d+1) := by simp [repunit,Finset.sum_range_succ]

private theorem repunit_even (x s : ℕ) :
    repunit x (2 * s) = (x + 1) * repunit (x ^ 2) s := by
  induction s with
  | zero => simp [repunit]
  | succ s ih =>
    rw [show 2 * (s + 1) = 2 * s + 1 + 1 by omega,
      repunit_shift, repunit_shift, ih, repunit_shift]
    ring

private theorem repunit_mod_square (y n : ℕ) (hn : 2 ≤ n) :
    repunit y n ≡ 1 + y [MOD y * y] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 2 = k + 1 + 1 by omega, repunit_shift, repunit_shift]
  have hTail : y * y * repunit y k ≡ 0 [MOD y * y] :=
    (dvd_mul_right _ _).modEq_zero_nat
  convert hTail.add_left (1 + y) using 1 <;> ring

/-- Equality between repunits in consecutive bases forces a large shorter length. -/
private theorem consecutive_repunit_length_bound {x n : ℕ} (hx : 2 ≤ x) (hn : 4 ≤ n)
    (h : repunit x (n + 1) = repunit (x + 1) n) : x * (x + 4) ≤ n - 1 := by
  -- Modulo x the left repunit is 1 and the right repunit is n.
  have hModX : 1 ≡ n [MOD x] := by
    have hLeft := repunit_congr (Nat.modulus_modEq_zero (n := x)) (n + 1)
    have hRight := repunit_congr (Nat.add_modEq_left (n := x) (a := 1)) n
    rw [h] at hLeft
    simpa [repunit_shift 0 n, repunit] using hLeft.symm.trans hRight

  -- Modulo x + 1 an even number of terms on the left would give zero.
  have hRightSquare := repunit_mod_square (x + 1) n (by omega)
  have hRightMod : repunit (x + 1) n ≡ 1 [MOD x + 1] :=
    (hRightSquare.of_mul_right (x + 1)).trans Nat.add_modEq_right
  have hEven : n % 2 = 0 := by
    by_contra hOdd
    have hLength : n + 1 = 2 * (n / 2 + 1) := by omega
    rw [← h, hLength, repunit_even] at hRightMod
    have hZero : (x + 1) * repunit (x ^ 2) (n / 2 + 1) ≡ 0 [MOD x + 1] :=
      (dvd_mul_right _ _).modEq_zero_nat
    have hxOne := Nat.dvd_one.mp (Nat.modEq_zero_iff_dvd.mp (hRightMod.symm.trans hZero))
    omega

  -- Modulo (x + 1)^2 the two repunits force n / 2 ≡ -1 modulo x + 1.
  let s := n / 2
  have hLength : n = 2 * s := by dsimp [s]; omega
  have hSquare : x ^ 2 ≡ 1 [MOD x + 1] := by
    apply Nat.add_modulus_modEq_iff.mp
    rw [show x ^ 2 + (x + 1) = 1 + x * (x + 1) by ring, Nat.add_mul_modulus_modEq_iff]
  have hPaired : repunit (x ^ 2) s ≡ s [MOD x + 1] := by
    simpa [repunit] using repunit_congr hSquare s
  rw [← h, hLength, repunit_shift, repunit_even] at hRightSquare
  have hCoeff : (x + 1) * (x * repunit (x ^ 2) s) ≡ (x + 1) * 1 [MOD (x + 1) * (x + 1)] := by
    simpa only [mul_left_comm x (x + 1), mul_one] using
      Nat.ModEq.add_left_cancel' 1 hRightSquare
  have hMul : x * s ≡ 1 [MOD x + 1] :=
    (hPaired.mul_left x).symm.trans (Nat.ModEq.mul_left_cancel' (by omega) hCoeff)
  have hsMod : s ≡ x [MOD x + 1] := by
    have hTwice := hMul.mul_left x
    rw [← mul_assoc, ← pow_two, mul_one] at hTwice
    simpa only [one_mul] using (hSquare.mul_right s).symm.trans hTwice
  have hsDiv : x + 1 ∣ s + 1 :=
    Nat.modEq_zero_iff_dvd.mp ((hsMod.add_right 1).trans Nat.modulus_modEq_zero)
  have hDiv : 2 * (x + 1) ∣ n + 2 := by
    rw [hLength, show 2 * s + 2 = 2 * (s + 1) by ring]
    exact Nat.mul_dvd_mul_left 2 hsDiv

  -- Write n + 2 = 2(x + 1)t. Modulo x this gives 2t ≡ 3.
  obtain ⟨t, ht⟩ := hDiv
  have hQuotientMod : 3 ≡ 2 * t [MOD x] := calc
    3 ≡ n + 2 [MOD x] := hModX.add_right 2
    _ ≡ 2 * t [MOD x] := by
      rw [ht, show 2 * (x + 1) * t = x * (2 * t) + 2 * t by ring]
      exact Nat.ModEq.modulus_mul_add
  have htLarge : 3 < 2 * t := by
    by_contra htSmall
    have htPos : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at ht)
    have htOne : t = 1 := by omega
    rw [htOne] at hQuotientMod
    have hxOne : x = 1 := Nat.dvd_one.mp hQuotientMod.symm.dvd'
    omega
  have hSize : (x + 1) * (x + 3) ≤ n + 2 := calc
    (x + 1) * (x + 3) ≤ (x + 1) * (2 * t) :=
      Nat.mul_le_mul_left _
        (by simpa only [add_comm x 3] using hQuotientMod.add_le_of_lt htLarge)
    _ = n + 2 := by rw [ht]; ring
  rw [show (x + 1) * (x + 3) = x * (x + 4) + 3 by ring] at hSize
  omega

theorem no_coprime_consecutive {x y n : ℕ} (hx : 2 ≤ x) (hxy : x < y)
    (hc : x.Coprime y) (hn : 4 ≤ n) : repunit x (n+1) ≠ repunit y n := by
  intro h
  obtain rfl := consecutive_lengths hxy hc h
  have hl := consecutive_repunit_length_bound hx hn h
  have hb := (Nat.mul_le_mul_left x (show x+1 ≤ x+4 by omega)).trans hl
  exact (impossible_of_length_bound hx hb).ne h

theorem repunit_eq_residual_divisor {x y m n : ℕ}
    (hx : 2 ≤ x) (hxy : x < y) (hn : 2 ≤ n) (hnm : n < m)
    (h : repunit x m = repunit y n) :
    ∃ c, 0 < c ∧ y = x + (x.gcd y) ^ n * c ∧
      c.Coprime x ∧ c ∣ repunit x (m - n) := by
  have hg0 : x.gcd y ≠ 0 := Nat.gcd_ne_zero_left (by omega)
  have hgap0 : y - x ≠ 0 := by omega
  obtain ⟨c, hgap⟩ := repunit_eq_gcd_pow_dvd_gap hx hxy hn hnm h
  have hc0 : c ≠ 0 := fun hc => hgap0 (by simpa [hc] using hgap)
  have hy : y = x + (x.gcd y) ^ n * c := by omega
  have hc_dvd_gap : c ∣ y - x := by
    rw [hgap]
    exact dvd_mul_left c _
  have hcop : c.Coprime x := by
    refine Nat.coprime_of_dvd fun p hp hpc hpx => ?_
    have hpy : p ∣ y := by
      rw [hy]
      exact Nat.dvd_add hpx (hpc.trans (dvd_mul_left c _))
    have hpg : p ∣ x.gcd y := Nat.dvd_gcd hpx hpy
    have hexact := repunit_eq_gap_factorization hx hxy hn hnm h hp hpg
    have hfactor : (y - x).factorization p =
        n * (x.gcd y).factorization p + c.factorization p := by
      rw [hgap, Nat.factorization_mul (pow_ne_zero _ hg0) hc0, Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.nsmul_apply, nsmul_eq_mul, Nat.cast_id]
    have hpositive := hp.factorization_pos_of_dvd hc0 hpc
    omega
  have hlength : n + (m - n) = m := by omega
  have heq : repunit x (n + (m - n)) = repunit y n := by rwa [hlength]
  have hdiv : c ∣ repunit x (m - n) :=
    (hcop.pow_right n).dvd_of_dvd_mul_left (hc_dvd_gap.trans (gap_dvd hxy.le heq))
  exact ⟨c, Nat.pos_of_ne_zero hc0, hy, hcop, hdiv⟩

private theorem shorter_length_of_lt_base {x y m n : ℕ} (hxy : x < y) (hn : 2 ≤ n)
    (h : repunit x m = repunit y n) : n < m := by
  by_contra! hmn
  have hle : repunit x m ≤ repunit x n := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [repunit_add]
    exact Nat.le_add_right _ _
  have hlt : repunit x n < repunit y n := by
    unfold repunit
    apply Finset.sum_lt_sum
    · intro i _
      exact Nat.pow_le_pow_left hxy.le i
    · refine ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
      simpa only [pow_one] using hxy
  exact (hle.trans_lt hlt).ne h

private theorem ordered_case (h1 : H1) (h2 : H2) {x y m n : ℕ}
    (hx : 2 ≤ x) (hxy : x < y) (hn : 4 ≤ n) (h : repunit x m = repunit y n) :
    repunit x m = 31 ∨ repunit x m = 8191 := by
  have hnm := shorter_length_of_lt_base hxy (by omega) h
  by_cases hcop : x.Coprime y
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hnm.le
    have ht : 2 ≤ t := by
      by_contra! ht
      have ht1 : t = 1 := by omega
      exact no_coprime_consecutive hx hxy hcop hn (by simpa only [ht1] using h)
    have hy : x + (y - x) = y := by omega
    have hcopgap := ((Nat.coprime_sub_self_left hxy.le).2 hcop.symm).symm
    exact h1 x (y - x) n t hx hn ht (by omega) hcopgap
      (coprime_gap_dvd hxy.le hcop h) (by rwa [hy])
  · have hg : 1 < x.gcd y := by
      have hg1 : x.gcd y ≠ 1 := hcop
      have hgpos := Nat.gcd_pos_of_pos_left y (show 0 < x by omega)
      omega
    obtain ⟨c, hcpos, hy, hcx, hcdvd⟩ := repunit_eq_residual_divisor hx hxy (by omega) hnm h
    have hs := repunit_eq_primeFactors_ne (by omega) (by omega) hxy.ne
      (by omega) (by omega) h
    exact h2 x (x.gcd y) c m n hx hn hnm hg hcpos (by rw [← hy]) hcx hcdvd
      (by rwa [← hy]) (by rwa [← hy])

theorem main : H1 → H2 → OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1.H3 := by
  intro h1 h2 x y m n hx hy hne hm hn h
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · exact ordered_case h1 h2 hx hxy hn h
  · simpa only [← h] using ordered_case h1 h2 hy hyx hm h.symm

end OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H3_R2
