import OMAStatements.S_oeis_a255134
import Mathlib

-- Problem: A255134 (first differences of A097764, the numbers (k p)^p, are all > 1)
-- Source: https://oeis.org/A255134 (entry by its OEIS authors; statement credit @max-otc).
--
-- Proof (agent S3): it suffices that no X^p + 1 = Y^q with X = a p, Y = b q (p, q prime, a, b >= 1).
--  * p = q: p^p divides both sides.
--  * q < p: Y - 1 is coprime to sum Y^i (q | Y), so Y - 1 = u^p and X lies strictly between u^q and u^q + 1.
--  * p < q, p odd: X + 1 is coprime to (X^p+1)/(X+1) (p | X), so X + 1 = s^q and Y lies strictly between
--    s^p - 1 and s^p (a Cassels-type trap).
--  * p = 2 < q: Lebesgue's theorem (1850) for (2a)^2 + 1 = Y^q via Gaussian integers, with the classical
--    2-adic estimate on Re((1 + s i)^q).

namespace OMA.A255134Proof


/-- `A^q + 1 < (A+1)^q` for `A ≥ 1`, `q ≥ 2`. -/
lemma succ_pow_gt (A q : ℕ) (hA : 1 ≤ A) (hq : 2 ≤ q) : A ^ q + 1 < (A + 1) ^ q := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 2 := ⟨q - 2, by omega⟩
  have h1 : A ^ r ≤ (A + 1) ^ r := Nat.pow_le_pow_left (by omega) r
  have h2 : 1 ≤ A ^ r := Nat.one_le_pow _ _ (by omega)
  have e1 : A ^ (r + 2) = A ^ r * A ^ 2 := by ring
  have e2 : (A + 1) ^ (r + 2) = (A + 1) ^ r * (A + 1) ^ 2 := by ring
  rw [e1, e2]
  have h3 : A ^ r * (A + 1) ^ 2 ≤ (A + 1) ^ r * (A + 1) ^ 2 := Nat.mul_le_mul_right _ h1
  nlinarith

/-- `(u^(q+d)+1)^q < (u^q+1)^(q+d)` for `u ≥ 1`, `d ≥ 1`. -/
lemma ineq1 (u q d : ℕ) (hu : 1 ≤ u) (hd : 1 ≤ d) :
    (u ^ (q + d) + 1) ^ q < (u ^ q + 1) ^ (q + d) := by
  have hud : 1 ≤ u ^ d := Nat.one_le_pow _ _ (by omega)
  have hle : u ^ (q + d) + 1 ≤ (u ^ q + 1) * u ^ d := by
    rw [pow_add]; nlinarith
  have step1 : (u ^ (q + d) + 1) ^ q ≤ (u ^ q + 1) ^ q * (u ^ q) ^ d := by
    calc (u ^ (q + d) + 1) ^ q ≤ ((u ^ q + 1) * u ^ d) ^ q := Nat.pow_le_pow_left hle q
      _ = (u ^ q + 1) ^ q * (u ^ q) ^ d := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm d q]
  have step2 : (u ^ q) ^ d < (u ^ q + 1) ^ d := Nat.pow_lt_pow_left (by omega) (by omega)
  have hpos : 0 < (u ^ q + 1) ^ q := by positivity
  calc (u ^ (q + d) + 1) ^ q ≤ (u ^ q + 1) ^ q * (u ^ q) ^ d := step1
    _ < (u ^ q + 1) ^ q * (u ^ q + 1) ^ d := Nat.mul_lt_mul_of_pos_left step2 hpos
    _ = (u ^ q + 1) ^ (q + d) := by rw [pow_add]

/-- `(s^p - 1)^(p+d) < (s^(p+d) - 1)^p` for `s ≥ 2`, `p ≥ 1`, `d ≥ 1`. -/
lemma ineq2 (s p d : ℕ) (hs : 2 ≤ s) (hp : 1 ≤ p) (hd : 1 ≤ d) :
    (s ^ p - 1) ^ (p + d) < (s ^ (p + d) - 1) ^ p := by
  have hsp : 2 ≤ s ^ p := le_trans hs (Nat.le_self_pow (by omega) s)
  have hsd : 1 ≤ s ^ d := Nat.one_le_pow _ _ (by omega)
  have hle : (s ^ p - 1) * s ^ d ≤ s ^ (p + d) - 1 := by
    rw [pow_add, Nat.sub_mul, one_mul]; omega
  have step1 : (s ^ p - 1) ^ p * (s ^ p) ^ d ≤ (s ^ (p + d) - 1) ^ p := by
    calc (s ^ p - 1) ^ p * (s ^ p) ^ d = ((s ^ p - 1) * s ^ d) ^ p := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm d p]
      _ ≤ (s ^ (p + d) - 1) ^ p := Nat.pow_le_pow_left hle p
  have step2 : (s ^ p - 1) ^ d < (s ^ p) ^ d := Nat.pow_lt_pow_left (by omega) (by omega)
  have hpos : 0 < (s ^ p - 1) ^ p := by
    have : 0 < s ^ p - 1 := by omega
    positivity
  calc (s ^ p - 1) ^ (p + d) = (s ^ p - 1) ^ p * (s ^ p - 1) ^ d := by rw [pow_add]
    _ < (s ^ p - 1) ^ p * (s ^ p) ^ d := Nat.mul_lt_mul_of_pos_left step2 hpos
    _ ≤ (s ^ (p + d) - 1) ^ p := step1

/-- No `X` with `A^n < X^n < (A+1)^n`. -/
lemma no_between (A X n : ℕ) (hn : n ≠ 0) (h1 : A ^ n < X ^ n) (h2 : X ^ n < (A + 1) ^ n) :
    False := by
  rw [Nat.pow_lt_pow_iff_left hn] at h1 h2
  omega

/-- If `n ∣ Y` and `Y = y + 1`, then `y` is coprime to `∑ i < n, Y^i`. -/
lemma coprime_geom (y n : ℕ) (hn : n ∣ y + 1) :
    Nat.Coprime y (∑ i ∈ Finset.range n, (y + 1) ^ i) := by
  apply Nat.coprime_of_dvd
  intro r hr hry hrG
  have : Fact r.Prime := ⟨hr⟩
  have hy0 : ((y : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hry
  have hG : ((∑ i ∈ Finset.range n, (y + 1) ^ i : ℕ) : ZMod r) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hrG
  push_cast at hG
  rw [hy0, zero_add] at hG
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hG
  have hrn : r ∣ n := (ZMod.natCast_eq_zero_iff _ _).mp hG
  have hr1 : r ∣ y + 1 := dvd_trans hrn hn
  have : r ∣ 1 := (Nat.dvd_add_right hry).mp hr1
  exact hr.one_lt.ne' (Nat.dvd_one.mp this)

/-- Case `q < p`: no `X^p + 1 = Y^q` with `q ∣ Y`. -/
lemma caseA (p q X Y : ℕ) (hq : 2 ≤ q) (hqp : q < p) (hqY : q ∣ Y) (hY : 0 < Y)
    (h : X ^ p + 1 = Y ^ q) : False := by
  obtain ⟨y, rfl⟩ : ∃ y, Y = y + 1 := ⟨Y - 1, by omega⟩
  have hy1 : 1 ≤ y := by
    have := Nat.le_of_dvd hY hqY; omega
  set G := ∑ i ∈ Finset.range q, (y + 1) ^ i with hGdef
  have hgeom : G * y + 1 = (y + 1) ^ q := geom_sum_mul_add y q
  have hprod : y * G = X ^ p := by rw [mul_comm]; omega
  have hcop := coprime_geom y q hqY
  obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop) hprod
  subst hu
  have hu1 : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with h0 | h0
    · subst h0; rw [zero_pow (by omega)] at hy1; omega
    · exact h0
  obtain ⟨d, rfl⟩ : ∃ d, p = q + d := ⟨p - q, by omega⟩
  have hd : 1 ≤ d := by omega
  have hlow : (u ^ q) ^ (q + d) < X ^ (q + d) := by
    have := succ_pow_gt (u ^ (q + d)) q (Nat.one_le_pow _ _ (by omega)) hq
    have e : (u ^ q) ^ (q + d) = (u ^ (q + d)) ^ q := by rw [← pow_mul, ← pow_mul, mul_comm]
    rw [e]; omega
  have hhigh : X ^ (q + d) < (u ^ q + 1) ^ (q + d) := by
    have := ineq1 u q d hu1 hd
    omega
  exact no_between (u ^ q) X (q + d) (by omega) hlow hhigh

/-- For odd `p`, `(X+1) * Ψ = X^p + 1` with `Ψ = ∑ (-X)^i`, and `X+1` is coprime to the cofactor
when `p ∣ X`. -/
lemma coprime_odd (X p : ℕ) (hp : Odd p) (hpX : p ∣ X) :
    ∃ Ψ : ℕ, (X + 1) * Ψ = X ^ p + 1 ∧ Nat.Coprime (X + 1) Ψ := by
  obtain ⟨Ψ, hΨ⟩ := Odd.nat_add_dvd_pow_add_pow X 1 hp
  rw [one_pow] at hΨ
  refine ⟨Ψ, hΨ.symm, ?_⟩
  -- integer geometric sum
  have hgeo : (∑ i ∈ Finset.range p, (-(X : ℤ)) ^ i) * ((-(X : ℤ)) - 1) = (-(X : ℤ)) ^ p - 1 :=
    geom_sum_mul _ _
  rw [hp.neg_pow] at hgeo
  have hXpos : ((X : ℤ) + 1) ≠ 0 := by positivity
  have hΨZ : (Ψ : ℤ) = ∑ i ∈ Finset.range p, (-(X : ℤ)) ^ i := by
    have h1 : ((X : ℤ) + 1) * Ψ = (X : ℤ) ^ p + 1 := by exact_mod_cast hΨ.symm
    have h2 : ((X : ℤ) + 1) * (∑ i ∈ Finset.range p, (-(X : ℤ)) ^ i) = (X : ℤ) ^ p + 1 := by
      linear_combination (-1 : ℤ) * hgeo
    exact mul_left_cancel₀ hXpos (h1.trans h2.symm)
  apply Nat.coprime_of_dvd
  intro r hr hrX hrΨ
  have : Fact r.Prime := ⟨hr⟩
  have hx : ((X + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hrX
  have hΨ0 : ((Ψ : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hrΨ
  have hcast : ((Ψ : ℤ) : ZMod r) = ((∑ i ∈ Finset.range p, (-(X : ℤ)) ^ i : ℤ) : ZMod r) := by
    rw [hΨZ]
  push_cast at hcast hx
  have hX1 : -((X : ZMod r)) = 1 := by linear_combination (-1 : ZMod r) * hx
  rw [hX1] at hcast
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcast
  rw [hΨ0] at hcast
  have hrp : r ∣ p := (ZMod.natCast_eq_zero_iff _ _).mp hcast.symm
  have hr1 : r ∣ X := dvd_trans hrp hpX
  have : r ∣ 1 := (Nat.dvd_add_right hr1).mp hrX
  exact hr.one_lt.ne' (Nat.dvd_one.mp this)

/-- Case `p < q`, `p` odd: no `X^p + 1 = Y^q` with `p ∣ X`, `X ≥ 1`. -/
lemma caseB (p q X Y : ℕ) (hp : Odd p) (hp3 : 3 ≤ p) (hpq : p < q) (hpX : p ∣ X) (hX : 1 ≤ X)
    (h : X ^ p + 1 = Y ^ q) : False := by
  obtain ⟨Ψ, hΨ, hcop⟩ := coprime_odd X p hp hpX
  have hprod : (X + 1) * Ψ = Y ^ q := hΨ.trans h
  obtain ⟨s, hs⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop) hprod
  have hs2 : 2 ≤ s := by
    by_contra hlt
    have : s ^ q ≤ 1 := by
      calc s ^ q ≤ 1 ^ q := Nat.pow_le_pow_left (by omega) q
        _ = 1 := one_pow q
    omega
  obtain ⟨d, rfl⟩ : ∃ d, q = p + d := ⟨q - p, by omega⟩
  have hd : 1 ≤ d := by omega
  have hsq : 2 ≤ s ^ (p + d) := le_trans hs2 (Nat.le_self_pow (by omega) s)
  have hX' : X = s ^ (p + d) - 1 := by omega
  have hlow : (s ^ p - 1) ^ (p + d) < Y ^ (p + d) := by
    have := ineq2 s p d hs2 (by omega) hd
    rw [← h, hX']; omega
  have hhigh : Y ^ (p + d) < (s ^ p - 1 + 1) ^ (p + d) := by
    have hsp : 1 ≤ s ^ p := Nat.one_le_pow _ _ (by omega)
    have e1 : s ^ p - 1 + 1 = s ^ p := by omega
    rw [e1, ← h, hX']
    have := succ_pow_gt (s ^ (p + d) - 1) p (by omega) (by omega)
    have e2 : s ^ (p + d) - 1 + 1 = s ^ (p + d) := by omega
    rw [e2] at this
    have e3 : (s ^ p) ^ (p + d) = (s ^ (p + d)) ^ p := by rw [← pow_mul, ← pow_mul, mul_comm]
    rw [e3]; exact this
  exact no_between (s ^ p - 1) Y (p + d) (by omega) hlow hhigh


open Zsqrtd

/-- `w.im` divides the imaginary part of every power of `w`. -/
lemma im_dvd_im_pow (w : GaussianInt) : ∀ n : ℕ, w.im ∣ (w ^ n).im
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, Zsqrtd.im_mul]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left (im_dvd_im_pow w n) _)

/-- Units of `ℤ[i]` satisfy `u^4 = 1`. -/
lemma unit_pow_four (u : GaussianInt) (hu : IsUnit u) : u ^ 4 = 1 := by
  have hn : u.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by norm_num) u).mpr hu
  rw [Zsqrtd.norm_def] at hn
  obtain ⟨a, b⟩ := u
  simp only at hn
  have ha : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith [sq_nonneg b]
  have hb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith [sq_nonneg a]
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  interval_cases a <;> interval_cases b <;> simp_all <;> decide

/-- Real part of a finite sum. -/
lemma re_sum {ι : Type*} (S : Finset ι) (f : ι → GaussianInt) :
    (∑ i ∈ S, f i).re = ∑ i ∈ S, (f i).re := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Zsqrtd.re_add, ih]

/-- `m < 2^(m-1)` for `m ≥ 3`. -/
lemma lt_two_pow_pred (m : ℕ) (hm : 3 ≤ m) : m < 2 ^ (m - 1) := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_ge k 3 with hk | hk
    · interval_cases k <;> simp_all
    · have := ih hk
      have e : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [e, pow_succ]; omega

/-- 2-adic bound: if `2^(t+1) ∣ A * (m*(m-1))` with `m ≥ 3`, then `2^(t+1) ∣ A * 2^(m-2)`. -/
lemma two_adic_step (A m t : ℕ) (hm : 3 ≤ m) (h : 2 ^ (t + 1) ∣ A * (m * (m - 1))) :
    2 ^ (t + 1) ∣ A * 2 ^ (m - 2) := by
  have hne : m * (m - 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  obtain ⟨g, o, ho, hmo⟩ := Nat.exists_eq_two_pow_mul_odd hne
  have hcop : Nat.Coprime (2 ^ (t + 1)) o := Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr ho)
  rw [hmo, ← mul_assoc] at h
  have h1 : 2 ^ (t + 1) ∣ A * 2 ^ g := hcop.dvd_of_dvd_mul_right h
  -- 2^g ≤ m
  have hg : 2 ^ g ≤ m := by
    have hdvd : 2 ^ g ∣ m * (m - 1) := ⟨o, hmo⟩
    rcases Nat.even_or_odd m with he | hod
    · have hodd : Odd (m - 1) := by
        rcases he with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      have c : Nat.Coprime (2 ^ g) (m - 1) := Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hodd)
      exact Nat.le_of_dvd (by omega) (c.dvd_of_dvd_mul_right hdvd)
    · have c : Nat.Coprime (2 ^ g) m := Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hod)
      have := Nat.le_of_dvd (by omega) (c.dvd_of_dvd_mul_left hdvd)
      omega
  have hlt := lt_two_pow_pred m hm
  have hgm : g ≤ m - 2 := by
    by_contra hc
    have : 2 ^ (m - 1) ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  exact dvd_trans h1 (mul_dvd_mul_left A (Nat.pow_dvd_pow 2 hgm))

/-- Key binomial divisibility: for `3 ≤ m`, `2^(t+1) ∣ C(q,m) * 2^(m-2)` where `2^t ∣ C(q,2)`. -/
lemma choose_two_adic (q m t : ℕ) (hm : 3 ≤ m) (ht : 2 ^ t ∣ q.choose 2) :
    2 ^ (t + 1) ∣ q.choose m * 2 ^ (m - 2) := by
  apply two_adic_step _ m t hm
  have hcm := Nat.choose_mul (n := q) (k := m) (s := 2) (by omega)
  have h2 : m.choose 2 * 2 = m * (m - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.div_mul_cancel (Nat.even_mul_pred_self m).two_dvd
  have : 2 ^ t * 2 ∣ q.choose m * m.choose 2 * 2 := by
    rw [hcm]; exact mul_dvd_mul (dvd_mul_of_dvd_left ht _) dvd_rfl
  rw [pow_succ, ← h2, ← mul_assoc]
  exact this

/-- The Gaussian unit `i`. -/
def gI : GaussianInt := ⟨0, 1⟩

lemma term_re (s : ℤ) (q m : ℕ) :
    (((s : GaussianInt) * gI) ^ m * 1 ^ (q - m) * (q.choose m : GaussianInt)).re =
      (q.choose m : ℤ) * s ^ m * (gI ^ m).re := by
  rw [one_pow, mul_one, mul_pow,
    show (s : GaussianInt) ^ m * gI ^ m * (q.choose m : GaussianInt)
      = (((q.choose m : ℤ) * s ^ m : ℤ) : GaussianInt) * gI ^ m by push_cast; ring,
    Zsqrtd.re_smul]

/-- For even nonzero `s` and `q ≥ 3`, the real part of `(1 + s i)^q` is not `±1`. -/
lemma re_pow_ne (s : ℤ) (q : ℕ) (hq : 3 ≤ q) (hs : Even s) (hs0 : s ≠ 0) :
    ((⟨1, s⟩ : GaussianInt) ^ q).re ≠ 1 ∧ ((⟨1, s⟩ : GaussianInt) ^ q).re ≠ -1 := by
  have hα : (⟨1, s⟩ : GaussianInt) = (s : GaussianInt) * gI + 1 := by
    ext <;> simp [gI]
  set T : ℕ → ℤ := fun m => (q.choose m : ℤ) * s ^ m * (gI ^ m).re with hT
  have hre : ((⟨1, s⟩ : GaussianInt) ^ q).re = ∑ m ∈ Finset.range (q + 1), T m := by
    rw [hα, add_pow, re_sum]
    exact Finset.sum_congr rfl (fun m _ => term_re s q m)
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 3 := ⟨q - 3, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ'] at hre
  have hT0 : T 0 = 1 := by simp [hT]
  have hT1 : T (0 + 1) = 0 := by simp [hT, gI]
  have hT2 : T (0 + 1 + 1) = -(((r + 3).choose 2 : ℕ) : ℤ) * s ^ 2 := by
    simp [hT, gI, pow_two]
  rw [hT0, hT1, hT2] at hre
  obtain ⟨t, o, ho, hco⟩ := Nat.exists_eq_two_pow_mul_odd (n := (r + 3).choose 2)
    (Nat.choose_pos (by omega)).ne'
  obtain ⟨s1, hs1⟩ := hs
  have hs2 : s = 2 * s1 := by omega
  set D : ℤ := s ^ 2 * 2 ^ (t + 1) with hD
  have hdiv : D ∣ ∑ m ∈ Finset.range (r + 1), T (m + 1 + 1 + 1) := by
    apply Finset.dvd_sum
    intro m _
    have hn := choose_two_adic (r + 3) (m + 3) t (by omega) (by rw [hco]; exact dvd_mul_right _ _)
    have hz : ((2 : ℤ) ^ (t + 1)) ∣ ((r + 3).choose (m + 3) : ℤ) * 2 ^ (m + 1) := by
      have := Int.natCast_dvd_natCast.mpr hn
      push_cast at this
      simpa using this
    obtain ⟨k, hk⟩ := hz
    refine ⟨k * s1 ^ (m + 1) * (gI ^ (m + 1 + 1 + 1)).re, ?_⟩
    simp only [hT]
    have e : (((r + 3).choose (m + 1 + 1 + 1) : ℕ) : ℤ) * s ^ (m + 1 + 1 + 1)
        = s ^ 2 * (((r + 3).choose (m + 3) : ℤ) * 2 ^ (m + 1)) * s1 ^ (m + 1) := by
      rw [hs2]; ring
    rw [e, hk, hD]; ring
  obtain ⟨M, hM⟩ := hdiv
  have hsq : 4 ≤ s ^ 2 := by
    have h1 : s1 ≠ 0 := by rintro rfl; simp at hs2; exact hs0 hs2
    have : 0 < s1 ^ 2 := by positivity
    rw [hs2]; nlinarith
  constructor
  · intro h1
    rw [h1, hM] at hre
    -- 0 = -C2 s^2 + D M
    have key : s ^ 2 * (((r + 3).choose 2 : ℕ) : ℤ) = s ^ 2 * (2 ^ (t + 1) * M) := by
      rw [hD] at hre; linarith
    have hs2ne : s ^ 2 ≠ 0 := by positivity
    have key2 := mul_left_cancel₀ hs2ne key
    rw [hco] at key2
    push_cast at key2
    have : (o : ℤ) = 2 * M := by
      have h2t : (2 : ℤ) ^ t ≠ 0 := by positivity
      apply mul_left_cancel₀ h2t
      rw [key2]; ring
    obtain ⟨j, hj⟩ := ho
    omega
  · intro h1
    rw [h1, hM, hD] at hre
    have : s ^ 2 ∣ 2 := ⟨(((r + 3).choose 2 : ℕ) : ℤ) - 2 ^ (t + 1) * M, by linarith⟩
    have := Int.le_of_dvd (by norm_num) this
    omega

lemma norm_pow' (w : GaussianInt) : ∀ n : ℕ, (w ^ n).norm = w.norm ^ n
  | 0 => by simp
  | n + 1 => by rw [pow_succ, Zsqrtd.norm_mul, norm_pow' w n, pow_succ]

/-- Lebesgue (1850), even case: `(2a)^2 + 1 = y^q` has no solution for `a ≥ 1`, odd `q ≥ 3`. -/
lemma lebesgue (a y q : ℕ) (ha : 1 ≤ a) (hq3 : 3 ≤ q) (hqo : Odd q)
    (h : (2 * a) ^ 2 + 1 = y ^ q) : False := by
  set x : ℤ := 2 * (a : ℤ) with hx
  have hZ : x ^ 2 + 1 = (y : ℤ) ^ q := by rw [hx]; exact_mod_cast h
  set z : GaussianInt := ⟨x, 1⟩ with hz
  have hzz : z * (⟨x, -1⟩ : GaussianInt) = ((y : ℤ) : GaussianInt) ^ q := by
    rw [show ((y : ℤ) : GaussianInt) ^ q = ((x ^ 2 + 1 : ℤ) : GaussianInt) by rw [hZ]; push_cast; ring,
      Zsqrtd.intCast_val]
    ext <;> simp [hz] <;> ring
  have hcop : IsCoprime z (⟨x, -1⟩ : GaussianInt) := by
    refine ⟨⟨x, 2 * (a : ℤ) ^ 2 - 1⟩, ⟨0, -(2 * (a : ℤ) ^ 2)⟩, ?_⟩
    ext <;> simp [hz, hx] <;> ring
  obtain ⟨d, hd⟩ := exists_associated_pow_of_mul_eq_pow' hcop hzz
  obtain ⟨u, hu⟩ := hd
  have hu4 : (u : GaussianInt) ^ 4 = 1 := unit_pow_four _ u.isUnit
  obtain ⟨j, hj⟩ := hqo
  have huq : (u : GaussianInt) = ((u : GaussianInt) ^ q) ^ q := by
    rw [← pow_mul, show q * q = 4 * (j * j + j) + 1 by rw [hj]; ring, pow_add, pow_mul, hu4,
      one_pow, one_mul, pow_one]
  set w : GaussianInt := d * (u : GaussianInt) ^ q with hw
  have hwq : w ^ q = z := by rw [hw, mul_pow, ← huq, hu]
  have hwim : w.im ∣ 1 := by
    have := im_dvd_im_pow w q
    rwa [hwq] at this
  have he : w.im = 1 ∨ w.im = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one hwim)
  have he2 : w.im * w.im = 1 := by rcases he with h | h <;> rw [h] <;> norm_num
  -- norms
  have hnz : z.norm = x ^ 2 + 1 := by rw [Zsqrtd.norm_def, hz]; ring
  have hN : w.norm ^ q = (y : ℤ) ^ q := by rw [← norm_pow', hwq, hnz, hZ]
  have hNy : w.norm = y :=
    (pow_left_inj₀ (GaussianInt.norm_nonneg w) (Int.natCast_nonneg y) (by omega)).mp hN
  have hcy : w.re * w.re + 1 = y := by
    rw [← hNy, Zsqrtd.norm_def]; linear_combination (-1 : ℤ) * he2
  -- parity
  have hyodd : Odd y := by
    have : Odd (y ^ q) := by rw [← h]; exact ⟨2 * a ^ 2, by ring⟩
    exact (Nat.odd_pow_iff (by omega)).mp this
  have hceven : Even w.re := by
    have h1 : Even (w.re * w.re) := by
      obtain ⟨k, hk⟩ := hyodd
      exact ⟨k, by push_cast [hk] at hcy; linarith⟩
    rcases Int.even_mul.mp h1 with h2 | h2 <;> exact h2
  have hc0 : w.re ≠ 0 := by
    intro h0
    rw [h0] at hcy
    have hy1 : y = 1 := by omega
    rw [hy1, one_pow] at h
    have : (2 * a) ^ 2 = 0 := by omega
    have : 2 * a = 0 := pow_eq_zero_iff (by norm_num) |>.mp this
    omega
  -- decomposition w = (e i) (1 + s i)
  set e := w.im with he_def
  set c := w.re with hc_def
  set s : ℤ := -e * c with hs
  have hdec : w = (⟨0, e⟩ : GaussianInt) * ⟨1, s⟩ := by
    ext
    · simp [hs]; linear_combination (-c) * he2
    · simp [he_def]
  have hsq : (⟨0, e⟩ : GaussianInt) ^ 2 = -1 := by
    ext
    · simp [pow_two]; linarith
    · simp [pow_two]
  have hpowe : (⟨0, e⟩ : GaussianInt) ^ q = (((-1 : ℤ) ^ j : ℤ) : GaussianInt) * ⟨0, e⟩ := by
    rw [hj, pow_succ, pow_mul, hsq]; push_cast; ring
  set R := ((⟨1, s⟩ : GaussianInt) ^ q).re with hR
  have him : (w ^ q).im = (-1 : ℤ) ^ j * e * R := by
    rw [hdec, mul_pow, hpowe, mul_assoc, Zsqrtd.im_smul, Zsqrtd.im_mul]
    simp [hR]; ring
  rw [hwq] at him
  have hR1 : R * ((-1 : ℤ) ^ j * e) = 1 := by
    have : z.im = 1 := by simp [hz]
    rw [this] at him; linarith
  have hRu : R = 1 ∨ R = -1 := Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ hR1)
  have hseven : Even s := by rw [hs]; exact hceven.mul_left _
  have hs0 : s ≠ 0 := by
    rw [hs]
    have : e ≠ 0 := by rcases he with h | h <;> rw [h] <;> norm_num
    exact mul_ne_zero (neg_ne_zero.mpr this) hc0
  have := re_pow_ne s q hq3 hseven hs0
  rcases hRu with h1 | h1
  · exact this.1 h1
  · exact this.2 h1


/-- No two numbers of the form `(a p)^p` (`p` prime, `a ≥ 1`) differ by exactly one. -/
lemma no_succ (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime) (ha : 0 < a) (hb : 0 < b) :
    (a * p) ^ p + 1 ≠ (b * q) ^ q := by
  intro h
  rcases lt_trichotomy p q with hlt | heq | hgt
  · rcases hp.eq_two_or_odd' with h2 | hodd
    · subst h2
      have hq3 : 3 ≤ q := by
        have := hq.two_le
        rcases Nat.lt_or_ge q 3 with h' | h'
        · interval_cases q <;> omega
        · exact h'
      exact lebesgue a (b * q) q ha hq3 (hq.odd_of_ne_two (by omega)) (by rw [mul_comm 2 a]; exact h)
    · have hp3 : 3 ≤ p := by
        have := hp.two_le
        rcases Nat.lt_or_ge p 3 with h' | h'
        · interval_cases p; exact absurd hodd (by decide)
        · exact h'
      exact caseB p q (a * p) (b * q) hodd hp3 hlt (dvd_mul_left p a)
        (Nat.mul_pos ha hp.pos) h
  · subst heq
    have h1 : p ^ p ∣ (a * p) ^ p := by rw [mul_pow]; exact dvd_mul_left _ _
    have h2 : p ^ p ∣ (b * p) ^ p := by rw [mul_pow]; exact dvd_mul_left _ _
    rw [← h] at h2
    have h3 : p ^ p ∣ 1 := (Nat.dvd_add_right h1).mp h2
    have h4 : p ^ p = 1 := Nat.dvd_one.mp h3
    have : 2 ≤ p ^ p := le_trans hp.two_le (Nat.le_self_pow hp.ne_zero p)
    omega
  · exact caseA p q (a * p) (b * q) hq.two_le hgt (dvd_mul_left q b) (Nat.mul_pos hb hq.pos) h

open OMA.S_oeis_a255134

lemma inS_infinite : (setOf inS).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  refine ⟨((N + 1) * 2) ^ 2, ⟨2, N + 1, Nat.prime_two, by omega, rfl⟩, ?_⟩
  nlinarith

lemma not_adjacent (x y : ℕ) (hx : inS x) (hy : inS y) : x + 1 ≠ y := by
  obtain ⟨p, a, hp, ha, rfl⟩ := hx
  obtain ⟨q, b, hq, hb, rfl⟩ := hy
  exact no_succ p q a b hp hq ha hb

theorem main' : ∀ n : ℕ, 1 ≤ n → 1 < a n := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hmono := Nat.nth_strictMono inS_infinite
  have hlt : Nat.nth inS m < Nat.nth inS (m + 1) := hmono (Nat.lt_succ_self m)
  have hx := Nat.nth_mem_of_infinite inS_infinite m
  have hy := Nat.nth_mem_of_infinite inS_infinite (m + 1)
  have hne := not_adjacent _ _ hx hy
  have h2 : Nat.nth inS m + 2 ≤ Nat.nth inS (m + 1) := by omega
  simp only [a, A097764, Nat.add_sub_cancel]
  omega

end OMA.A255134Proof

open OMA.A255134Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a255134.main := main'

