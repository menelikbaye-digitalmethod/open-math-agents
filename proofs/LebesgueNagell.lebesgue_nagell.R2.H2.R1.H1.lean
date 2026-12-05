import OMAReductions.R_LebesgueNagell_lebesgue_nagell_R2_H2_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.GroupTheory.OrderOfElement

/-! Proof of `LebesgueNagell.lebesgue_nagell.R2.H2.R1.H1`:
working modulo `d^2` in `Zsqrtd 2` shows `d^2 ∣ z.re + z.im - 1`, real embeddings exclude
`z.re + z.im = 1`, and the norm bound gives `|z.re + z.im - 1| ≤ 3 * |z.im|`. -/

namespace OMA.Proof_LebesgueNagell_R2_H2_R1_H1

private lemma totient_mul_of_prime_dvd :
    ∀ a b : ℕ, (∀ p : ℕ, p.Prime → p ∣ a → p ∣ b) → (a * b).totient = a * b.totient := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro b hdiv
    match a with
    | 0 => simp
    | 1 => simp
    | a + 2 =>
      set p := (a + 2).minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpa : p ∣ a + 2 := Nat.minFac_dvd (a + 2)
      obtain ⟨a', ha'⟩ := hpa
      have ha'_lt : a' < a + 2 := by nlinarith [hp.two_le]
      have hdiv' : ∀ q : ℕ, q.Prime → q ∣ a' → q ∣ b := fun q hq hqa' =>
        hdiv q hq (ha' ▸ dvd_mul_of_dvd_right hqa' p)
      have hpb : p ∣ b := hdiv p hp (ha' ▸ dvd_mul_right p a')
      have h1 : (p * (a' * b)).totient = p * (a' * b).totient :=
        Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_of_dvd_right hpb a')
      rw [ha', mul_assoc, h1, ih a' ha'_lt b hdiv', ← mul_assoc]

private lemma totient_sq (d : ℕ) : (d ^ 2).totient = d * d.totient := by
  rw [sq]
  exact totient_mul_of_prime_dvd d d (fun _ _ h => h)

private lemma prime_dvd_totient_imp {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, n ≠ 0 → p ∣ n.totient → p ∣ n ∨ ∃ q ∈ n.primeFactors, p ∣ q - 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn0 hdiv
    match n with
    | 0 => exact absurd rfl hn0
    | 1 =>
      simp at hdiv
      exact absurd hdiv hp.ne_one
    | n + 2 =>
      set q := (n + 2).minFac
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have hqn : q ∣ n + 2 := Nat.minFac_dvd (n + 2)
      obtain ⟨m, hm⟩ := hqn
      have hm0 : m ≠ 0 := by rintro rfl; simp at hm
      have hm_lt : m < n + 2 := by nlinarith [hq.two_le, Nat.pos_of_ne_zero hm0]
      have hq_mem : q ∈ (n + 2).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hq, hm ▸ dvd_mul_right q m, hn0⟩
      rw [hm] at hdiv
      by_cases hqm : q ∣ m
      · rw [Nat.totient_mul_of_prime_of_dvd hq hqm] at hdiv
        rcases hp.dvd_mul.mp hdiv with hpq | hpm
        · exact Or.inl (hm ▸ dvd_mul_of_dvd_left hpq m)
        · rcases ih m hm_lt hm0 hpm with h1 | ⟨r, hr, hpr⟩
          · exact Or.inl (hm ▸ dvd_mul_of_dvd_right h1 q)
          · refine Or.inr ⟨r, ?_, hpr⟩
            have hr' := Nat.mem_primeFactors.mp hr
            exact Nat.mem_primeFactors.mpr ⟨hr'.1, hm ▸ dvd_mul_of_dvd_right hr'.2.1 q, hn0⟩
      · have hcop : q.Coprime m := hq.coprime_iff_not_dvd.mpr hqm
        rw [Nat.totient_mul hcop, Nat.totient_prime hq] at hdiv
        rcases hp.dvd_mul.mp hdiv with hpq1 | hpm
        · exact Or.inr ⟨q, hq_mem, hpq1⟩
        · rcases ih m hm_lt hm0 hpm with h1 | ⟨r, hr, hpr⟩
          · exact Or.inl (hm ▸ dvd_mul_of_dvd_right h1 q)
          · refine Or.inr ⟨r, ?_, hpr⟩
            have hr' := Nat.mem_primeFactors.mp hr
            exact Nat.mem_primeFactors.mpr ⟨hr'.1, hm ▸ dvd_mul_of_dvd_right hr'.2.1 q, hn0⟩

private lemma zsqrtd_pow_mod_sq (z : Zsqrtd 2) (m : ℤ) (hm : m ∣ z.im) :
    ∀ n : ℕ, m ^ 2 ∣ (z ^ (n + 1)).re - z.re ^ (n + 1) ∧
      m ^ 2 ∣ (z ^ (n + 1)).im - (n + 1 : ℤ) * z.re ^ n * z.im := by
  obtain ⟨b', hb'⟩ := hm
  intro n
  induction n with
  | zero =>
    simp
  | succ n ih =>
    obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := ih
    have hre : (z ^ (n + 1)).re = z.re ^ (n + 1) + m ^ 2 * r := by linarith
    have him : (z ^ (n + 1)).im = (n + 1 : ℤ) * z.re ^ n * z.im + m ^ 2 * s := by linarith
    constructor
    · refine ⟨r * z.re + 2 * ((n + 1 : ℤ) * z.re ^ n * b' ^ 2 + m * s * b'), ?_⟩
      have hmul : (z ^ (n + 2)).re = (z ^ (n + 1)).re * z.re + 2 * (z ^ (n + 1)).im * z.im := by
        rw [pow_succ]; simp
      rw [hmul, hre, him, hb']
      ring
    · refine ⟨r * z.im + s * z.re, ?_⟩
      have hmul : (z ^ (n + 2)).im = (z ^ (n + 1)).re * z.im + (z ^ (n + 1)).im * z.re := by
        rw [pow_succ]; simp
      rw [hmul, hre, him]
      push_cast
      ring

private lemma one_add_mul_pow_mod_sq (k m : ℤ) :
    ∀ n : ℕ, m ^ 2 ∣ (1 + k * m) ^ n - (1 + (n : ℤ) * k * m) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    have h1 : (1 + k * m) ^ n = 1 + (n : ℤ) * k * m + m ^ 2 * r := by linarith
    refine ⟨(n : ℤ) * k ^ 2 + r + r * k * m, ?_⟩
    rw [pow_succ, h1]
    push_cast
    ring

private lemma zmod_pow_eq_one_imp_dvd {d p : ℕ} (hd : 0 < d) (hp : 0 < p) {a : ℤ}
    (hcop : p.Coprime d.totient) (hdvd : (d : ℤ) ∣ a ^ p - 1) : (d : ℤ) ∣ a - 1 := by
  have : NeZero d := ⟨by omega⟩
  have hcast : ((a ^ p - 1 : ℤ) : ZMod d) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ p - 1) d).mpr hdvd
  have hx : ((a : ZMod d) ^ p) = 1 := by
    have : ((a : ZMod d) ^ p) - 1 = 0 := by simpa using hcast
    exact sub_eq_zero.mp this
  let x : ZMod d := a
  let u : (ZMod d)ˣ :=
    { val := x
      inv := x ^ (p - 1)
      val_inv := by rw [← pow_succ', Nat.sub_add_cancel hp]; exact hx
      inv_val := by rw [← pow_succ, Nat.sub_add_cancel hp]; exact hx }
  have hup : u ^ p = 1 := by
    ext
    simp [u, x, hx]
  have hut : u ^ d.totient = 1 := by
    rw [← ZMod.card_units_eq_totient]
    exact pow_card_eq_one
  have ho1 : orderOf u ∣ p := orderOf_dvd_of_pow_eq_one hup
  have ho2 : orderOf u ∣ d.totient := orderOf_dvd_of_pow_eq_one hut
  have hog : orderOf u ∣ Nat.gcd p d.totient := Nat.dvd_gcd ho1 ho2
  rw [hcop.gcd_eq_one, Nat.dvd_one] at hog
  have hu1 : u = 1 := orderOf_eq_one_iff.mp hog
  have hx1 : (a : ZMod d) = 1 := congrArg Units.val hu1
  have hsub : ((a - 1 : ℤ) : ZMod d) = 0 := by simp [hx1]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a - 1) d).mp hsub

private lemma re_add_im_ne_one {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {z : Zsqrtd 2}
    (hb : 4 ≤ z.im.natAbs) (hhit : ((⟨1, 1⟩ : Zsqrtd 2) * z ^ p).im = 1) :
    z.re + z.im ≠ 1 := by
  intro hsum
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  let s : ℝ := Real.sqrt 2
  have hs2 : s * s = 2 := Real.mul_self_sqrt (by norm_num)
  have hs_pos : 0 ≤ s := Real.sqrt_nonneg 2
  have hs_lo : (1.4 : ℝ) < s := by nlinarith
  have hs_hi : s < (1.5 : ℝ) := by nlinarith
  let σp : Zsqrtd 2 →+* ℝ :=
    { toFun := fun w => (w.re : ℝ) + (w.im : ℝ) * s
      map_one' := by simp
      map_mul' := fun x y => by
        change ((x.re * y.re + 2 * x.im * y.im : ℤ) : ℝ) +
            ((x.re * y.im + x.im * y.re : ℤ) : ℝ) * s =
            ((x.re : ℝ) + (x.im : ℝ) * s) * ((y.re : ℝ) + (y.im : ℝ) * s)
        push_cast
        have hmul_s : ((x.re : ℝ) + (x.im : ℝ) * s) * ((y.re : ℝ) + (y.im : ℝ) * s) =
            (x.re : ℝ) * (y.re : ℝ) + (x.im : ℝ) * (y.im : ℝ) * (s * s) +
            ((x.re : ℝ) * (y.im : ℝ) + (x.im : ℝ) * (y.re : ℝ)) * s := by ring
        rw [hmul_s, hs2]; ring
      map_zero' := by simp
      map_add' := fun x y => by
        change ((x.re + y.re : ℤ) : ℝ) + ((x.im + y.im : ℤ) : ℝ) * s =
            ((x.re : ℝ) + (x.im : ℝ) * s) + ((y.re : ℝ) + (y.im : ℝ) * s)
        push_cast; ring }
  let σm : Zsqrtd 2 →+* ℝ :=
    { toFun := fun w => (w.re : ℝ) - (w.im : ℝ) * s
      map_one' := by simp
      map_mul' := fun x y => by
        change ((x.re * y.re + 2 * x.im * y.im : ℤ) : ℝ) -
            ((x.re * y.im + x.im * y.re : ℤ) : ℝ) * s =
            ((x.re : ℝ) - (x.im : ℝ) * s) * ((y.re : ℝ) - (y.im : ℝ) * s)
        push_cast
        have hmul_s : ((x.re : ℝ) - (x.im : ℝ) * s) * ((y.re : ℝ) - (y.im : ℝ) * s) =
            (x.re : ℝ) * (y.re : ℝ) + (x.im : ℝ) * (y.im : ℝ) * (s * s) -
            ((x.re : ℝ) * (y.im : ℝ) + (x.im : ℝ) * (y.re : ℝ)) * s := by ring
        rw [hmul_s, hs2]; ring
      map_zero' := by simp
      map_add' := fun x y => by
        change ((x.re + y.re : ℤ) : ℝ) - ((x.im + y.im : ℤ) : ℝ) * s =
            ((x.re : ℝ) - (x.im : ℝ) * s) + ((y.re : ℝ) - (y.im : ℝ) * s)
        push_cast; ring }
  set w : Zsqrtd 2 := ⟨1, 1⟩ * z ^ p
  have hdiff : σp w - σm w = 2 * s := by
    change ((w.re : ℝ) + (w.im : ℝ) * s) - ((w.re : ℝ) - (w.im : ℝ) * s) = 2 * s
    rw [hhit]
    push_cast
    ring
  have hw_p : σp w = (1 + s) * (σp z) ^ p := by
    dsimp [w]
    rw [map_mul, map_pow]
    change ((1 : ℤ) + (1 : ℤ) * s) * (σp z) ^ p = (1 + s) * (σp z) ^ p
    push_cast; ring
  have hw_m : σm w = (1 - s) * (σm z) ^ p := by
    dsimp [w]
    rw [map_mul, map_pow]
    change ((1 : ℤ) - (1 : ℤ) * s) * (σm z) ^ p = (1 - s) * (σm z) ^ p
    push_cast; ring
  have hare : (z.re : ℝ) = 1 - (z.im : ℝ) := by
    have : z.re = 1 - z.im := by omega
    exact_mod_cast this
  have hzp : σp z = 1 - (z.im : ℝ) + (z.im : ℝ) * s := by
    change (z.re : ℝ) + (z.im : ℝ) * s = _
    rw [hare]
  have hzm : σm z = 1 - (z.im : ℝ) - (z.im : ℝ) * s := by
    change (z.re : ℝ) - (z.im : ℝ) * s = _
    rw [hare]
  have hcases : (4 : ℤ) ≤ z.im ∨ z.im ≤ -4 := by omega
  rcases hcases with hb_pos | hb_neg
  · have hbR : (4 : ℝ) ≤ (z.im : ℝ) := by exact_mod_cast hb_pos
    set u : ℝ := (z.im : ℝ) * (s + 1) - 1
    set v : ℝ := 1 + (z.im : ℝ) * (s - 1)
    have hv_eq : σp z = v := by rw [hzp]; ring
    have hu_eq : σm z = -u := by rw [hzm]; ring
    have hv_pos : 0 < v := by nlinarith
    have h2v_lt_u : 2 * v < u := by nlinarith
    have hpow1 : (2 * v) ^ p ≤ u ^ p := pow_le_pow_left₀ (by linarith) (le_of_lt h2v_lt_u) p
    have h2p : (8 : ℝ) ≤ (2 : ℝ) ^ p := by
      have : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ p := pow_le_pow_right₀ (by norm_num) hp3
      linarith
    have hvp_pos : 0 < v ^ p := pow_pos hv_pos p
    have hup : 8 * v ^ p ≤ u ^ p := by
      have hmul : (2 * v) ^ p = (2 : ℝ) ^ p * v ^ p := mul_pow 2 v p
      rw [hmul] at hpow1
      nlinarith
    have hσm_w : σm w = (s - 1) * u ^ p := by
      rw [hw_m, hu_eq, hodd.neg_pow]
      ring
    have hσp_w : σp w = (s + 1) * v ^ p := by
      rw [hw_p, hv_eq]
      ring
    nlinarith
  · set c : ℝ := -(z.im : ℝ)
    have hcR : (4 : ℝ) ≤ c := by
      have h1 : (4 : ℤ) ≤ -z.im := by omega
      have h2 : (4 : ℝ) ≤ ((-z.im : ℤ) : ℝ) := by exact_mod_cast h1
      simpa [c] using h2
    set u : ℝ := c * (s + 1) + 1
    set v : ℝ := c * (s - 1) - 1
    have hv_eq : σp z = -v := by rw [hzp]; dsimp [c, v]; ring
    have hu_eq : σm z = u := by rw [hzm]; dsimp [c, u]; ring
    have hv_pos : 0 < v := by nlinarith
    have hu_lo : (10 : ℝ) ≤ u := by nlinarith
    have h4v_lt_u : 4 * v < u := by nlinarith
    have hpow1 : (4 * v) ^ p ≤ u ^ p := pow_le_pow_left₀ (by linarith) (le_of_lt h4v_lt_u) p
    have h4p : (64 : ℝ) ≤ (4 : ℝ) ^ p := by
      have : (4 : ℝ) ^ 3 ≤ (4 : ℝ) ^ p := pow_le_pow_right₀ (by norm_num) hp3
      linarith
    have hvp_pos : 0 < v ^ p := pow_pos hv_pos p
    have hup_ge_v : 64 * v ^ p ≤ u ^ p := by
      have hmul : (4 * v) ^ p = (4 : ℝ) ^ p * v ^ p := mul_pow 4 v p
      rw [hmul] at hpow1
      nlinarith
    have hup_lo : (1000 : ℝ) ≤ u ^ p := by
      have h1 : (10 : ℝ) ^ 3 ≤ (10 : ℝ) ^ p := pow_le_pow_right₀ (by norm_num) hp3
      have h2 : (10 : ℝ) ^ p ≤ u ^ p := pow_le_pow_left₀ (by norm_num) hu_lo p
      linarith
    have hσp_w : σp w = -(s + 1) * v ^ p := by
      rw [hw_p, hv_eq, hodd.neg_pow]
      ring
    have hσm_w : σm w = -(s - 1) * u ^ p := by
      rw [hw_m, hu_eq]
      ring
    nlinarith

private lemma abs_re_add_im_sub_one_le {z : Zsqrtd 2}
    (hb : 4 ≤ z.im.natAbs) (hnorm : 1 < -z.norm) :
    (z.re + z.im - 1).natAbs ≤ 3 * z.im.natAbs := by
  have hsq : z.re ^ 2 + 1 < 2 * z.im ^ 2 := by
    have : 1 < -(z.re * z.re - 2 * z.im * z.im) := hnorm
    nlinarith
  have hbZ : (4 : ℤ) ≤ |z.im| := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hb
  have him_sq : |z.im| ^ 2 = z.im ^ 2 := sq_abs z.im
  have ha_sq : z.re ^ 2 < (2 * |z.im| - 1) ^ 2 := by nlinarith
  have ha_abs : |z.re| < 2 * |z.im| - 1 := by
    have h1 : |z.re| ^ 2 < (2 * |z.im| - 1) ^ 2 := by rw [sq_abs]; exact ha_sq
    nlinarith [abs_nonneg z.re]
  have hbound : |z.re + z.im - 1| ≤ 3 * |z.im| := by
    rw [abs_le]
    constructor <;> linarith [neg_abs_le z.re, le_abs_self z.re, neg_abs_le z.im, le_abs_self z.im]
  zify
  exact hbound

private lemma divisor_bound {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {z : Zsqrtd 2}
    (hb : 4 ≤ z.im.natAbs) (hnorm : 1 < -z.norm)
    (hhit : ((⟨1, 1⟩ : Zsqrtd 2) * z ^ p).im = 1)
    {d : ℕ} (hd : 0 < d) (hd_dvd : d ∣ z.im.natAbs) (hcop : p.Coprime (d ^ 2).totient) :
    d ^ 2 ≤ 3 * z.im.natAbs := by
  rw [totient_sq] at hcop
  have hcop_d : p.Coprime d := Nat.Coprime.coprime_mul_right_right hcop
  have hcop_tot : p.Coprime d.totient := Nat.Coprime.coprime_mul_left_right hcop
  have hdz_im : (d : ℤ) ∣ z.im := Int.natCast_dvd.mpr hd_dvd
  have hhit_eq : (z ^ p).re + (z ^ p).im = 1 := by
    have h1 : (z ^ p).im + (z ^ p).re = 1 := by simpa using hhit
    linarith
  have hp_pos : 0 < p := by omega
  have hpow := zsqrtd_pow_mod_sq z (d : ℤ) hdz_im (p - 1)
  rw [Nat.sub_add_cancel hp_pos] at hpow
  obtain ⟨⟨r1, hr1⟩, ⟨s1, hs1⟩⟩ := hpow
  have hp_cast : ((p - 1 : ℕ) : ℤ) + 1 = (p : ℤ) := by omega
  rw [hp_cast] at hs1
  have hzp_re : (z ^ p).re = z.re ^ p + (d : ℤ) ^ 2 * r1 := by linarith
  have hzp_im : (z ^ p).im = (p : ℤ) * z.re ^ (p - 1) * z.im + (d : ℤ) ^ 2 * s1 := by linarith
  obtain ⟨l, hl⟩ := hdz_im
  have hd_ap : (d : ℤ) ∣ z.re ^ p - 1 := by
    refine ⟨-((p : ℤ) * z.re ^ (p - 1) * l + (d : ℤ) * (r1 + s1)), ?_⟩
    rw [hzp_re, hzp_im, hl] at hhit_eq
    linarith
  have hd_a1 : (d : ℤ) ∣ z.re - 1 := zmod_pow_eq_one_imp_dvd hd hp_pos hcop_tot hd_ap
  obtain ⟨k, hk⟩ := hd_a1
  have ha_eq : z.re = 1 + k * (d : ℤ) := by linarith
  obtain ⟨r2, hr2⟩ := one_add_mul_pow_mod_sq k (d : ℤ) p
  have hap_eq : z.re ^ p = 1 + (p : ℤ) * k * (d : ℤ) + (d : ℤ) ^ 2 * r2 := by
    rw [ha_eq]; linarith
  obtain ⟨r3, hr3⟩ := one_add_mul_pow_mod_sq k (d : ℤ) (p - 1)
  have hap1_eq : z.re ^ (p - 1) = 1 + ((p - 1 : ℕ) : ℤ) * k * (d : ℤ) + (d : ℤ) ^ 2 * r3 := by
    rw [ha_eq]; linarith
  have hd2_dvd_int : (d : ℤ) ^ 2 ∣ (p : ℤ) * (z.re + z.im - 1) := by
    refine ⟨-(r1 + s1 + r2 + (p : ℤ) * (((p - 1 : ℕ) : ℤ) * k * l + (d : ℤ) * r3 * l)), ?_⟩
    have hsum : (z ^ p).re + (z ^ p).im = 1 := hhit_eq
    rw [hzp_re, hzp_im, hap_eq, hap1_eq, hl] at hsum
    have : z.re + z.im - 1 = k * (d : ℤ) + (d : ℤ) * l := by linarith [ha_eq, hl]
    rw [this]
    linarith
  have hd2_dvd_nat : d ^ 2 ∣ p * (z.re + z.im - 1).natAbs := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hd2_dvd_int
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
  have hcop_d2 : (d ^ 2).Coprime p := (hcop_d.pow_right 2).symm
  have hd2_dvd_abs : d ^ 2 ∣ (z.re + z.im - 1).natAbs :=
    hcop_d2.dvd_of_dvd_mul_left hd2_dvd_nat
  have hne : z.re + z.im - 1 ≠ 0 := by
    intro h0
    exact re_add_im_ne_one hp hp3 hb hhit (by linarith)
  have hpos : 0 < (z.re + z.im - 1).natAbs := Int.natAbs_pos.mpr hne
  have hle1 : d ^ 2 ≤ (z.re + z.im - 1).natAbs := Nat.le_of_dvd hpos hd2_dvd_abs
  exact le_trans hle1 (abs_re_add_im_sub_one_le hb hnorm)

private theorem proof_H1 : OMA.R_LebesgueNagell_lebesgue_nagell_R2_H2_R1.H1 := by
  intro p z hp hp3 hb hnorm hhit
  have hsmall : ∀ d : ℕ, 0 < d → d ∣ z.im.natAbs → p.Coprime (d ^ 2).totient →
      d ^ 2 ≤ 3 * z.im.natAbs :=
    fun d hd hd_dvd hcop => divisor_bound hp hp3 hb hnorm hhit hd hd_dvd hcop
  refine ⟨?_, hsmall⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨hndvd, hnq⟩ := hnot
  have hcop_b : p.Coprime z.im.natAbs := hp.coprime_iff_not_dvd.mpr hndvd
  have hndvd_tot : ¬ p ∣ z.im.natAbs.totient := by
    intro hdiv
    rcases prime_dvd_totient_imp hp z.im.natAbs (by omega) hdiv with h1 | ⟨q, hq, hq1⟩
    · exact hndvd h1
    · exact hnq q hq hq1
  have hcop_tot : p.Coprime z.im.natAbs.totient := hp.coprime_iff_not_dvd.mpr hndvd_tot
  have hcop_sq : p.Coprime (z.im.natAbs ^ 2).totient := by
    rw [totient_sq]
    exact hcop_b.mul_right hcop_tot
  have hle := hsmall z.im.natAbs (by omega) dvd_rfl hcop_sq
  nlinarith

end OMA.Proof_LebesgueNagell_R2_H2_R1_H1

theorem OMA.solution : OMA.R_LebesgueNagell_lebesgue_nagell_R2_H2_R1.H1 :=
  OMA.Proof_LebesgueNagell_R2_H2_R1_H1.proof_H1
