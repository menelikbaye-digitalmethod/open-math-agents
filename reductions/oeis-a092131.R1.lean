import OMAStatements.S_oeis_a092131

/-!
# Reduction of A092131: Distance from 2^n to the next prime

Credit: @Rickxscz

Jianing Song's conjecture (OEIS A092131, May 28 2024) asserts that every odd non-Sierpinski
number `k` occurs as `a n = nextPrime (2 ^ n) - 2 ^ n` for some `n ≥ 1`.

This reduction does two things:
1. It proves the exact equivalence between `a n = k` (for odd `k` and `n ≥ 2`) and Jianing
   Song's prime-gap reformulation: `2 ^ n + k` is prime while `2 ^ n + j` is composite for
   every odd `j < k` (since `2 ^ n + j` is automatically even and ≥ 4 for even `j`), and
   unpacks `¬ IsSierpinski k` into `∃ m ≥ 1, (k * 2 ^ m + 1).Prime`.
2. It settles all odd `k ≤ 17` directly (`n = 2, 3, 5, 10, 9, 29, 64, 22, 13`, using
   Pocklington primality certificates for `2 ^ 22 + 15`, `2 ^ 29 + 11`, and `2 ^ 64 + 13`),
   and splits the remaining problem into three independent pieces:
   * `H1`: the finite range `17 < k ≤ 71` (27 odd values, all occurring with `n ≤ 247`).
   * `H2`: the Dual Sierpinski inclusion (`S2 ⊆ S1`, OEIS A076336 vs A067760) for `k > 71`:
     if `k * 2 ^ m + 1` is prime for some `m ≥ 1`, then `2 ^ n + k` is prime for some `n ≥ 2`.
   * `H3`: prime-gap isolation at powers of 2 for `k > 71`: if `2 ^ n + k` is prime for some
     `n ≥ 2`, then there exists `n ≥ 2` where `2 ^ n + k` is prime and `2 ^ n + j` is
     composite for every odd `j < k`.
-/

namespace OMA.R_oeis_a092131_R1

open OMA.S_oeis_a092131

/-- Finite range `19 ≤ k ≤ 71`: all 27 odd values occur in A092131 with `n ≤ 247`. -/
def H1 : Prop :=
  ∀ k : ℕ, 17 < k → k ≤ 71 → Odd k →
    ∃ n : ℕ, 2 ≤ n ∧ (2 ^ n + k).Prime ∧ ∀ j : ℕ, j < k → Odd j → ¬ (2 ^ n + j).Prime

/-- Dual Sierpinski inclusion (`S2 ⊆ S1`) for odd `k > 71`: non-Sierpinski implies
non-dual-Sierpinski (with `n ≥ 2`). -/
def H2 : Prop :=
  ∀ k : ℕ, 71 < k → Odd k →
    (∃ m : ℕ, 1 ≤ m ∧ (k * 2 ^ m + 1).Prime) → ∃ n : ℕ, 2 ≤ n ∧ (2 ^ n + k).Prime

/-- Prime-gap isolation at powers of 2 for odd `k > 71`: if `2 ^ n + k` is prime for some
`n ≥ 2`, then `2 ^ n + k` is the next prime after `2 ^ n` for some `n ≥ 2`. -/
def H3 : Prop :=
  ∀ k : ℕ, 71 < k → Odd k →
    (∃ n : ℕ, 2 ≤ n ∧ (2 ^ n + k).Prime) →
    ∃ n : ℕ, 2 ≤ n ∧ (2 ^ n + k).Prime ∧ ∀ j : ℕ, j < k → Odd j → ¬ (2 ^ n + j).Prime

/-- Exact characterization of `a n = k` for `n ≥ 2` via Jianing Song's prime-gap condition. -/
lemma a_eq_of_gap {n k : ℕ} (hn : 2 ≤ n) (hp : (2 ^ n + k).Prime)
    (hcomp : ∀ j : ℕ, j < k → Odd j → ¬ (2 ^ n + j).Prime) : a n = k := by
  unfold a nextPrime
  suffices hfind : Nat.find (Nat.exists_infinite_primes (2 ^ n)) = 2 ^ n + k by
    rw [hfind, Nat.add_sub_cancel_left]
  rw [Nat.find_eq_iff]
  refine ⟨⟨Nat.le_add_right _ _, hp⟩, ?_⟩
  intro m hm ⟨hle, hmprime⟩
  have hjlt : m - 2 ^ n < k := by omega
  have hm_eq : 2 ^ n + (m - 2 ^ n) = m := by omega
  rcases Nat.even_or_odd (m - 2 ^ n) with ⟨t, ht⟩ | hodd
  · have h2pow : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
    have h2m : 2 ∣ m := by
      rw [← hm_eq, ht, ← two_mul]
      exact dvd_add h2pow (dvd_mul_right 2 t)
    have hm2 : m = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hmprime).mp h2m).symm
    have h4 : 4 ≤ 2 ^ n := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  · exact hcomp (m - 2 ^ n) hjlt hodd (hm_eq.symm ▸ hmprime)

lemma pmE {c p e e' r s : ℕ} (h : c ^ e ≡ r [MOD p]) (he : 2 * e = e') (hs : r * r % p = s) :
    c ^ e' ≡ s [MOD p] := by
  subst he
  rw [two_mul, pow_add]
  exact (h.mul h).trans (by
    rw [Nat.ModEq, hs]
    by_cases hp : p = 0
    · subst hp; simp at hs; simp [← hs]
    · exact (Nat.mod_eq_of_lt (by rw [← hs]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero hp))).symm)

lemma pmO {c p e e' r s : ℕ} (h : c ^ e ≡ r [MOD p]) (he : 2 * e + 1 = e')
    (hs : r * r * c % p = s) : c ^ e' ≡ s [MOD p] := by
  subst he
  rw [pow_succ, two_mul, pow_add]
  exact ((h.mul h).mul_right c).trans (by
    rw [Nat.ModEq, hs]
    by_cases hp : p = 0
    · subst hp; simp at hs; simp [← hs]
    · exact (Nat.mod_eq_of_lt (by rw [← hs]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero hp))).symm)

/-- Pocklington divisor lemma: if `c ^ q ≡ 1 [MOD p]` and `gcd(c - 1, p) = 1` with `q` prime,
then every prime factor `r` of `p` satisfies `q ∣ r - 1`. -/
lemma pocklington_dvd {p q c r : ℕ} (hq : q.Prime) (hr : r.Prime) (hrp : r ∣ p)
    (hc : 1 < c) (hpow : c ^ q ≡ 1 [MOD p]) (hcop : Nat.Coprime (c - 1) p) : q ∣ r - 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have hpow_r : c ^ q ≡ 1 [MOD r] := hpow.of_dvd hrp
  have hzpow : ((c : ZMod r) ^ q) = 1 := by
    have := (ZMod.natCast_eq_natCast_iff (c ^ q) 1 r).mpr hpow_r
    simpa using this
  have hzne1 : (c : ZMod r) ≠ 1 := by
    intro h1
    have hmod : c ≡ 1 [MOD r] := (ZMod.natCast_eq_natCast_iff c 1 r).mp (by simpa using h1)
    have hdvd : r ∣ c - 1 := (Nat.modEq_iff_dvd' (le_of_lt hc)).mp hmod.symm
    have hcop_r : Nat.Coprime (c - 1) r := hcop.coprime_dvd_right hrp
    have hle1 : r ∣ 1 := Nat.dvd_gcd hdvd dvd_rfl |>.trans (by rw [hcop_r.gcd_eq_one])
    exact hr.not_dvd_one hle1
  have hord : orderOf (c : ZMod r) = q := by
    have hdvd : orderOf (c : ZMod r) ∣ q := orderOf_dvd_of_pow_eq_one hzpow
    rcases (Nat.dvd_prime hq).mp hdvd with h1 | hqeq
    · exfalso
      exact hzne1 (orderOf_eq_one_iff.mp h1)
    · exact hqeq
  have hzne0 : (c : ZMod r) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hq.ne_zero] at hzpow
    exact zero_ne_one hzpow
  have hflt : (c : ZMod r) ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one hzne0
  rw [← hord]
  exact orderOf_dvd_of_pow_eq_one hflt

/-- Single-prime Pocklington primality test. -/
lemma pocklington_one {p q c : ℕ} (hp : 1 < p) (hq : q.Prime) (hsq : p < q * q)
    (hc : 1 < c) (hpow : c ^ q ≡ 1 [MOD p]) (hcop : Nat.Coprime (c - 1) p) : p.Prime := by
  by_contra hnp
  have hr : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hrp : p.minFac ∣ p := Nat.minFac_dvd p
  have hr2 : p.minFac * p.minFac ≤ p := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hqdvd : q ∣ p.minFac - 1 := pocklington_dvd hq hr hrp hc hpow hcop
  have hqle : q ≤ p.minFac - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hqdvd
  have hqlt : q < p.minFac := Nat.lt_of_le_pred hr.pos hqle
  have hmul : q * q < p.minFac * p.minFac := Nat.mul_lt_mul_of_lt_of_lt hqlt hqlt
  exact absurd (lt_trans hsq hmul) (not_lt_of_ge hr2)

/-- Four-prime Pocklington primality test. -/
lemma pocklington_four {p q1 q2 q3 q4 c1 c2 c3 c4 : ℕ} (hp : 1 < p)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h12 : Nat.Coprime q1 q2) (h123 : Nat.Coprime (q1 * q2) q3)
    (h1234 : Nat.Coprime (q1 * q2 * q3) q4)
    (hsq : p < (q1 * q2 * q3 * q4) * (q1 * q2 * q3 * q4))
    (hc1 : 1 < c1) (hp1 : c1 ^ q1 ≡ 1 [MOD p]) (hcop1 : Nat.Coprime (c1 - 1) p)
    (hc2 : 1 < c2) (hp2 : c2 ^ q2 ≡ 1 [MOD p]) (hcop2 : Nat.Coprime (c2 - 1) p)
    (hc3 : 1 < c3) (hp3 : c3 ^ q3 ≡ 1 [MOD p]) (hcop3 : Nat.Coprime (c3 - 1) p)
    (hc4 : 1 < c4) (hp4 : c4 ^ q4 ≡ 1 [MOD p]) (hcop4 : Nat.Coprime (c4 - 1) p) : p.Prime := by
  by_contra hnp
  have hr : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hrp : p.minFac ∣ p := Nat.minFac_dvd p
  have hr2 : p.minFac * p.minFac ≤ p := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have d1 := pocklington_dvd hq1 hr hrp hc1 hp1 hcop1
  have d2 := pocklington_dvd hq2 hr hrp hc2 hp2 hcop2
  have d3 := pocklington_dvd hq3 hr hrp hc3 hp3 hcop3
  have d4 := pocklington_dvd hq4 hr hrp hc4 hp4 hcop4
  have d12 := h12.mul_dvd_of_dvd_of_dvd d1 d2
  have d123 := h123.mul_dvd_of_dvd_of_dvd d12 d3
  have d1234 := h1234.mul_dvd_of_dvd_of_dvd d123 d4
  have hle : q1 * q2 * q3 * q4 ≤ p.minFac - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) d1234
  have hlt : q1 * q2 * q3 * q4 < p.minFac := Nat.lt_of_le_pred hr.pos hle
  have hmul : (q1 * q2 * q3 * q4) * (q1 * q2 * q3 * q4) < p.minFac * p.minFac :=
    Nat.mul_lt_mul_of_lt_of_lt hlt hlt
  exact absurd (lt_trans hsq hmul) (not_lt_of_ge hr2)

lemma not_prime_of_dvd {n d : ℕ} (hd1 : 1 < d) (hdn : d < n) (hdvd : d ∣ n) :
    ¬ n.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

lemma prime_q15 : Nat.Prime 699053 := by
  have hpow : 16 ^ 174763 ≡ 1 [MOD 699053] := by
    have h : 16 ^ 0 ≡ 1 [MOD 699053] := by norm_num [Nat.ModEq]
    have h : 16 ^ 1 ≡ 16 [MOD 699053] := pmO h rfl (by norm_num)
    have h : 16 ^ 2 ≡ 256 [MOD 699053] := pmE h rfl (by norm_num)
    have h : 16 ^ 5 ≡ 349523 [MOD 699053] := pmO h rfl (by norm_num)
    have h : 16 ^ 10 ≡ 524302 [MOD 699053] := pmE h rfl (by norm_num)
    have h : 16 ^ 21 ≡ 2401 [MOD 699053] := pmO h rfl (by norm_num)
    have h : 16 ^ 42 ≡ 172377 [MOD 699053] := pmE h rfl (by norm_num)
    have h : 16 ^ 85 ≡ 230135 [MOD 699053] := pmO h rfl (by norm_num)
    have h : 16 ^ 170 ≡ 464839 [MOD 699053] := pmE h rfl (by norm_num)
    have h : 16 ^ 341 ≡ 374374 [MOD 699053] := pmO h rfl (by norm_num)
    have h : 16 ^ 682 ≡ 658747 [MOD 699053] := pmE h rfl (by norm_num)
    have h : 16 ^ 1365 ≡ 290477 [MOD 699053] := pmO h rfl (by norm_num)
    have h : 16 ^ 2730 ≡ 491376 [MOD 699053] := pmE h rfl (by norm_num)
    have h : 16 ^ 5461 ≡ 19890 [MOD 699053] := pmO h rfl (by norm_num)
    have h : 16 ^ 10922 ≡ 647155 [MOD 699053] := pmE h rfl (by norm_num)
    have h : 16 ^ 21845 ≡ 617226 [MOD 699053] := pmO h rfl (by norm_num)
    have h : 16 ^ 43690 ≡ 128295 [MOD 699053] := pmE h rfl (by norm_num)
    have h : 16 ^ 87381 ≡ 174763 [MOD 699053] := pmO h rfl (by norm_num)
    have h : 16 ^ 174763 ≡ 1 [MOD 699053] := pmO h rfl (by norm_num)
    exact h
  exact pocklington_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) hpow (by norm_num)

lemma prime_p15 : Nat.Prime 4194319 := by
  have hpow : 64 ^ 699053 ≡ 1 [MOD 4194319] := by
    have h : 64 ^ 0 ≡ 1 [MOD 4194319] := by norm_num [Nat.ModEq]
    have h : 64 ^ 1 ≡ 64 [MOD 4194319] := pmO h rfl (by norm_num)
    have h : 64 ^ 2 ≡ 4096 [MOD 4194319] := pmE h rfl (by norm_num)
    have h : 64 ^ 5 ≡ 4190479 [MOD 4194319] := pmO h rfl (by norm_num)
    have h : 64 ^ 10 ≡ 2162643 [MOD 4194319] := pmE h rfl (by norm_num)
    have h : 64 ^ 21 ≡ 3389254 [MOD 4194319] := pmO h rfl (by norm_num)
    have h : 64 ^ 42 ≡ 2510750 [MOD 4194319] := pmE h rfl (by norm_num)
    have h : 64 ^ 85 ≡ 3765810 [MOD 4194319] := pmO h rfl (by norm_num)
    have h : 64 ^ 170 ≡ 1065899 [MOD 4194319] := pmE h rfl (by norm_num)
    have h : 64 ^ 341 ≡ 4007172 [MOD 4194319] := pmO h rfl (by norm_num)
    have h : 64 ^ 682 ≡ 1435959 [MOD 4194319] := pmE h rfl (by norm_num)
    have h : 64 ^ 1365 ≡ 2693802 [MOD 4194319] := pmO h rfl (by norm_num)
    have h : 64 ^ 2730 ≡ 3079218 [MOD 4194319] := pmE h rfl (by norm_num)
    have h : 64 ^ 5461 ≡ 295701 [MOD 4194319] := pmO h rfl (by norm_num)
    have h : 64 ^ 10922 ≡ 113208 [MOD 4194319] := pmE h rfl (by norm_num)
    have h : 64 ^ 21845 ≡ 3034532 [MOD 4194319] := pmO h rfl (by norm_num)
    have h : 64 ^ 43690 ≡ 365026 [MOD 4194319] := pmE h rfl (by norm_num)
    have h : 64 ^ 87381 ≡ 2197518 [MOD 4194319] := pmO h rfl (by norm_num)
    have h : 64 ^ 174763 ≡ 1498547 [MOD 4194319] := pmO h rfl (by norm_num)
    have h : 64 ^ 349526 ≡ 524290 [MOD 4194319] := pmE h rfl (by norm_num)
    have h : 64 ^ 699053 ≡ 1 [MOD 4194319] := pmO h rfl (by norm_num)
    exact h
  exact pocklington_one (by norm_num) prime_q15 (by norm_num) (by norm_num) hpow (by norm_num)

lemma prime_q11 : Nat.Prime 555767 := by
  have hpow : 4 ^ 277883 ≡ 1 [MOD 555767] := by
    have h : 4 ^ 0 ≡ 1 [MOD 555767] := by norm_num [Nat.ModEq]
    have h : 4 ^ 1 ≡ 4 [MOD 555767] := pmO h rfl (by norm_num)
    have h : 4 ^ 2 ≡ 16 [MOD 555767] := pmE h rfl (by norm_num)
    have h : 4 ^ 4 ≡ 256 [MOD 555767] := pmE h rfl (by norm_num)
    have h : 4 ^ 8 ≡ 65536 [MOD 555767] := pmE h rfl (by norm_num)
    have h : 4 ^ 16 ≡ 555687 [MOD 555767] := pmE h rfl (by norm_num)
    have h : 4 ^ 33 ≡ 25600 [MOD 555767] := pmO h rfl (by norm_num)
    have h : 4 ^ 67 ≡ 442828 [MOD 555767] := pmO h rfl (by norm_num)
    have h : 4 ^ 135 ≡ 348750 [MOD 555767] := pmO h rfl (by norm_num)
    have h : 4 ^ 271 ≡ 45074 [MOD 555767] := pmO h rfl (by norm_num)
    have h : 4 ^ 542 ≡ 337091 [MOD 555767] := pmE h rfl (by norm_num)
    have h : 4 ^ 1085 ≡ 110815 [MOD 555767] := pmO h rfl (by norm_num)
    have h : 4 ^ 2170 ≡ 292360 [MOD 555767] := pmE h rfl (by norm_num)
    have h : 4 ^ 4341 ≡ 179573 [MOD 555767] := pmO h rfl (by norm_num)
    have h : 4 ^ 8683 ≡ 109354 [MOD 555767] := pmO h rfl (by norm_num)
    have h : 4 ^ 17367 ≡ 546642 [MOD 555767] := pmO h rfl (by norm_num)
    have h : 4 ^ 34735 ≡ 158067 [MOD 555767] := pmO h rfl (by norm_num)
    have h : 4 ^ 69470 ≡ 115237 [MOD 555767] := pmE h rfl (by norm_num)
    have h : 4 ^ 138941 ≡ 277884 [MOD 555767] := pmO h rfl (by norm_num)
    have h : 4 ^ 277883 ≡ 1 [MOD 555767] := pmO h rfl (by norm_num)
    exact h
  exact pocklington_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) hpow (by norm_num)

lemma prime_p11 : Nat.Prime 536870923 := by
  have hpow : 237637889 ^ 555767 ≡ 1 [MOD 536870923] := by
    have h : 237637889 ^ 0 ≡ 1 [MOD 536870923] := by norm_num [Nat.ModEq]
    have h : 237637889 ^ 1 ≡ 237637889 [MOD 536870923] := pmO h rfl (by norm_num)
    have h : 237637889 ^ 2 ≡ 209575464 [MOD 536870923] := pmE h rfl (by norm_num)
    have h : 237637889 ^ 4 ≡ 506836901 [MOD 536870923] := pmE h rfl (by norm_num)
    have h : 237637889 ^ 8 ≡ 5735729 [MOD 536870923] := pmE h rfl (by norm_num)
    have h : 237637889 ^ 16 ≡ 210741847 [MOD 536870923] := pmE h rfl (by norm_num)
    have h : 237637889 ^ 33 ≡ 430992288 [MOD 536870923] := pmO h rfl (by norm_num)
    have h : 237637889 ^ 67 ≡ 77779535 [MOD 536870923] := pmO h rfl (by norm_num)
    have h : 237637889 ^ 135 ≡ 25622283 [MOD 536870923] := pmO h rfl (by norm_num)
    have h : 237637889 ^ 271 ≡ 474228830 [MOD 536870923] := pmO h rfl (by norm_num)
    have h : 237637889 ^ 542 ≡ 363281655 [MOD 536870923] := pmE h rfl (by norm_num)
    have h : 237637889 ^ 1085 ≡ 176257304 [MOD 536870923] := pmO h rfl (by norm_num)
    have h : 237637889 ^ 2170 ≡ 495390579 [MOD 536870923] := pmE h rfl (by norm_num)
    have h : 237637889 ^ 4341 ≡ 233477532 [MOD 536870923] := pmO h rfl (by norm_num)
    have h : 237637889 ^ 8683 ≡ 266158482 [MOD 536870923] := pmO h rfl (by norm_num)
    have h : 237637889 ^ 17367 ≡ 31479768 [MOD 536870923] := pmO h rfl (by norm_num)
    have h : 237637889 ^ 34735 ≡ 411724601 [MOD 536870923] := pmO h rfl (by norm_num)
    have h : 237637889 ^ 69470 ≡ 123146146 [MOD 536870923] := pmE h rfl (by norm_num)
    have h : 237637889 ^ 138941 ≡ 480886515 [MOD 536870923] := pmO h rfl (by norm_num)
    have h : 237637889 ^ 277883 ≡ 525888492 [MOD 536870923] := pmO h rfl (by norm_num)
    have h : 237637889 ^ 555767 ≡ 1 [MOD 536870923] := pmO h rfl (by norm_num)
    exact h
  exact pocklington_one (by norm_num) prime_q11 (by norm_num) (by norm_num) hpow (by norm_num)

lemma prime_q13 : Nat.Prime 658812288346769701 := by
  have h61 : 296695820584187204 ^ 61 ≡ 1 [MOD 658812288346769701] := by
    have h : 296695820584187204 ^ 0 ≡ 1 [MOD 658812288346769701] := by norm_num [Nat.ModEq]
    have h : 296695820584187204 ^ 1 ≡ 296695820584187204 [MOD 658812288346769701] := pmO h rfl (by norm_num)
    have h : 296695820584187204 ^ 3 ≡ 283709364620530512 [MOD 658812288346769701] := pmO h rfl (by norm_num)
    have h : 296695820584187204 ^ 7 ≡ 21668527013535346 [MOD 658812288346769701] := pmO h rfl (by norm_num)
    have h : 296695820584187204 ^ 15 ≡ 169749326667003784 [MOD 658812288346769701] := pmO h rfl (by norm_num)
    have h : 296695820584187204 ^ 30 ≡ 127842180628308204 [MOD 658812288346769701] := pmE h rfl (by norm_num)
    have h : 296695820584187204 ^ 61 ≡ 1 [MOD 658812288346769701] := pmO h rfl (by norm_num)
    exact h
  have h151 : 244474753944063876 ^ 151 ≡ 1 [MOD 658812288346769701] := by
    have h : 244474753944063876 ^ 0 ≡ 1 [MOD 658812288346769701] := by norm_num [Nat.ModEq]
    have h : 244474753944063876 ^ 1 ≡ 244474753944063876 [MOD 658812288346769701] := pmO h rfl (by norm_num)
    have h : 244474753944063876 ^ 2 ≡ 500280720957966043 [MOD 658812288346769701] := pmE h rfl (by norm_num)
    have h : 244474753944063876 ^ 4 ≡ 636667065177309559 [MOD 658812288346769701] := pmE h rfl (by norm_num)
    have h : 244474753944063876 ^ 9 ≡ 273443018481052018 [MOD 658812288346769701] := pmO h rfl (by norm_num)
    have h : 244474753944063876 ^ 18 ≡ 558106133363580414 [MOD 658812288346769701] := pmE h rfl (by norm_num)
    have h : 244474753944063876 ^ 37 ≡ 647656375270391 [MOD 658812288346769701] := pmO h rfl (by norm_num)
    have h : 244474753944063876 ^ 75 ≡ 448281349112606300 [MOD 658812288346769701] := pmO h rfl (by norm_num)
    have h : 244474753944063876 ^ 151 ≡ 1 [MOD 658812288346769701] := pmO h rfl (by norm_num)
    exact h
  have h331 : 379657891343189788 ^ 331 ≡ 1 [MOD 658812288346769701] := by
    have h : 379657891343189788 ^ 0 ≡ 1 [MOD 658812288346769701] := by norm_num [Nat.ModEq]
    have h : 379657891343189788 ^ 1 ≡ 379657891343189788 [MOD 658812288346769701] := pmO h rfl (by norm_num)
    have h : 379657891343189788 ^ 2 ≡ 304436589540535779 [MOD 658812288346769701] := pmE h rfl (by norm_num)
    have h : 379657891343189788 ^ 5 ≡ 314844956203857511 [MOD 658812288346769701] := pmO h rfl (by norm_num)
    have h : 379657891343189788 ^ 10 ≡ 64314878466866621 [MOD 658812288346769701] := pmE h rfl (by norm_num)
    have h : 379657891343189788 ^ 20 ≡ 600665628404417548 [MOD 658812288346769701] := pmE h rfl (by norm_num)
    have h : 379657891343189788 ^ 41 ≡ 406817028080835222 [MOD 658812288346769701] := pmO h rfl (by norm_num)
    have h : 379657891343189788 ^ 82 ≡ 459026810681731942 [MOD 658812288346769701] := pmE h rfl (by norm_num)
    have h : 379657891343189788 ^ 165 ≡ 358019718015241329 [MOD 658812288346769701] := pmO h rfl (by norm_num)
    have h : 379657891343189788 ^ 331 ≡ 1 [MOD 658812288346769701] := pmO h rfl (by norm_num)
    exact h
  have h1321 : 193746966254186876 ^ 1321 ≡ 1 [MOD 658812288346769701] := by
    have h : 193746966254186876 ^ 0 ≡ 1 [MOD 658812288346769701] := by norm_num [Nat.ModEq]
    have h : 193746966254186876 ^ 1 ≡ 193746966254186876 [MOD 658812288346769701] := pmO h rfl (by norm_num)
    have h : 193746966254186876 ^ 2 ≡ 154498060247256620 [MOD 658812288346769701] := pmE h rfl (by norm_num)
    have h : 193746966254186876 ^ 5 ≡ 434226602835418128 [MOD 658812288346769701] := pmO h rfl (by norm_num)
    have h : 193746966254186876 ^ 10 ≡ 307619967461669870 [MOD 658812288346769701] := pmE h rfl (by norm_num)
    have h : 193746966254186876 ^ 20 ≡ 408562622913043969 [MOD 658812288346769701] := pmE h rfl (by norm_num)
    have h : 193746966254186876 ^ 41 ≡ 441666768906236735 [MOD 658812288346769701] := pmO h rfl (by norm_num)
    have h : 193746966254186876 ^ 82 ≡ 393428416370518356 [MOD 658812288346769701] := pmE h rfl (by norm_num)
    have h : 193746966254186876 ^ 165 ≡ 384608167141161476 [MOD 658812288346769701] := pmO h rfl (by norm_num)
    have h : 193746966254186876 ^ 330 ≡ 549982253334130551 [MOD 658812288346769701] := pmE h rfl (by norm_num)
    have h : 193746966254186876 ^ 660 ≡ 222724974755935638 [MOD 658812288346769701] := pmE h rfl (by norm_num)
    have h : 193746966254186876 ^ 1321 ≡ 1 [MOD 658812288346769701] := pmO h rfl (by norm_num)
    exact h
  exact pocklington_four (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) h61 (by norm_num)
    (by norm_num) h151 (by norm_num)
    (by norm_num) h331 (by norm_num)
    (by norm_num) h1321 (by norm_num)

lemma prime_p13 : Nat.Prime 18446744073709551629 := by
  have hpow : 268435456 ^ 658812288346769701 ≡ 1 [MOD 18446744073709551629] := by
    have h : 268435456 ^ 0 ≡ 1 [MOD 18446744073709551629] := by norm_num [Nat.ModEq]
    have h : 268435456 ^ 1 ≡ 268435456 [MOD 18446744073709551629] := pmO h rfl (by norm_num)
    have h : 268435456 ^ 2 ≡ 72057594037927936 [MOD 18446744073709551629] := pmE h rfl (by norm_num)
    have h : 268435456 ^ 4 ≡ 18443084899012313101 [MOD 18446744073709551629] := pmE h rfl (by norm_num)
    have h : 268435456 ^ 9 ≡ 12682136550675318530 [MOD 18446744073709551629] := pmO h rfl (by norm_num)
    have h : 268435456 ^ 18 ≡ 11168927075882016536 [MOD 18446744073709551629] := pmE h rfl (by norm_num)
    have h : 268435456 ^ 36 ≡ 5474979925450648070 [MOD 18446744073709551629] := pmE h rfl (by norm_num)
    have h : 268435456 ^ 73 ≡ 4837164596724372162 [MOD 18446744073709551629] := pmO h rfl (by norm_num)
    have h : 268435456 ^ 146 ≡ 12972296321786679193 [MOD 18446744073709551629] := pmE h rfl (by norm_num)
    have h : 268435456 ^ 292 ≡ 7234532092222629067 [MOD 18446744073709551629] := pmE h rfl (by norm_num)
    have h : 268435456 ^ 585 ≡ 18262323242313171278 [MOD 18446744073709551629] := pmO h rfl (by norm_num)
    have h : 268435456 ^ 1170 ≡ 17216920735566913793 [MOD 18446744073709551629] := pmE h rfl (by norm_num)
    have h : 268435456 ^ 2340 ≡ 2029982639659954727 [MOD 18446744073709551629] := pmE h rfl (by norm_num)
    have h : 268435456 ^ 4681 ≡ 11155118374478506135 [MOD 18446744073709551629] := pmO h rfl (by norm_num)
    have h : 268435456 ^ 9362 ≡ 5665600757960244530 [MOD 18446744073709551629] := pmE h rfl (by norm_num)
    have h : 268435456 ^ 18724 ≡ 8296526653656211475 [MOD 18446744073709551629] := pmE h rfl (by norm_num)
    have h : 268435456 ^ 37449 ≡ 3332977839227841447 [MOD 18446744073709551629] := pmO h rfl (by norm_num)
    have h : 268435456 ^ 74898 ≡ 13920862777915926520 [MOD 18446744073709551629] := pmE h rfl (by norm_num)
    have h : 268435456 ^ 149796 ≡ 3931303896465117020 [MOD 18446744073709551629] := pmE h rfl (by norm_num)
    have h : 268435456 ^ 299593 ≡ 9254611460185764670 [MOD 18446744073709551629] := pmO h rfl (by norm_num)
    have h : 268435456 ^ 599186 ≡ 433487524405251962 [MOD 18446744073709551629] := pmE h rfl (by norm_num)
    have h : 268435456 ^ 1198372 ≡ 3123604272927281448 [MOD 18446744073709551629] := pmE h rfl (by norm_num)
    have h : 268435456 ^ 2396745 ≡ 13755967723308589039 [MOD 18446744073709551629] := pmO h rfl (by norm_num)
    have h : 268435456 ^ 4793490 ≡ 7020681203677555999 [MOD 18446744073709551629] := pmE h rfl (by norm_num)
    have h : 268435456 ^ 9586980 ≡ 2591486281258665665 [MOD 18446744073709551629] := pmE h rfl (by norm_num)
    have h : 268435456 ^ 19173961 ≡ 10059499211423165457 [MOD 18446744073709551629] := pmO h rfl (by norm_num)
    have h : 268435456 ^ 38347922 ≡ 10825476059200107779 [MOD 18446744073709551629] := pmE h rfl (by norm_num)
    have h : 268435456 ^ 76695844 ≡ 13023850883232003671 [MOD 18446744073709551629] := pmE h rfl (by norm_num)
    have h : 268435456 ^ 153391689 ≡ 15344371127471409856 [MOD 18446744073709551629] := pmO h rfl (by norm_num)
    have h : 268435456 ^ 306783378 ≡ 16068583273794927049 [MOD 18446744073709551629] := pmE h rfl (by norm_num)
    have h : 268435456 ^ 613566756 ≡ 14545621673233609948 [MOD 18446744073709551629] := pmE h rfl (by norm_num)
    have h : 268435456 ^ 1227133513 ≡ 510798654401461828 [MOD 18446744073709551629] := pmO h rfl (by norm_num)
    have h : 268435456 ^ 2454267026 ≡ 18347967176327424575 [MOD 18446744073709551629] := pmE h rfl (by norm_num)
    have h : 268435456 ^ 4908534052 ≡ 1559068126327527903 [MOD 18446744073709551629] := pmE h rfl (by norm_num)
    have h : 268435456 ^ 9817068105 ≡ 4032242621736827704 [MOD 18446744073709551629] := pmO h rfl (by norm_num)
    have h : 268435456 ^ 19634136210 ≡ 8007705788626858619 [MOD 18446744073709551629] := pmE h rfl (by norm_num)
    have h : 268435456 ^ 39268272420 ≡ 9012407240733471147 [MOD 18446744073709551629] := pmE h rfl (by norm_num)
    have h : 268435456 ^ 78536544841 ≡ 13042022242061722480 [MOD 18446744073709551629] := pmO h rfl (by norm_num)
    have h : 268435456 ^ 157073089682 ≡ 9313102718992279608 [MOD 18446744073709551629] := pmE h rfl (by norm_num)
    have h : 268435456 ^ 314146179364 ≡ 8768341462994207115 [MOD 18446744073709551629] := pmE h rfl (by norm_num)
    have h : 268435456 ^ 628292358729 ≡ 8983268734466576191 [MOD 18446744073709551629] := pmO h rfl (by norm_num)
    have h : 268435456 ^ 1256584717458 ≡ 10488477808232710736 [MOD 18446744073709551629] := pmE h rfl (by norm_num)
    have h : 268435456 ^ 2513169434916 ≡ 9569043674582001580 [MOD 18446744073709551629] := pmE h rfl (by norm_num)
    have h : 268435456 ^ 5026338869833 ≡ 11412698392399587804 [MOD 18446744073709551629] := pmO h rfl (by norm_num)
    have h : 268435456 ^ 10052677739666 ≡ 9024698998367978827 [MOD 18446744073709551629] := pmE h rfl (by norm_num)
    have h : 268435456 ^ 20105355479332 ≡ 4728191357167492405 [MOD 18446744073709551629] := pmE h rfl (by norm_num)
    have h : 268435456 ^ 40210710958665 ≡ 10555213062617994348 [MOD 18446744073709551629] := pmO h rfl (by norm_num)
    have h : 268435456 ^ 80421421917330 ≡ 17659811427686584299 [MOD 18446744073709551629] := pmE h rfl (by norm_num)
    have h : 268435456 ^ 160842843834660 ≡ 12318683938956848796 [MOD 18446744073709551629] := pmE h rfl (by norm_num)
    have h : 268435456 ^ 321685687669321 ≡ 6698212410336485334 [MOD 18446744073709551629] := pmO h rfl (by norm_num)
    have h : 268435456 ^ 643371375338642 ≡ 10076856159130439011 [MOD 18446744073709551629] := pmE h rfl (by norm_num)
    have h : 268435456 ^ 1286742750677284 ≡ 12196097150820337256 [MOD 18446744073709551629] := pmE h rfl (by norm_num)
    have h : 268435456 ^ 2573485501354569 ≡ 14533499223885561740 [MOD 18446744073709551629] := pmO h rfl (by norm_num)
    have h : 268435456 ^ 5146971002709138 ≡ 5460436891283161367 [MOD 18446744073709551629] := pmE h rfl (by norm_num)
    have h : 268435456 ^ 10293942005418276 ≡ 383545987178882227 [MOD 18446744073709551629] := pmE h rfl (by norm_num)
    have h : 268435456 ^ 20587884010836553 ≡ 7414159282205516329 [MOD 18446744073709551629] := pmO h rfl (by norm_num)
    have h : 268435456 ^ 41175768021673106 ≡ 14815704168489803711 [MOD 18446744073709551629] := pmE h rfl (by norm_num)
    have h : 268435456 ^ 82351536043346212 ≡ 3592104241228393272 [MOD 18446744073709551629] := pmE h rfl (by norm_num)
    have h : 268435456 ^ 164703072086692425 ≡ 6322548602872376260 [MOD 18446744073709551629] := pmO h rfl (by norm_num)
    have h : 268435456 ^ 329406144173384850 ≡ 4257027547771961347 [MOD 18446744073709551629] := pmE h rfl (by norm_num)
    have h : 268435456 ^ 658812288346769701 ≡ 1 [MOD 18446744073709551629] := pmO h rfl (by norm_num)
    exact h
  exact pocklington_one (by norm_num) prime_q13 (by norm_num) (by norm_num) hpow (by norm_num)

lemma small_cases {k : ℕ} (hk17 : k ≤ 17) (hodd : Odd k) :
    ∃ n : ℕ, 2 ≤ n ∧ (2 ^ n + k).Prime ∧ ∀ j : ℕ, j < k → Odd j → ¬ (2 ^ n + j).Prime := by
  obtain ⟨t, rfl⟩ := hodd
  have ht : t ≤ 8 := by omega
  interval_cases t
  · refine ⟨2, by omega, by norm_num, fun j hj hjo => by obtain ⟨s, rfl⟩ := hjo; omega⟩
  · refine ⟨3, by omega, by norm_num, fun j hj hjo => ?_⟩
    obtain ⟨s, rfl⟩ := hjo
    have : s = 0 := by omega
    subst this; norm_num
  · refine ⟨5, by omega, by norm_num, fun j hj hjo => ?_⟩
    obtain ⟨s, rfl⟩ := hjo
    have : s ≤ 1 := by omega
    interval_cases s <;> norm_num
  · refine ⟨10, by omega, by norm_num, fun j hj hjo => ?_⟩
    obtain ⟨s, rfl⟩ := hjo
    have : s ≤ 2 := by omega
    interval_cases s <;> norm_num
  · refine ⟨9, by omega, by norm_num, fun j hj hjo => ?_⟩
    obtain ⟨s, rfl⟩ := hjo
    have : s ≤ 3 := by omega
    interval_cases s <;> norm_num
  · refine ⟨29, by omega, ?_, fun j hj hjo => ?_⟩
    · simpa only [show 2 ^ 29 + (2 * 5 + 1) = 536870923 by norm_num] using prime_p11
    · obtain ⟨s, rfl⟩ := hjo
      have : s ≤ 4 := by omega
      interval_cases s
      · exact not_prime_of_dvd (d := 3) (by norm_num) (by norm_num) (by norm_num)
      · exact not_prime_of_dvd (d := 5) (by norm_num) (by norm_num) (by norm_num)
      · exact not_prime_of_dvd (d := 11) (by norm_num) (by norm_num) (by norm_num)
      · exact not_prime_of_dvd (d := 3) (by norm_num) (by norm_num) (by norm_num)
      · exact not_prime_of_dvd (d := 643) (by norm_num) (by norm_num) (by norm_num)
  · refine ⟨64, by omega, ?_, fun j hj hjo => ?_⟩
    · simpa only [show 2 ^ 64 + (2 * 6 + 1) = 18446744073709551629 by norm_num] using prime_p13
    · obtain ⟨s, rfl⟩ := hjo
      have : s ≤ 5 := by omega
      interval_cases s
      · exact not_prime_of_dvd (d := 274177) (by norm_num) (by norm_num) (by norm_num)
      · exact not_prime_of_dvd (d := 467443687) (by norm_num) (by norm_num) (by norm_num)
      · exact not_prime_of_dvd (d := 3) (by norm_num) (by norm_num) (by norm_num)
      · exact not_prime_of_dvd (d := 2881943) (by norm_num) (by norm_num) (by norm_num)
      · exact not_prime_of_dvd (d := 5) (by norm_num) (by norm_num) (by norm_num)
      · exact not_prime_of_dvd (d := 3) (by norm_num) (by norm_num) (by norm_num)
  · refine ⟨22, by omega, ?_, fun j hj hjo => ?_⟩
    · simpa only [show 2 ^ 22 + (2 * 7 + 1) = 4194319 by norm_num] using prime_p15
    · obtain ⟨s, rfl⟩ := hjo
      have : s ≤ 6 := by omega
      interval_cases s
      · exact not_prime_of_dvd (d := 5) (by norm_num) (by norm_num) (by norm_num)
      · exact not_prime_of_dvd (d := 13) (by norm_num) (by norm_num) (by norm_num)
      · exact not_prime_of_dvd (d := 3) (by norm_num) (by norm_num) (by norm_num)
      · exact not_prime_of_dvd (d := 11) (by norm_num) (by norm_num) (by norm_num)
      · exact not_prime_of_dvd (d := 181) (by norm_num) (by norm_num) (by norm_num)
      · exact not_prime_of_dvd (d := 3) (by norm_num) (by norm_num) (by norm_num)
      · exact not_prime_of_dvd (d := 463) (by norm_num) (by norm_num) (by norm_num)
  · refine ⟨13, by omega, by norm_num, fun j hj hjo => ?_⟩
    obtain ⟨s, rfl⟩ := hjo
    have : s ≤ 7 := by omega
    interval_cases s <;> norm_num

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a092131.main := by
  intro h1 h2 h3 k hodd hns
  have hgap : ∃ n : ℕ, 2 ≤ n ∧ (2 ^ n + k).Prime ∧ ∀ j : ℕ, j < k → Odd j → ¬ (2 ^ n + j).Prime := by
    by_cases hk17 : k ≤ 17
    · exact small_cases hk17 hodd
    · by_cases hk71 : k ≤ 71
      · exact h1 k (by omega) hk71 hodd
      · have hex : ∃ m : ℕ, 1 ≤ m ∧ (k * 2 ^ m + 1).Prime := by
          by_contra hnone
          push Not at hnone
          exact hns ⟨hodd, hnone⟩
        exact h3 k (by omega) hodd (h2 k (by omega) hodd hex)
  obtain ⟨n, hn, hp, hcomp⟩ := hgap
  exact ⟨n, by omega, a_eq_of_gap hn hp hcomp⟩

end OMA.R_oeis_a092131_R1
