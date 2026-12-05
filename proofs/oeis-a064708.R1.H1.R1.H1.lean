import OMAReductions.R_oeis_a064708_R1_H1_R1
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-! The number of distinct prime divisors of `z^q-1` strictly increases along each
odd prime exponentiation. In the common-base case, the first base can have just one
prime divisor in its difference from one only when it is six. -/

namespace OMA.A064708ExponentClassification

open Finset

private theorem factors_le {a b : ℕ} (h : a ∣ b) (hb : b ≠ 0) :
    a.primeFactors.card ≤ b.primeFactors.card :=
  card_le_card (Nat.primeFactors_mono h hb)

/-- Raising a base to an odd prime exponent adds a prime divisor to its difference from one. -/
private theorem factors_lt_of_prime_power {z q : ℕ} (hz : 1 < z)
    (hq : q.Prime) (hqodd : Odd q) :
    (z - 1).primeFactors.card < (z ^ q - 1).primeFactors.card := by
  let S := ∑ i ∈ range q, z ^ i
  have hfac : S * (z - 1) = z ^ q - 1 := geom_sum_mul_of_one_le hz.le q
  have hS : q < S := by
    calc
      q = ∑ _ ∈ range q, (1 : ℕ) := by simp
      _ < S := sum_lt_sum (fun i _ => Nat.pow_pos (by omega))
        ⟨1, mem_range.mpr hq.one_lt, by simpa using hz⟩
  have hS0 : S ≠ 0 := by omega
  have hbase0 : z - 1 ≠ 0 := by omega
  have hout0 : z ^ q - 1 ≠ 0 := by
    rw [← hfac]
    exact mul_ne_zero hS0 hbase0
  have hnew : ∃ r : ℕ, r.Prime ∧ r ∣ S ∧ ¬ r ∣ z - 1 := by
    by_contra! h
    have only_q {r : ℕ} (hr : r.Prime) (hrS : r ∣ S) : r = q := by
      have hsub : (r : ℤ) ∣ (z : ℤ) - 1 := by
        simpa [Int.natCast_sub hz.le] using Int.natCast_dvd_natCast.mpr (h r hr hrS)
      have hsum : (r : ℤ) ∣ ∑ i ∈ range q, (z : ℤ) ^ i * 1 ^ (q - 1 - i) := by
        simpa [S, Nat.cast_sum] using Int.natCast_dvd_natCast.mpr hrS
      have hqcast : (r : ℤ) ∣ (q : ℤ) := by
        simpa using (dvd_geom_sum₂_iff_of_dvd_sub (n := q) hsub).mp hsum
      exact (Nat.prime_dvd_prime_iff_eq hr hq).mp (Int.natCast_dvd_natCast.mp hqcast)
    obtain ⟨r, hr, hrS⟩ := Nat.exists_prime_and_dvd (show S ≠ 1 by
      have := hq.one_lt
      omega)
    have hqz : q ∣ z - 1 := only_q hr hrS ▸ h r hr hrS
    have hqnz : ¬ q ∣ z := by
      intro hd
      have hone : q ∣ 1 := by
        simpa [show z - (z - 1) = 1 by omega] using Nat.dvd_sub hd hqz
      exact hq.not_dvd_one hone
    let _ : Fact q.Prime := ⟨hq⟩
    have hval := padicValNat.pow_sub_pow hqodd (y := 1) hz hqz hqnz hq.ne_zero
    rw [one_pow, padicValNat.self hq.one_lt, ← hfac, padicValNat.mul hS0 hbase0] at hval
    have hvalS : padicValNat q S = 1 := by omega
    have hpow := Nat.eq_prime_pow_of_unique_prime_dvd hS0 (p := q) only_q
    have hexp : 2 ≤ S.primeFactorsList.length := by
      by_contra! he
      have hle := Nat.pow_le_pow_right hq.pos (show S.primeFactorsList.length ≤ 1 by omega)
      rw [← hpow, pow_one] at hle
      omega
    have hdq2 : q ^ 2 ∣ S := hpow ▸ Nat.pow_dvd_pow q hexp
    have := (padicValNat_dvd_iff_le hS0).mp hdq2
    omega
  obtain ⟨r, hr, hrS, hrnew⟩ := hnew
  have hmem : r ∈ (z ^ q - 1).primeFactors := hr.mem_primeFactors
    (by rw [← hfac]; exact dvd_mul_of_dvd_left hrS _) hout0
  have hsub : (z - 1).primeFactors ⊆ (z ^ q - 1).primeFactors :=
    Nat.primeFactors_mono (by rw [← hfac]; exact Nat.dvd_mul_left _ _) hout0
  have hcard := card_le_card (insert_subset hmem hsub)
  rw [card_insert_of_notMem (fun h => hrnew (Nat.dvd_of_mem_primeFactors h))] at hcard
  omega

private theorem five_divides_base_sub_one {u v : ℕ} (huv : u % 4 = v % 4)
    (hz : 1 ≤ 2 ^ u * 3 ^ v) : 5 ∣ 2 ^ u * 3 ^ v - 1 := by
  have mod_pow (x : ZMod 5) (hx : x ^ 4 = 1) (j : ℕ) : x ^ j = x ^ (j % 4) := by
    conv_lhs => rw [show j = j % 4 + 4 * (j / 4) by omega]
    rw [pow_add, pow_mul, hx, one_pow, mul_one]
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast [Nat.cast_sub hz]
  have htwo : (2 : ZMod 5) ^ 4 = 1 := by decide
  have hthree : (3 : ZMod 5) ^ 4 = 1 := by decide
  have hsix : (2 : ZMod 5) * 3 = 1 := by decide
  rw [mod_pow _ htwo, mod_pow _ hthree, huv, ← mul_pow, hsix, one_pow, sub_self]

private theorem five_power_base_eq_six {u v s : ℕ} (hu : 0 < u) (hv : 0 < v)
    (h : 5 ^ s + 1 = 2 ^ u * 3 ^ v) : 2 ^ u * 3 ^ v = 6 := by
  have h2mod : (5 ^ s + 1) % 4 = 2 := by
    rw [Nat.add_mod, Nat.pow_mod]
    norm_num
  have hu1 : u = 1 := by
    by_contra hne
    have hfour : 4 ∣ 2 ^ u * 3 ^ v :=
      dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (show 2 ≤ u by omega)) _
    rw [← h, Nat.dvd_iff_mod_eq_zero, h2mod] at hfour
    omega
  have h3 : 3 ∣ 5 ^ s + 1 := by
    rw [h]
    exact dvd_mul_of_dvd_right (by simpa using Nat.pow_dvd_pow 3 (show 1 ≤ v by omega)) _
  have hs : Odd s := by
    by_contra hnot
    obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp hnot
    have hz : ((5 ^ (k + k) + 1 : ℕ) : ZMod 3) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr h3
    push_cast at hz
    have hfive : (5 : ZMod 3) ^ 2 = 1 := by decide
    rw [← two_mul, pow_mul, hfive, one_pow] at hz
    exact (by decide : (1 : ZMod 3) + 1 ≠ 0) hz
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hlift := padicValNat.pow_add_pow (p := 3) (x := 5) (y := 1)
    (by decide) (by decide) (by decide) hs
  have hval2 : padicValNat 3 2 = 0 :=
    padicValNat.eq_zero_of_not_dvd (by decide)
  have hval6 : padicValNat 3 6 = 1 := by
    change padicValNat 3 (3 * 2) = 1
    rw [padicValNat.mul (by decide) (by decide), padicValNat.self (by decide), hval2, add_zero]
  have hvalu : padicValNat 3 (2 ^ u) = 0 := by
    rw [padicValNat.pow, hval2, mul_zero]
  rw [one_pow, h, padicValNat.mul
    (Nat.pow_pos (by decide : 0 < 2)).ne' (Nat.pow_pos (by decide : 0 < 3)).ne', hvalu,
    padicValNat.pow, padicValNat.self (by decide : 1 < 3), Nat.mul_one, zero_add] at hlift
  change v = padicValNat 3 6 + padicValNat 3 s at hlift
  rw [hval6] at hlift
  have hbound : 5 ^ s + 1 ≤ 6 * s := by
    have hpowle := Nat.le_of_dvd hs.pos (pow_padicValNat_dvd (p := 3) (n := s))
    rw [h, hu1, pow_one, hlift, pow_add, pow_one]
    omega
  have hgrowth (j : ℕ) : 6 * (j + 2) < 5 ^ (j + 2) + 1 := by
    induction j with
    | zero => decide
    | succ j ih =>
      change 6 * (j + 2 + 1) < 5 ^ (j + 2 + 1) + 1
      rw [pow_succ]
      omega
  have hs1 : s = 1 := by
    by_contra hne
    obtain ⟨j, rfl⟩ : ∃ j, s = j + 2 := ⟨s - 2, by have := hs.pos; omega⟩
    exact (not_lt_of_ge hbound) (hgrowth j)
  simpa [hs1] using h.symm

private theorem two_factors_of_base_ne_six {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (huv : u % 4 = v % 4) (hne : 2 ^ u * 3 ^ v ≠ 6) :
    2 ≤ (2 ^ u * 3 ^ v - 1).primeFactors.card := by
  let z := 2 ^ u * 3 ^ v
  have hz : 1 < z := by
    have h2 : 2 ≤ 2 ^ u := by simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ u by omega))
    have h3 := Nat.pow_pos (a := 3) (n := v) (by decide : 0 < 3)
    exact lt_of_lt_of_le (by decide : 1 < 2)
      (calc 2 ≤ 2 ^ u := h2
            _ ≤ z := Nat.le_mul_of_pos_right _ h3)
  have hfive : 5 ∈ (z - 1).primeFactors := (by decide : Nat.Prime 5).mem_primeFactors
    (five_divides_base_sub_one huv hz.le) (by omega)
  by_contra! hsmall
  change (z - 1).primeFactors.card < 2 at hsmall
  have honly {p : ℕ} (hp : p.Prime) (hpd : p ∣ z - 1) : p = 5 :=
    card_le_one.mp (show (z - 1).primeFactors.card ≤ 1 by omega)
      _ (hp.mem_primeFactors hpd (by omega)) _ hfive
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd (show z - 1 ≠ 0 by omega) honly
  have heq : 5 ^ (z - 1).primeFactorsList.length + 1 = z := by omega
  exact hne (five_power_base_eq_six hu hv heq)

private theorem mod_four_quotients {d u v : ℕ} (hd : Odd d)
    (ha : (d * u) % 12 = 1) (hb : (d * v) % 12 = 1) : u % 4 = v % 4 := by
  have ha4 : (d * u) % 4 = 1 := by omega
  have hb4 : (d * v) % 4 = 1 := by omega
  have hd4 : d % 4 = 1 ∨ d % 4 = 3 := by
    have := Nat.odd_iff.mp hd
    omega
  rw [Nat.mul_mod] at ha4 hb4
  rcases hd4 with hd4 | hd4 <;> rw [hd4] at ha4 hb4 <;> omega

private theorem base_six_exponents {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (h : 2 ^ u * 3 ^ v = 6) : u = 1 ∧ v = 1 := by
  have h2 : 2 ≤ 2 ^ u := by simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ u by omega))
  have h3 : 3 ≤ 3 ^ v := by simpa using (Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ v by omega))
  constructor
  · by_contra hne
    have h4 : 4 ≤ 2 ^ u := by simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ u by omega))
    have hbig := Nat.mul_le_mul h4 h3
    omega
  · by_contra hne
    have h9 : 9 ≤ 3 ^ v := by simpa using (Nat.pow_le_pow_right (by decide : 0 < 3) (show 2 ≤ v by omega))
    have hbig := Nat.mul_le_mul h2 h9
    omega

theorem classify : ∀ a b : ℕ, 13 ≤ a → 13 ≤ b → a % 12 = 1 → b % 12 = 1 →
    (∀ i < 9, (2 ^ a * 3 ^ b - 5 + i).primeFactors.card = 2) →
    Nat.gcd a b = 1 ∨ (a = b ∧ a.Prime) := by
  intro a b ha hb ha12 hb12 hall
  let d := Nat.gcd a b
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  right
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  have hda : d ∣ a := Nat.gcd_dvd_left _ _
  have hdb : d ∣ b := Nat.gcd_dvd_right _ _
  have hao : Odd a := Nat.odd_iff.mpr (by omega)
  have ho_of_dvd {t : ℕ} (ht : t ∣ a) : Odd t := by
    by_contra hnot
    have he := Nat.not_odd_iff_even.mp hnot
    have hdiv : 2 ∣ a := (even_iff_two_dvd.mp he).trans ht
    have hmod := Nat.dvd_iff_mod_eq_zero.mp hdiv
    omega
  have hdo : Odd d := ho_of_dvd hda
  obtain ⟨u, hu⟩ := Nat.gcd_dvd_left a b
  change a = d * u at hu
  obtain ⟨v, hv⟩ := hdb
  have hu0 : 0 < u := by
    by_contra! h
    have he : u = 0 := by omega
    simp [he] at hu
    omega
  have hv0 : 0 < v := by
    by_contra! h
    have he : v = 0 := by omega
    simp [he] at hv
    omega
  have huv := mod_four_quotients hdo (hu ▸ ha12) (hv ▸ hb12)
  let z := 2 ^ u * 3 ^ v
  have hz6 : 6 ≤ z := by
    have h2 : 2 ≤ 2 ^ u := by simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ u by omega))
    have h3 : 3 ≤ 3 ^ v := by simpa using (Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ v by omega))
    exact Nat.mul_le_mul h2 h3
  have hz : 1 < z := by omega
  have hrepr : 2 ^ a * 3 ^ b = z ^ d := by
    rw [hu, hv, Nat.mul_comm d u, Nat.mul_comm d v, pow_mul, pow_mul, ← mul_pow]
  have hzd : z ≤ z ^ d := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < z) (show 1 ≤ d by omega)
  have hout0 : z ^ d - 1 ≠ 0 := by omega
  have htop : (z ^ d - 1).primeFactors.card = 2 := by
    have h := hall 4 (by decide)
    rw [hrepr, show z ^ d - 5 + 4 = z ^ d - 1 by omega] at h
    exact h
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hd1
  have hqo := ho_of_dvd (hqd.trans hda)
  have hlt := factors_lt_of_prime_power hz hq hqo
  have hstep := factors_le (Nat.pow_sub_one_dvd_pow_sub_one z hqd) hout0
  have heq6 : z = 6 := by
    by_contra hne
    have htwo := two_factors_of_base_ne_six hu0 hv0 huv hne
    change 2 ≤ (z - 1).primeFactors.card at htwo
    omega
  have hbase : 1 ≤ (z - 1).primeFactors.card := by
    have h5 : 5 ∈ (z - 1).primeFactors := by
      rw [heq6]
      exact (by decide : Nat.Prime 5).mem_primeFactors (by decide) (by decide)
    exact card_pos.mpr ⟨5, h5⟩
  have hdprime : d.Prime := by
    obtain ⟨e, he⟩ := hqd
    have he1 : e = 1 := by
      by_contra hne
      obtain ⟨r, hr, hre⟩ := Nat.exists_prime_and_dvd hne
      have hqrd : q * r ∣ d := by
        rw [he]
        exact Nat.mul_dvd_mul_left q hre
      have hro := ho_of_dvd ((Nat.dvd_mul_left r q).trans (hqrd.trans hda))
      have hqz : 1 < z ^ q := lt_of_lt_of_le hz (by
        simpa using Nat.pow_le_pow_right (by omega : 0 < z) hq.one_lt.le)
      have hnext := factors_lt_of_prime_power hqz hr hro
      have hnextle := factors_le (Nat.pow_sub_one_dvd_pow_sub_one z hqrd) hout0
      rw [pow_mul] at hnextle
      omega
    simpa [he, he1] using hq
  obtain ⟨hu1, hv1⟩ := base_six_exponents hu0 hv0 heq6
  have haeq : a = d := by simpa [hu1] using hu
  have hbeq : b = d := by simpa [hv1] using hv
  exact ⟨haeq.trans hbeq.symm, haeq.symm ▸ hdprime⟩

end OMA.A064708ExponentClassification

theorem OMA.solution : OMA.R_oeis_a064708_R1_H1_R1.H1 :=
  OMA.A064708ExponentClassification.classify
