import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H4_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H2.R1.H4.R1.H4.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H2.R1.H4.R1.H4
-- Credit: @muhuuh

/-!
Here `a = v_2(n)` has `a % 256 = 128`, so `a / 128` is odd and the Fermat number
`F7 = 2 ^ 128 + 1` divides `2 * n` (`H1`, the unitary factor layer for the prime 2). The prime
`P = 59649589127497217` divides `F7` (primality by nested Lucas certificates below), hence divides
`n`. Write `e = n.factorization P`. If `e % (2 * d) = d`, then `P ^ d + 1` divides `2 * n` (`H1`
again), so its odd prime factors divide `n`. The only primes below 2100 dividing `n` are
2, 3, 5, 7, 19, 31, 223, 607, and the small factors 733, 17, 97, 113, 1409, 257 of `P ^ d + 1`
for d = 1, 2, 4, 8, 64, 128 exclude these classes. So `e % 16 = 0`, `e % 128 ≠ 64`,
`e % 256 ≠ 128` and `e ≥ 16`: `P` is a repeated prime of `n`, i.e. `P ∈ S`.
`H2` is the step with these extra facts.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1

/-- The unitary factor layer: if `e % (2 * d) = d` then `z ^ d + 1 ∣ 2 * n`. -/
def H1 : Prop :=
  ∀ n z d : ℕ, Erdos1052.IsUnitaryPerfect n → z.Prime → z ∣ n →
    n.factorization z % (2 * d) = d → z ^ d + 1 ∣ 2 * n

/-- The step with the forced repeated prime `59649589127497217` and its exponent classes. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    48 ≤ padicValNat 2 n → 128 ∣ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    3 ≤ S.card → S.card ≤ 44 →
    ∀ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 → z % 768 = 257 → Even (n.factorization z) →
    25000 ≤ z → z < 25005 * S.card →
    padicValNat 2 (padicValNat 2 n) = 7 → padicValNat 2 n % 256 = 128 →
    z ∈ ({36353, 45569, 51713, 76289, 113153, 125441, 136193, 183809, 211457, 226817, 251393, 260609, 303617, 320513, 340481, 355841, 368129, 383489, 414209, 420353, 424961, 444929, 509441, 524801, 555521, 566273, 572417, 573953, 629249, 632321, 718337, 742913, 767489, 782849, 785921, 825857, 911873, 928769, 985601, 994817, 1004033, 1013249, 1043969, 1067009, 1082369} : Finset ℕ) →
    59649589127497217 ∈ S → n.factorization 59649589127497217 % 16 = 0 →
    n.factorization 59649589127497217 % 128 ≠ 64 → n.factorization 59649589127497217 % 256 ≠ 128 →
    padicValNat 2 n ≤ A

lemma lucas_ne_one' {p a e r : ℕ}
    (hpow : (a : ZMod p) ^ e = ((r : ℕ) : ZMod p))
    (hr : r % p ≠ 1 % p) : (a : ZMod p) ^ e ≠ 1 := by
  rw [hpow]
  intro h
  have h1 : ((r : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h
  exact hr ((ZMod.natCast_eq_natCast_iff' r 1 p).mp h1)

theorem prime_18533742247 : Nat.Prime 18533742247 := by
  refine lucas_primality 18533742247 (6 : ZMod 18533742247) ?_
    (fun q hq hd => ?_)
  · rw [show 18533742247 - 1 = 18533742246 from by norm_num]
    reduce_mod_char
  · have e : 18533742247 - 1 =
        [2 ^ 1, 3 ^ 3, 181 ^ 1, 1896229 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18533742247 - 1) / 2 = 9266871123 from by norm_num]
      exact lucas_ne_one' (r := 18533742246) (by push_cast; reduce_mod_char)
        (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18533742247 - 1) / 3 = 6177914082 from by norm_num]
      exact lucas_ne_one' (r := 17436423204) (by push_cast; reduce_mod_char)
        (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18533742247 - 1) / 181 = 102396366 from by norm_num]
      exact lucas_ne_one' (r := 4318986892) (by push_cast; reduce_mod_char)
        (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18533742247 - 1) / 1896229 = 9774 from by norm_num]
      exact lucas_ne_one' (r := 16378712013) (by push_cast; reduce_mod_char)
        (by norm_num)

theorem prime_116503103764643 : Nat.Prime 116503103764643 := by
  refine lucas_primality 116503103764643 (2 : ZMod 116503103764643) ?_
    (fun q hq hd => ?_)
  · rw [show 116503103764643 - 1 = 116503103764642 from by norm_num]
    reduce_mod_char
  · have e : 116503103764643 - 1 =
        [2 ^ 1, 7 ^ 1, 449 ^ 1, 18533742247 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116503103764643 - 1) / 2 = 58251551882321 from by norm_num]
      exact lucas_ne_one' (r := 116503103764642) (by push_cast; reduce_mod_char)
        (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116503103764643 - 1) / 7 = 16643300537806 from by norm_num]
      exact lucas_ne_one' (r := 10593569056013) (by push_cast; reduce_mod_char)
        (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116503103764643 - 1) / 449 = 259472391458 from by norm_num]
      exact lucas_ne_one' (r := 12829831376547) (by push_cast; reduce_mod_char)
        (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_18533742247).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116503103764643 - 1) / 18533742247 = 6286 from by norm_num]
      exact lucas_ne_one' (r := 65489195555553) (by push_cast; reduce_mod_char)
        (by norm_num)

theorem prime_59649589127497217 : Nat.Prime 59649589127497217 := by
  refine lucas_primality 59649589127497217 (3 : ZMod 59649589127497217) ?_
    (fun q hq hd => ?_)
  · rw [show 59649589127497217 - 1 = 59649589127497216 from by norm_num]
    reduce_mod_char
  · have e : 59649589127497217 - 1 =
        [2 ^ 9, 116503103764643 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (59649589127497217 - 1) / 2 = 29824794563748608 from by norm_num]
      exact lucas_ne_one' (r := 59649589127497216) (by push_cast; reduce_mod_char)
        (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_116503103764643).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (59649589127497217 - 1) / 116503103764643 = 512 from by norm_num]
      exact lucas_ne_one' (r := 20416608684428934) (by push_cast; reduce_mod_char)
        (by norm_num)


/-- Reduce `c ∣ w ^ d + 1` to a small modular computation. -/
theorem dvd_of_pow_mod {c w d : ℕ} (h : ((w % c) ^ d % c + 1 % c) % c = 0) : c ∣ w ^ d + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
  exact h

/-- An odd prime factor of `w ^ d + 1` divides `n` when `e % (2 * d) = d`. -/
theorem key (L : H1) {n w d c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hwp : w.Prime)
    (hwn : w ∣ n) (hc : c.Prime) (hc2 : c ≠ 2) (hcd : c ∣ w ^ d + 1)
    (hl : n.factorization w % (2 * d) = d) : c ∣ n := by
  have h2n : c ∣ 2 * n := hcd.trans (L n w d hn hwp hwn hl)
  have hcop : Nat.Coprime c 2 := (Nat.coprime_primes hc Nat.prime_two).mpr hc2
  exact hcop.dvd_of_dvd_mul_left h2n

/-- A small prime factor of `w ^ d + 1` outside the list excludes `e % (2 * d) = d`. -/
theorem excl (L : H1) {n w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hwp : w.Prime) (hwn : w ∣ n) {d c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcd : c ∣ w ^ d + 1)
    (hlt : c < 2100) (hne : c ≠ 3 ∧ c ≠ 5 ∧ c ≠ 7 ∧ c ≠ 19 ∧ c ≠ 31 ∧ c ≠ 223 ∧ c ≠ 607) :
    n.factorization w % (2 * d) ≠ d := by
  intro hl
  obtain ⟨b, e, f, g, i, j, k⟩ := hne
  rcases hsmall c hc (key L hn hwp hwn hc hc2 hcd hl) hlt with h | h | h | h | h | h | h | h <;>
    contradiction

theorem w_dvd_F7 : 59649589127497217 ∣ 2 ^ 128 + 1 := by
  first
  | exact ⟨5704689200685129054721, by norm_num⟩
  | exact Nat.dvd_of_mod_eq_zero (by norm_num)
  | exact Nat.dvd_of_mod_eq_zero (by decide)

theorem c1 : 733 ∣ 59649589127497217 ^ 1 + 1 := dvd_of_pow_mod (by norm_num)
theorem c2 : 17 ∣ 59649589127497217 ^ 2 + 1 := dvd_of_pow_mod (by norm_num)
theorem c4 : 97 ∣ 59649589127497217 ^ 4 + 1 := dvd_of_pow_mod (by norm_num)
theorem c8 : 113 ∣ 59649589127497217 ^ 8 + 1 := dvd_of_pow_mod (by norm_num)
theorem c64 : 1409 ∣ 59649589127497217 ^ 64 + 1 := dvd_of_pow_mod (by norm_num)
theorem c128 : 257 ∣ 59649589127497217 ^ 128 + 1 := dvd_of_pow_mod (by norm_num)

/-- `F7` divides `2 * n`, so its prime factor `59649589127497217` divides `n`. -/
theorem w_dvd (L : H1) {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hmod : padicValNat 2 n % 256 = 128) : 59649589127497217 ∣ n := by
  have hf : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2l : n.factorization 2 % (2 * 128) = 128 := by rw [hf]; omega
  have h2n : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hF : 2 ^ 128 + 1 ∣ 2 * n := L n 2 128 hn Nat.prime_two h2n h2l
  have hw : 59649589127497217 ∣ 2 * n := w_dvd_F7.trans hF
  have hcop : Nat.Coprime 59649589127497217 2 := by norm_num
  exact hcop.dvd_of_dvd_mul_left hw

theorem facts (L : H1) {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hmod : padicValNat 2 n % 256 = 128) :
    59649589127497217 ∈ S ∧ n.factorization 59649589127497217 % 16 = 0 ∧
      n.factorization 59649589127497217 % 128 ≠ 64 ∧
      n.factorization 59649589127497217 % 256 ≠ 128 := by
  have hwp := prime_59649589127497217
  have hwn : 59649589127497217 ∣ n := w_dvd L hn hmod
  have hn0 : n ≠ 0 := hn.2.ne'
  have hpos : 0 < n.factorization 59649589127497217 := hwp.factorization_pos_of_dvd hn0 hwn
  have e1 := excl L hn hsmall hwp hwn (d := 1) (c := 733) (by norm_num) (by norm_num)
    c1 (by norm_num) (by norm_num)
  have e2 := excl L hn hsmall hwp hwn (d := 2) (c := 17) (by norm_num) (by norm_num)
    c2 (by norm_num) (by norm_num)
  have e4 := excl L hn hsmall hwp hwn (d := 4) (c := 97) (by norm_num) (by norm_num)
    c4 (by norm_num) (by norm_num)
  have e8 := excl L hn hsmall hwp hwn (d := 8) (c := 113) (by norm_num) (by norm_num)
    c8 (by norm_num) (by norm_num)
  have e64 := excl L hn hsmall hwp hwn (d := 64) (c := 1409) (by norm_num) (by norm_num)
    c64 (by norm_num) (by norm_num)
  have e128 := excl L hn hsmall hwp hwn (d := 128) (c := 257) (by norm_num) (by norm_num)
    c128 (by norm_num) (by norm_num)
  have h16 : n.factorization 59649589127497217 % 16 = 0 := by omega
  have h128 : n.factorization 59649589127497217 % 128 ≠ 64 := by omega
  have h256 : n.factorization 59649589127497217 % 256 ≠ 128 := by omega
  have hsq : 59649589127497217 ^ 2 ∣ n := (hwp.pow_dvd_iff_le_factorization hn0).mpr (by omega)
  exact ⟨(hS 59649589127497217).2 ⟨hwp, by norm_num, hsq⟩, h16, h128, h256⟩

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H4_R1.H4 := by
  intro L H
  obtain ⟨A, hA⟩ := H
  refine ⟨A, ?_⟩
  intro n hn hsq S hS hmin hprod h3n h5 h7 h19 h31 h223 h607 hN hsmall h48 h128 hthick
    hc3 hc44 z hzS hzdvd hzmod heven hzlo hzhi hk7 hmod hzm
  obtain ⟨hwS, h16, h128', h256⟩ := facts L hn hS hsmall hmod
  exact hA n hn hsq S hS hmin hprod h3n h5 h7 h19 h31 h223 h607 hN hsmall h48 h128 hthick
    hc3 hc44 z hzS hzdvd hzmod heven hzlo hzhi hk7 hmod hzm hwS h16 h128' h256

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1
