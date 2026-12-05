import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R3.H1.R2.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R3.H1.R2.H1
-- Credit: @Nutcasey

/-!
The fixed supplier 223 and the small prime classification constrain both
seeds. Below 43999 the binary seed has only the factor 5. The eleven seed
has only 2, 61, and possibly 1933, with the last present exactly in the
phase e = 14 modulo 28. Both seeds need a prime at least 43999.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (kernel_balance_one facts S_sq prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)

open scoped BigOperators

private theorem order_dyadic {q s : ℕ} [Fact q.Prime] [Fact (2 < q)]
    {z : ZMod q} (h : z ^ (2 ^ s) = -1) : orderOf z = 2 ^ (s + 1) := by
  apply orderOf_eq_prime_pow (p := 2)
  · exact h ▸ ZMod.neg_one_ne_one
  · rw [pow_succ, pow_mul, h, neg_one_sq]

private theorem power_two_phase {q a : ℕ} [Fact q.Prime] [Fact (2 < q)] {z : ZMod q}
    (ha : a % 4 = 2) (h : z ^ a = -1) :
    4 ∣ orderOf z ∧ ¬ 8 ∣ orderOf z ∧ orderOf z ∣ 2 * a := by
  have hs : (z ^ (a / 2)) ^ (2 ^ 1) = -1 := by
    rw [← pow_mul, show (a / 2) * 2 ^ 1 = a by omega, h]
  have h4 := orderOf_pow_dvd (x := z) (a / 2)
  rw [order_dyadic hs] at h4
  have h2 : orderOf z ∣ 2 * a := orderOf_dvd_of_pow_eq_one (by
    rw [Nat.mul_comm 2 a, pow_mul, h, neg_one_sq])
  exact ⟨h4, fun hh => by have := hh.trans h2; omega, h2⟩

private theorem reject_small_order {q d : ℕ} {z : ZMod q}
    (h4 : 4 ∣ orderOf z) (hp : z ^ d = 1) (hbad : ¬ 4 ∣ d) : False :=
  hbad (h4.trans (orderOf_dvd_of_pow_eq_one hp))

private theorem reject_large_order {q k : ℕ} [Fact q.Prime] [Fact (2 < q)] {z : ZMod q}
    (h8 : ¬ 8 ∣ orderOf z) (hp : z ^ (k * 4) = -1) : False := by
  have hz : (z ^ k) ^ (2 ^ 2) = -1 := by rw [← pow_mul, show (2 : ℕ) ^ 2 = 4 by decide, hp]
  have hs := orderOf_pow_dvd (x := z) k
  rw [order_dyadic hz] at hs
  exact h8 hs

private theorem reject_odd_order_factor {q a l d : ℕ} {z : ZMod q}
    (hp : l.Prime) (hl2 : l ≠ 2) (hord : orderOf z ∣ 2 * a) (ha : ¬ l ∣ a)
    (hpow : z ^ (l * d) = 1) (hsub : z ^ d ≠ 1) : False := by
  have hL : ¬ l ∣ orderOf z := by
    intro h
    rcases hp.dvd_mul.mp (h.trans hord) with h2 | hA
    · exact hl2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
    · exact ha hA
  have hc : (orderOf z).Coprime l := (hp.coprime_iff_not_dvd.mpr hL).symm
  exact hsub (orderOf_dvd_iff_pow_eq_one.mp (hc.dvd_of_dvd_mul_left (orderOf_dvd_of_pow_eq_one hpow)))

private theorem modular_neg_of_dvd {q b a : ℕ} (hd : q ∣ b ^ a + 1) :
    (b : ZMod q) ^ a = -1 := by
  have hz := (ZMod.natCast_eq_zero_iff _ q).mpr hd
  push_cast at hz
  exact add_eq_zero_iff_eq_neg.mp hz

private theorem modular_dvd_of_neg {q b a : ℕ} (hz : (b : ZMod q) ^ a = -1) :
    q ∣ 1 + b ^ a := by
  apply (ZMod.natCast_eq_zero_iff _ q).mp
  push_cast
  rw [hz, add_neg_cancel]

private theorem nineteen_thirty_three_phase {e : ℕ} :
    1933 ∣ 1 + 11 ^ e ↔ e % 28 = 14 := by
  let : Fact (Nat.Prime 1933) := ⟨by norm_num⟩
  let : Fact (2 < 1933) := ⟨by decide⟩
  constructor
  · intro hd
    have hz := modular_neg_of_dvd (b := 11) (a := e) (by simpa only [Nat.add_comm] using hd)
    change (11 : ZMod 1933) ^ e = -1 at hz
    have ho : orderOf (11 : ZMod 1933) = 28 := by
      apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by reduce_mod_char)
      intro r hr hrd
      rcases hr.dvd_mul.mp (show r ∣ 4 * 7 from hrd) with h4 | h7
      · have h2 := hr.dvd_of_dvd_pow (show r ∣ (2 : ℕ) ^ 2 from h4)
        have heq := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2
        subst r
        change (11 : ZMod 1933) ^ 14 ≠ 1
        reduce_mod_char; decide
      · have heq := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 7)).mp h7
        subst r
        change (11 : ZMod 1933) ^ 4 ≠ 1
        reduce_mod_char; decide
    have h2e := orderOf_dvd_of_pow_eq_one (x := (11 : ZMod 1933))
      (show (11 : ZMod 1933) ^ (2 * e) = 1 by rw [Nat.mul_comm 2 e, pow_mul, hz, neg_one_sq])
    have hn : ¬ orderOf (11 : ZMod 1933) ∣ e := by
      intro he
      exact ZMod.neg_one_ne_one (hz.symm.trans (orderOf_dvd_iff_pow_eq_one.mp he))
    rw [ho] at h2e hn
    omega
  · intro he
    exact (modular_dvd_of_neg (q := 1933) (b := 11) (a := 14) (by reduce_mod_char)).trans
      (one_add_pow_dvd_of_odd_mul (e0 := 14) he)

set_option maxHeartbeats 1800000 in
private theorem binary_small_candidates {q a : ℕ}
    (hp : q.Prime) (hp2 : 2 < q)
    (hq : q ∈ ([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ))
    (ha : a % 4 = 2) (h3 : ¬ 3 ∣ a) (h5 : ¬ 5 ∣ a) (h7 : ¬ 7 ∣ a) (hblock : q ≠ 3373)
    (hd : q ∣ 2 ^ a + 1) : q = 5 := by
  let : Fact q.Prime := ⟨hp⟩
  let : Fact (2 < q) := ⟨hp2⟩
  obtain ⟨ho4, ho8, ho2a⟩ := power_two_phase ha (modular_neg_of_dvd hd)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (reject_small_order ho4 (d := 2) (by reduce_mod_char) (by decide)).elim
  · decide
  · exact (reject_small_order ho4 (d := 3) (by reduce_mod_char) (by decide)).elim
  · exact (reject_small_order ho4 (d := 5) (by reduce_mod_char) (by decide)).elim
  · exact (reject_small_order ho4 (d := 14) (by reduce_mod_char) (by decide)).elim
  · exact (reject_odd_order_factor (l := 3) (d := 20) (by decide) (by decide)
      ho2a h3 (by reduce_mod_char) (by reduce_mod_char; decide)).elim
  · exact (reject_small_order ho4 (d := 7) (by reduce_mod_char) (by decide)).elim
  · exact (reject_small_order ho4 (d := 37) (by reduce_mod_char) (by decide)).elim
  · exact (reject_large_order ho8 (k := 3) (by reduce_mod_char)).elim
  · exact (reject_small_order ho4 (d := 102) (by reduce_mod_char) (by decide)).elim
  · exact (reject_small_order ho4 (d := 25) (by reduce_mod_char) (by decide)).elim
  · exact (reject_odd_order_factor (l := 3) (d := 204) (by decide) (by decide)
      ho2a h3 (by reduce_mod_char) (by reduce_mod_char; decide)).elim
  · exact (reject_small_order ho4 (d := 483) (by reduce_mod_char) (by decide)).elim
  · exact (reject_odd_order_factor (l := 3) (d := 100) (by decide) (by decide)
      ho2a h3 (by reduce_mod_char) (by reduce_mod_char; decide)).elim
  · exact (reject_small_order ho4 (d := 615) (by reduce_mod_char) (by decide)).elim
  · exact (reject_odd_order_factor (l := 3) (d := 564) (by decide) (by decide)
      ho2a h3 (by reduce_mod_char) (by reduce_mod_char; decide)).elim
  · exact (reject_small_order ho4 (d := 74) (by reduce_mod_char) (by decide)).elim
  · exact (reject_small_order ho4 (d := 891) (by reduce_mod_char) (by decide)).elim
  · exact (reject_odd_order_factor (l := 7) (d := 92) (by decide) (by decide)
      ho2a h7 (by reduce_mod_char) (by reduce_mod_char; decide)).elim
  · exact (reject_odd_order_factor (l := 3) (d := 52) (by decide) (by decide)
      ho2a h3 (by reduce_mod_char) (by reduce_mod_char; decide)).elim
  · exact (hblock rfl).elim
  · exact (reject_small_order ho4 (d := 1791) (by reduce_mod_char) (by decide)).elim
  · exact (reject_small_order ho4 (d := 537) (by reduce_mod_char) (by decide)).elim
  · exact (reject_small_order ho4 (d := 2451) (by reduce_mod_char) (by decide)).elim
  · exact (reject_small_order ho4 (d := 1774) (by reduce_mod_char) (by decide)).elim
  · exact (reject_small_order ho4 (d := 917) (by reduce_mod_char) (by decide)).elim
  · exact (reject_small_order ho4 (d := 13) (by reduce_mod_char) (by decide)).elim
  · exact (reject_odd_order_factor (l := 3) (d := 220) (by decide) (by decide)
      ho2a h3 (by reduce_mod_char) (by reduce_mod_char; decide)).elim
  · exact (reject_small_order ho4 (d := 1605) (by reduce_mod_char) (by decide)).elim
  · exact (reject_small_order ho4 (d := 3270) (by reduce_mod_char) (by decide)).elim
  · exact (reject_small_order ho4 (d := 6243) (by reduce_mod_char) (by decide)).elim
  · exact (reject_large_order ho8 (k := 846) (by reduce_mod_char)).elim
  · exact (reject_odd_order_factor (l := 3) (d := 5460) (by decide) (by decide)
      ho2a h3 (by reduce_mod_char) (by reduce_mod_char; decide)).elim
  · exact (reject_small_order ho4 (d := 955) (by reduce_mod_char) (by decide)).elim
  · exact (reject_small_order ho4 (d := 9615) (by reduce_mod_char) (by decide)).elim
  · exact (reject_odd_order_factor (l := 3) (d := 2764) (by decide) (by decide)
      ho2a h3 (by reduce_mod_char) (by reduce_mod_char; decide)).elim
  · exact (reject_small_order ho4 (d := 12483) (by reduce_mod_char) (by decide)).elim
  · exact (reject_odd_order_factor (l := 3) (d := 9020) (by decide) (by decide)
      ho2a h3 (by reduce_mod_char) (by reduce_mod_char; decide)).elim
  · exact (reject_large_order ho8 (k := 846) (by reduce_mod_char)).elim
  · exact (reject_small_order ho4 (d := 4517) (by reduce_mod_char) (by decide)).elim
  · exact (reject_small_order ho4 (d := 4741) (by reduce_mod_char) (by decide)).elim
  · exact (reject_small_order ho4 (d := 14331) (by reduce_mod_char) (by decide)).elim
  · exact (reject_small_order ho4 (d := 15135) (by reduce_mod_char) (by decide)).elim
  · exact (reject_small_order ho4 (d := 17163) (by reduce_mod_char) (by decide)).elim
  · exact (reject_odd_order_factor (l := 3) (d := 3820) (by decide) (by decide)
      ho2a h3 (by reduce_mod_char) (by reduce_mod_char; decide)).elim
  · exact (reject_small_order ho4 (d := 549) (by reduce_mod_char) (by decide)).elim
  · exact (reject_odd_order_factor (l := 5) (d := 2564) (by decide) (by decide)
      ho2a h5 (by reduce_mod_char) (by reduce_mod_char; decide)).elim

set_option maxHeartbeats 1800000 in
private theorem eleven_small_candidates {q a : ℕ}
    (hp : q.Prime) (hp2 : 2 < q)
    (hq : q ∈ ([3, 5, 7, 31, 43, 61, 127, 223, 241, 307, 601, 613, 967, 1201, 1231, 1693, 1777, 1783, 1933, 3121, 3373, 3583, 4297, 4903, 5323, 5503, 8191, 8581, 9631, 9811, 12487, 13537, 16381, 17191, 19231, 24877, 24967, 27061, 27073, 27103, 28447, 28663, 30271, 34327, 34381, 38431, 38461] : List ℕ))
    (ha : a % 4 = 2) (h3 : ¬ 3 ∣ a) (hblock : q ≠ 1693)
    (hd : q ∣ 11 ^ a + 1) : q = 61 ∨ q = 1933 := by
  let : Fact q.Prime := ⟨hp⟩
  let : Fact (2 < q) := ⟨hp2⟩
  obtain ⟨ho4, ho8, ho2a⟩ := power_two_phase ha (modular_neg_of_dvd hd)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (reject_small_order ho4 (d := 2) (by reduce_mod_char) (by decide)).elim
  · exact (reject_small_order ho4 (d := 1) (by reduce_mod_char) (by decide)).elim
  · exact (reject_small_order ho4 (d := 3) (by reduce_mod_char) (by decide)).elim
  · exact (reject_small_order ho4 (d := 30) (by reduce_mod_char) (by decide)).elim
  · exact (reject_small_order ho4 (d := 7) (by reduce_mod_char) (by decide)).elim
  · decide
  · exact (reject_small_order ho4 (d := 63) (by reduce_mod_char) (by decide)).elim
  · exact (reject_small_order ho4 (d := 222) (by reduce_mod_char) (by decide)).elim
  · exact (reject_large_order ho8 (k := 6) (by reduce_mod_char)).elim
  · exact (reject_small_order ho4 (d := 153) (by reduce_mod_char) (by decide)).elim
  · exact (reject_large_order ho8 (k := 75) (by reduce_mod_char)).elim
  · exact (reject_odd_order_factor (l := 3) (d := 204) (by decide) (by decide)
      ho2a h3 (by reduce_mod_char) (by reduce_mod_char; decide)).elim
  · exact (reject_small_order ho4 (d := 161) (by reduce_mod_char) (by decide)).elim
  · exact (reject_large_order ho8 (k := 150) (by reduce_mod_char)).elim
  · exact (reject_small_order ho4 (d := 41) (by reduce_mod_char) (by decide)).elim
  · exact (hblock rfl).elim
  · exact (reject_large_order ho8 (k := 6) (by reduce_mod_char)).elim
  · exact (reject_small_order ho4 (d := 1782) (by reduce_mod_char) (by decide)).elim
  · decide
  · exact (reject_large_order ho8 (k := 30) (by reduce_mod_char)).elim
  · exact (reject_odd_order_factor (l := 3) (d := 1124) (by decide) (by decide)
      ho2a h3 (by reduce_mod_char) (by reduce_mod_char; decide)).elim
  · exact (reject_small_order ho4 (d := 597) (by reduce_mod_char) (by decide)).elim
  · exact (reject_large_order ho8 (k := 537) (by reduce_mod_char)).elim
  · exact (reject_small_order ho4 (d := 817) (by reduce_mod_char) (by decide)).elim
  · exact (reject_small_order ho4 (d := 2661) (by reduce_mod_char) (by decide)).elim
  · exact (reject_small_order ho4 (d := 5502) (by reduce_mod_char) (by decide)).elim
  · exact (reject_small_order ho4 (d := 4095) (by reduce_mod_char) (by decide)).elim
  · exact (reject_small_order ho4 (d := 1430) (by reduce_mod_char) (by decide)).elim
  · exact (reject_small_order ho4 (d := 4815) (by reduce_mod_char) (by decide)).elim
  · exact (reject_small_order ho4 (d := 981) (by reduce_mod_char) (by decide)).elim
  · exact (reject_small_order ho4 (d := 6243) (by reduce_mod_char) (by decide)).elim
  · exact (reject_large_order ho8 (k := 1692) (by reduce_mod_char)).elim
  · exact (reject_odd_order_factor (l := 3) (d := 5460) (by decide) (by decide)
      ho2a h3 (by reduce_mod_char) (by reduce_mod_char; decide)).elim
  · exact (reject_small_order ho4 (d := 1910) (by reduce_mod_char) (by decide)).elim
  · exact (reject_small_order ho4 (d := 19230) (by reduce_mod_char) (by decide)).elim
  · exact (reject_odd_order_factor (l := 3) (d := 2764) (by decide) (by decide)
      ho2a h3 (by reduce_mod_char) (by reduce_mod_char; decide)).elim
  · exact (reject_small_order ho4 (d := 12483) (by reduce_mod_char) (by decide)).elim
  · exact (reject_small_order ho4 (d := 41) (by reduce_mod_char) (by decide)).elim
  · exact (reject_large_order ho8 (k := 1128) (by reduce_mod_char)).elim
  · exact (reject_small_order ho4 (d := 13551) (by reduce_mod_char) (by decide)).elim
  · exact (reject_small_order ho4 (d := 28446) (by reduce_mod_char) (by decide)).elim
  · exact (reject_small_order ho4 (d := 14331) (by reduce_mod_char) (by decide)).elim
  · exact (reject_small_order ho4 (d := 15135) (by reduce_mod_char) (by decide)).elim
  · exact (reject_small_order ho4 (d := 5721) (by reduce_mod_char) (by decide)).elim
  · exact (reject_odd_order_factor (l := 3) (d := 3820) (by decide) (by decide)
      ho2a h3 (by reduce_mod_char) (by reduce_mod_char; decide)).elim
  · exact (reject_small_order ho4 (d := 19215) (by reduce_mod_char) (by decide)).elim
  · exact (reject_small_order ho4 (d := 9615) (by reduce_mod_char) (by decide)).elim

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3
  (global_candidates source_rules)

private theorem large_prime_of_small_support {M bound : ℕ} {F : Finset ℕ}
    (hsf : Squarefree M) (hpos : 0 < ∏ q ∈ F, q)
    (hM : (∏ q ∈ F, q) < M)
    (hsmall : ∀ q ∈ M.primeFactors, q < bound → q ∈ F) :
    ∃ q ∈ M.primeFactors, bound ≤ q := by
  by_contra! h
  have hs : M.primeFactors ⊆ F := fun q hq => hsmall q hq (h q hq)
  have hd := Finset.prod_dvd_prod_of_subset _ _ id hs
  change (∏ q ∈ M.primeFactors, q) ∣ ∏ q ∈ F, q at hd
  rw [Nat.prod_primeFactors_of_squarefree hsf] at hd
  exact (not_le_of_gt hM) (Nat.le_of_dvd hpos hd)

private theorem seed_frontiers {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hUnique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he6 : 6 ≤ n.factorization 11) (he : n.factorization 11 % 4 = 2)
    (ha4 : padicValNat 2 n % 4 = 2) (ha20 : padicValNat 2 n % 20 ≠ 10)
    (ha28 : padicValNat 2 n % 28 ≠ 14) (ha12 : 12 ≤ padicValNat 2 n)
    (hn13 : ¬ 13 ∣ n) (hn223 : 223 ∣ n) :
    (∀ q ∈ (2 ^ padicValNat 2 n + 1).primeFactors, q < 43999 → q = 5) ∧
    (∀ q ∈ (1 + 11 ^ n.factorization 11).primeFactors, q < 43999 → q = 2 ∨ q = 61 ∨ q = 1933) ∧
    (∃ q ∈ (2 ^ padicValNat 2 n + 1).primeFactors, 43999 ≤ q) ∧
    (∃ q ∈ (1 + 11 ^ n.factorization 11).primeFactors, 43999 ≤ q) := by
  classical
  let a := padicValNat 2 n
  let e := n.factorization 11
  let B : ℕ := 2 ^ a + 1
  let D : ℕ := 1 + 11 ^ e
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({11} : Finset ℕ))
  have h11div : 11 ∣ n := (dvd_pow_self 11 (by decide : 2 ≠ 0)).trans ((hUnique 11).mpr rfl).2.2
  have h11pf : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h11div, hn.2.ne'⟩
  have hSimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 11 → n.factorization r = 1 := by
    intro r hr h2 h11
    have hp := Nat.prime_of_mem_primeFactors hr
    have hpos := hp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hne
    have hsq := (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega : 2 ≤ n.factorization r)
    exact h11 ((hUnique r).mp ⟨hp, h2, hsq⟩)
  obtain ⟨hP, balance⟩ := kernel_balance_one hn h11pf (by decide) hSimple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  change B * D * (∏ p ∈ P, (p + 1)) = 2 ^ (a + 1) * 11 ^ e * (∏ p ∈ P, p) at balance
  change ∀ q ∈ P, q.Prime ∧ q ≠ 2 at hP
  have no11 : 11 ∉ P := by simp [P]
  have no13 : 13 ∉ P := fun hp => hn13 (Nat.dvd_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1))
  have h223 : 223 ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by norm_num, hn223, hn.2.ne'⟩⟩, by decide⟩
  have hK := prime_dvd_prime_pow (z := 11) (e := e) (by decide)
  obtain ⟨_, binary, one_supplier, _, no_binary_square, _, repeated, _⟩ := facts hP hK balance
  have blocked {q : ℕ} (hne : q ≠ 223) (h7 : 7 ∣ q + 1) : q ∉ P := by
    intro hq
    exact hne (one_supplier 7 (by decide) (by decide) (by decide) q hq 223 h223 h7 (by decide))
  have h3373 := blocked (q := 3373) (by decide) (by decide)
  have h1693 := blocked (q := 1693) (by decide) (by decide)
  have rules := source_rules hP balance ha4 he
  have candidates := global_candidates hP no11 no13 rules
  have ha3 : ¬ 3 ∣ a := by
    intro hd
    have hmod : a % 12 = 6 := by omega
    have hb : 13 ∣ B := by
      change 13 ∣ 2 ^ a + 1
      rw [Nat.add_comm]
      exact (by decide : 13 ∣ 1 + 2 ^ 6).trans
        (one_add_pow_dvd_of_odd_mul (e0 := 6) hmod)
    exact no13 (binary 13 (by decide) (by decide) (by decide) hb)
  have he3 : ¬ 3 ∣ e := by
    intro hd
    have hmod : e % 12 = 6 := by omega
    have hb : 13 ∣ D := (by decide : 13 ∣ 1 + 11 ^ 6).trans
      (one_add_pow_dvd_of_odd_mul (e0 := 6) hmod)
    exact no13 (repeated 13 (by decide) (by decide) (by decide) hb)
  have ha5 : ¬ 5 ∣ a := by omega
  have ha7 : ¬ 7 ∣ a := by omega
  have hB2 : ¬ 2 ∣ B := by
    intro h
    have hd : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    exact (by decide : ¬ 2 ∣ (1 : ℕ)) ((Nat.dvd_add_right hd).mp h)
  have hB11 : ¬ 11 ∣ B := by
    intro h
    let : Fact (Nat.Prime 11) := ⟨by decide⟩
    have hz := modular_neg_of_dvd (b := 2) (a := a) h
    have hs : ((2 : ZMod 11) ^ (a / 2)) ^ 2 = -1 := by
      rw [← pow_mul, show (a / 2) * 2 = a by omega]
      exact hz
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_one hs (by decide)
  have hD11 : ¬ 11 ∣ D := by
    intro h
    have hd : 11 ∣ 11 ^ e := dvd_pow_self 11 (by omega)
    exact (by decide : ¬ 11 ∣ (1 : ℕ)) ((Nat.dvd_add_left hd).mp h)
  have hD4 : D % 4 = 2 := by
    have he2 : e = 2 * (e / 2) := by omega
    change (1 + 11 ^ e) % 4 = 2
    rw [he2, pow_mul, Nat.add_mod, Nat.pow_mod]
    norm_num
  have hBL : ∀ q ∈ B.primeFactors, q < 43999 → q = 5 := by
    intro q hq hlt
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := fun h => hB2 (h ▸ hqd)
    have hq11 : q ≠ 11 := fun h => hB11 (h ▸ hqd)
    have hqmem := binary q hqp hq2 (by simpa using hq11) hqd
    exact binary_small_candidates hqp (lt_of_le_of_ne hqp.two_le (Ne.symm hq2))
      (candidates q hqmem hlt) ha4 ha3 ha5 ha7 (fun h => h3373 (h ▸ hqmem)) hqd
  have hDL : ∀ q ∈ D.primeFactors, q < 43999 → q = 2 ∨ q = 61 ∨ q = 1933 := by
    intro q hq hlt
    by_cases hq2 : q = 2
    · exact Or.inl hq2
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hq11 : q ≠ 11 := fun h => hD11 (h ▸ hqd)
    have hqmem := repeated q hqp hq2 (by simpa using hq11) hqd
    exact Or.inr (eleven_small_candidates hqp (lt_of_le_of_ne hqp.two_le (Ne.symm hq2))
      (candidates q hqmem hlt) he he3 (fun h => h1693 (h ▸ hqmem))
      (by simpa only [D, Nat.add_comm] using hqd))
  have hBsf : Squarefree B := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro q hp hd
    have hq2 : q ≠ 2 := fun h => hB2 (h ▸ (dvd_mul_right q q).trans hd)
    have hq11 : q ≠ 11 := fun h => hB11 (h ▸ (dvd_mul_right q q).trans hd)
    exact no_binary_square q hp hq2 (by simpa using hq11) hd
  have hDsf : Squarefree D := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro q hp hd
    by_cases hq2 : q = 2
    · subst q
      change 4 ∣ D at hd
      omega
    have hq11 : q ≠ 11 := fun h => hD11 (h ▸ (dvd_mul_right q q).trans hd)
    exact S_sq hP hK balance hp hq2 (by simpa using hq11)
      (hd.trans ((dvd_mul_left D B).trans (dvd_mul_right (B * D) _)))
  have hBpos : (∏ q ∈ ({5} : Finset ℕ), q) < B := by
    have hpow := Nat.pow_le_pow_right (n := 2) (by decide) ha12
    rw [Finset.prod_singleton]
    exact (by decide : 5 < 2 ^ 12 + 1).trans_le (Nat.add_le_add_right hpow 1)
  have hDpos : (∏ q ∈ ({2, 61, 1933} : Finset ℕ), q) < D := by
    have hpow := Nat.pow_le_pow_right (n := 11) (by decide) he6
    exact (by decide : (∏ q ∈ ({2, 61, 1933} : Finset ℕ), q) < 1 + 11 ^ 6).trans_le
      (Nat.add_le_add_left hpow 1)
  refine ⟨hBL, hDL, large_prime_of_small_support hBsf (by decide) hBpos ?_,
    large_prime_of_small_support hDsf (by decide) hDpos ?_⟩
  · intro q hq hlt
    simpa using hBL q hq hlt
  · intro q hq hlt
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hDL q hq hlt

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    12 ≤ padicValNat 2 n → 127 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 127∣p+1 ∧ 77977≤p) →
    223 ∣ n →
    padicValNat 2 n % 16 = 2 →
    2 ^ padicValNat 2 n ≡ 4 [MOD 257] →
    (∀ q ∈ (2 ^ padicValNat 2 n + 1).primeFactors, q < 43999 → q = 5) →
    (∃ q ∈ (2 ^ padicValNat 2 n + 1).primeFactors, 43999 ≤ q) →
    (∃ q ∈ (1 + 11 ^ n.factorization 11).primeFactors, 43999 ≤ q) →
    n.factorization 11 % 28 = 14 →
    1933 ∣ 1 + 11 ^ n.factorization 11 →
    (∀ q ∈ (1 + 11 ^ n.factorization 11).primeFactors, q < 43999 → q = 2 ∨ q = 61 ∨ q = 1933) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    12 ≤ padicValNat 2 n → 127 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 127∣p+1 ∧ 77977≤p) →
    223 ∣ n →
    padicValNat 2 n % 16 = 2 →
    2 ^ padicValNat 2 n ≡ 4 [MOD 257] →
    (∀ q ∈ (2 ^ padicValNat 2 n + 1).primeFactors, q < 43999 → q = 5) →
    (∃ q ∈ (2 ^ padicValNat 2 n + 1).primeFactors, 43999 ≤ q) →
    (∃ q ∈ (1 + 11 ^ n.factorization 11).primeFactors, 43999 ≤ q) →
    n.factorization 11 % 28 ≠ 14 →
    (∀ q ∈ (1 + 11 ^ n.factorization 11).primeFactors, q < 43999 → q = 2 ∨ q = 61) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hUnique he6 he ha4 ha20 ha28 h7 hn13 ha12 h127 hsup h223 ha16 h257
  obtain ⟨hBL, hDL, hBbig, hDbig⟩ := seed_frontiers hn hUnique he6 he ha4 ha20 ha28 ha12 hn13 h223
  by_cases hp : n.factorization 11 % 28 = 14
  · exact (hA n hn hUnique he6 he ha4 ha20 ha28 h7 hn13 ha12 h127 hsup h223 ha16 h257
        hBL hBbig hDbig hp (nineteen_thirty_three_phase.mpr hp) hDL).trans (le_max_left _ _)
  · have hsmall (q : ℕ) (hq : q ∈ (1 + 11 ^ n.factorization 11).primeFactors)
        (hlt : q < 43999) : q = 2 ∨ q = 61 := by
      rcases hDL q hq hlt with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · subst q
        exact (hp (nineteen_thirty_three_phase.mp (Nat.dvd_of_mem_primeFactors hq))).elim
    exact (hB n hn hUnique he6 he ha4 ha20 ha28 h7 hn13 ha12 h127 hsup h223 ha16 h257
        hBL hBbig hDbig hp hsmall).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2_H1_R1
