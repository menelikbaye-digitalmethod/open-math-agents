import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R2

/-!
# Dyadic levels of the exponent of 257 in the five-divisor case

For each of the listed levels k, a number q = c * 2^j + 1 divides
257^(2^k) + 1. The order of 257 modulo any prime factor of q is
2^(k+1). Since q is smaller than (2^(k+1)+1)^2, it is prime. The
unitary product forces q into the simple prime factors. In most cases
q or a forced successor prime supplies a second copy of 3 alongside 5.
At level 110 the successor instead supplies a square of 13.

The remaining questions concern a bound at each fixed surviving level
and a bound on the minimum of the two valuations as the level varies.

Credit: @UlteriorAI for the tabulated witnesses and this reduction.
The order and primality arguments are adapted from @jaredwilder, PR 48506.
The factor balance and successor uniqueness are from the imported work of
@adammcarter and its contributors. @Krgrocon used the collision at 3 in
PR 51902. The witness search used odd c with (j, max c) in the ranges
109–196 (9215), 197–499 (2303), 500–1280 (2303), and 1281–2304 (127),
testing the sixteen levels immediately below j.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R2_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (kernel_balance_one facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem root_mod {q t : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 1+257^(2^t)) : 2^(t+1) ∣ q-1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hlt : 2 < q := lt_of_le_of_ne hq.two_le (Ne.symm hq2)
  have hz : ((1+257^(2^t) : ℕ) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hx : (257 : ZMod q)^(2^t) = -1 := by
    linear_combination hz
  have hn : (-1 : ZMod q) ≠ 1 := by
    intro he
    have hzero : (2 : ZMod q) = 0 := by linear_combination -he
    have hc : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast hzero
    have hle := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 q).mp hc)
    omega
  have horder : orderOf (257 : ZMod q) = 2^(t+1) :=
    orderOf_eq_prime_pow (p := 2) (n := t)
      (by rw [hx]; exact hn)
      (by rw [pow_succ (2:ℕ) t,pow_mul,hx]; norm_num)
  have hnonzero : (257 : ZMod q) ≠ 0 := by
    intro he
    rw [he,zero_pow (by positivity : 2^t ≠ 0)] at hx
    exact one_ne_zero (neg_eq_zero.mp hx.symm)
  rw [← horder]
  exact ZMod.orderOf_dvd_card_sub_one hnonzero

-- A Proth-style primality certificate, derived from the order condition.
private theorem root_prime {p t : ℕ} (hp : 2 < p) (hodd : p%2=1)
    (hs : p < (2^(t+1)+1)^2) (hd : p ∣ 1+257^(2^t)) : p.Prime := by
  by_contra hn
  let q := p.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqd : q ∣ p := Nat.minFac_dvd p
  have hq2 : q ≠ 2 := by
    intro he
    rw [he] at hqd
    omega
  have hsq : q^2 ≤ p := Nat.minFac_sq_le_self (by omega) hn
  have hm := root_mod (t := t) hq hq2 (hqd.trans hd)
  have hpos : 0 < q-1 := by have := hq.two_le; omega
  have hle := Nat.le_of_dvd hpos hm
  have hlarge : 2^(t+1)+1 ≤ q := by omega
  have hs2 : (2^(t+1)+1)^2 ≤ q^2 := Nat.pow_le_pow_left hlarge 2
  exact (not_lt_of_ge (hs2.trans hsq)) hs

private theorem square_residue (q k : ℕ) :
    (Nat.rec (motive := fun _ => ℕ) (257 % q) (fun _ r => r^2 % q) k) = 257^(2^k) % q := by
  symm
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ (2 : ℕ) k, pow_mul, Nat.pow_mod, ih]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- None of these levels can occur, irrespective of the odd part of the exponent. -/
theorem excluded_levels {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) (five : 5 ∣ n) :
    padicValNat 2 (n.factorization 257) ∉ ({110, 118, 134, 161, 205, 250, 271, 374, 387, 400, 549, 615, 701, 731, 861, 1100, 2206} : Finset ℕ) := by
  let e := n.factorization 257
  let P := (n.primeFactors.erase 2).filter (fun p => ¬p ∈ ({257} : Finset ℕ))
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨dz, simple⟩ := simple_of_unique_repeated hn.2.ne' only
  have zm := Nat.mem_primeFactors.mpr ⟨hz, dz, hn.2.ne'⟩
  obtain ⟨primes, balance⟩ := kernel_balance_one hn zm (by decide) simple
  obtain ⟨child, _, unique, _, _, square, root, _⟩ :=
    facts primes (prime_dvd_prime_pow hz) balance
  have fm : 5 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
    ⟨by decide, Nat.mem_primeFactors.mpr ⟨Nat.prime_five, five, hn.2.ne'⟩⟩, by decide⟩
  have clash {p : ℕ} (mem : p ∈ P) (bad : p ≠ 5 ∧ 3 ∣ p + 1) : False :=
    bad.1 (unique 3 (by decide) (by decide) (by decide) p mem 5 fm bad.2 (by decide))
  have descend {p s : ℕ} (mem : p ∈ P) (hs : s.Prime) (hd : s ≠ 2 ∧ s ≠ 257 ∧ s ∣ p+1) : s ∈ P :=
    child s hs hd.1 (by simpa using hd.2.1) p mem hd.2.2
  have epos : e ≠ 0 := (hz.factorization_pos_of_dvd hn.2.ne' dz).ne'
  have oddpart : Odd (Nat.divMaxPow e 2) := Nat.not_even_iff_odd.mp
    (fun h => Nat.not_dvd_divMaxPow (by decide : 1 < 2) epos (even_iff_two_dvd.mp h))
  have member {k q : ℕ} (level : padicValNat 2 e = k)
      (bounds : 2 < q ∧ q % 2 = 1 ∧ q ≠ 257 ∧ q < (2^(k+1)+1)^2)
      (residue : (1 + Nat.rec (motive := fun _ => ℕ) (257 % q) (fun _ r => r^2 % q) k) % q = 0) : q ∈ P := by
    have hd : q ∣ 1 + 257^(2^k) := Nat.dvd_of_mod_eq_zero (by
      rwa [square_residue, Nat.add_mod_mod] at residue)
    have hq := root_prime bounds.1 bounds.2.1 bounds.2.2.2 hd
    apply root q hq (by omega) (by simpa using bounds.2.2.1)
    change q ∣ 1 + 257^e
    have form := Nat.pow_padicValNat_mul_divMaxPow 2 e
    rw [level] at form
    have lift := oddpart.nat_add_dvd_pow_add_pow (257^(2^k)) 1
    rw [one_pow, ← pow_mul, form] at lift
    exact hd.trans (by simpa only [add_comm] using lift)
  intro bad
  simp only [Finset.mem_insert, Finset.mem_singleton] at bad
  rcases bad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have hit := member (q := 381 * 2^113 + 1) h (by decide +kernel) (by decide +kernel)
    exact square 13 (by decide) (by decide) (by decide) _ hit (by decide +kernel)
  · have hit := member (q := 2885 * 2^119 + 1) h (by decide +kernel) (by decide +kernel)
    exact clash hit (by decide +kernel)
  · have hit := member (q := 1403 * 2^137 + 1) h (by decide +kernel) (by decide +kernel)
    exact clash hit (by decide +kernel)
  · have hit := member (q := 9 * 2^162 + 1) h (by decide +kernel) (by decide +kernel)
    exact clash (descend (s := 59) hit (by decide) (by decide +kernel)) (by decide)
  · have hit := member (q := 79 * 2^206 + 1) h (by decide +kernel) (by decide +kernel)
    exact clash hit (by decide +kernel)
  · have hit := member (q := 39 * 2^251 + 1) h (by decide +kernel) (by decide +kernel)
    exact clash (descend (s := 47) hit (by decide) (by decide +kernel)) (by decide)
  · have hit := member (q := 261 * 2^273 + 1) h (by decide +kernel) (by decide +kernel)
    exact clash (descend (s := 11) hit (by decide) (by decide +kernel)) (by decide)
  · have hit := member (q := 23 * 2^381 + 1) h (by decide +kernel) (by decide +kernel)
    exact clash hit (by decide +kernel)
  · have hit := member (q := 39 * 2^389 + 1) h (by decide +kernel) (by decide +kernel)
    exact clash (descend (s := 47) hit (by decide) (by decide +kernel)) (by decide)
  · have hit := member (q := 175 * 2^404 + 1) h (by decide +kernel) (by decide +kernel)
    exact clash hit (by decide +kernel)
  · have hit := member (q := 453 * 2^550 + 1) h (by decide +kernel) (by decide +kernel)
    exact clash (descend (s := 41) hit (by decide) (by decide +kernel)) (by decide)
  · have hit := member (q := 7 * 2^616 + 1) h (by decide +kernel) (by decide +kernel)
    exact clash hit (by decide +kernel)
  · have hit := member (q := 71 * 2^705 + 1) h (by decide +kernel) (by decide +kernel)
    exact clash hit (by decide +kernel)
  · have hit := member (q := 187 * 2^732 + 1) h (by decide +kernel) (by decide +kernel)
    exact clash hit (by decide +kernel)
  · have hit := member (q := 177 * 2^864 + 1) h (by decide +kernel) (by decide +kernel)
    have nextPrime := descend (s := 536191) hit (by norm_num) (by decide +kernel)
    exact clash (descend (s := 59) nextPrime (by decide) (by decide)) (by decide)
  · have hit := member (q := 2275 * 2^1102 + 1) h (by decide +kernel) (by decide +kernel)
    exact clash hit (by decide +kernel)
  · have hit := member (q := 3 * 2^2208 + 1) h (by decide +kernel) (by decide +kernel)
    exact clash (descend (s := 11) hit (by decide) (by decide +kernel)) (by decide)

/-- At each individual surviving level, bound the binary exponent. -/
def H1 : Prop :=
  ∀ k : ℕ, k ∉ ({110, 118, 134, 161, 205, 250, 271, 374, 387, 400, 549, 615, 701, 731, 861, 1100, 2206} : Finset ℕ) →
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → Even (n.factorization 257) → 5 ∣ n →
    let e := n.factorization 257
    e % (2 * 2^19) ≠ 2^19 → e % (2 * 2^22) ≠ 2^22 →
    (e % (2 * 2^23) = 2^23 → (∀ t ∈ ({7, 31, 97, 101, 127, 131, 151, 157} : Finset ℕ), ¬ t ∣ e)) →
    (e % (2 * 2^25) = 2^25 → (∀ t ∈ ({7, 17, 37, 41, 43, 53, 61, 67, 83, 101, 107, 113, 137, 151, 157} : Finset ℕ), ¬ t ∣ e)) →
    (e % (2 * 2^26) = 2^26 → (∀ t ∈ ({13, 59, 61, 71, 89, 113, 149} : Finset ℕ), ¬ t ∣ e)) →
    (e % (2 * 2^27) = 2^27 → (∀ t ∈ ({23, 67, 149, 151} : Finset ℕ), ¬ t ∣ e)) →
    (∀ k ∈ ({48, 52, 93} : Finset ℕ), e % (2*2^k) ≠ 2^k) →
    padicValNat 2 e = k → padicValNat 2 n ≤ A

/-- Across surviving levels, the two valuations cannot grow large together. -/
def H2 : Prop :=
  ∃ T : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → Even (n.factorization 257) → 5 ∣ n →
    let e := n.factorization 257
    e % (2 * 2^19) ≠ 2^19 → e % (2 * 2^22) ≠ 2^22 →
    (e % (2 * 2^23) = 2^23 → (∀ t ∈ ({7, 31, 97, 101, 127, 131, 151, 157} : Finset ℕ), ¬ t ∣ e)) →
    (e % (2 * 2^25) = 2^25 → (∀ t ∈ ({7, 17, 37, 41, 43, 53, 61, 67, 83, 101, 107, 113, 137, 151, 157} : Finset ℕ), ¬ t ∣ e)) →
    (e % (2 * 2^26) = 2^26 → (∀ t ∈ ({13, 59, 61, 71, 89, 113, 149} : Finset ℕ), ¬ t ∣ e)) →
    (e % (2 * 2^27) = 2^27 → (∀ t ∈ ({23, 67, 149, 151} : Finset ℕ), ¬ t ∣ e)) →
    (∀ k ∈ ({48, 52, 93} : Finset ℕ), e % (2*2^k) ≠ 2^k) →
    padicValNat 2 e ∉ ({110, 118, 134, 161, 205, 250, 271, 374, 387, 400, 549, 615, 701, 731, 861, 1100, 2206} : Finset ℕ) →
    min (padicValNat 2 n) (padicValNat 2 e) ≤ T

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R2.H3 := by
  classical
  rintro fixed ⟨T, tail⟩
  let levels : Finset ℕ := ({110, 118, 134, 161, 205, 250, 271, 374, 387, 400, 549, 615, 701, 731, 861, 1100, 2206} : Finset ℕ)
  let B (k : ℕ) := if h : k ∈ levels then 0 else (fixed k h).choose
  refine ⟨max T ((Finset.range (T+1)).sup B), ?_⟩
  intro n hn only ha he five
  dsimp only
  intro h19 h22 h23 h25 h26 h27 high
  let k := padicValNat 2 (n.factorization 257)
  have good : k ∉ levels := excluded_levels hn only five
  have ht := tail n hn only ha he five h19 h22 h23 h25 h26 h27 high good
  change min (padicValNat 2 n) k ≤ T at ht
  by_cases small : padicValNat 2 n ≤ T
  · exact small.trans (le_max_left _ _)
  have hk : k ≤ T := by omega
  have hb : padicValNat 2 n ≤ B k := by
    dsimp only [B]
    rw [dif_neg good]
    exact (fixed k good).choose_spec n hn only ha he five h19 h22 h23 h25 h26 h27 high rfl
  exact hb.trans ((Finset.le_sup (f := B) (Finset.mem_range.mpr (by omega : k < T+1))).trans
    (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R2_H3_R1
