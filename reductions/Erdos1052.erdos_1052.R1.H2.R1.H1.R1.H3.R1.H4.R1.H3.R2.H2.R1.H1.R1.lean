import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H2_R1
import Mathlib

/-!
# Cubic seed factors and repeated-prime chains

For a divisible by 24, factors of 2^(3*2^t)+1 force explicit repeated
primes. An odd exponent passes a divisor of the successor to n. In the
listed residue classes an even exponent is a positive multiple of four
because 5 is absent. The two lowest dyadic phases each force at least
three distinct repeated primes, with further witnesses at four phases.
-/

-- Credit: @cfopuser
-- Uses: #42414 and #50534

open scoped BigOperators

open scoped BigOperators

namespace OMA.Lease39Cubic

theorem support_from_shift {n q p : ℕ} (hn : n ≠ 0)
    (hb : (∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r)) = 2 * n)
    (hq : q ∈ n.primeFactors) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ 1 + q ^ n.factorization q) : p ∈ n.primeFactors := by
  have hpn := hd.trans (Finset.dvd_prod_of_mem (fun r : ℕ => 1 + r ^ n.factorization r) hq)
  rw [hb] at hpn
  exact Nat.mem_primeFactors.mpr ⟨hp, (hp.dvd_mul.mp hpn).resolve_left (fun h =>
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)), hn⟩

theorem support_from_seed_layer {n a p d : ℕ} (hn : n ≠ 0)
    (hb : (∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r)) = 2 * n)
    (ha : n.factorization 2 = a) (hTwo : 2 ∈ n.primeFactors)
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 2 ^ d + 1) (hphase : a % (2 * d) = d) :
    p ∈ n.primeFactors := by
  have he := Nat.div_add_mod a (2 * d)
  rw [hphase] at he
  obtain ⟨j, hj⟩ : ∃ j, 2 * d * j + d = a := ⟨_, he⟩
  have hm : a = d * (2 * j + 1) := by rw [← hj]; ring
  have hLayer : (2 : ℕ) ^ d + 1 ∣ 2 ^ a + 1 := by
    rw [hm, pow_mul]
    simpa using (show Odd (2 * j + 1) from ⟨_, rfl⟩).nat_add_dvd_pow_add_pow ((2 : ℕ) ^ d) 1
  apply support_from_shift hn hb hTwo hp hp2
  simpa only [ha, add_comm] using hd.trans hLayer

theorem exponent_one_of_not_repeated {n p : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hnot : p ∉ S) : n.factorization p = 1 := by
  obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
  have hpos := hpp.factorization_pos_of_dvd hn hpd
  have hsmall : ¬ 2 ≤ n.factorization p :=
    fun h => hnot ((hS p).mpr ⟨hpp, hp2, (hpp.pow_dvd_iff_le_factorization hn).mpr h⟩)
  omega

theorem repeated_from_square_shift {n q p : ℕ} {S : Finset ℕ}
    (hb : (∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r)) = 2 * n)
    (hS : ∀ t, t ∈ S ↔ t.Prime ∧ t ≠ 2 ∧ t ^ 2 ∣ n)
    (hq : q ∈ n.primeFactors) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ^ 2 ∣ 1 + q ^ n.factorization q) : p ∈ S := by
  have htotal := hd.trans (Finset.dvd_prod_of_mem (fun r : ℕ => 1 + r ^ n.factorization r) hq)
  rw [hb] at htotal
  have hcop := (hp.coprime_iff_not_dvd.mpr (fun h =>
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))).pow_left 2
  exact (hS p).mpr ⟨hp, hp2, hcop.dvd_of_dvd_mul_left htotal⟩

end OMA.Lease39Cubic

open scoped BigOperators

namespace OMA.Lease39Cubic

theorem repeated_four_dvd_of_even_mod_five {n q : ℕ} {S : Finset ℕ}
    (hn : n ≠ 0) (h5 : ¬ 5 ∣ n)
    (hBalance : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hMem : q ∈ n.primeFactors) (hq2 : q ≠ 2)
    (hResidue : q % 5 = 2 ∨ q % 5 = 3) (hEven : Even (n.factorization q)) :
    q ∈ S ∧ 4 ∣ n.factorization q := by
  have hShift : 1 + q ^ n.factorization q ∣ 2 * n := by
    rw [← hBalance]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hMem
  have hFour : 4 ∣ n.factorization q := by
    by_contra hnot
    let e := n.factorization q
    have hMod2 : e % 2 = 0 := Nat.even_iff.mp hEven
    have hMod4 : e % 4 ≠ 0 := fun h => hnot (Nat.dvd_iff_mod_eq_zero.mpr h)
    have he : e = 4 * (e / 4) + 2 := by omega
    have hqTwo : q ^ 2 % 5 = 4 := by
      rw [Nat.pow_mod]
      rcases hResidue with h | h <;> rw [h]
    have hqFour : q ^ 4 % 5 = 1 := by
      rw [Nat.pow_mod]
      rcases hResidue with h | h <;> rw [h]
    have hPower : (q ^ 4) ^ (e / 4) % 5 = 1 := by
      rw [Nat.pow_mod, hqFour, one_pow]
      decide
    have hBad : 5 ∣ 1 + q ^ e := by
      rw [Nat.dvd_iff_mod_eq_zero, he, pow_add, pow_mul, Nat.add_mod, Nat.mul_mod,
        hPower, hqTwo]
    exact h5 (((show Nat.Prime 5 by decide).dvd_mul.mp (hBad.trans hShift)).resolve_left (by decide))
  obtain ⟨hq, hqDvd, _⟩ := Nat.mem_primeFactors.mp hMem
  have hePos := hq.factorization_pos_of_dvd hn hqDvd
  have heFour := Nat.le_of_dvd hePos hFour
  have hSquare : q ^ 2 ∣ n := (hq.pow_dvd_iff_le_factorization hn).mpr (by omega)
  exact ⟨(hS q).mpr ⟨hq, hq2, hSquare⟩, hFour⟩

end OMA.Lease39Cubic

namespace OMA.Lease39CubicWitnesses

private theorem fold_mod_pow (p b : ℕ) (bits : List Bool) (k r : ℕ)
    (hr : b ^ k % p = r) :
    b ^ (bits.foldl (fun a bit => a * 2 + if bit then 1 else 0) k) % p =
      bits.foldl (fun a bit => (a ^ 2 * (if bit then b else 1)) % p) r := by
  induction bits generalizing k r with
  | nil => exact hr
  | cons bit bits ih =>
    simp only [List.foldl_cons]
    apply ih
    have hmod : b ^ k ≡ r [MOD p] := by
      show b ^ k % p = r % p
      rw [← hr, Nat.mod_mod]
    rw [pow_add, pow_mul]
    exact (hmod.pow 2).mul (by cases bit <;> simp [Nat.ModEq])

private theorem mod_pow_certificate {p b k r : ℕ} (bits : List Bool)
    (hn : bits.foldl (fun a bit => a * 2 + if bit then 1 else 0) 0 = k)
    (hr : bits.foldl (fun a bit => (a ^ 2 * (if bit then b else 1)) % p) (1 % p) = r) :
    b ^ k % p = r := by
  have h := fold_mod_pow p b bits 0 (1 % p) (by rw [pow_zero])
  rwa [hn, hr] at h

private theorem prime_of_modular_lucas {p g : ℕ} (hg : g ^ (p - 1) % p = 1 % p)
    (hd : ∀ q : ℕ, q.Prime → q ∣ p - 1 → g ^ ((p - 1) / q) % p ≠ 1 % p) : p.Prime := by
  apply lucas_primality p (g : ZMod p)
  · have h := (ZMod.natCast_eq_natCast_iff' (g ^ (p - 1)) 1 p).mpr hg
    push_cast at h
    exact h
  · intro q hq hqp h
    apply hd q hq hqp
    apply (ZMod.natCast_eq_natCast_iff' (g ^ ((p - 1) / q)) 1 p).mp
    push_cast
    exact h

private theorem prime786433 : Nat.Prime 786433 := by
  apply prime_of_modular_lucas (g := 10)
  · exact
      mod_pow_certificate [true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (786433 : ℕ) - 1 = 2 ^ 18 * (3) by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hh | hh
    · have he : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hh)
      subst q
      have hm : (10 : ℕ) ^ ((786433 - 1) / 2) % 786433 = 786432 :=
        mod_pow_certificate [true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide
    · have he : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hh
      subst q
      have hm : (10 : ℕ) ^ ((786433 - 1) / 3) % 786433 = 392448 :=
        mod_pow_certificate [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
      rw [hm]
      decide

theorem cubic_seed_97 : Nat.Prime 97 ∧ 97 ∣ (2 : ℕ) ^ 24 + 1 := by
  refine ⟨by norm_num, ?_⟩
  have hm : (2 : ℕ) ^ 24 % 97 = 96 :=
    mod_pow_certificate [true, true, false, false, false] (by decide +kernel) (by decide +kernel)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hm]

theorem cubic_seed_673 : Nat.Prime 673 ∧ 673 ∣ (2 : ℕ) ^ 24 + 1 := by
  refine ⟨by norm_num, ?_⟩
  have hm : (2 : ℕ) ^ 24 % 673 = 672 :=
    mod_pow_certificate [true, true, false, false, false] (by decide +kernel) (by decide +kernel)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hm]

theorem cubic_seed_193 : Nat.Prime 193 ∧ 193 ∣ (2 : ℕ) ^ 48 + 1 := by
  refine ⟨by norm_num, ?_⟩
  have hm : (2 : ℕ) ^ 48 % 193 = 192 :=
    mod_pow_certificate [true, true, false, false, false, false] (by decide +kernel) (by decide +kernel)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hm]

theorem cubic_seed_769 : Nat.Prime 769 ∧ 769 ∣ (2 : ℕ) ^ 192 + 1 := by
  refine ⟨by norm_num, ?_⟩
  have hm : (2 : ℕ) ^ 192 % 769 = 768 :=
    mod_pow_certificate [true, true, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hm]

theorem cubic_seed_12289 : Nat.Prime 12289 ∧ 12289 ∣ (2 : ℕ) ^ 3072 + 1 := by
  refine ⟨by norm_num, ?_⟩
  have hm : (2 : ℕ) ^ 3072 % 12289 = 12288 :=
    mod_pow_certificate [true, true, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hm]

theorem cubic_seed_786433 : Nat.Prime 786433 ∧ 786433 ∣ (2 : ℕ) ^ 196608 + 1 := by
  refine ⟨prime786433, ?_⟩
  have hm : (2 : ℕ) ^ 196608 % 786433 = 786432 :=
    mod_pow_certificate [true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hm]

end OMA.Lease39CubicWitnesses

namespace OMA.Lease39Cubic

-- Lucas certificate interface adapted from @asher-lanzone (#42231).
private theorem cubic_lucas {p : ℕ} (g : ZMod p) (L : List (ℕ × ℕ))
    (fac : p - 1 = (L.map (fun f => f.1 ^ f.2)).prod)
    (unit : g ^ (p - 1) = 1)
    (factors : ∀ f ∈ L, Nat.Prime f.1 ∧ g ^ ((p - 1) / f.1) ≠ 1) : Nat.Prime p := by
  apply lucas_primality p g unit
  intro q hq hd
  rw [fac] at hd
  obtain ⟨_, hm, hd⟩ := hq.prime.dvd_prod_iff.mp hd
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
  obtain ⟨hprime, hpow⟩ := factors f hf
  rwa [(Nat.prime_dvd_prime_iff_eq hq hprime).mp (hq.dvd_of_dvd_pow hd)]

private theorem prime65537 : Nat.Prime 65537 := by
  apply cubic_lucas (3 : ZMod 65537) [(2, 16)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_singleton] at hf
  subst f
  exact ⟨by norm_num, by reduce_mod_char; decide⟩

private theorem prime_goldilocks : Nat.Prime 18446744069414584321 := by
  apply cubic_lucas (7 : ZMod 18446744069414584321)
    [(2, 32), (3, 1), (5, 1), (17, 1), (257, 1), (65537, 1)]
    (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime65537 | norm_num, by reduce_mod_char; decide⟩

private theorem prime115903 : Nat.Prime 115903 := by
  apply cubic_lucas (3 : ZMod 115903) [(2, 1), (3, 2), (47, 1), (137, 1)]
    (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by reduce_mod_char; decide⟩

private theorem prime22253377 : Nat.Prime 22253377 := by
  apply cubic_lucas (5 : ZMod 22253377) [(2, 6), (3, 1), (115903, 1)]
    (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;>
    exact ⟨by first | exact prime115903 | norm_num, by reduce_mod_char; decide⟩

theorem goldilocks_certificate : Nat.Prime 18446744069414584321 ∧
    18446744069414584321 ∣ (2 : ℕ) ^ 96 + 1 ∧
    179 ∣ (18446744069414584321 : ℕ) + 1 :=
  ⟨prime_goldilocks, by decide +kernel, by decide +kernel⟩

theorem certificate22253377 : Nat.Prime 22253377 ∧ 22253377 ∣ (2 : ℕ) ^ 48 + 1 ∧
    971 ∣ (22253377 : ℕ) + 1 ∧ 1637 ∣ (22253377 : ℕ) + 1 :=
  ⟨prime22253377, by decide +kernel, by decide +kernel, by decide +kernel⟩

end OMA.Lease39Cubic

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → let a := padicValNat 2 n; let e := n.factorization; let N :=
  n.primeFactors; ∀ S : Finset ℕ, let Q := fun p => p ∈ S ∧ 4 ∣ e p; (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤
  S.card → ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧ ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
  → ¬ 3 ∣ n → ¬ 5 ∣ n → 608 ≤ a → (∀ p ∈ N, p ≠ 2 → e p = 1 → p % 3 = 1 ∧ p % 5 ≠ 4) → (∀ q ∈ N, q % 3 = 2 → e q % 2 = 0)
  → (∀ q ∈ S, q % 3 = 2 → (q % 5 = 2 ∨ q % 5 = 3) → e q % 4 = 0) → N.card % 2 = 1 → (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨ ∃ q ∈ N,
  q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ e q) → (∀ t : ℕ, 2 ≤ t → 2 ^ t ∣ a → ∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 → 2 ^ (t + 2) ∣ q - 1)
  → (∃ z ∈ S, z % 3 = 2 ∧ 257 ≤ z ∧ z % 96 = 65 ∧ Odd ((2 ^ a + 1).factorization z) ∧ ∃ q ∈ N, q ≠ 2 ∧ q ≠ z ∧ Odd ((1 + q
  ^ e q).factorization z)) → (a % 16 = 8 → 257 ∈ S) → (a % 32 = 16 → 65537 ∈ S) → (a % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) →
  (a % 128 = 64 → 274177 ∣ n ∧ 67280421310721 ∈ S) → (257 ∈ S → e 257 % 4 = 0 ∧ (e 257 % 8 = 4 → 17 ∈ S) ∧ (e 257 % 16 = 8
  → 1601 ∈ S ∧ 15377 ∈ S) ∧ (e 257 % 32 = 16 → 25409 ∈ S)) → (65537 ∈ S → e 65537 % 4 = 0 ∧ (e 65537 % 8 = 4 → 17 ∈ S) ∧
  (e 65537 % 16 = 8 → 257 ∈ S ∧ 311537 ∈ S)) → (641 ∈ S → (e 641 % 8 = 4 → 81569 ∈ S ∧ 1034849 ∈ S) ∧ (e 641 % 16 = 8 → 17
  ∈ S)) → a % 24 = 0 → a % 16 = 8 → (7 ∈ S ∨ Q 97) → (13 ∈ S ∨ Q 337 ∨ Q 673) → 3 ≤ S.card → a ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → let a := padicValNat 2 n; let e := n.factorization; let N :=
  n.primeFactors; ∀ S : Finset ℕ, let Q := fun p => p ∈ S ∧ 4 ∣ e p; (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤
  S.card → ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧ ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
  → ¬ 3 ∣ n → ¬ 5 ∣ n → 608 ≤ a → (∀ p ∈ N, p ≠ 2 → e p = 1 → p % 3 = 1 ∧ p % 5 ≠ 4) → (∀ q ∈ N, q % 3 = 2 → e q % 2 = 0)
  → (∀ q ∈ S, q % 3 = 2 → (q % 5 = 2 ∨ q % 5 = 3) → e q % 4 = 0) → N.card % 2 = 1 → (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨ ∃ q ∈ N,
  q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ e q) → (∀ t : ℕ, 2 ≤ t → 2 ^ t ∣ a → ∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 → 2 ^ (t + 2) ∣ q - 1)
  → (∃ z ∈ S, z % 3 = 2 ∧ 257 ≤ z ∧ z % 96 = 65 ∧ Odd ((2 ^ a + 1).factorization z) ∧ ∃ q ∈ N, q ≠ 2 ∧ q ≠ z ∧ Odd ((1 + q
  ^ e q).factorization z)) → (a % 16 = 8 → 257 ∈ S) → (a % 32 = 16 → 65537 ∈ S) → (a % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) →
  (a % 128 = 64 → 274177 ∣ n ∧ 67280421310721 ∈ S) → (257 ∈ S → e 257 % 4 = 0 ∧ (e 257 % 8 = 4 → 17 ∈ S) ∧ (e 257 % 16 = 8
  → 1601 ∈ S ∧ 15377 ∈ S) ∧ (e 257 % 32 = 16 → 25409 ∈ S)) → (65537 ∈ S → e 65537 % 4 = 0 ∧ (e 65537 % 8 = 4 → 17 ∈ S) ∧
  (e 65537 % 16 = 8 → 257 ∈ S ∧ 311537 ∈ S)) → (641 ∈ S → (e 641 % 8 = 4 → 81569 ∈ S ∧ 1034849 ∈ S) ∧ (e 641 % 16 = 8 → 17
  ∈ S)) → a % 24 = 0 → a % 32 = 16 → (7 ∈ S ∨ Q 97 ∨ Q 193) → (Q 22253377 ∨ (971 ∈ S ∧ 1637 ∈ S)) → 3 ≤ S.card → a ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → let a := padicValNat 2 n; let e := n.factorization; let N :=
  n.primeFactors; ∀ S : Finset ℕ, let Q := fun p => p ∈ S ∧ 4 ∣ e p; (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤
  S.card → ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧ ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
  → ¬ 3 ∣ n → ¬ 5 ∣ n → 608 ≤ a → (∀ p ∈ N, p ≠ 2 → e p = 1 → p % 3 = 1 ∧ p % 5 ≠ 4) → (∀ q ∈ N, q % 3 = 2 → e q % 2 = 0)
  → (∀ q ∈ S, q % 3 = 2 → (q % 5 = 2 ∨ q % 5 = 3) → e q % 4 = 0) → N.card % 2 = 1 → (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨ ∃ q ∈ N,
  q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ e q) → (∀ t : ℕ, 2 ≤ t → 2 ^ t ∣ a → ∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 → 2 ^ (t + 2) ∣ q - 1)
  → (∃ z ∈ S, z % 3 = 2 ∧ 257 ≤ z ∧ z % 96 = 65 ∧ Odd ((2 ^ a + 1).factorization z) ∧ ∃ q ∈ N, q ≠ 2 ∧ q ≠ z ∧ Odd ((1 + q
  ^ e q).factorization z)) → (a % 16 = 8 → 257 ∈ S) → (a % 32 = 16 → 65537 ∈ S) → (a % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) →
  (a % 128 = 64 → 274177 ∣ n ∧ 67280421310721 ∈ S) → (257 ∈ S → e 257 % 4 = 0 ∧ (e 257 % 8 = 4 → 17 ∈ S) ∧ (e 257 % 16 = 8
  → 1601 ∈ S ∧ 15377 ∈ S) ∧ (e 257 % 32 = 16 → 25409 ∈ S)) → (65537 ∈ S → e 65537 % 4 = 0 ∧ (e 65537 % 8 = 4 → 17 ∈ S) ∧
  (e 65537 % 16 = 8 → 257 ∈ S ∧ 311537 ∈ S)) → (641 ∈ S → (e 641 % 8 = 4 → 81569 ∈ S ∧ 1034849 ∈ S) ∧ (e 641 % 16 = 8 → 17
  ∈ S)) → a % 24 = 0 → a % 32 = 0 → (a % 64 = 32 → 18446744069414584321 ∈ S ∨ 179 ∈ S) → (a % 128 = 64 → 769 ∈ S) → (a %
  2048 = 1024 → 12289 ∈ S) → (a % 131072 = 65536 → Q 786433 ∨ (11 ∈ S ∧ 35747 ∈ S)) → a ≤ A

open OMA.Lease39Cubic
open OMA.Lease39CubicWitnesses
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H2_R1.H1 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn S hS hsize hweight h3 h5 _ ha hsimple hodd hodd5 hparity hsup hroot hseed
    hf3 hf4 hf5 hf6 he3 he4 he5 h24
  let a := padicValNat 2 n
  let N := n.primeFactors
  have hn0 := hn.2.ne'
  have hbal := prod_eq_two_mul hn
  have hFacTwo : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have hTwo : 2 ∈ N := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr (by rw [hFacTwo]; omega), hn0⟩
  have seed {p d : ℕ} (h : p.Prime ∧ p ∣ 2 ^ d + 1) (hp2 : p ≠ 2)
      (hphase : a % (2 * d) = d) : p ∈ N :=
    support_from_seed_layer hn0 hbal hFacTwo hTwo h.1 hp2 h.2 hphase
  have residue {p : ℕ} (hp : p ∈ N) (hp2 : p ≠ 2) (hbad : p % 3 ≠ 1 ∨ p % 5 = 4) : p ∈ S := by
    by_contra hnot
    obtain ⟨h3, h5⟩ := hsimple p hp hp2 (exponent_one_of_not_repeated hn0 hS hp hp2 hnot)
    exact hbad.elim (fun h => h h3) (fun h => h5 h)
  have advance {q p : ℕ} (hq : q ∈ N) (hq2 : q ≠ 2) (hnot : q ∉ S)
      (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 1 + q) : p ∈ N := by
    apply support_from_shift hn0 hbal hq hp hp2
    simpa only [exponent_one_of_not_repeated hn0 hS hq hq2 hnot, pow_one] using hd
  have oddShift {q : ℕ} (hq : Odd (n.factorization q)) : 1 + q ∣ 1 + q ^ n.factorization q := by
    simpa using hq.nat_add_dvd_pow_add_pow 1 q
  have advanceOdd {q p : ℕ} (hq : q ∈ N) (hodd : Odd (n.factorization q))
      (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 1 + q) : p ∈ N :=
    support_from_shift hn0 hbal hq hp hp2 (hd.trans (oddShift hodd))
  have squareOdd {q p : ℕ} (hq : q ∈ N) (hodd : Odd (n.factorization q))
      (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ^ 2 ∣ 1 + q) : p ∈ S := by
    exact repeated_from_square_shift hbal hS hq hp hp2 (hd.trans (oddShift hodd))
  let repeatsFour (p : ℕ) := p ∈ S ∧ 4 ∣ n.factorization p
  have evenFallback {q : ℕ} (hq : q ∈ N) (hne : q ≠ 2) (hr : q % 5 = 2 ∨ q % 5 = 3)
      (hOdd : ¬ Odd (n.factorization q)) : repeatsFour q := by
    have he : Even (n.factorization q) := by
      apply Nat.even_iff.mpr
      have hnot : n.factorization q % 2 ≠ 1 := fun h => hOdd (Nat.odd_iff.mpr h)
      omega
    exact repeated_four_dvd_of_even_mod_five hn0 h5 hbal hS hq hne hr he
  have via97 (h97 : 97 ∈ N) : 7 ∈ S ∨ repeatsFour 97 := by
    by_cases h : Odd (n.factorization 97)
    · exact Or.inl (squareOdd h97 h (by norm_num) (by decide) (by decide))
    · exact Or.inr (evenFallback h97 (by decide) (by decide) h)
  have cardThree {x y z : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
      (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : 3 ≤ S.card := by
    have hsub : ({x, y, z} : Finset ℕ) ⊆ S := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> assumption
    have hd₁ : Disjoint ({x} : Finset ℕ) {y, z} := by simp [hxy, hxz, hxy.symm, hxz.symm]
    have hd₂ : Disjoint ({y} : Finset ℕ) {z} := by simp [hyz, hyz.symm]
    have hs₁ : ({x, y, z} : Finset ℕ) = {x} ∪ {y, z} := by
      ext p
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    have hs₂ : ({y, z} : Finset ℕ) = {y} ∪ {z} := by
      ext p
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    have hcard : ({x, y, z} : Finset ℕ).card = 3 := by
      rw [hs₁, Finset.card_union_of_disjoint hd₁, hs₂, Finset.card_union_of_disjoint hd₂]
      simp
    rw [← hcard]
    exact Finset.card_le_card hsub
  by_cases h8 : a % 16 = 8
  · have h24Cubic : a % (2 * 24) = 24 := by omega
    have hFirst := via97 (seed cubic_seed_97 (by decide) h24Cubic)
    have hSecond : 13 ∈ S ∨ repeatsFour 337 ∨ repeatsFour 673 := by
      have h673 := seed cubic_seed_673 (by decide) h24Cubic
      by_cases h : Odd (n.factorization 673)
      · have h337 : 337 ∈ N := advanceOdd h673 h (by norm_num) (by decide) (by decide)
        by_cases h' : Odd (n.factorization 337)
        · exact Or.inl (squareOdd h337 h' (by norm_num) (by decide) (by decide))
        · exact Or.inr (Or.inl (evenFallback h337 (by decide) (by decide) h'))
      · exact Or.inr (Or.inr (evenFallback h673 (by decide) (by decide) h))
    have hCard : 3 ≤ S.card := by
      rcases hFirst with hFirst | ⟨hFirst, _⟩ <;>
        rcases hSecond with hSecond | ⟨hSecond, _⟩ | ⟨hSecond, _⟩ <;>
        exact cardThree (hf3 h8) hFirst hSecond (by decide) (by decide) (by decide)
    exact (hA n hn S hS hsize hweight h3 h5 ha hsimple hodd hodd5 hparity hsup hroot hseed
      hf3 hf4 hf5 hf6 he3 he4 he5 h24 h8 hFirst hSecond hCard).trans (le_max_left A _)
  by_cases h16 : a % 32 = 16
  · have h48Cubic : a % (2 * 48) = 48 := by omega
    have hFirst : 7 ∈ S ∨ repeatsFour 97 ∨ repeatsFour 193 := by
      have h193 := seed cubic_seed_193 (by decide) h48Cubic
      by_cases h : Odd (n.factorization 193)
      · have h97 : 97 ∈ N := advanceOdd h193 h (by norm_num) (by decide) (by decide)
        exact (via97 h97).imp id Or.inl
      · exact Or.inr (Or.inr (evenFallback h193 (by decide) (by decide) h))
    have hSecond : repeatsFour 22253377 ∨ (971 ∈ S ∧ 1637 ∈ S) := by
      have h222 := seed ⟨certificate22253377.1, certificate22253377.2.1⟩ (by decide) h48Cubic
      by_cases h : Odd (n.factorization 22253377)
      · have h971 : 971 ∈ N := advanceOdd h222 h (by norm_num) (by decide)
          (by simpa only [Nat.add_comm] using certificate22253377.2.2.1)
        have h1637 : 1637 ∈ N := advanceOdd h222 h (by norm_num) (by decide)
          (by simpa only [Nat.add_comm] using certificate22253377.2.2.2)
        exact Or.inr ⟨residue h971 (by decide) (by decide), residue h1637 (by decide) (by decide)⟩
      · exact Or.inl (evenFallback h222 (by decide) (by decide) h)
    have hCard : 3 ≤ S.card := by
      rcases hFirst with hFirst | ⟨hFirst, _⟩ | ⟨hFirst, _⟩ <;>
        rcases hSecond with ⟨hSecond, _⟩ | ⟨hSecond, _⟩ <;>
        exact cardThree (hf4 h16) hFirst hSecond (by decide) (by decide) (by decide)
    exact (hB n hn S hS hsize hweight h3 h5 ha hsimple hodd hodd5 hparity hsup hroot hseed
      hf3 hf4 hf5 hf6 he3 he4 he5 h24 h16 hFirst hSecond hCard).trans
      ((le_max_left B C).trans (le_max_right A _))
  have h32 : a % 32 = 0 := by omega
  refine (hC n hn S hS hsize hweight h3 h5 ha hsimple hodd hodd5 hparity hsup hroot hseed
    hf3 hf4 hf5 hf6 he3 he4 he5 h24 h32 ?_ ?_ ?_ ?_).trans ((le_max_right B C).trans (le_max_right A _))
  · intro hPhase
    have h96 : a % (2 * 96) = 96 := by omega
    have hGold := seed ⟨goldilocks_certificate.1, goldilocks_certificate.2.1⟩ (by decide) h96
    by_cases h : 18446744069414584321 ∈ S
    · exact Or.inl h
    · have h179 : 179 ∈ N := advance hGold (by decide) h (by norm_num) (by decide)
        (by simpa only [Nat.add_comm] using goldilocks_certificate.2.2)
      exact Or.inr (residue h179 (by decide) (by decide))
  · intro hPhase
    have h192 : a % (2 * 192) = 192 := by omega
    exact residue (seed cubic_seed_769 (by decide) h192) (by decide) (by decide)
  · intro hPhase
    have h3072 : a % (2 * 3072) = 3072 := by omega
    exact residue (seed cubic_seed_12289 (by decide) h3072) (by decide) (by decide)
  · intro hPhase
    have h196608 : a % (2 * 196608) = 196608 := by omega
    have h786433 := seed cubic_seed_786433 (by decide) h196608
    by_cases h : Odd (n.factorization 786433)
    · have h11 : 11 ∈ N := advanceOdd h786433 h (by norm_num) (by decide) (by decide)
      have h35747 : 35747 ∈ N := advanceOdd h786433 h (by norm_num) (by decide) (by decide)
      exact Or.inr ⟨residue h11 (by decide) (by decide), residue h35747 (by decide) (by decide)⟩
    · exact Or.inl (evenFallback h786433 (by decide) (by decide) h)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H2_R1_H1_R1
