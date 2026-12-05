import OMAStatements.S_oeis_a387197
import Mathlib

/-!
Reduction oeis-a387197.R1 of the conjecture that 32 * 3^k - 1 and 32 * 3^k + 1 are both prime
only for k = 4.

Proved here: 2591 and 2593 are prime, and a covering argument with the primes 5, 7, 11, 41
(the order of 3 modulo these primes is 4, 6, 5, 8) excludes every k outside eight residue
classes modulo 60: all k not divisible by 4, and k = 0, 8, 20, 32, 40, 44, 56 mod 60.

Left over: the classes k = 4, 16, 28, 52 mod 60 (H1) and k = 12, 24, 36, 48 mod 60 (H2).
-/

namespace OMA.R_oeis_a387197_R1

/-- The classes `k ≡ 4 (mod 12)`, `k ≢ 40 (mod 60)`: only `k = 4` gives twin primes. -/
def H1 : Prop := ∀ k : ℕ, k % 12 = 4 → k % 60 ≠ 40 →
  (32 * 3 ^ k - 1).Prime → (32 * 3 ^ k + 1).Prime → k = 4

/-- The classes `k ≡ 0 (mod 12)`, `k ≢ 0 (mod 60)`: no twin primes. -/
def H2 : Prop := ∀ k : ℕ, k % 12 = 0 → k % 60 ≠ 0 →
  (32 * 3 ^ k - 1).Prime → ¬ (32 * 3 ^ k + 1).Prime

lemma key (k : ℕ) : (32 * 3 ^ k) % 15785 = (32 * 3 ^ (k % 120)) % 15785 := by
  have h0 : 3 ^ 120 ≡ 1 [MOD 15785] := by norm_num [Nat.ModEq]
  have h := ((h0.pow (k / 120)).mul_right (3 ^ (k % 120))).mul_left 32
  rw [← pow_mul, ← pow_add, Nat.div_add_mod, one_pow, one_mul] at h
  exact h

lemma fin : ∀ r < 120, (r % 12 = 4 ∧ r % 60 ≠ 40) ∨ (r % 12 = 0 ∧ r % 60 ≠ 0) ∨
    ∃ p ∈ [5, 7, 11, 41], (32 * 3 ^ r) % 15785 % p = 1 ∨ (32 * 3 ^ r) % 15785 % p = p - 1 := by
  decide +kernel

lemma kill (k p : ℕ) (hp : p.Prime) (hd : p ∣ 15785) (hbig : p + 1 < 32 * 3 ^ k)
    (hv : (32 * 3 ^ (k % 120)) % 15785 % p = 1 ∨ (32 * 3 ^ (k % 120)) % 15785 % p = p - 1)
    (hA : (32 * 3 ^ k - 1).Prime) (hB : (32 * 3 ^ k + 1).Prime) : False := by
  rw [← key k, Nat.mod_mod_of_dvd _ hd] at hv
  have h2 := hp.two_le
  rcases hv with hv | hv
  · have hdv : p ∣ 32 * 3 ^ k - 1 := by
      apply (Nat.modEq_iff_dvd' (by omega)).1
      unfold Nat.ModEq
      rw [hv, Nat.mod_eq_of_lt (show 1 < p by omega)]
    have := (Nat.prime_dvd_prime_iff_eq hp hA).1 hdv
    omega
  · have hdv : p ∣ 32 * 3 ^ k + 1 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, hv, Nat.mod_eq_of_lt (show 1 < p by omega), Nat.sub_add_cancel (show 1 ≤ p by omega),
        Nat.mod_self]
    have := (Nat.prime_dvd_prime_iff_eq hp hB).1 hdv
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a387197.main := by
  intro h1 h2
  refine ⟨?_, ?_, ?_⟩
  · unfold OMA.S_oeis_a387197.InA387197; norm_num
  · unfold OMA.S_oeis_a387197.InA387201; norm_num
  intro k hA hB
  unfold OMA.S_oeis_a387197.InA387197 at hA
  unfold OMA.S_oeis_a387197.InA387201 at hB
  by_cases c1 : k % 12 = 4 ∧ k % 60 ≠ 40
  · exact h1 k c1.1 c1.2 hA hB
  by_cases c2 : k % 12 = 0 ∧ k % 60 ≠ 0
  · exact absurd hB (h2 k c2.1 c2.2 hA)
  exfalso
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · norm_num at hB
  have h3 : 3 ^ 1 ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hkpos
  have hfin := fin (k % 120) (Nat.mod_lt _ (by norm_num))
  rcases hfin with h | h | ⟨p, hp, hv⟩
  · omega
  · omega
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact kill k 5 (by norm_num) (by norm_num) (by omega) hv hA hB
    · exact kill k 7 (by norm_num) (by norm_num) (by omega) hv hA hB
    · exact kill k 11 (by norm_num) (by norm_num) (by omega) hv hA hB
    · exact kill k 41 (by norm_num) (by norm_num) (by omega) hv hA hB

end OMA.R_oeis_a387197_R1
