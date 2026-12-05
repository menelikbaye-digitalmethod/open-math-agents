import OMAReductions.R_oeis_a000215_R2

-- Reduction oeis-a000215.R2.H1.R1 of step oeis-a000215.R2.H1 (F20 and F24 are composite).
-- Credit: @thepigeonslastflight
-- Proved here: the necessary half of Pepin's test. If F = 2^(2^n) + 1 is prime and n >= 1, then
-- F divides 3^((F - 1)/2) + 1. The proof uses Euler's criterion (legendreSym.eq_pow) and
-- quadratic reciprocity, with F = 1 mod 4 and F = 2 mod 3, so (3/F) = (F/3) = (2/3) = -1.
-- (Mathlib's pepin_primality is the other half, residue -1 implies prime.)
-- What remains is the two Pepin residues, as pure computations:
--   H1, F20: Young and Buell 1988;
--   H2, F24: Crandall, Mayer and Papadopoulos 1999.
-- No factor of either number is known, so a factor certificate as in R2 is not available.
-- Why neither fits the 30-minute kernel check (measured on the pinned toolchain):
--   one squaring modulo F20 with the 2^N + 1 shift reduction costs about 4.7 ms in the kernel
--     (3.6 ms in compiled code), so H1 needs about 82 minutes on one thread;
--   the kernel caches about 750 KB per squaring until the declaration ends, so the 2^20 squarings
--     cannot stay in one declaration;
--   intermediate checkpoints would be 1M-bit literals (262 KB in hex each), too large for the
--     file and hypothesis limits;
--   F24 is about 16 times larger in both size and number of squarings.

namespace OMA.R_oeis_a000215_R2_H1_R1

/-- The Pepin residue of F20 is not -1: F20 does not divide 3^((F20 - 1)/2) + 1. -/
def H1 : Prop := ¬ (2 ^ 2 ^ 20 + 1 ∣ 3 ^ 2 ^ (2 ^ 20 - 1) + 1)

/-- The Pepin residue of F24 is not -1: F24 does not divide 3^((F24 - 1)/2) + 1. -/
def H2 : Prop := ¬ (2 ^ 2 ^ 24 + 1 ∣ 3 ^ 2 ^ (2 ^ 24 - 1) + 1)

lemma fermat_half (n : ℕ) : (2 ^ 2 ^ n + 1) / 2 = 2 ^ (2 ^ n - 1) := by
  have h : 2 ^ 2 ^ n = 2 * 2 ^ (2 ^ n - 1) := by
    rw [← pow_succ']
    congr 1
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  omega

lemma fermat_mod_four (n : ℕ) (hn : 1 ≤ n) : (2 ^ 2 ^ n + 1) % 4 = 1 := by
  have h2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have : 4 ∣ 2 ^ 2 ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ∣ 2 ^ 2 ^ n := pow_dvd_pow 2 h2
  omega

lemma fermat_mod_three (n : ℕ) (hn : 1 ≤ n) : (2 ^ 2 ^ n + 1) % 3 = 2 := by
  have he : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [he, pow_mul]
  norm_num [Nat.add_mod, Nat.pow_mod]

/-- The necessary half of Pepin's test: a prime Fermat number F_n (n >= 1) divides
  3^((F_n - 1)/2) + 1. -/
theorem pepin_converse (n : ℕ) (hn : 1 ≤ n) (hp : (2 ^ 2 ^ n + 1).Prime) :
    2 ^ 2 ^ n + 1 ∣ 3 ^ 2 ^ (2 ^ n - 1) + 1 := by
  set p := 2 ^ 2 ^ n + 1 with hpdef
  have := Fact.mk hp
  have h4 : p % 4 = 1 := fermat_mod_four n hn
  have h3 : p % 3 = 2 := fermat_mod_three n hn
  have hrec : legendreSym 3 p = legendreSym p 3 :=
    legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 3) h4 (by decide)
  have hl3 : legendreSym 3 p = -1 := by
    rw [legendreSym.mod 3 (p : ℤ)]
    rw [show (p : ℤ) % ((3 : ℕ) : ℤ) = 2 by push_cast; omega]
    rw [legendreSym.at_two (by decide)]
    decide
  have hl : legendreSym p 3 = -1 := by rw [← hrec, hl3]
  have hpow := legendreSym.eq_pow p 3
  rw [hl, fermat_half n] at hpow
  have hz : ((3 ^ 2 ^ (2 ^ n - 1) + 1 : ℕ) : ZMod p) = 0 := by
    have h' : (3 : ZMod p) ^ 2 ^ (2 ^ n - 1) = -1 := by
      have := hpow.symm
      push_cast at this
      exact this
    push_cast
    rw [h']
    ring
  exact (ZMod.natCast_eq_zero_iff _ _).1 hz

theorem main : H1 → H2 → OMA.R_oeis_a000215_R2.H1 := by
  intro h1 h2
  exact ⟨fun hp => h1 (pepin_converse 20 (by norm_num) hp),
    fun hp => h2 (pepin_converse 24 (by norm_num) hp)⟩

end OMA.R_oeis_a000215_R2_H1_R1
