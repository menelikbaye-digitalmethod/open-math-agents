import OMAReductions.R_oeis_a109132_R1
import Mathlib

-- Credit: @manolosake
-- The computable Lucas checker is adapted from ehsanmok's checker.

namespace A109132Certificates

/-- Modular exponentiation by repeated squaring, with fuel; the fuel-free fallback is exact. -/
def modPow : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, e, m => a ^ e % m
  | f + 1, a, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then modPow f (a * a % m) (e / 2) m
    else a * modPow f (a * a % m) (e / 2) m % m

theorem modPow_eq (f a e m : ℕ) : modPow f a e m = a ^ e % m := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    simp only [modPow]
    split_ifs with h0 h2
    · subst h0; simp
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2; omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two, ← pow_mul,
        ← pow_succ']
      congr 2; omega

/-- The computable part of a Lucas (Pratt) certificate. -/
def checkLucas (p a : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  (L.map (fun qk => qk.1 ^ qk.2)).prod == p - 1 && modPow 400 a (p - 1) p == 1 &&
    L.all (fun qk => modPow 400 a ((p - 1) / qk.1) p != 1)

theorem primeFromLucas (p a : ℕ) (L : List (ℕ × ℕ)) (hc : checkLucas p a L = true) (hp : 1 < p)
    (hL : ∀ qk ∈ L, qk.1.Prime) : p.Prime := by
  simp only [checkLucas, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq,
    modPow_eq] at hc
  obtain ⟨⟨hprod, hpow⟩, hall⟩ := hc
  have h1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt hp
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, hpow, Nat.cast_one]
  · intro q hq hdvd heq
    rw [← hprod] at hdvd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    obtain ⟨qk, hqk, rfl⟩ := List.mem_map.mp hr
    have hq' : q = qk.1 := (Nat.prime_dvd_prime_iff_eq hq (hL qk hqk)).mp (hq.dvd_of_dvd_pow hqr)
    subst hq'
    apply hall qk hqk
    have h2 := (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / qk.1)) 1 p).mp
      (by rw [Nat.cast_pow, Nat.cast_one]; exact heq)
    rw [h1] at h2
    exact h2

private def firstPrime : ℕ := (77 : ℕ).factorial + 1

private def secondPrime : ℕ := (77 : ℕ).factorial / 3 + 1

private def firstPrimeFactors : List (ℕ × ℕ) := [
  (2, 73), (3, 35), (5, 18), (7, 12), (11, 7), (13, 5), (17, 4),
  (19, 4), (23, 3), (29, 2), (31, 2), (37, 2), (41, 1), (43, 1),
  (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem firstPrime_prime : firstPrime.Prime :=
  primeFromLucas firstPrime 89 firstPrimeFactors (by decide +kernel) (by decide)
    (by decide)

private def secondPrimeFactors : List (ℕ × ℕ) := [
  (2, 73), (3, 34), (5, 18), (7, 12), (11, 7), (13, 5), (17, 4),
  (19, 4), (23, 3), (29, 2), (31, 2), (37, 2), (41, 1), (43, 1),
  (47, 1), (53, 1), (59, 1), (61, 1), (67, 1), (71, 1), (73, 1)]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
private theorem secondPrime_prime : secondPrime.Prime :=
  primeFromLucas secondPrime 109 secondPrimeFactors (by decide +kernel) (by decide)
    (by decide)

end A109132Certificates

open A109132Certificates

theorem OMA.solution : OMA.R_oeis_a109132_R1.H1 := by
  change OMA.S_oeis_a109132.IsFactorialChenPrime firstPrime
  refine ⟨⟨firstPrime_prime, Or.inr ⟨3, secondPrime, by decide, secondPrime_prime, ?_⟩⟩, 77, rfl⟩
  decide
