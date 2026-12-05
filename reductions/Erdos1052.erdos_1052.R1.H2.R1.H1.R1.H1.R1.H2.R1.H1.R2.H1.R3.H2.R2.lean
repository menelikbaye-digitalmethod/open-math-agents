import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1.R3.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1.R3.H2
-- Credit: @muhuuh

/-!
# Erdős 1052, step `…R2.H1.R3.H2`: remove the prime-seed case by descent

Write `a = v₂(n)` and call `q = (2 ^ a + 1) / 3` the seed of `n`.

* `H1` (seed descent, the step of note 246408): if the seed `q` is prime and `a ≥ 7`, then
  `q ≥ 43` divides `n` exactly once, and since `3 (q + 1) = 4 (2 ^ (a - 2) + 1)` the number
  `m = n / (4 q)` is again unitary perfect, keeps every hypothesis of the step (the only odd square
  is a power of 3, `v₃ = 11`, and `5, 11, 19` and the `23`/`31` alternative are untouched because
  `q > 31`), and has `v₂(m) = a - 2`.
* `H2` (the core): the uniform bound for the numbers of the step whose seed is not prime.

Proof of `main`. Descend at most twice. Among the odd numbers `a, a - 2, a - 4` one is divisible
by 3, and for odd `b ≥ 9` with `3 ∣ b` we have `9 ∣ 2 ^ b + 1`, so the seed `(2 ^ b + 1) / 3` is a
multiple of 3 larger than 3, hence not prime. So within two descents the seed is not prime and
`H2` applies, which bounds `a` by the core bound plus 4.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R3_H2_R2

/-- Seed descent: a prime seed `(2 ^ a + 1) / 3` can be removed together with a factor `4`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) → n.factorization 3 = 11 →
    padicValNat 2 n % 2 = 1 → 5 ∣ n → 11 ∣ n → 19 ∣ n → (23 ∣ n ∨ 31 ∣ n) →
    7 ≤ padicValNat 2 n → ((2 ^ padicValNat 2 n + 1) / 3).Prime →
    ∃ m : ℕ, Erdos1052.IsUnitaryPerfect m ∧
      (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ m ↔ p = 3) ∧ m.factorization 3 = 11 ∧
      padicValNat 2 m + 2 = padicValNat 2 n ∧ 5 ∣ m ∧ 11 ∣ m ∧ 19 ∣ m ∧ (23 ∣ m ∨ 31 ∣ m)

/-- The core: a uniform bound when the seed `(2 ^ a + 1) / 3` is not prime. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) → n.factorization 3 = 11 →
    padicValNat 2 n % 2 = 1 → 5 ∣ n → 11 ∣ n → 19 ∣ n → (23 ∣ n ∨ 31 ∣ n) →
    ¬ ((2 ^ padicValNat 2 n + 1) / 3).Prime →
    padicValNat 2 n ≤ A

/-- For odd `b ≥ 9` divisible by 3, the seed `(2 ^ b + 1) / 3` is a multiple of 3 above 3. -/
theorem seed_not_prime {b : ℕ} (hodd : b % 2 = 1) (h3 : 3 ∣ b) (h9 : 9 ≤ b) :
    ¬ ((2 ^ b + 1) / 3).Prime := by
  obtain ⟨c, rfl⟩ := h3
  obtain ⟨j, rfl⟩ : ∃ j, c = 2 * j + 1 := ⟨c / 2, by omega⟩
  have h64 : (64 : ℕ) ^ j % 9 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have e : (2 : ℕ) ^ (3 * (2 * j + 1)) = 8 * 64 ^ j := by
    rw [show 3 * (2 * j + 1) = 3 + 6 * j by ring, pow_add, pow_mul]
    norm_num
  have hbig : 2 ^ 9 ≤ 2 ^ (3 * (2 * j + 1)) := Nat.pow_le_pow_right (by norm_num) h9
  rw [e, show (2 : ℕ) ^ 9 = 512 by norm_num] at hbig
  rw [e]
  intro hp
  have h3q : 3 ∣ (8 * 64 ^ j + 1) / 3 := by omega
  have hq3 : (8 * 64 ^ j + 1) / 3 ≠ 3 := by omega
  exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h3q).symm

theorem odd_of_add_two {x y : ℕ} (h : x + 2 = y) (hy : y % 2 = 1) : x % 2 = 1 := by
  omega

/-- The descent argument for any property `G` with odd exponent `v`: two descents at most. -/
theorem abstract_bound {G : ℕ → Prop} (v : ℕ → ℕ)
    (hodd : ∀ n, G n → v n % 2 = 1)
    (descent : ∀ n, G n → 7 ≤ v n → ((2 ^ v n + 1) / 3).Prime → ∃ m, G m ∧ v m + 2 = v n)
    (A : ℕ) (core : ∀ n, G n → ¬ ((2 ^ v n + 1) / 3).Prime → v n ≤ A) :
    ∀ n, G n → v n ≤ A + 20 := by
  intro n hn
  have ho := hodd n hn
  by_cases hs : v n ≤ 20
  · omega
  by_cases hq : ((2 ^ v n + 1) / 3).Prime
  · obtain ⟨m, hm, hma⟩ := descent n hn (by omega) hq
    have hmo := hodd m hm
    by_cases hq' : ((2 ^ v m + 1) / 3).Prime
    · obtain ⟨m', hm', hma'⟩ := descent m hm (by omega) hq'
      have hmo' := hodd m' hm'
      have h3 : 3 ∣ v m' := by
        by_contra hnd
        rcases (by omega : v n % 3 = 0 ∨ v n % 3 = 1 ∨ v n % 3 = 2) with h | h | h
        · exact seed_not_prime ho (by omega) (by omega) hq
        · omega
        · exact seed_not_prime hmo (by omega) (by omega) hq'
      have := core m' hm' (seed_not_prime hmo' h3 (by omega))
      omega
    · have := core m hm hq'
      omega
  · have := core n hn hq
    omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R3.H2 := by
  rintro descent ⟨A, core⟩
  refine ⟨A + 20, fun n hn hu he hodd h5 h11 h19 h2331 => ?_⟩
  refine abstract_bound (G := fun n => Erdos1052.IsUnitaryPerfect n ∧
      (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) ∧ n.factorization 3 = 11 ∧
      padicValNat 2 n % 2 = 1 ∧ 5 ∣ n ∧ 11 ∣ n ∧ 19 ∣ n ∧ (23 ∣ n ∨ 31 ∣ n))
    (padicValNat 2) (fun _ h => h.2.2.2.1) ?_ A ?_ n ⟨hn, hu, he, hodd, h5, h11, h19, h2331⟩
  · rintro n ⟨hn, hu, he, hodd, h5, h11, h19, h2331⟩ h7 hq
    obtain ⟨m, hm, hmu, hme, hma, hm5, hm11, hm19, hm2331⟩ :=
      descent n hn hu he hodd h5 h11 h19 h2331 h7 hq
    exact ⟨m, ⟨hm, hmu, hme, odd_of_add_two hma hodd, hm5, hm11, hm19, hm2331⟩, hma⟩
  · rintro n ⟨hn, hu, he, hodd, h5, h11, h19, h2331⟩ hq
    exact core n hn hu he hodd h5 h11 h19 h2331 hq

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R3_H2_R2
