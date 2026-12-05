import OMAStatements.S_oeis_a033919
import Mathlib

/-!
Reduction oeis-a033919.R1 of A033919 (dual Sierpinski problem).

Proved here: the covering argument, so `78557 + 2^m` is never prime, and with it the whole
`IsLeast` conjunct follows from the first conjunct. Put `L = 3 · 5 · 7 · 13 · 19 · 37 · 73`.
Then `2^36 ≡ 1 (mod L)`, so `78557 + 2^m ≡ 78557 + 2^(m % 36) (mod L)`, and for each
`r < 36` one of these seven primes divides `78557 + 2^r` (one kernel computation). Since
`78557 + 2^m > 73`, it has a proper prime factor.

Left open: the dual Sierpinski conjecture itself, that every odd `k < 78557` has a prime
`k + 2^m`, split by `k mod 4` as H1 and H2.
-/

namespace OMA.R_oeis_a033919_R1

/-- Odd `k < 78557` with `k ≡ 1 (mod 4)` have a prime `k + 2^m`. -/
def H1 : Prop :=
  ∀ k : ℕ, k % 4 = 1 → k < 78557 → ∃ m : ℕ, (k + 2 ^ m).Prime

/-- Odd `k < 78557` with `k ≡ 3 (mod 4)` have a prime `k + 2^m`. -/
def H2 : Prop :=
  ∀ k : ℕ, k % 4 = 3 → k < 78557 → ∃ m : ℕ, (k + 2 ^ m).Prime

/-- For each `r < 36` a prime `q ∣ L` divides `78557 + 2^r`. -/
theorem cover : (List.range 36).all
    (fun r => ([3, 5, 7, 13, 19, 37, 73] : List ℕ).any (fun q =>
      (78557 + 2 ^ r) % q == 0 && 70050435 % q == 0 && decide (1 < q) && decide (q < 78557)))
      = true := by
  decide +kernel

lemma pow_mod_L (m : ℕ) : 2 ^ m ≡ 2 ^ (m % 36) [MOD 70050435] := by
  have h1 : 2 ^ 36 ≡ 1 [MOD 70050435] := by decide
  have h := (h1.pow (m / 36)).mul_right (2 ^ (m % 36))
  rw [one_pow, one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at h
  exact h

/-- The covering argument: `78557 + 2^m` is never prime. -/
theorem never_prime (m : ℕ) : ¬ (78557 + 2 ^ m).Prime := by
  have hr : m % 36 < 36 := Nat.mod_lt _ (by norm_num)
  have hc := List.all_eq_true.mp cover (m % 36) (List.mem_range.mpr hr)
  obtain ⟨q, -, hq⟩ := List.any_eq_true.mp hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hq
  obtain ⟨⟨⟨hcq, hLq⟩, hq1⟩, hq2⟩ := hq
  have hX : 78557 + 2 ^ m ≡ 78557 + 2 ^ (m % 36) [MOD 70050435] := (pow_mod_L m).add_left _
  have hXq := hX.of_dvd (Nat.dvd_of_mod_eq_zero hLq)
  have hdvd : q ∣ 78557 + 2 ^ m := by
    apply Nat.dvd_of_mod_eq_zero
    rw [hXq]
    exact hcq
  intro hp
  rcases hp.eq_one_or_self_of_dvd q hdvd with h | h
  · omega
  · have : 0 < 2 ^ m := by positivity
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a033919.main := by
  intro h1 h2
  have hall : ∀ k : ℕ, Odd k → k < 78557 → ∃ m : ℕ, (k + 2 ^ m).Prime := by
    intro k hk hlt
    obtain ⟨j, rfl⟩ := hk
    rcases (show (2 * j + 1) % 4 = 1 ∨ (2 * j + 1) % 4 = 3 by omega) with h | h
    · exact h1 _ h hlt
    · exact h2 _ h hlt
  refine ⟨hall, ⟨⟨⟨39278, by norm_num⟩, never_prime⟩, ?_⟩⟩
  rintro k ⟨hk, hnp⟩
  by_contra hlt
  obtain ⟨m, hm⟩ := hall k hk (by omega)
  exact hnp m hm

end OMA.R_oeis_a033919_R1
