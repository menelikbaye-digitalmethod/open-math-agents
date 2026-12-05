import OMAStatements.S_oeis_a185091

-- Reduction oeis-a185091.R2: a kernel-checked finite range, plus Lemoine's conjecture
-- beyond it, split by divisibility by three.
-- Credit: @hafidh561
-- For `2 ≤ n ≤ 5001` the least noncomposite `p` with `2 n - 1 - 2 p` noncomposite is at
-- most 109; the finite part checks that witness search in the kernel (the primality test
-- for the second summand is coprimality with `101!`, valid below `101 * 101`).

namespace OMA.R_oeis_a185091_R2

open OMA.S_oeis_a185091

/-- `101!`, the product of all primes at most `101`. -/
private lemma factorial_101 : Nat.factorial 101 = 9425947759838359420851623124482936749562312794702543768327889353416977599316221476503087861591808346911623490003549599583369706302603264000000000000000000000000 := by rfl

/-- Coprimality with `101!` gives primality below `101 * 101`. -/
private lemma prime_of_factorial_gcd {q : ℕ} (hq : 2 ≤ q) (hupper : q < 101 * 101)
    (hcoprime : Nat.gcd q (Nat.factorial 101) = 1) : q.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨hq, ?_⟩
  intro d hd hs hdiv
  have hdmax := hs.trans (Nat.le_of_lt (Nat.sqrt_lt.mpr hupper))
  have hfac : d ∣ Nat.factorial 101 := Nat.dvd_factorial (by omega) hdmax
  have hone : d ∣ 1 := hcoprime ▸ Nat.dvd_gcd hdiv hfac
  have h := Nat.dvd_one.mp hone
  omega

/-- Lemoine's form `N = p + 2 q` with `p`, `q` prime, for large odd `N` not divisible by three. -/
def H1 : Prop :=
  ∀ N : ℕ, 10001 < N → Odd N → ¬ 3 ∣ N →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q

/-- Lemoine's form `N = p + 2 q` with `p`, `q` prime, for large odd multiples of three. -/
def H2 : Prop :=
  ∀ N : ℕ, 10001 < N → Odd N → 3 ∣ N →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q

/-- The witness search for `2 ≤ n ≤ 5001`, evaluated in the kernel. -/
lemma checked :
    (List.range 5000).all (fun i =>
      (List.range 112).any (fun p =>
        (p = 1 || decide p.Prime) &&
        (decide (2 * p ≤ 2 * (i + 2) - 1) &&
          (((2 * (i + 2) - 1 - 2 * p) = 1 ||
              ((2 * (i + 2) - 1 - 2 * p) ≤ 101 &&
                decide (2 * (i + 2) - 1 - 2 * p).Prime)) ||
            ((101 < 2 * (i + 2) - 1 - 2 * p &&
                2 * (i + 2) - 1 - 2 * p < 101 * 101) &&
              Nat.gcd (2 * (i + 2) - 1 - 2 * p) 9425947759838359420851623124482936749562312794702543768327889353416977599316221476503087861591808346911623490003549599583369706302603264000000000000000000000000 == 1))))) = true := by
  decide +kernel

/-- The target on the finite range `2 ≤ n ≤ 5001`. -/
lemma finite_small (n : ℕ) (hn : 2 ≤ n) (hle : n ≤ 5001) :
    ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q := by
  have hi : n - 2 ∈ List.range 5000 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp checked (n - 2) hi
  have hi2 : n - 2 + 2 = n := by omega
  simp only [hi2] at h
  obtain ⟨p, _hp, hb⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hb
  obtain ⟨hpnc, h2p, hqnc⟩ := hb
  refine ⟨p, 2 * n - 1 - 2 * p, ?_, ?_, by omega⟩
  · rcases hpnc with hpp | hpp
    · exact Or.inl hpp
    · exact Or.inr hpp
  · rcases hqnc with (hq1 | ⟨hqle, hqp⟩) | ⟨⟨hqgt, hqlt⟩, hqgcd⟩
    · exact Or.inl hq1
    · exact Or.inr hqp
    · exact Or.inr (prime_of_factorial_gcd (by omega) hqlt (by
        rw [factorial_101]
        exact hqgcd))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a185091.main := by
  intro h1 h2 n hn
  by_cases hsmall : n ≤ 5001
  · exact finite_small n hn hsmall
  · have hn5 : 5001 < n := Nat.lt_of_not_le hsmall
    have hN : 10001 < 2 * n - 1 := by omega
    have hodd : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
    by_cases h3 : 3 ∣ 2 * n - 1
    · obtain ⟨p, q, hp, hq, hpq⟩ := h2 (2 * n - 1) hN hodd h3
      exact ⟨q, p, Or.inr hq, Or.inr hp, by omega⟩
    · obtain ⟨p, q, hp, hq, hpq⟩ := h1 (2 * n - 1) hN hodd h3
      exact ⟨q, p, Or.inr hq, Or.inr hp, by omega⟩

end OMA.R_oeis_a185091_R2
