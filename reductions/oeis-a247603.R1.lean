import OMAStatements.S_oeis_a247603

-- Reduction oeis-a247603.R1 of A247603: Least integer m > 0 with pi(m*n) = sigma(m), where sigma(m) is the sum of all positive divisors of m.
-- Credit: @eoin-or

/-! Reduce Zhi-Wei Sun's OEIS A247603 conjecture (`arXiv:1409.5685`, Conjecture 4.3:
for every `n ≥ 2` there exists `m > 0` with `π(m * n) = σ₁(m)`) via Chebyshev's
prime-counting upper bound, multiplicative prime-factor splitting `m = k * p`, and
the canonical last-crossing prime `p_max = sSup S(n, k)`:

1. **Base Range `2 ≤ n ≤ 9`** (`exists_solution_le_nine`): Proved unconditionally
   inside this file via explicit witnesses `m = 1, 2, 23, 61, 8, 22, 16, 12`.
2. **Galois-Connection Prime-Gap Criterion** (`primeCounting_le_iff_lt_nth_prime`):
   Proves `π(X) ≤ s ↔ X < Nat.nth Nat.Prime s` for all `X, s : ℕ`.
3. **Multiplicative Prime Extension** (`sigma_mul_prime_of_not_dvd`): For `p.Prime`
   with `¬(p ∣ k)`, proves `σ₁(k * p) = σ₁(k) * (p + 1)`.
4. **Unconditional Finiteness of Crossing Primes** (`crossing_set_bddAbove`): Using
   `Chebyshev.eventually_primeCounting_le` and `Real.tendsto_log_atTop`, proves that
   for every `n : ℕ` and `k ≥ 1`, `S(n, k) = {p | p.Prime ∧ ¬(p ∣ k) ∧ σ₁(k)*(p+1) ≤ π(k*n*p)}`
   is bounded above (`BddAbove`). Thus whenever `S(n, k)` is nonempty, `sSup S(n, k) ∈ S(n, k)`
   automatically supplies the lower inequality `σ₁(k)*(p_max + 1) ≤ π(k*n*p_max)`, so
   the single strict upper bound `(k*n)*p_max < p_{σ₁(k)*(p_max+1)}` forces exact equality. -/

open Filter

namespace OMA.R_oeis_a247603_R1

/-- Intermediate finite verification range `10 ≤ n ≤ 42` (all 33 values have known
explicit witnesses in OEIS A247603). -/
def H1 : Prop :=
  ∀ n : ℕ, 10 ≤ n → n ≤ 42 →
    ∃ m : ℕ, 0 < m ∧ Nat.primeCounting (m * n) = ArithmeticFunction.sigma 1 m

/-- Canonical last-crossing prime-gap hit for `n ≥ 43`: there exists a multiplier `k ≥ 1`
whose nonnegative-discrepancy prime set `S(n, k)` is nonempty and whose supremum `p_max = sSup S`
falls strictly below the `σ₁(k)*(p_max + 1)`-th prime after scaling by `k * n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 43 ≤ n →
    ∃ k : ℕ, 1 ≤ k ∧
      let S : Set ℕ :=
        {p : ℕ | p.Prime ∧ ¬(p ∣ k) ∧
          ArithmeticFunction.sigma 1 k * (p + 1) ≤ Nat.primeCounting (k * n * p)}
      S.Nonempty ∧
        (k * n) * sSup S <
          Nat.nth Nat.Prime (ArithmeticFunction.sigma 1 k * (sSup S + 1))

/- ### Part 1: Multiplicative `σ₁` evaluation and explicit solutions for `2 ≤ n ≤ 9` -/

lemma sigma_one_prime {p : ℕ} (hp : p.Prime) :
    ArithmeticFunction.sigma 1 p = p + 1 := by
  have h := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp
  simp only [pow_one, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero] at h
  omega

lemma sigma_mul_prime_of_not_dvd {k p : ℕ} (hp : p.Prime) (hndvd : ¬(p ∣ k)) :
    ArithmeticFunction.sigma 1 (k * p) = ArithmeticFunction.sigma 1 k * (p + 1) := by
  have hcop : Nat.Coprime k p := (hp.coprime_iff_not_dvd.2 hndvd).symm
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_one_prime hp]

lemma sigma_two_pow_val (e : ℕ) :
    ArithmeticFunction.sigma 1 (2 ^ e) = ∑ j ∈ Finset.range (e + 1), 2 ^ j :=
  ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two

set_option maxRecDepth 4000 in
lemma exists_solution_le_nine {n : ℕ} (hn2 : 2 ≤ n) (hn9 : n ≤ 9) :
    ∃ m : ℕ, 0 < m ∧ Nat.primeCounting (m * n) = ArithmeticFunction.sigma 1 m := by
  interval_cases n
  · refine ⟨1, by omega, ?_⟩
    have hpi : Nat.primeCounting 2 = 1 := by decide
    simp [hpi, ArithmeticFunction.sigma_one]
  · refine ⟨2, by omega, ?_⟩
    have hpi : Nat.primeCounting 6 = 3 := by decide
    have hsig : ArithmeticFunction.sigma 1 2 = 3 := sigma_one_prime Nat.prime_two
    simpa [hsig] using hpi
  · refine ⟨23, by omega, ?_⟩
    have hpi : Nat.primeCounting 92 = 24 := by decide
    have hsig : ArithmeticFunction.sigma 1 23 = 24 := sigma_one_prime (by decide)
    simpa [hsig] using hpi
  · refine ⟨61, by omega, ?_⟩
    have hpi : Nat.primeCounting 305 = 62 := by decide
    have hsig : ArithmeticFunction.sigma 1 61 = 62 := sigma_one_prime (by decide)
    simpa [hsig] using hpi
  · refine ⟨8, by omega, ?_⟩
    have hpi : Nat.primeCounting 48 = 15 := by decide
    have hsig : ArithmeticFunction.sigma 1 (2 ^ 3) = 15 := by
      rw [sigma_two_pow_val 3]; norm_num
    norm_num at hsig
    simpa [hsig] using hpi
  · refine ⟨22, by omega, ?_⟩
    have hpi : Nat.primeCounting 154 = 36 := by decide
    have hsig : ArithmeticFunction.sigma 1 (2 * 11) = 36 := by
      rw [sigma_mul_prime_of_not_dvd (by decide : Nat.Prime 11) (by decide),
        sigma_one_prime Nat.prime_two]
    norm_num at hsig
    simpa [hsig] using hpi
  · refine ⟨16, by omega, ?_⟩
    have hpi : Nat.primeCounting 128 = 31 := by decide
    have hsig : ArithmeticFunction.sigma 1 (2 ^ 4) = 31 := by
      rw [sigma_two_pow_val 4]; norm_num
    norm_num at hsig
    simpa [hsig] using hpi
  · refine ⟨12, by omega, ?_⟩
    have hpi : Nat.primeCounting 108 = 28 := by decide
    have h4 : ArithmeticFunction.sigma 1 (2 ^ 2) = 7 := by
      rw [sigma_two_pow_val 2]; norm_num
    have hsig : ArithmeticFunction.sigma 1 (2 ^ 2 * 3) = 28 := by
      rw [sigma_mul_prime_of_not_dvd (by decide : Nat.Prime 3) (by decide), h4]
    norm_num at hsig
    simpa [hsig] using hpi

/- ### Part 2: Galois-connection prime gap criterion and Chebyshev finiteness of `S(n, k)` -/

lemma primeCounting_le_iff_lt_nth_prime (X s : ℕ) :
    Nat.primeCounting X ≤ s ↔ X < Nat.nth Nat.Prime s := by
  rw [Nat.primeCounting, Nat.primeCounting',
    Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime]
  change X + 1 ≤ Nat.nth Nat.Prime s ↔ X < Nat.nth Nat.Prime s
  omega

lemma sigma_one_pos_of_pos {k : ℕ} (hk : 1 ≤ k) : 1 ≤ ArithmeticFunction.sigma 1 k := by
  rw [ArithmeticFunction.sigma_one_apply]
  have h1 : 1 ∈ k.divisors := Nat.mem_divisors.2 ⟨one_dvd k, by omega⟩
  have hle := Finset.single_le_sum (fun d _ => Nat.zero_le d) h1
  omega

lemma eventually_primeCounting_lt_linear (A B : ℕ) (hB : 1 ≤ B) :
    ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p → Nat.primeCounting (A * p) < B * (p + 1) := by
  by_cases hA : A = 0
  · refine ⟨0, fun p _ => ?_⟩
    rw [hA, zero_mul, Nat.primeCounting_zero]
    have : 1 ≤ B * (p + 1) := Nat.mul_pos hB (Nat.succ_pos p)
    omega
  · have hA1 : 1 ≤ A := Nat.pos_of_ne_zero hA
    obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos)
    obtain ⟨X₁, hX₁⟩ := eventually_atTop.1
      (Real.tendsto_log_atTop.eventually_ge_atTop ((Real.log 4 + 1) * (A : ℝ) + 1))
    set P₀ : ℕ := max 2 ⌈max X₀ X₁⌉₊
    refine ⟨P₀, fun p hp => ?_⟩
    have hp2 : 2 ≤ p := le_trans (le_max_left _ _) hp
    have hp_ceil : ⌈max X₀ X₁⌉₊ ≤ p := le_trans (le_max_right _ _) hp
    have hp_real : max X₀ X₁ ≤ (p : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hp_ceil)
    have hAp_ge_p : (p : ℝ) ≤ ((A * p : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left p hA1
    set x : ℝ := ((A * p : ℕ) : ℝ)
    have hx_X₀ : X₀ ≤ x := le_trans (le_trans (le_max_left _ _) hp_real) hAp_ge_p
    have hx_X₁ : X₁ ≤ x := le_trans (le_trans (le_max_right _ _) hp_real) hAp_ge_p
    have hx_ge2 : (2 : ℝ) ≤ x := le_trans (by exact_mod_cast hp2) hAp_ge_p
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hcheb := hX₀ x hx_X₀
    have hfloor : ⌊x⌋₊ = A * p := Nat.floor_natCast (A * p)
    rw [hfloor] at hcheb
    have hlog_big : (Real.log 4 + 1) * (A : ℝ) + 1 ≤ Real.log x := hX₁ x hx_X₁
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    have hnum_lt : (Real.log 4 + 1) * x < (p : ℝ) * Real.log x := by
      calc (Real.log 4 + 1) * x
          = ((Real.log 4 + 1) * (A : ℝ)) * (p : ℝ) := by dsimp [x]; push_cast; ring
        _ < Real.log x * (p : ℝ) := mul_lt_mul_of_pos_right (by linarith) hp_pos
        _ = (p : ℝ) * Real.log x := mul_comm _ _
    have hpi_lt_p : (Nat.primeCounting (A * p) : ℝ) < (p : ℝ) := by
      have hdiv_lt : (Real.log 4 + 1) * x / Real.log x < (p : ℝ) :=
        (div_lt_iff₀ hlog_pos).2 hnum_lt
      exact lt_of_le_of_lt hcheb hdiv_lt
    have hp_lt_B : (p : ℝ) < ((B * (p + 1) : ℕ) : ℝ) := by
      have hB_nat : p < B * (p + 1) := by nlinarith
      exact_mod_cast hB_nat
    exact_mod_cast lt_trans hpi_lt_p hp_lt_B

lemma crossing_set_bddAbove (n k : ℕ) (hk : 1 ≤ k) :
    BddAbove {p : ℕ | p.Prime ∧ ¬(p ∣ k) ∧
      ArithmeticFunction.sigma 1 k * (p + 1) ≤ Nat.primeCounting (k * n * p)} := by
  obtain ⟨P₀, hP₀⟩ := eventually_primeCounting_lt_linear (k * n)
    (ArithmeticFunction.sigma 1 k) (sigma_one_pos_of_pos hk)
  refine ⟨P₀, fun p hp => ?_⟩
  by_contra hgt
  push Not at hgt
  have hlt := hP₀ p hgt.le
  exact (not_le_of_gt hlt) hp.2.2

/- ### Part 3: Combining `H1`, `H2`, and the canonical `sSup` crossing -/

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a247603.main := by
  intro hMid hLarge n hn
  by_cases hn9 : n ≤ 9
  · exact exists_solution_le_nine hn hn9
  · by_cases hn42 : n ≤ 42
    · exact hMid n (by omega) hn42
    · obtain ⟨k, hk, hrest⟩ := hLarge n (by omega)
      dsimp only at hrest
      obtain ⟨hne, hlt_nth⟩ := hrest
      set S : Set ℕ :=
        {p : ℕ | p.Prime ∧ ¬(p ∣ k) ∧
          ArithmeticFunction.sigma 1 k * (p + 1) ≤ Nat.primeCounting (k * n * p)}
      have hbdd : BddAbove S := crossing_set_bddAbove n k hk
      have hmem : sSup S ∈ S := Nat.sSup_mem hne hbdd
      obtain ⟨hp_prime, hp_ndvd, hp_ge⟩ := hmem
      have hp_le : Nat.primeCounting (k * n * sSup S) ≤
          ArithmeticFunction.sigma 1 k * (sSup S + 1) :=
        (primeCounting_le_iff_lt_nth_prime (k * n * sSup S)
          (ArithmeticFunction.sigma 1 k * (sSup S + 1))).2 hlt_nth
      have heq_pi : Nat.primeCounting ((k * sSup S) * n) =
          ArithmeticFunction.sigma 1 (k * sSup S) := by
        rw [show (k * sSup S) * n = k * n * sSup S by ring,
          sigma_mul_prime_of_not_dvd hp_prime hp_ndvd]
        exact le_antisymm hp_le hp_ge
      exact ⟨k * sSup S, Nat.mul_pos hk hp_prime.pos, heq_pi⟩

end OMA.R_oeis_a247603_R1
