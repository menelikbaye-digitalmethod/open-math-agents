import FormalConjectures.Wikipedia.EllipticDivisibilitySequence
import Mathlib

/-!
A fixed eightfold descent for Silverman's primitive divisor theorem.
Write Q(n) = x(P) - x(nP) as the adjacent-term Ward quotient. At n = 8m+r,
the pole of x([8]T+rP) has order two at each preimage of infinity.
The geometric input describes those poles using finitely many real algebraic
abscissas. Roth at exponent three then costs at most six times the height at m.
On the quadratic scale this is 6/64, whereas the elementary old-divisor bound
uses at most 3/4. This gives a strict gap without a limiting local-height formula.

Credit: @kasugano-haluka. The reciprocal-square estimate is from the merged R1.
The rational-height calculation follows @saphitv in PR #113407.
The EDS coordinate identity is available in the proof of R1.H2.R1.H2.
The repository's proof of Constant7a.irrationalityExponent_of_algebraic contains
the Roth theorem used by the last step (take the set of finite places empty).
-/

namespace OMA.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R3

open EllipticDivisibilitySequence Filter Finset Real

/-- Bound the contribution of denominator primes already seen at an earlier
positive index by the denominator sizes at the shorter division indices. -/
def H1 : Prop := ∀ W : ℤ → ℤ, IsNonsingularEDS W →
  (∀ i : ℤ, i ≠ 0 → W i ≠ 0) →
  let Q (n : ℕ) := Rat.divInt (W ((n : ℤ) + 1) * W ((n : ℤ) - 1)) (W (n : ℤ) ^ 2)
  ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 2 ≤ n →
    let d := (Q n).den
    let earlier := ∏ k ∈ Ico 1 n, (W (k : ℤ)).natAbs
    (∑ p ∈ d.primeFactors.filter (fun p => p ∣ earlier),
        (d.factorization p : ℝ) * log p) ≤
      B * n + ∑ j ∈ Icc 2 n, log (Q (n / j)).den

/-- Bounded difference between the global height and its positive quadratic
part along the orbit. Translation by the fixed abscissa changes height by O(1). -/
def H2 : Prop := ∀ W : ℤ → ℤ, IsNonsingularEDS W →
  (∀ i : ℤ, i ≠ 0 → W i ≠ 0) →
  let Q (n : ℕ) := Rat.divInt (W ((n : ℤ) + 1) * W ((n : ℤ) - 1)) (W (n : ℤ) ^ 2)
  ∃ c : ℝ, 0 < c ∧ ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ,
    |Height.logHeight₁ (Q n) - c * (n : ℝ)^2| ≤ D

/-- On each residue class modulo eight, archimedean growth can only come from
infinity or from a pole over a fixed algebraic abscissa at the divided index.
The inequality records the pole order, with no Diophantine estimate. -/
def H3 : Prop := ∀ W : ℤ → ℤ, IsNonsingularEDS W →
  (∀ i : ℤ, i ≠ 0 → W i ≠ 0) →
  let Q (n : ℕ) := Rat.divInt (W ((n : ℤ) + 1) * W ((n : ℤ) - 1)) (W (n : ℤ) ^ 2)
  ∃ T : Finset ℝ, (∀ a ∈ T, IsAlgebraic ℚ a) ∧ ∃ K : ℝ, 0 ≤ K ∧
    ∀ᶠ n : ℕ in atTop,
      let q := Q (n / 8)
      log (max 1 |(Q n : ℝ)|) ≤ K + log (max 1 |(q : ℝ)|) ∨
      ∃ a ∈ T, (q : ℝ) ≠ a ∧
        log (max 1 |(Q n : ℝ)|) ≤ K - 2 * log |(q : ℝ) - a|

/-- The exponent-three case of Roth's finiteness theorem over the rationals. -/
def H4 : Prop := ∀ a : ℝ, IsAlgebraic ℚ a →
  {q : ℚ | |(q : ℝ) - a| < 1 / (q.den : ℝ)^3}.Finite

/-- Exact decomposition of the rational height into real and denominator parts. -/
lemma height_parts (q : ℚ) :
    Height.logHeight₁ q = log (max 1 |(q : ℝ)|) + log (q.den : ℝ) := by
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hmax : 0 < max 1 |(q : ℝ)| := zero_lt_one.trans_le (le_max_left _ _)
  have prod : max 1 |(q : ℝ)| * q.den = max (q.den : ℝ) |(q.num : ℝ)| := by
    rw [max_mul_of_nonneg _ _ hd.le, one_mul, Rat.cast_def, abs_div, abs_of_pos hd,
      div_mul_cancel₀ _ hd.ne']
  rw [Rat.logHeight₁_eq_log_max, Nat.cast_max, Nat.cast_natAbs, Int.cast_abs,
    max_comm, ← prod, Real.log_mul hmax.ne' hd.ne']

lemma roth_bound (roth : H4) (T : Finset ℝ) (alg : ∀ a ∈ T, IsAlgebraic ℚ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ T, ∀ q : ℚ,
      -log |(q : ℝ) - a| ≤ C + 3 * log (q.den : ℝ) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨D, hD, hs⟩ := ih (fun b hb => alg b (mem_insert_of_mem hb))
    obtain ⟨M, hM⟩ := ((roth a (alg a (mem_insert_self ..))).image
      (fun q : ℚ => -log |(q : ℝ) - a|)).bddAbove
    refine ⟨max D M, hD.trans (le_max_left _ _), ?_⟩
    intro b hb q
    rcases mem_insert.mp hb with rfl | hb
    · by_cases ex : |(q : ℝ) - b| < 1 / (q.den : ℝ)^3
      · have hx := hM (Set.mem_image_of_mem _ ex)
        linarith [le_max_right D M, log_natCast_nonneg q.den]
      · have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
        have hx := Real.log_le_log (show 0 < 1 / (q.den : ℝ)^3 by positivity)
          (le_of_not_gt ex)
        rw [one_div, Real.log_inv, Real.log_pow] at hx
        norm_num at hx
        rw [Real.log_abs]
        linarith only [hx, hD.trans (le_max_left D M)]
    · exact (hs b hb q).trans (add_le_add (le_max_left D M) le_rfl)

/-- Telescoping from the second term leaves a uniform saving of one quarter. -/
lemma reciprocalSquares (n : ℕ) (hn : 2 ≤ n) :
    ∑ q ∈ Icc 2 n, 1/(q : ℝ)^2 ≤ 3/4 - 1/(n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ n+1)]
    have hp : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have step : 1/((n : ℝ)+1)^2 ≤ 1/(n : ℝ) - 1/((n : ℝ)+1) := by
      field_simp
      nlinarith
    push_cast
    linarith

lemma div_sq (n j : ℕ) (hj : 0 < j) :
    (↑(n/j) : ℝ)^2 ≤ (n : ℝ)^2 / (j : ℝ)^2 := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have h : (↑(n/j) : ℝ) ≤ (n : ℝ)/j := (le_div_iff₀ hj').mpr (by
    exact_mod_cast Nat.div_mul_le_self n j)
  simpa only [div_pow] using pow_le_pow_left₀ (by positivity : 0 ≤ (↑(n/j) : ℝ)) h 2

lemma quotient_sum (L : ℕ → ℝ) {c D : ℝ} (hc : 0 ≤ c) (hD : 0 ≤ D)
    (upper : ∀ m : ℕ, L m ≤ c * (m : ℝ)^2 + D) (n : ℕ) (hn : 2 ≤ n) :
    ∑ j ∈ Icc 2 n, L (n/j) ≤ c * (n : ℝ)^2 * (3/4) + n * D := by
  have each (j : ℕ) (hj : j ∈ Icc 2 n) :
      L (n/j) ≤ c * (n : ℝ)^2 * (1/(j : ℝ)^2) + D := by
    have h := mul_le_mul_of_nonneg_left (div_sq n j (by
      have := (mem_Icc.mp hj).1
      omega)) hc
    calc
      _ ≤ c * (↑(n/j) : ℝ)^2 + D := upper _
      _ ≤ c * ((n : ℝ)^2 / (j : ℝ)^2) + D := add_le_add h le_rfl
      _ = _ := by ring
  have hs := Finset.sum_le_sum each
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hs
  have weight := (reciprocalSquares n hn).trans (sub_le_self _ (by positivity))
  have count : (Icc 2 n).card ≤ n := by simp [Nat.card_Icc]
  exact hs.trans (add_le_add (mul_le_mul_of_nonneg_left weight (by positivity))
    (mul_le_mul_of_nonneg_right (by exact_mod_cast count) hD))

/-- Every prime in a reduced denominator divides the original squared
denominator. If no prime is new, the old part therefore has its full weight. -/
lemma old_mass {W : ℤ → ℤ} {n : ℕ} (q : ℚ) (hd : (q.den : ℤ) ∣ W n ^ 2)
    (none : ¬ HasPrimitivePrimeDivisor W n) :
    (∑ p ∈ q.den.primeFactors.filter
      (fun p => p ∣ ∏ k ∈ Ico 1 n, (W (k : ℤ)).natAbs),
        (q.den.factorization p : ℝ) * log p) = log q.den := by
  classical
  have allOld (p : ℕ) (hp : p ∈ q.den.primeFactors) :
      p ∣ ∏ k ∈ Ico 1 n, (W (k : ℤ)).natAbs := by
    have prime := Nat.prime_of_mem_primeFactors hp
    have pd : (p : ℤ) ∣ (q.den : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hp)
    have ppow : p ∣ (W (n : ℤ)).natAbs ^ 2 := by
      simpa only [Int.natAbs_pow] using Int.natCast_dvd.mp (pd.trans hd)
    have term := prime.dvd_of_dvd_pow ppow
    by_contra absent
    apply none
    refine ⟨p, prime, Int.natCast_dvd.mpr term, ?_⟩
    intro k hk hkn pk
    exact absent ((Int.natCast_dvd.mp pk).trans
      (Finset.dvd_prod_of_mem (fun j : ℕ => (W (j : ℤ)).natAbs) (mem_Ico.mpr ⟨hk, hkn⟩)))
  rw [Finset.filter_eq_self.mpr allOld, Real.log_nat_eq_sum_factorization q.den,
    Finsupp.sum, Nat.support_factorization]

/-- Combining the pole order and rational approximation exponent bounds the
real contribution at n by six times the global height at floor(n/8). -/
lemma arch_bound (Q : ℕ → ℚ) {c D K C : ℝ} {T : Finset ℝ}
    (hc : 0 ≤ c) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (height : ∀ n, |Height.logHeight₁ (Q n) - c * (n : ℝ)^2| ≤ D)
    (nearby : ∀ a ∈ T, ∀ q : ℚ, -log |(q : ℝ) - a| ≤ C + 3 * log (q.den : ℝ))
    (poles : ∀ᶠ n : ℕ in atTop,
      log (max 1 |(Q n : ℝ)|) ≤ K + log (max 1 |(Q (n/8) : ℝ)|) ∨
      ∃ a ∈ T, (Q (n/8) : ℝ) ≠ a ∧
        log (max 1 |(Q n : ℝ)|) ≤ K - 2 * log |(Q (n/8) : ℝ) - a|) :
    ∀ᶠ n : ℕ in atTop, log (max 1 |(Q n : ℝ)|) ≤
      (K + 2*C + 6*D) + (6/64) * c * (n : ℝ)^2 := by
  filter_upwards [poles] with n hn
  let m := n/8
  have hs := (abs_le.mp (height m)).2
  have parts := height_parts (Q m)
  have realNonneg := Real.log_nonneg (le_max_left 1 |(Q m : ℝ)|)
  have denNonneg := log_natCast_nonneg (Q m).den
  have scaled : c * (m : ℝ)^2 ≤ c * ((n : ℝ)^2/64) := by
    apply mul_le_mul_of_nonneg_left _ hc
    simpa only [m, Nat.cast_ofNat, show (8 : ℝ)^2 = 64 by norm_num] using div_sq n 8 (by decide)
  have scaleNonneg : 0 ≤ c * ((n : ℝ)^2/64) := by positivity
  change log (max 1 |(Q n : ℝ)|) ≤ K + log (max 1 |(Q m : ℝ)|) ∨
    ∃ a ∈ T, (Q m : ℝ) ≠ a ∧ log (max 1 |(Q n : ℝ)|) ≤ K - 2 * log |(Q m : ℝ) - a| at hn
  rcases hn with single | ⟨a, ha, _, near⟩
  · nlinarith only [single, hs, parts, denNonneg, scaled, scaleNonneg, hD, hC]
  · nlinarith only [near, nearby a ha (Q m), hs, parts, realNonneg, scaled]

/-- The 3/4 divisor cost and 6/64 real-place cost leave 5/32 of the positive
quadratic height, enough to absorb all the linear and constant errors. -/
lemma denominator_gap (Q : ℕ → ℚ) {B c D A : ℝ}
    (hc : 0 < c) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (height : ∀ n, |Height.logHeight₁ (Q n) - c * (n : ℝ)^2| ≤ D)
    (arch : ∀ᶠ n : ℕ in atTop,
      log (max 1 |(Q n : ℝ)|) ≤ A + (6/64) * c * (n : ℝ)^2) :
    ∀ᶠ n : ℕ in atTop,
      B*n + ∑ j ∈ Icc 2 n, log (Q (n/j)).den < log (Q n).den := by
  have upper (m : ℕ) : log (Q m).den ≤ c * (m : ℝ)^2 + D := by
    have h := (abs_le.mp (height m)).2
    rw [height_parts] at h
    linarith [Real.log_nonneg (le_max_left 1 |(Q m : ℝ)|)]
  have positive : 0 < 5*c/32 := by positivity
  obtain ⟨M, hM⟩ := exists_nat_gt ((B + 2*D + A)/(5*c/32))
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop 2, arch] with n hMn hn ha
  have npos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have start := (div_lt_iff₀ positive).mp (hM.trans_le (show (M : ℝ) ≤ n by exact_mod_cast hMn))
  have margin := mul_lt_mul_of_pos_right start npos
  have drift := mul_le_mul_of_nonneg_left n1 (add_nonneg hD hA)
  have sum := quotient_sum (fun j => log (Q j).den) hc.le hD upper n hn
  have low := (abs_le.mp (height n)).1
  rw [height_parts] at low
  nlinarith only [low, ha, sum, margin, drift]

theorem main : H1 → H2 → H3 → H4 → type_of% @EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors := by
  intro old global geom roth W hW hnz
  let Q (n : ℕ) := Rat.divInt (W ((n : ℤ) + 1) * W ((n : ℤ) - 1)) (W (n : ℤ) ^ 2)
  obtain ⟨B, _, balance⟩ := old W hW hnz
  obtain ⟨c, hc, D, hD, height⟩ := global W hW hnz
  obtain ⟨T, alg, K, hK, poles⟩ := geom W hW hnz
  obtain ⟨C, hC, nearby⟩ := roth_bound roth T alg
  have arch := arch_bound Q hc.le hD hC height nearby poles
  have gap := denominator_gap (B := B) Q hc hD (by positivity) height arch
  filter_upwards [eventually_ge_atTop 2, gap] with n hn hgap
  by_contra none
  have hd : ((Q n).den : ℤ) ∣ W (n : ℤ)^2 := Rat.den_dvd _ _
  have mass := old_mass (Q n) hd none
  exact (not_le_of_gt hgap) (mass ▸ balance n hn)

end OMA.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R3
