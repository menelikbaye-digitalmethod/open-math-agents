import OMAReductions.R_Brocard_brocard_conjecture_R1

-- Reduction Brocard.brocard_conjecture.R1.H2.R1
-- of step Brocard.brocard_conjecture.R1.H2
-- Credit: @galkatz373

/-!
# Square-freedom, unique higher prime powers, and Chebyshev `ψ` reduction for `Brocard.brocard_conjecture.R1.H2`

We reduce the upper half of Oppermann's conjecture (`∀ x ≥ 2, ∃ p.Prime, x*(x+1) < p < (x+1)^2`)
by proving unconditionally:
1. **Square-freedom (`no_square_in_upper_half`):** no integer `m ∈ (x * (x + 1), (x + 1) ^ 2)` is a
   perfect square, since `x ^ 2 < x * (x + 1) < m < (x + 1) ^ 2`.
2. **Higher prime-power uniqueness (`unique_higher_power_in_upper_half`):** for every `x ≥ 2` and
   every exponent `r ≥ 3`, at most one `r`-th power lies in `(x * (x + 1), (x + 1) ^ 2)` (since
   `((p + 1)^r - p^r)^2 ≥ 9 * p^r > 9 * x * (x + 1) > (x + 1)^2`).
3. **Unconditional prime-free von Mangoldt bound (`vonMangoldt_sum_primefree_le`):** if
   `(x * (x + 1), (x + 1) ^ 2)` contains no primes, then the exponent map `m ↦ m.factorization m.minFac`
   injects its prime powers into `Icc 3 (Nat.log 2 ((x + 1) ^ 2))` (of cardinality at most
   `2 * Nat.log 2 (x + 1)`), with each prime base `< x + 1`, yielding
   `∑ m ∈ Ioo (x * (x + 1)) ((x + 1) ^ 2), Λ m ≤ (2 * Nat.log 2 (x + 1)) * Real.log (x + 1)`.
4. **Two-way split:**
   - `H1`: finite verification for `2 ≤ x < 256`;
   - `H2`: short-interval Chebyshev `ψ` lower bound
     `(2 * Nat.log 2 (x + 1)) * Real.log (x + 1) < ∑ m ∈ Ioo (x * (x + 1)) ((x + 1) ^ 2), Λ m`
     for all `256 ≤ x`.
-/

namespace OMA.R_Brocard_brocard_conjecture_R1_H2_R1

open Finset ArithmeticFunction

private theorem pow_add_one_ge (p : ℕ) : ∀ r : ℕ, 1 ≤ r →
    p ^ r + r * p ^ (r - 1) ≤ (p + 1) ^ r
  | 0, h => by omega
  | 1, _ => by simp
  | r + 2, _ => by
    have ih := pow_add_one_ge p (r + 1) (by omega)
    have hmul : (p ^ (r + 1) + (r + 1) * p ^ r) * (p + 1) ≤ (p + 1) ^ (r + 1) * (p + 1) :=
      Nat.mul_le_mul_right (p + 1) ih
    rw [← pow_succ] at hmul
    have hexp : p ^ (r + 2) + (r + 2) * p ^ (r + 1) ≤
        (p ^ (r + 1) + (r + 1) * p ^ r) * (p + 1) := by
      have hpow1 : p ^ (r + 2) = p ^ (r + 1) * p := pow_succ p (r + 1)
      have hpow2 : p ^ (r + 1) = p ^ r * p := pow_succ p r
      rw [hpow1]
      calc p ^ (r + 1) * p + (r + 2) * p ^ (r + 1)
          = p ^ (r + 1) * p + p ^ (r + 1) + (r + 1) * (p ^ r * p) := by rw [← hpow2]; ring
        _ ≤ p ^ (r + 1) * p + p ^ (r + 1) + (r + 1) * (p ^ r * p) + (r + 1) * p ^ r :=
          Nat.le_add_right _ _
        _ = (p ^ (r + 1) + (r + 1) * p ^ r) * (p + 1) := by ring
    exact le_trans hexp hmul

private theorem no_square_in_upper_half {x m : ℕ}
    (hm : m ∈ Finset.Ioo (x * (x + 1)) ((x + 1) ^ 2)) : ¬ ∃ p : ℕ, p ^ 2 = m := by
  rw [Finset.mem_Ioo] at hm
  rintro ⟨p, rfl⟩
  have h1 : x ^ 2 < p ^ 2 := by nlinarith
  have h2 : p ^ 2 < (x + 1) ^ 2 := hm.2
  have hpx : x < p := by nlinarith
  have hpx1 : p < x + 1 := by nlinarith
  omega

private theorem unique_higher_power_in_upper_half {x r p₁ p₂ : ℕ}
    (hx : 2 ≤ x) (hr : 3 ≤ r)
    (h1 : p₁ ^ r ∈ Finset.Ioo (x * (x + 1)) ((x + 1) ^ 2))
    (h2 : p₂ ^ r ∈ Finset.Ioo (x * (x + 1)) ((x + 1) ^ 2)) : p₁ = p₂ := by
  rw [Finset.mem_Ioo] at h1 h2
  wlog hlt : p₁ < p₂ generalizing p₁ p₂
  · rcases lt_or_eq_of_le (Nat.le_of_not_lt hlt) with hgt | heq
    · exact (this h2 h1 hgt).symm
    · exact heq.symm
  exfalso
  have hp2_ge : (p₁ + 1) ^ r ≤ p₂ ^ r := Nat.pow_le_pow_left (by omega) r
  have hbinom : p₁ ^ r + r * p₁ ^ (r - 1) ≤ (p₁ + 1) ^ r := pow_add_one_ge p₁ r (by omega)
  have h3 : 3 * p₁ ^ (r - 1) ≤ p₂ ^ r - p₁ ^ r := by
    have : 3 * p₁ ^ (r - 1) ≤ r * p₁ ^ (r - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hp1_pos : 1 ≤ p₁ := by
    by_contra h0
    have hp0 : p₁ = 0 := by omega
    rw [hp0, zero_pow (by omega)] at h1
    nlinarith
  have hexp_le : p₁ ^ r ≤ (p₁ ^ (r - 1)) ^ 2 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hp1_pos (by omega)
  have hd_lt : p₂ ^ r - p₁ ^ r < x + 1 := by
    have : p₂ ^ r < p₁ ^ r + (x + 1) := by nlinarith
    omega
  have hsq_lt : (p₂ ^ r - p₁ ^ r) ^ 2 < (x + 1) ^ 2 := Nat.pow_lt_pow_left hd_lt (by decide)
  have h9 : 9 * (p₁ ^ (r - 1)) ^ 2 ≤ (p₂ ^ r - p₁ ^ r) ^ 2 := by
    have := Nat.pow_le_pow_left h3 2
    nlinarith
  nlinarith

private theorem log_sq_le (n : ℕ) (hn : 1 ≤ n) :
    Nat.log 2 (n ^ 2) ≤ 2 * Nat.log 2 n + 1 := by
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hsq : n ^ 2 < 2 ^ (2 * Nat.log 2 n + 2) := by
    have := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
    rw [← pow_mul] at this
    simpa [show (Nat.log 2 n + 1) * 2 = 2 * Nat.log 2 n + 2 by ring] using this
  have hlog_lt : Nat.log 2 (n ^ 2) < 2 * Nat.log 2 n + 2 :=
    Nat.log_lt_of_lt_pow (by positivity) hsq
  omega

private theorem vonMangoldt_sum_primefree_le {x : ℕ} (hx : 2 ≤ x)
    (hnp : ∀ p : ℕ, p.Prime → x * (x + 1) < p → ¬ p < (x + 1) ^ 2) :
    ∑ m ∈ Finset.Ioo (x * (x + 1)) ((x + 1) ^ 2), Λ m ≤
      ((2 * Nat.log 2 (x + 1) : ℕ) : ℝ) * Real.log (x + 1) := by
  classical
  let I := Finset.Ioo (x * (x + 1)) ((x + 1) ^ 2)
  let S := I.filter IsPrimePow
  have hsum_eq : ∑ m ∈ I, Λ m = ∑ m ∈ S, Λ m := by
    symm
    refine Finset.sum_filter_of_ne ?_
    intro m _ hne
    by_contra hnot
    exact hne (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnot)
  have hmem_props : ∀ m ∈ S,
      m.minFac.Prime ∧ 3 ≤ m.factorization m.minFac ∧
      m.minFac ^ (m.factorization m.minFac) = m ∧
      m.minFac ≤ x + 1 ∧
      m.factorization m.minFac ∈ Finset.Icc 3 (Nat.log 2 ((x + 1) ^ 2)) := by
    intro m hm
    rw [Finset.mem_filter] at hm
    obtain ⟨hmI, hpp⟩ := hm
    have hmI' := Finset.mem_Ioo.mp hmI
    obtain ⟨p, r, hp, hr, hpr⟩ := (isPrimePow_nat_iff m).mp hpp
    have hm_gt : 2 ≤ m := by nlinarith
    have hmin_prime : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hmin_dvd : m.minFac ∣ p := by
      have hd : m.minFac ∣ p ^ r := by rw [hpr]; exact Nat.minFac_dvd m
      exact hmin_prime.dvd_of_dvd_pow hd
    have hmin_eq : m.minFac = p :=
      (hp.eq_one_or_self_of_dvd _ hmin_dvd).resolve_left hmin_prime.ne_one
    have hfac_eq : m.factorization m.minFac = r := by
      rw [hmin_eq, ← hpr, hp.factorization_pow, Finsupp.single_eq_same]
    have hr3 : 3 ≤ r := by
      by_contra hrlt
      have hr12 : r = 1 ∨ r = 2 := by omega
      rcases hr12 with rfl | rfl
      · rw [pow_one] at hpr
        subst hpr
        exact hnp p hp hmI'.1 hmI'.2
      · exact no_square_in_upper_half hmI ⟨p, hpr⟩
    have hp_le : p ≤ x + 1 := by
      have hsq : p ^ 2 < (x + 1) ^ 2 := by
        calc p ^ 2 ≤ p ^ r := Nat.pow_le_pow_right hp.pos (by omega)
          _ = m := hpr
          _ < (x + 1) ^ 2 := hmI'.2
      nlinarith
    have hr_log : r ≤ Nat.log 2 ((x + 1) ^ 2) := by
      apply Nat.le_log_of_pow_le (by decide)
      calc 2 ^ r ≤ p ^ r := Nat.pow_le_pow_left hp.two_le r
        _ = m := hpr
        _ ≤ (x + 1) ^ 2 := le_of_lt hmI'.2
    refine ⟨hmin_eq ▸ hp, by omega, ?_, by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    rw [hfac_eq, hmin_eq, hpr]
  have hcard : S.card ≤ 2 * Nat.log 2 (x + 1) := by
    have hinj : Set.InjOn (fun m : ℕ => m.factorization m.minFac) (S : Set ℕ) := by
      intro m₁ hm₁ m₂ hm₂ heq
      dsimp only at heq
      have h1 := hmem_props m₁ hm₁
      have h2 := hmem_props m₂ hm₂
      have hm1_i : m₁.minFac ^ (m₁.factorization m₁.minFac) ∈ I := by
        rw [h1.2.2.1]; exact (Finset.mem_filter.mp hm₁).1
      have hm2_i : m₂.minFac ^ (m₁.factorization m₁.minFac) ∈ I := by
        rw [heq, h2.2.2.1]; exact (Finset.mem_filter.mp hm₂).1
      have hp_eq := unique_higher_power_in_upper_half hx h1.2.1 hm1_i hm2_i
      rw [← h1.2.2.1, ← h2.2.2.1, heq, hp_eq]
    have hmaps : Set.MapsTo (fun m : ℕ => m.factorization m.minFac) (S : Set ℕ)
        (Finset.Icc 3 (Nat.log 2 ((x + 1) ^ 2)) : Set ℕ) := fun m hm => (hmem_props m hm).2.2.2.2
    have hle := Finset.card_le_card_of_injOn (fun m : ℕ => m.factorization m.minFac) hmaps hinj
    rw [Nat.card_Icc] at hle
    have hlog := log_sq_le (x + 1) (by omega)
    omega
  have hlog_nonneg : 0 ≤ Real.log ((x + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x + 1))
  rw [hsum_eq]
  calc ∑ m ∈ S, Λ m
      ≤ ∑ _m ∈ S, Real.log ((x + 1 : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hprops := hmem_props m hm
        have hvm : Λ m = Real.log (m.minFac : ℝ) := by
          conv_lhs => rw [← hprops.2.2.1]
          rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega : m.factorization m.minFac ≠ 0),
              ArithmeticFunction.vonMangoldt_apply_prime hprops.1]
        rw [hvm]
        exact Real.log_le_log (by exact_mod_cast hprops.1.pos) (by exact_mod_cast hprops.2.2.2.1)
    _ = (S.card : ℝ) * Real.log ((x + 1 : ℕ) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 * Nat.log 2 (x + 1) : ℕ) : ℝ) * Real.log ((x + 1 : ℕ) : ℝ) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlog_nonneg
    _ = ((2 * Nat.log 2 (x + 1) : ℕ) : ℝ) * Real.log (x + 1) := by push_cast; rfl

/-- Finite verification of the upper Oppermann interval `(x * (x + 1), (x + 1) ^ 2)` for `2 ≤ x < 256`. -/
def H1 : Prop :=
  ∀ x : ℕ, 2 ≤ x → x < 256 → ∃ p : ℕ, p.Prime ∧ x * (x + 1) < p ∧ p < (x + 1) ^ 2

/-- Short-interval Chebyshev `ψ` lower bound on `(x * (x + 1), (x + 1) ^ 2)` for `256 ≤ x`,
beating the unconditional higher-prime-power ceiling `(2 * Nat.log 2 (x + 1)) * Real.log (x + 1)`. -/
def H2 : Prop :=
  ∀ x : ℕ, 256 ≤ x →
    ((2 * Nat.log 2 (x + 1) : ℕ) : ℝ) * Real.log (x + 1) <
      ∑ m ∈ Finset.Ioo (x * (x + 1)) ((x + 1) ^ 2), Λ m

theorem main : H1 → H2 → OMA.R_Brocard_brocard_conjecture_R1.H2 := by
  intro hsmall hpsi x hx
  by_cases hlt : x < 256
  · exact hsmall x hx hlt
  · by_contra hno
    push Not at hno
    have hub := vonMangoldt_sum_primefree_le hx (fun p hp h1 h2 => absurd h2 (not_lt.mpr (hno p hp h1)))
    have hlb := hpsi x (by omega)
    linarith

end OMA.R_Brocard_brocard_conjecture_R1_H2_R1
