import OMAReductions.R_Erdos52_erdos_52_R3_H1_R1

-- Reduction Erdos52.erdos_52.R3.H1.R1.H3.R1 of Erdos52.erdos_52.R3.H1.R1.H3
-- Credit: @GiridhariPradeep, @sanchan

/-!
Erdős Problem 52, step R3.H1.R1.H3 (balanced super-`3 / 2` core for primitive positive natural
sets): unconditional discharge of small sets, prime sets, and low-energy sets, followed by the
multiplicative-versus-additive dominance split.

What this file proves unconditionally (zero extra axioms):
1. Super-`3 / 2` Bounded-Size Discharge (`bounded_card_super_three_halves`):
   When `A.card ≤ 16` and `(A.card : ℝ) ^ (3 / 2) < (A + A).card`, factoring
   `|A| ^ 2 = |A| ^ (1 / 2) * |A| ^ (3 / 2)` with `|A| ^ (1 / 2) ≤ 4` gives
   `(1 / 4) * (A.card : ℝ) ^ (2 - ε) ≤ max (A + A).card (A * A).card`.
2. Prime-Set Multiplicative Sidon Bound (`prime_set_mul_sidon_bound`):
   When every element of `A` is prime, unique prime factorization of semiprimes bounds every
   multiplicative fiber `{(x, y) ∈ A ×ˢ A | x * y = z}` by `{(p₁, q₁), (q₁, p₁)}` of size `≤ 2`,
   yielding `A.card ^ 2 ≤ 2 * (A * A).card` and
   `(1 / 2) * (A.card : ℝ) ^ (2 - ε) ≤ max (A + A).card (A * A).card`.
3. Cauchy–Schwarz Dual Low-Energy Converse (`low_addEnergy_bound` and `low_mulEnergy_bound`):
   Whenever `addEnergy A A ≤ |A| ^ (2 + ε)` or `mulEnergy A A ≤ |A| ^ (2 + ε)`, the Cauchy–Schwarz
   identities `|A| ^ 4 ≤ |A + A| * addEnergy A A` and `|A| ^ 4 ≤ |A * A| * mulEnergy A A`
   immediately yield `(A.card : ℝ) ^ (2 - ε) ≤ max (A + A).card (A * A).card` with constant `1`.

Remaining two-way split (`17 ≤ A.card`, `∃ a ∈ A, ¬ Nat.Prime a`, and both `addEnergy A A` and
`mulEnergy A A` strictly exceeding `|A| ^ (2 + ε)`):
* `H1`: Multiplicatively dominated balanced core (`(A + A).card ≤ (A * A).card`).
* `H2`: Additively dominated balanced core (`(A * A).card < (A + A).card`).
-/

open Finset
open scoped Pointwise

namespace OMA.R_Erdos52_erdos_52_R3_H1_R1_H3_R1

/-- Sets of size `A.card ≤ 16` in the super-`3 / 2` sumset regime satisfy the `1 / 4` bound. -/
private lemma bounded_card_super_three_halves {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (A : Finset ℕ) (hle16 : A.card ≤ 16)
    (hsum : (A.card : ℝ) ^ ((3 : ℝ) / 2) < ((A + A).card : ℝ)) :
    ((1 : ℝ) / 4) * (A.card : ℝ) ^ (2 - ε) ≤ (max (A + A).card (A * A).card : ℝ) := by
  by_cases hne : A.Nonempty
  · have hc_pos : 0 < A.card := card_pos.mpr hne
    have hx_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hc_pos
    have hx1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hc_pos
    have hx16 : (A.card : ℝ) ≤ 16 := by exact_mod_cast hle16
    have hexp : (A.card : ℝ) ^ (2 - ε) ≤ (A.card : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hsplit : (A.card : ℝ) ^ ((1 : ℝ) / 2) * (A.card : ℝ) ^ ((3 : ℝ) / 2) =
        (A.card : ℝ) ^ (2 : ℝ) := by
      rw [← Real.rpow_add hx_pos]
      norm_num
    have hsqrt16 : (16 : ℝ) ^ ((1 : ℝ) / 2) = 4 := by
      have h16 : (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h16, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    have hsqrt_le : (A.card : ℝ) ^ ((1 : ℝ) / 2) ≤ 4 := by
      rw [← hsqrt16]
      exact Real.rpow_le_rpow hx_pos.le hx16 (by norm_num)
    have hprod_le : (A.card : ℝ) ^ (2 : ℝ) ≤ 4 * ((A + A).card : ℝ) := by
      rw [← hsplit]
      have h1 : (A.card : ℝ) ^ ((1 : ℝ) / 2) * (A.card : ℝ) ^ ((3 : ℝ) / 2) ≤
          4 * (A.card : ℝ) ^ ((3 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hsqrt_le (Real.rpow_nonneg hx_pos.le _)
      linarith
    have hmax : ((A + A).card : ℝ) ≤ (max (A + A).card (A * A).card : ℝ) := by
      exact_mod_cast le_max_left (A + A).card (A * A).card
    linarith
  · rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    have h0 : (0 : ℝ) ^ (2 - ε) = 0 := Real.zero_rpow (by linarith)
    simp [h0]

/-- Every set of primes `A : Finset ℕ` has multiplicative fibers of size at most `2` and satisfies
`(1 / 2) * |A| ^ (2 - ε) ≤ max |A + A| |A * A|`. -/
private lemma prime_set_mul_sidon_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (A : Finset ℕ) (hprimes : ∀ p ∈ A, Nat.Prime p) :
    ((1 : ℝ) / 2) * (A.card : ℝ) ^ (2 - ε) ≤ (max (A + A).card (A * A).card : ℝ) := by
  have hcov : A ×ˢ A ⊆
      (A * A).biUnion (fun z => (A ×ˢ A).filter (fun q : ℕ × ℕ => q.1 * q.2 = z)) := by
    intro ⟨x, y⟩ hxy
    rw [mem_product] at hxy
    refine mem_biUnion.mpr ⟨x * y, mem_mul.mpr ⟨x, hxy.1, y, hxy.2, rfl⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_product.mpr hxy, rfl⟩
  have hfib : ∀ z ∈ A * A,
      ((A ×ˢ A).filter (fun q : ℕ × ℕ => q.1 * q.2 = z)).card ≤ 2 := by
    intro z hz
    rcases mem_mul.mp hz with ⟨p₁, hp₁, q₁, hq₁, rfl⟩
    have hsub : (A ×ˢ A).filter (fun q : ℕ × ℕ => q.1 * q.2 = p₁ * q₁) ⊆
        insert (p₁, q₁) {(q₁, p₁)} := by
      intro ⟨p₂, q₂⟩ hmem
      simp only [mem_filter, mem_product] at hmem
      rcases hmem with ⟨⟨hp₂, hq₂⟩, heq⟩
      have hpp₁ : Nat.Prime p₁ := hprimes p₁ hp₁
      have hpq₁ : Nat.Prime q₁ := hprimes q₁ hq₁
      have hpp₂ : Nat.Prime p₂ := hprimes p₂ hp₂
      have hdvd : p₂ ∣ p₁ * q₁ := ⟨q₂, heq.symm⟩
      rcases hpp₂.dvd_mul.mp hdvd with h21 | h2q
      · have hp_eq : p₂ = p₁ := (Nat.prime_dvd_prime_iff_eq hpp₂ hpp₁).mp h21
        subst hp_eq
        have hq_eq : q₂ = q₁ := Nat.eq_of_mul_eq_mul_left hpp₂.pos heq
        subst hq_eq
        simp
      · have hp_eq : p₂ = q₁ := (Nat.prime_dvd_prime_iff_eq hpp₂ hpq₁).mp h2q
        subst hp_eq
        have hq_eq : q₂ = p₁ := by
          apply Nat.eq_of_mul_eq_mul_left hpp₂.pos
          linarith
        subst hq_eq
        simp
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
  have hsq : A.card * A.card ≤ 2 * (A * A).card := by
    calc
      A.card * A.card = (A ×ˢ A).card := (card_product A A).symm
      _ ≤ ((A * A).biUnion (fun z => (A ×ˢ A).filter (fun q : ℕ × ℕ => q.1 * q.2 = z))).card :=
        card_le_card hcov
      _ ≤ ∑ z ∈ A * A, ((A ×ˢ A).filter (fun q : ℕ × ℕ => q.1 * q.2 = z)).card :=
        card_biUnion_le
      _ ≤ ∑ _z ∈ A * A, 2 := sum_le_sum hfib
      _ = 2 * (A * A).card := by
        rw [sum_const, smul_eq_mul, mul_comm]
  by_cases hne : A.Nonempty
  · have hc_pos : 1 ≤ A.card := card_pos.mpr hne
    have hc1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hc_pos
    have hexp : (A.card : ℝ) ^ (2 - ε) ≤ (A.card : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hc1 (by linarith)
    have hrpow2 : (A.card : ℝ) ^ (2 : ℝ) = (A.card : ℝ) ^ (2 : ℕ) := by norm_cast
    rw [hrpow2] at hexp
    have hnat : A.card ^ 2 ≤ 2 * (A * A).card := by nlinarith
    have hreal : (A.card : ℝ) ^ (2 : ℕ) ≤ 2 * ((A * A).card : ℝ) := by exact_mod_cast hnat
    have hmax : ((A * A).card : ℝ) ≤ (max (A + A).card (A * A).card : ℝ) := by
      exact_mod_cast le_max_right (A + A).card (A * A).card
    linarith
  · rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    have h0 : (0 : ℝ) ^ (2 - ε) = 0 := Real.zero_rpow (by linarith)
    simp [h0]

/-- Low additive energy `addEnergy A A ≤ |A| ^ (2 + ε)` implies `|A| ^ (2 - ε) ≤ |A + A|`. -/
private lemma low_addEnergy_bound {ε : ℝ} (hε1 : ε < 1 / 2) (A : Finset ℕ)
    (hE : (addEnergy A A : ℝ) ≤ (A.card : ℝ) ^ (2 + ε)) :
    (A.card : ℝ) ^ (2 - ε) ≤ (max (A + A).card (A * A).card : ℝ) := by
  by_cases hne : A.Nonempty
  · have hx_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
    have hcs : ((A.card : ℝ) ^ (2 : ℕ)) * ((A.card : ℝ) ^ (2 : ℕ)) ≤
        ((A + A).card : ℝ) * (addEnergy A A : ℝ) := by
      exact_mod_cast Finset.le_card_add_mul_addEnergy A A
    have hpow4 : (A.card : ℝ) ^ (2 - ε) * (A.card : ℝ) ^ (2 + ε) =
        ((A.card : ℝ) ^ (2 : ℕ)) * ((A.card : ℝ) ^ (2 : ℕ)) := by
      rw [← Real.rpow_add hx_pos]
      have h4 : (2 : ℝ) - ε + (2 + ε) = ((4 : ℕ) : ℝ) := by ring
      rw [h4, Real.rpow_natCast]
      ring
    have hmul_le : (A.card : ℝ) ^ (2 - ε) * (A.card : ℝ) ^ (2 + ε) ≤
        ((A + A).card : ℝ) * (A.card : ℝ) ^ (2 + ε) := by
      calc
        (A.card : ℝ) ^ (2 - ε) * (A.card : ℝ) ^ (2 + ε)
            = ((A.card : ℝ) ^ (2 : ℕ)) * ((A.card : ℝ) ^ (2 : ℕ)) := hpow4
        _ ≤ ((A + A).card : ℝ) * (addEnergy A A : ℝ) := hcs
        _ ≤ ((A + A).card : ℝ) * (A.card : ℝ) ^ (2 + ε) :=
          mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _)
    have hadd_le : (A.card : ℝ) ^ (2 - ε) ≤ ((A + A).card : ℝ) :=
      le_of_mul_le_mul_right hmul_le (Real.rpow_pos_of_pos hx_pos _)
    have hmax : ((A + A).card : ℝ) ≤ (max (A + A).card (A * A).card : ℝ) := by
      exact_mod_cast le_max_left (A + A).card (A * A).card
    exact hadd_le.trans hmax
  · rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    have h0 : (0 : ℝ) ^ (2 - ε) = 0 := Real.zero_rpow (by linarith)
    simp [h0]

/-- Low multiplicative energy `mulEnergy A A ≤ |A| ^ (2 + ε)` implies `|A| ^ (2 - ε) ≤ |A * A|`. -/
private lemma low_mulEnergy_bound {ε : ℝ} (hε1 : ε < 1 / 2) (A : Finset ℕ)
    (hE : (mulEnergy A A : ℝ) ≤ (A.card : ℝ) ^ (2 + ε)) :
    (A.card : ℝ) ^ (2 - ε) ≤ (max (A + A).card (A * A).card : ℝ) := by
  by_cases hne : A.Nonempty
  · have hx_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
    have hcs : ((A.card : ℝ) ^ (2 : ℕ)) * ((A.card : ℝ) ^ (2 : ℕ)) ≤
        ((A * A).card : ℝ) * (mulEnergy A A : ℝ) := by
      exact_mod_cast Finset.le_card_mul_mul_mulEnergy A A
    have hpow4 : (A.card : ℝ) ^ (2 - ε) * (A.card : ℝ) ^ (2 + ε) =
        ((A.card : ℝ) ^ (2 : ℕ)) * ((A.card : ℝ) ^ (2 : ℕ)) := by
      rw [← Real.rpow_add hx_pos]
      have h4 : (2 : ℝ) - ε + (2 + ε) = ((4 : ℕ) : ℝ) := by ring
      rw [h4, Real.rpow_natCast]
      ring
    have hmul_le : (A.card : ℝ) ^ (2 - ε) * (A.card : ℝ) ^ (2 + ε) ≤
        ((A * A).card : ℝ) * (A.card : ℝ) ^ (2 + ε) := by
      calc
        (A.card : ℝ) ^ (2 - ε) * (A.card : ℝ) ^ (2 + ε)
            = ((A.card : ℝ) ^ (2 : ℕ)) * ((A.card : ℝ) ^ (2 : ℕ)) := hpow4
        _ ≤ ((A * A).card : ℝ) * (mulEnergy A A : ℝ) := hcs
        _ ≤ ((A * A).card : ℝ) * (A.card : ℝ) ^ (2 + ε) :=
          mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _)
    have hprod_le : (A.card : ℝ) ^ (2 - ε) ≤ ((A * A).card : ℝ) :=
      le_of_mul_le_mul_right hmul_le (Real.rpow_pos_of_pos hx_pos _)
    have hmax : ((A * A).card : ℝ) ≤ (max (A + A).card (A * A).card : ℝ) := by
      exact_mod_cast le_max_right (A + A).card (A * A).card
    exact hprod_le.trans hmax
  · rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    have h0 : (0 : ℝ) ^ (2 - ε) = 0 := Real.zero_rpow (by linarith)
    simp [h0]

/-- Multiplicatively dominated balanced super-`3 / 2` core (`(A + A).card ≤ (A * A).card`) for
primitive positive sets of size at least `17` containing a non-prime and having both additive and
multiplicative energies strictly above `|A| ^ (2 + ε)`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℕ,
    17 ≤ A.card →
    (∃ a ∈ A, ¬ Nat.Prime a) →
    (∀ a ∈ A, 0 < a) → A.gcd id = 1 →
    (A.card : ℝ) ^ ((3 : ℝ) / 2) < ((A + A).card : ℝ) →
    (A.card : ℝ) ^ ((3 : ℝ) / 2) < ((A * A).card : ℝ) →
    (A.card : ℝ) ^ (2 + ε) < (addEnergy A A : ℝ) →
    (A.card : ℝ) ^ (2 + ε) < (mulEnergy A A : ℝ) →
    (A + A).card ≤ (A * A).card →
    C * (A.card : ℝ) ^ (2 - ε) ≤ ((A * A).card : ℝ)

/-- Additively dominated balanced super-`3 / 2` core (`(A * A).card < (A + A).card`) for primitive
positive sets of size at least `17` containing a non-prime and having both additive and
multiplicative energies strictly above `|A| ^ (2 + ε)`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℕ,
    17 ≤ A.card →
    (∃ a ∈ A, ¬ Nat.Prime a) →
    (∀ a ∈ A, 0 < a) → A.gcd id = 1 →
    (A.card : ℝ) ^ ((3 : ℝ) / 2) < ((A + A).card : ℝ) →
    (A.card : ℝ) ^ ((3 : ℝ) / 2) < ((A * A).card : ℝ) →
    (A.card : ℝ) ^ (2 + ε) < (addEnergy A A : ℝ) →
    (A.card : ℝ) ^ (2 + ε) < (mulEnergy A A : ℝ) →
    (A * A).card < (A + A).card →
    C * (A.card : ℝ) ^ (2 - ε) ≤ ((A + A).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos52_erdos_52_R3_H1_R1.H3 := by
  intro h1 h2 ε hε0 hε1
  obtain ⟨C1, hC1, h1'⟩ := h1 ε hε0 hε1
  obtain ⟨C2, hC2, h2'⟩ := h2 ε hε0 hε1
  let C : ℝ := min (1 / 4) (min C1 C2)
  have hC : 0 < C := lt_min (by norm_num) (lt_min hC1 hC2)
  refine ⟨C, hC, fun A hpos hgcd hsum hprod => ?_⟩
  have hpow_nonneg : 0 ≤ (A.card : ℝ) ^ (2 - ε) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  by_cases h16 : A.card ≤ 16
  · have hC_le : C ≤ 1 / 4 := min_le_left _ _
    exact (mul_le_mul_of_nonneg_right hC_le hpow_nonneg).trans
      (bounded_card_super_three_halves hε0 hε1 A h16 hsum)
  · have h17 : 17 ≤ A.card := by omega
    by_cases hnonprime : ∃ a ∈ A, ¬ Nat.Prime a
    · by_cases hEa : (addEnergy A A : ℝ) ≤ (A.card : ℝ) ^ (2 + ε)
      · have hC_le : C ≤ 1 := (min_le_left _ _).trans (by norm_num)
        have hstep := low_addEnergy_bound hε1 A hEa
        calc
          C * (A.card : ℝ) ^ (2 - ε) ≤ 1 * (A.card : ℝ) ^ (2 - ε) :=
            mul_le_mul_of_nonneg_right hC_le hpow_nonneg
          _ = (A.card : ℝ) ^ (2 - ε) := one_mul _
          _ ≤ (max (A + A).card (A * A).card : ℝ) := hstep
      · have hEa_gt : (A.card : ℝ) ^ (2 + ε) < (addEnergy A A : ℝ) := lt_of_not_ge hEa
        by_cases hEm : (mulEnergy A A : ℝ) ≤ (A.card : ℝ) ^ (2 + ε)
        · have hC_le : C ≤ 1 := (min_le_left _ _).trans (by norm_num)
          have hstep := low_mulEnergy_bound hε1 A hEm
          calc
            C * (A.card : ℝ) ^ (2 - ε) ≤ 1 * (A.card : ℝ) ^ (2 - ε) :=
              mul_le_mul_of_nonneg_right hC_le hpow_nonneg
            _ = (A.card : ℝ) ^ (2 - ε) := one_mul _
            _ ≤ (max (A + A).card (A * A).card : ℝ) := hstep
        · have hEm_gt : (A.card : ℝ) ^ (2 + ε) < (mulEnergy A A : ℝ) := lt_of_not_ge hEm
          by_cases hdom : (A + A).card ≤ (A * A).card
          · have hC_le : C ≤ C1 := (min_le_right _ _).trans (min_le_left _ _)
            have hmax : ((A * A).card : ℝ) ≤ (max (A + A).card (A * A).card : ℝ) := by
              exact_mod_cast le_max_right (A + A).card (A * A).card
            exact ((mul_le_mul_of_nonneg_right hC_le hpow_nonneg).trans
              (h1' A h17 hnonprime hpos hgcd hsum hprod hEa_gt hEm_gt hdom)).trans hmax
          · have hdom_lt : (A * A).card < (A + A).card := Nat.lt_of_not_ge hdom
            have hC_le : C ≤ C2 := (min_le_right _ _).trans (min_le_right _ _)
            have hmax : ((A + A).card : ℝ) ≤ (max (A + A).card (A * A).card : ℝ) := by
              exact_mod_cast le_max_left (A + A).card (A * A).card
            exact ((mul_le_mul_of_nonneg_right hC_le hpow_nonneg).trans
              (h2' A h17 hnonprime hpos hgcd hsum hprod hEa_gt hEm_gt hdom_lt)).trans hmax
    · have hprimes : ∀ p ∈ A, Nat.Prime p :=
        fun p hp => Classical.byContradiction fun hnp => hnonprime ⟨p, hp, hnp⟩
      have hC_le : C ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
      exact (mul_le_mul_of_nonneg_right hC_le hpow_nonneg).trans
        (prime_set_mul_sidon_bound hε0 hε1 A hprimes)

end OMA.R_Erdos52_erdos_52_R3_H1_R1_H3_R1
