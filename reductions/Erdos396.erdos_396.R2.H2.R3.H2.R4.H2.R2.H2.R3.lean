import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2
import Mathlib

-- Reduction Erdos396.erdos_396.R2.H2.R3.H2.R4.H2.R2.H2.R3 of step Erdos396.erdos_396.R2.H2.R3.H2.R4.H2.R2.H2
-- Credit: @OjusSinghal

/-!
# Cubic-Scale Dyadic Elimination and 3-Digit Middle-Digit Collapse for Erdos 396 (`R2.H2.R3`)

Reduces `OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2.H2` (positive sub-square higher-scale carry
survival ratio inside the `sqrt(2n)`-smooth `(k + 1)`-tuple set `G₀`) by extending the parent's
dyadic-square elimination one full power deeper to the cubic scale `p ^ 3`:

1. `H1` (3-digit band middle-digit survival inside `G₀`): on the band `(2n)^(1/3) < p ≤ n^(1/2)`
   (`p ^ 2 ≤ n ∧ 2 * n < p ^ 3`), the unbounded higher-scale carry existential
   `∃ j ≥ 2, p ^ j ≤ 2 * (n % p ^ j)` collapses unconditionally to the single middle base-`p`
   digit inequality `p ≤ 2 * ((n / p) % p)`. `H1` asks for a positive survival ratio `1 / c₁` of
   this middle-digit condition inside `G₀`.
2. `H2` (Multi-digit sub-cubic carry survival inside `G_mid`): on the remaining sub-cubic band
   `B < p ≤ n^(1/3)` (`p ^ 3 ≤ n`), every prime has at least four base-`p` digits. `H2` asks for
   a positive survival ratio `1 / c₂` of sub-cubic higher-scale carries inside `G_mid`.

Inside `section Helpers` and `main`, we prove unconditionally:
- Automatic `j = 3` carry on the dyadic cubic band `n < p ^ 3 ≤ 2 * n`, eliminating every prime
  in `(n^(1/3), (2n)^(1/3)]` from the carry sieve.
- Exact base-`p` two-digit decomposition `n % p ^ 2 = p * ((n / p) % p) + n % p`.
- Exact two-way equivalence on `p ^ 2 ≤ n ∧ 2 * n < p ^ 3` (when `2 * i < p` and `p ∣ n - i`):
  `(∃ j ≥ 2, p ^ j ≤ 2 * (n % p ^ j)) ↔ p ≤ 2 * ((n / p) % p)`.
- Exact Finset identity `G_both = G₀ ∩ G_carry` and multiplicative survival-constant assembly
  `c = c₁ * c₂`, `B₂ = max B₁ B₂'`, `T₂ = max T₁ T₂'`.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H2_R3

open Finset
open scoped Classical

/-- Survival ratio of the 3-digit band middle-digit carry condition `p ≤ 2 * ((n / p) % p)` for
primes in `((2n)^(1/3), n^(1/2)]` inside the `sqrt(2n)`-smooth tuple set `G₀`. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ c₁ B₁ : ℕ, 1 ≤ c₁ ∧ 2 * k + 2 ≤ B₁ ∧
    ∀ B : ℕ, B₁ ≤ B → ∀ M : ℕ, k + 1 < M →
      (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∃ T₁ : ℕ, ∀ T : ℕ, T₁ ≤ T →
        ((range T).filter fun t =>
          ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
            p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)).card ≤
        c₁ * ((range T).filter fun t =>
          (∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
            p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)) ∧
          (∀ p : ℕ, p.Prime → B < p → p ^ 2 ≤ M * (t + 1) - 1 →
            2 * (M * (t + 1) - 1) < p ^ 3 → ∀ i ≤ k,
              p ∣ M * (t + 1) - 1 - i → p ≤ 2 * (((M * (t + 1) - 1) / p) % p))).card

/-- Survival ratio of the multi-digit sub-cubic carry condition (`p ^ 3 ≤ n`, at least four base-`p`
digits) inside the 3-digit-surviving smooth tuple set `G_mid`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ c₂ B₂ : ℕ, 1 ≤ c₂ ∧ 2 * k + 2 ≤ B₂ ∧
    ∀ B : ℕ, B₂ ≤ B → ∀ M : ℕ, k + 1 < M →
      (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∃ T₂ : ℕ, ∀ T : ℕ, T₂ ≤ T →
        ((range T).filter fun t =>
          (∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
            p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)) ∧
          (∀ p : ℕ, p.Prime → B < p → p ^ 2 ≤ M * (t + 1) - 1 →
            2 * (M * (t + 1) - 1) < p ^ 3 → ∀ i ≤ k,
              p ∣ M * (t + 1) - 1 - i → p ≤ 2 * (((M * (t + 1) - 1) / p) % p))).card ≤
        c₂ * ((range T).filter fun t =>
          (∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
            p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)) ∧
          (∀ p : ℕ, p.Prime → B < p → p ^ 2 ≤ M * (t + 1) - 1 →
            2 * (M * (t + 1) - 1) < p ^ 3 → ∀ i ≤ k,
              p ∣ M * (t + 1) - 1 - i → p ≤ 2 * (((M * (t + 1) - 1) / p) % p)) ∧
          (∀ p : ℕ, p.Prime → B < p → p ^ 3 ≤ M * (t + 1) - 1 → ∀ i ≤ k,
            p ∣ M * (t + 1) - 1 - i →
              ∃ j : ℕ, 2 ≤ j ∧
                p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j))).card

section Helpers

private lemma mod_sq_decomp (n p : ℕ) :
    n % p ^ 2 = p * ((n / p) % p) + n % p := by
  by_cases hp : p = 0
  · subst hp; simp
  · have hpos : 0 < p := Nat.pos_of_ne_zero hp
    have h1 : n = p ^ 2 * ((n / p) / p) + (p * ((n / p) % p) + n % p) := by
      have ha := Nat.div_add_mod n p
      have hb := Nat.div_add_mod (n / p) p
      rw [sq]
      nlinarith
    have hlt : p * ((n / p) % p) + n % p < p ^ 2 := by
      have ha := Nat.mod_lt n hpos
      have hb := Nat.mod_lt (n / p) hpos
      rw [sq]
      nlinarith
    conv_lhs => rw [h1]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private lemma mod_eq_of_dvd_sub {n p i : ℕ} (hin : i ≤ n) (hip : i < p) (hd : p ∣ n - i) :
    n % p = i := by
  have h : i % p = n % p := (Nat.modEq_iff_dvd' hin).mpr hd
  rw [← h]
  exact Nat.mod_eq_of_lt hip

private lemma carry_cube_of_dyadic_cube {n p : ℕ} (h1 : n < p ^ 3) (h2 : p ^ 3 ≤ 2 * n) :
    p ^ 3 ≤ 2 * (n % p ^ 3) := by
  rw [Nat.mod_eq_of_lt h1]
  exact h2

private lemma carry_sq_of_mid_digit {n p : ℕ} (hmid : p ≤ 2 * ((n / p) % p)) :
    p ^ 2 ≤ 2 * (n % p ^ 2) := by
  rw [mod_sq_decomp]
  have hmul : p * p ≤ p * (2 * ((n / p) % p)) := Nat.mul_le_mul_left p hmid
  have hcomm : p * (2 * ((n / p) % p)) = 2 * (p * ((n / p) % p)) := by ring
  rw [← sq, hcomm] at hmul
  omega

private lemma mid_digit_of_carry_gt_cube {n p i j : ℕ} (hp : 0 < p) (hj : 2 ≤ j)
    (hcube : 2 * n < p ^ 3) (hin : i ≤ n) (h2i : 2 * i < p) (hd : p ∣ n - i)
    (hcarry : p ^ j ≤ 2 * (n % p ^ j)) :
    p ≤ 2 * ((n / p) % p) := by
  have hj2 : j = 2 := by
    by_contra hne
    have hj3 : 3 ≤ j := by omega
    have hpow : p ^ 3 ≤ p ^ j := Nat.pow_le_pow_right hp hj3
    have hmod : n % p ^ j ≤ n := Nat.mod_le n (p ^ j)
    omega
  subst hj2
  have hmodp : n % p = i := mod_eq_of_dvd_sub hin (by omega) hd
  rw [mod_sq_decomp, hmodp] at hcarry
  by_contra hlt
  have hle : 2 * ((n / p) % p) + 1 ≤ p := by omega
  have hmul : p * (2 * ((n / p) % p) + 1) ≤ p * p := Nat.mul_le_mul_left p hle
  rw [← sq] at hmul
  nlinarith

private lemma cubic_band_split_eq {k B M T : ℕ} (hBk : 2 * k + 2 ≤ B) (hM : k + 1 < M) :
    ((range T).filter fun t =>
      (∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)) ∧
      (∀ p : ℕ, p.Prime → B < p → p ^ 2 ≤ M * (t + 1) - 1 →
        2 * (M * (t + 1) - 1) < p ^ 3 → ∀ i ≤ k,
          p ∣ M * (t + 1) - 1 - i → p ≤ 2 * (((M * (t + 1) - 1) / p) % p)) ∧
      (∀ p : ℕ, p.Prime → B < p → p ^ 3 ≤ M * (t + 1) - 1 → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
          ∃ j : ℕ, 2 ≤ j ∧
            p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j))) =
    ((range T).filter fun t =>
      (∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)) ∧
      (∀ p : ℕ, p.Prime → B < p → p ^ 2 ≤ M * (t + 1) - 1 → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
          ∃ j : ℕ, 2 ≤ j ∧
            p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j))) := by
  ext t
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨htT, hsm, hmid, hsub⟩
    refine ⟨htT, hsm, fun p hp hBp hsq i hik hdvd => ?_⟩
    by_cases hle3 : p ^ 3 ≤ M * (t + 1) - 1
    · exact hsub p hp hBp hle3 i hik hdvd
    · by_cases hdyad : p ^ 3 ≤ 2 * (M * (t + 1) - 1)
      · exact ⟨3, by omega, carry_cube_of_dyadic_cube (Nat.lt_of_not_ge hle3) hdyad⟩
      · exact ⟨2, le_rfl,
          carry_sq_of_mid_digit (hmid p hp hBp hsq (Nat.lt_of_not_ge hdyad) i hik hdvd)⟩
  · rintro ⟨htT, hsm, hcar⟩
    refine ⟨htT, hsm, fun p hp hBp hsq hcube i hik hdvd => ?_,
      fun p hp hBp hle3 i hik hdvd => ?_⟩
    · obtain ⟨j, hj2, hcarry⟩ := hcar p hp hBp hsq i hik hdvd
      have hin : i ≤ M * (t + 1) - 1 := by
        have hle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
        omega
      exact mid_digit_of_carry_gt_cube hp.pos hj2 hcube hin (by omega) hdvd hcarry
    · have hsq : p ^ 2 ≤ M * (t + 1) - 1 :=
        (Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ 3)).trans hle3
      exact hcar p hp hBp hsq i hik hdvd

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2.H2 := by
  intro hmid hsub k
  obtain ⟨c₁, B₁, hc₁, hB₁, hmid_k⟩ := hmid k
  obtain ⟨c₂, B₂, hc₂, hB₂, hsub_k⟩ := hsub k
  refine ⟨c₁ * c₂, max B₁ B₂, Nat.mul_pos hc₁ hc₂, hB₁.trans (le_max_left B₁ B₂),
    fun B hB M hM hMsmooth => ?_⟩
  have hBk : 2 * k + 2 ≤ B := (hB₁.trans (le_max_left B₁ B₂)).trans hB
  obtain ⟨T₁, hT₁⟩ := hmid_k B ((le_max_left B₁ B₂).trans hB) M hM hMsmooth
  obtain ⟨T₂, hT₂⟩ := hsub_k B ((le_max_right B₁ B₂).trans hB) M hM hMsmooth
  refine ⟨max T₁ T₂, fun T hT => ?_⟩
  have h1 := hT₁ T ((le_max_left T₁ T₂).trans hT)
  have h2 := hT₂ T ((le_max_right T₁ T₂).trans hT)
  have hmul : c₁ * ((range T).filter fun t =>
      (∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)) ∧
      (∀ p : ℕ, p.Prime → B < p → p ^ 2 ≤ M * (t + 1) - 1 →
        2 * (M * (t + 1) - 1) < p ^ 3 → ∀ i ≤ k,
          p ∣ M * (t + 1) - 1 - i → p ≤ 2 * (((M * (t + 1) - 1) / p) % p))).card ≤
      c₁ * (c₂ * ((range T).filter fun t =>
      (∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)) ∧
      (∀ p : ℕ, p.Prime → B < p → p ^ 2 ≤ M * (t + 1) - 1 →
        2 * (M * (t + 1) - 1) < p ^ 3 → ∀ i ≤ k,
          p ∣ M * (t + 1) - 1 - i → p ≤ 2 * (((M * (t + 1) - 1) / p) % p)) ∧
      (∀ p : ℕ, p.Prime → B < p → p ^ 3 ≤ M * (t + 1) - 1 → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
          ∃ j : ℕ, 2 ≤ j ∧
            p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j))).card) :=
    Nat.mul_le_mul_left c₁ h2
  have hcomb := h1.trans hmul
  rw [← Nat.mul_assoc, cubic_band_split_eq hBk hM] at hcomb
  exact hcomb

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H2_R3
