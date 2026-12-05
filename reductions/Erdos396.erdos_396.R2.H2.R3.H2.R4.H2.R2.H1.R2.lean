import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2
import Mathlib

-- Reduction Erdos396.erdos_396.R2.H2.R3.H2.R4.H2.R2.H1.R2 of step Erdos396.erdos_396.R2.H2.R3.H2.R4.H2.R2.H1
-- Credit: @OjusSinghal

/-!
# Dyadic fixed-cutoff smoothing and modular transfer for Erdos 396 step H1

Reduces `OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2.H1` (uniform linear-density lower bound
for `sqrt(2n)`-smooth `(k + 1)`-tuples along `B`-smooth progressions `n = M * (t + 1) - 1`,
beating `c * (k + 1) * (T / B + Nat.sqrt (M * T) + 1)`) to two canonical analytic-number-theory
subgoals that eliminate `c`, `B`, `B₁`, `B`-smoothness of `M`, the `B < p` prime guard, the
sublinear error `Nat.sqrt (M * T) + 1`, and the `t`-dependent cutoff `2 * (M * (t + 1) - 1)`:

1. `H1` (Global dyadic positive lower density of `sqrt(X)`-smooth `(k + 1)`-tuples): for every
   `k`, there exist `d ≥ 1` and `X₀` such that for all `X ≥ X₀`, at least `X / d` integers
   `n ∈ [X / 2, X)` have every shift `n - i` (`i ≤ k`) free of prime factors exceeding `sqrt(X)`.
2. `H2` (Fixed-modulus progression transfer on dyadic intervals): for every `k`, there exists
   `C ≥ 1` such that for every modulus `M > k + 1`, eventually for all large `T`, the dyadic
   `sqrt(M * T)`-smooth `(k + 1)`-tuple count in `[M * T / 2, M * T)` is at most `C * M` times
   the count along the progression `M * (t + 1) - 1` for `t ∈ [T / 2, T)`.

Inside `section Helpers` and `main`, we prove unconditionally:
- Dyadic threshold dominance `M * T ≤ 2 * (M * (t + 1) - 1)` for all `t ≥ T / 2` and `M ≥ 2`.
- Filter inclusion dropping both the varying bound `2 * (M * (t + 1) - 1)` and the `B < p` guard.
- Explicit cutoff `B₁ = max (2 * k + 2) (2 * d * C * c * (k + 1))` and explicit threshold
  `T₁ = max T₀ (max X₀ (16 * K ^ 2 * M + 4 * K + 1))` absorbing `Nat.sqrt (M * T) + 1`.
- Exact cancellation of `M > 0` and `d * C ≥ 1`.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H1_R2

open Finset
open scoped Classical

/-- Global dyadic positive lower density of `sqrt(X)`-smooth `(k + 1)`-tuples in `[X / 2, X)`. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ d X₀ : ℕ, 1 ≤ d ∧
    ∀ X : ℕ, X₀ ≤ X →
      X ≤ d * ((Finset.Ico (X / 2) X).filter fun n =>
        ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ n - i → p ^ 2 ≤ X).card

/-- Fixed-modulus progression transfer for dyadic `sqrt(M * T)`-smooth `(k + 1)`-tuples onto
`n = M * (t + 1) - 1` with constant `C` independent of `M`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ C : ℕ, 1 ≤ C ∧
    ∀ M : ℕ, k + 1 < M →
      ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
        ((Finset.Ico (M * T / 2) (M * T)).filter fun n =>
          ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ n - i → p ^ 2 ≤ M * T).card ≤
        C * M * ((Finset.Ico (T / 2) T).filter fun t =>
          ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ M * T).card

section Helpers

private lemma dyadic_two_mul_ge {M T t : ℕ} (hM : 2 ≤ M) (ht : T / 2 ≤ t) :
    M * T ≤ 2 * (M * (t + 1) - 1) := by
  have h1 : T + 1 ≤ 2 * (t + 1) := by omega
  have h2 : M * (T + 1) ≤ M * (2 * (t + 1)) := Nat.mul_le_mul_left M h1
  have h3 : 1 ≤ M * (t + 1) := Nat.mul_pos (by omega) (Nat.succ_pos t)
  have h4 : M * T + M ≤ 2 * (M * (t + 1)) := by nlinarith
  omega

private lemma dyadic_smooth_filter_subset {k B M T : ℕ} (hM : 2 ≤ M) :
    ((Finset.Ico (T / 2) T).filter fun t =>
      ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ M * T) ⊆
    ((Finset.range T).filter fun t =>
      ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)) := by
  intro t ht
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at ht ⊢
  refine ⟨ht.1.2, fun p hp _ i hik hdvd => ?_⟩
  exact (ht.2 i hik p hp hdvd).trans (dyadic_two_mul_ge hM ht.1.1)

private lemma dyadic_smooth_card_le {k B M T : ℕ} (hM : 2 ≤ M) :
    ((Finset.Ico (T / 2) T).filter fun t =>
      ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ M * T).card ≤
    ((Finset.range T).filter fun t =>
      ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)).card :=
  Finset.card_le_card (dyadic_smooth_filter_subset hM)

private lemma mul_sqrt_lt_of_sq_lt {K M T : ℕ} (hT : 16 * K ^ 2 * M < T) :
    4 * K * Nat.sqrt (M * T) < T := by
  have hTpos : 0 < T := by omega
  have hsq : (4 * K * Nat.sqrt (M * T)) ^ 2 < T ^ 2 := by
    have hs : Nat.sqrt (M * T) * Nat.sqrt (M * T) ≤ M * T := Nat.sqrt_le (M * T)
    have hmul : 16 * K ^ 2 * M * T < T * T := Nat.mul_lt_mul_of_pos_right hT hTpos
    nlinarith
  nlinarith

private lemma linear_error_lt {K B M T : ℕ} (hB : 2 * K ≤ B)
    (hT : 16 * K ^ 2 * M + 4 * K < T) :
    K * (T / B + Nat.sqrt (M * T) + 1) < T := by
  have hdiv : 2 * K * (T / B) ≤ T := by
    calc
      2 * K * (T / B) ≤ B * (T / B) := Nat.mul_le_mul_right (T / B) hB
      _ ≤ T := Nat.mul_div_le T B
  have hsqrt : 4 * K * Nat.sqrt (M * T) < T := mul_sqrt_lt_of_sq_lt (by omega)
  have hconst : 4 * K < T := by omega
  have h2 : 2 * K * (Nat.sqrt (M * T) + 1) < T := by nlinarith
  nlinarith

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2.H1 := by
  intro hglob hprog k c hc
  obtain ⟨d, X₀, hd1, hglob_k⟩ := hglob k
  obtain ⟨C, hC1, hprog_k⟩ := hprog k
  let D : ℕ := d * C
  have hD1 : 1 ≤ D := Nat.mul_pos hd1 hC1
  let K : ℕ := D * (c * (k + 1))
  refine ⟨max (2 * k + 2) (2 * K), le_max_left _ _, fun B hB M hM _ => ?_⟩
  have hM2 : 2 ≤ M := by omega
  have hMpos : 0 < M := by omega
  have h2KB : 2 * K ≤ B := (le_max_right (2 * k + 2) (2 * K)).trans hB
  obtain ⟨T₀, hprog_M⟩ := hprog_k M hM
  refine ⟨max T₀ (max X₀ (16 * K ^ 2 * M + 4 * K + 1)), fun T hT => ?_⟩
  have hT0 : T₀ ≤ T := (le_max_left _ _).trans hT
  have hTX0 : X₀ ≤ M * T := by
    have hX : X₀ ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
    exact hX.trans (Nat.le_mul_of_pos_left T hMpos)
  have hTerr : 16 * K ^ 2 * M + 4 * K < T := by
    have hE : 16 * K ^ 2 * M + 4 * K + 1 ≤ T :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hT
    omega
  have h1 := hglob_k (M * T) hTX0
  have h2 := hprog_M T hT0
  have h3 := dyadic_smooth_card_le (k := k) (B := B) (M := M) (T := T) hM2
  have hMT : M * T ≤ M * (D * ((Finset.range T).filter fun t =>
      ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)).card) := by
    calc
      M * T ≤ d * ((Finset.Ico (M * T / 2) (M * T)).filter fun n =>
          ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ n - i → p ^ 2 ≤ M * T).card := h1
      _ ≤ d * (C * M * ((Finset.Ico (T / 2) T).filter fun t =>
          ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ M * T).card) :=
        Nat.mul_le_mul_left d h2
      _ ≤ d * (C * M * ((Finset.range T).filter fun t =>
          ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
            p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)).card) :=
        Nat.mul_le_mul_left d (Nat.mul_le_mul_left (C * M) h3)
      _ = M * (D * ((Finset.range T).filter fun t =>
          ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
            p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)).card) := by
        dsimp only [D]
        ring
  have hTle : T ≤ D * ((Finset.range T).filter fun t =>
      ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)).card :=
    Nat.le_of_mul_le_mul_left hMT hMpos
  have hlt : D * (c * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1))) < T := by
    have hlin := linear_error_lt h2KB hTerr
    have heq : D * (c * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1))) =
        K * (T / B + Nat.sqrt (M * T) + 1) := by
      dsimp only [K]
      ring
    rw [heq]
    exact hlin
  exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hlt hTle)

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H1_R2
