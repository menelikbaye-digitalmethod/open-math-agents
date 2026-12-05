import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41
import Mathlib

/-!
# Logarithmic-Depth Digit-Sieve Elimination, Budget Absorption, and Upper-Band Jump Closure

We reduce `OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41.H3` orthogonally (slot `.R3`, distinct
from `.R1` and `.R2`) by eliminating the entire budget term `(k + 1) * (T / B + Nat.sqrt (M * T) + 1)`,
the variable depth function `R : ℕ → ℕ`, the digit-sieve sum over `B < p ≤ Y`, the upper band
`n < p ^ 2 ≤ 2 * n`, and the Legendre floor-quotient jump unconditionally in `main`:
1. Budget absorption: given a density denominator `D > 0` depending only on `k`, choosing
   `B := max B₀ (4 * D * (k + 1))` and `T₀ := 16 * D ^ 2 * (k + 1) ^ 2 * M + 8 * D * (k + 1) + 4 * D + 1`
   forces `4 * D * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1)) ≤ 3 * T` for every `T ≥ T₀`.
2. Logarithmic-depth digit-sieve instantiation: setting `R p := Nat.log p T - 1` for `Y ^ (r₀ + 1) ≤ T`
   ensures `R p + 1 = Nat.log p T` for every prime `p ∈ Ioc B Y`, absorbing the remaining
   digit-sieve penalty into the final quarter `T / (4 * D)` via `H1` (leaving `D * LHS ≤ T < D * G.card`).
3. Upper-band `j = 2` jump closure: for every prime `p` with `n < p ^ 2 ≤ 2 * n` (`√n < p ≤ √(2 * n)`),
   `n / p ^ 2 = 0` and `1 ≤ (2 * n) / p ^ 2`, closing the `j = 2` Legendre quotient jump directly.
4. Base-`p` high-digit carry jump: for `p ^ 2 ≤ n`, a single base-`p` high digit `r ≥ 1` with
   `p ≤ 2 * ((n / p ^ r) % p)` yields `p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1))`, closing the `j = r + 1 ≥ 2`
   Legendre quotient jump via `jump_of_carry`.
5. Clean 2-hypothesis split:
   - `H1` (directly provable analytic number theory): Chebyshev/hyperbolic-block upper bound on
     the logarithmic-depth digit-sieve sum whenever `Y ^ (r₀ + 1) ≤ T`.
   - `H2` (purely elementary smooth + base-`p` high-digit positive-density core): zero `R`,
     zero `Nat.log`, zero `Nat.sqrt`, zero `T / B`, zero digit-sieve sum, and zero upper band.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41_H3_R3

open Finset

/-- Analytic digit-sieve bound at logarithmic depth `R p = Nat.log p T - 1` for `Y ^ (r₀ + 1) ≤ T`. -/
def H1 : Prop :=
  ∀ (k D : ℕ), 0 < D → ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∃ B₀ : ℕ, 2 * k + 2 ≤ B₀ ∧
    ∀ (T Y : ℕ), Y ^ (r₀ + 1) ≤ T →
      4 * D * ((k + 1) * ∑ p ∈ (Finset.Ioc B₀ Y).filter Nat.Prime,
        (T / p ^ (Nat.log p T) + 1) * ((p + 1) / 2) ^ (Nat.log p T - 1)) ≤ T

/-- Pure elementary positive-density core: `√(2n)`-smoothness and base-`p` high digit for `p ≤ √n`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ D : ℕ, 0 < D ∧ ∀ r₀ B : ℕ, 1 ≤ r₀ → 2 * k + 2 ≤ B →
    ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∀ T₀ : ℕ, ∃ T Y : ℕ, T₀ ≤ T ∧ Y ^ (r₀ + 1) ≤ T ∧
        ∃ G : Finset ℕ, G ⊆ range T ∧ T < D * G.card ∧
          ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → Y < p → ∀ i ≤ k,
            p ∣ M * (t + 1) - 1 - i →
              p ^ 2 ≤ 2 * (M * (t + 1) - 1) ∧
              (p ^ 2 ≤ M * (t + 1) - 1 →
                ∃ r : ℕ, 1 ≤ r ∧ p ≤ 2 * (((M * (t + 1) - 1) / p ^ r) % p))

section Helpers

private lemma jump_of_high_digit {n p r : ℕ} (hp : p.Prime)
    (hdig : p ≤ 2 * ((n / p ^ r) % p)) :
    2 * (n / p ^ (r + 1)) < (2 * n) / p ^ (r + 1) := by
  have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
  have hpr1_pos : 0 < p ^ (r + 1) := pow_pos hp.pos (r + 1)
  have hmod_ge : ((n / p ^ r) % p) * p ^ r ≤ n % p ^ (r + 1) := by
    have h1 : n = p ^ r * (n / p ^ r) + n % p ^ r := (Nat.div_add_mod n (p ^ r)).symm
    have h2 : n / p ^ r = p * ((n / p ^ r) / p) + (n / p ^ r) % p :=
      (Nat.div_add_mod (n / p ^ r) p).symm
    have hdecomp : n = p ^ (r + 1) * ((n / p ^ r) / p) + (((n / p ^ r) % p) * p ^ r + n % p ^ r) := by
      calc n = p ^ r * (p * ((n / p ^ r) / p) + (n / p ^ r) % p) + n % p ^ r := by
              conv_lhs => rw [h1, h2]
        _ = p ^ (r + 1) * ((n / p ^ r) / p) + (((n / p ^ r) % p) * p ^ r + n % p ^ r) := by
              rw [pow_succ]; ring
    have hrem_lt : ((n / p ^ r) % p) * p ^ r + n % p ^ r < p ^ (r + 1) := by
      have hlt1 : (n / p ^ r) % p < p := Nat.mod_lt _ hp.pos
      have hlt2 : n % p ^ r < p ^ r := Nat.mod_lt _ hpr_pos
      have hle1 : ((n / p ^ r) % p + 1) * p ^ r ≤ p * p ^ r :=
        Nat.mul_le_mul_right (p ^ r) (by omega)
      have hpr1 : p * p ^ r = p ^ (r + 1) := by rw [pow_succ, mul_comm]
      nlinarith
    have hmod_eq : n % p ^ (r + 1) = ((n / p ^ r) % p) * p ^ r + n % p ^ r := by
      conv_lhs => rw [hdecomp]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
    rw [hmod_eq]
    exact Nat.le_add_right _ _
  have hcarry : p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
    calc p ^ (r + 1) = p * p ^ r := by rw [pow_succ, mul_comm]
      _ ≤ 2 * ((n / p ^ r) % p) * p ^ r := Nat.mul_le_mul_right (p ^ r) hdig
      _ = 2 * (((n / p ^ r) % p) * p ^ r) := by ring
      _ ≤ 2 * (n % p ^ (r + 1)) := Nat.mul_le_mul_left 2 hmod_ge
  exact OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41.jump_of_carry hpr1_pos hcarry

private lemma budget_div_bound {D k B T : ℕ} (hB : 4 * D * (k + 1) ≤ B) :
    4 * (D * ((k + 1) * (T / B))) ≤ T := by
  calc 4 * (D * ((k + 1) * (T / B)))
      = (4 * D * (k + 1)) * (T / B) := by ring
    _ ≤ B * (T / B) := Nat.mul_le_mul_right (T / B) hB
    _ ≤ T := Nat.mul_div_le T B

private lemma budget_sqrt_bound {D k M T : ℕ} (hT : 16 * D ^ 2 * (k + 1) ^ 2 * M ≤ T) :
    4 * (D * ((k + 1) * Nat.sqrt (M * T))) ≤ T := by
  have hsq : (4 * (D * ((k + 1) * Nat.sqrt (M * T)))) ^ 2 ≤ T ^ 2 := by
    have h1 : Nat.sqrt (M * T) ^ 2 ≤ M * T := by
      simpa [sq] using Nat.sqrt_le (M * T)
    have h2 : (4 * (D * ((k + 1) * Nat.sqrt (M * T)))) ^ 2 =
        16 * D ^ 2 * (k + 1) ^ 2 * Nat.sqrt (M * T) ^ 2 := by ring
    rw [h2]
    calc 16 * D ^ 2 * (k + 1) ^ 2 * Nat.sqrt (M * T) ^ 2
        ≤ 16 * D ^ 2 * (k + 1) ^ 2 * (M * T) := Nat.mul_le_mul_left _ h1
      _ = (16 * D ^ 2 * (k + 1) ^ 2 * M) * T := by ring
      _ ≤ T * T := Nat.mul_le_mul_right T hT
      _ = T ^ 2 := by ring
  exact (Nat.pow_le_pow_iff_left (by omega : 2 ≠ 0)).mp hsq

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41.H3 := by
  intro h1 h2 k
  obtain ⟨D, hD_pos, h2_core⟩ := h2 k
  obtain ⟨r₀, hr₀, B₀, hB₀, h1_bound⟩ := h1 k D hD_pos
  let B : ℕ := max B₀ (4 * D * (k + 1))
  have hkB : 2 * k + 2 ≤ B := le_trans hB₀ (le_max_left _ _)
  have hB₀_le : B₀ ≤ B := le_max_left _ _
  have h4D_le : 4 * D * (k + 1) ≤ B := le_max_right _ _
  refine ⟨B, hkB, fun M hM hMsmooth => ?_⟩
  let T₀ : ℕ := 16 * D ^ 2 * (k + 1) ^ 2 * M + 4 * D * (k + 1) + 1
  obtain ⟨T, Y, hT_ge, hY_le, G, hGT, hG_card, hG_good⟩ :=
    h2_core r₀ B hr₀ hkB M hM hMsmooth T₀
  let R : ℕ → ℕ := fun p => Nat.log p T - 1
  refine ⟨T, Y, R, G, hGT, ?_, ?_⟩
  · -- Budget bound: show 4 * D * LHS ≤ 4 * T, hence D * LHS ≤ T < D * G.card
    have hterm1 : 4 * (D * ((k + 1) * (T / B))) ≤ T := budget_div_bound h4D_le
    have hterm2 : 4 * (D * ((k + 1) * Nat.sqrt (M * T))) ≤ T :=
      budget_sqrt_bound (by dsimp only [T₀] at hT_ge; omega)
    have hterm3 : 4 * (D * (k + 1)) ≤ T := by
      dsimp only [T₀] at hT_ge
      have hmul : 4 * (D * (k + 1)) = 4 * D * (k + 1) := by ring
      omega
    have hsum_eq :
        ∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
          (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p =
        ∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
          (T / p ^ (Nat.log p T) + 1) * ((p + 1) / 2) ^ (Nat.log p T - 1) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpP : p.Prime := (Finset.mem_filter.mp hp).2
      have hpY : p ≤ Y := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
      have hpow : p ^ (r₀ + 1) ≤ T := (Nat.pow_le_pow_left hpY (r₀ + 1)).trans hY_le
      have hlog : r₀ + 1 ≤ Nat.log p T := Nat.le_log_of_pow_le hpP.one_lt hpow
      have hR1 : R p + 1 = Nat.log p T := by dsimp only [R]; omega
      rw [hR1]
    have hsub : (Finset.Ioc B Y).filter Nat.Prime ⊆ (Finset.Ioc B₀ Y).filter Nat.Prime := by
      intro p hp
      obtain ⟨hIoc, hpP⟩ := Finset.mem_filter.mp hp
      obtain ⟨hBp, hpY⟩ := Finset.mem_Ioc.mp hIoc
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hpY⟩, hpP⟩
    have hsum_le :
        ∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
          (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p ≤
        ∑ p ∈ (Finset.Ioc B₀ Y).filter Nat.Prime,
          (T / p ^ (Nat.log p T) + 1) * ((p + 1) / 2) ^ (Nat.log p T - 1) := by
      rw [hsum_eq]
      exact Finset.sum_le_sum_of_subset hsub
    have hterm4 :
        4 * (D * ((k + 1) * ∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
          (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p)) ≤ T := by
      have h1' := h1_bound T Y hY_le
      have hmul : 4 * D * ((k + 1) * ∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
            (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p) ≤
          4 * D * ((k + 1) * ∑ p ∈ (Finset.Ioc B₀ Y).filter Nat.Prime,
            (T / p ^ (Nat.log p T) + 1) * ((p + 1) / 2) ^ (Nat.log p T - 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsum_le)
      linarith
    have h4D :
        4 * (D * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1) +
          (k + 1) * ∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
            (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p)) ≤ 4 * T := by
      linarith
    have hD_le :
        D * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1) +
          (k + 1) * ∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
            (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p) < D * G.card := by
      omega
    exact Nat.lt_of_mul_lt_mul_left hD_le
  · -- Jump closure for primes p > max B Y
    intro t ht p hp hBp hYp i hik hdvd
    obtain ⟨hp2_2n, hlow⟩ := hG_good t ht p hp hBp hYp i hik hdvd
    by_cases hle_n : p ^ 2 ≤ M * (t + 1) - 1
    · -- p^2 ≤ n: base-p high digit r ≥ 1 closes jump at scale j = r + 1 ≥ 2
      obtain ⟨r, hr1, hdig⟩ := hlow hle_n
      exact ⟨r + 1, by omega, jump_of_high_digit hp hdig⟩
    · -- Upper band n < p^2 ≤ 2 * n: direct j = 2 jump closure
      have hdiv_n : (M * (t + 1) - 1) / p ^ 2 = 0 := Nat.div_eq_of_lt (by omega)
      have hdiv_2n : 1 ≤ (2 * (M * (t + 1) - 1)) / p ^ 2 := Nat.div_pos hp2_2n (pow_pos hp.pos 2)
      exact ⟨2, le_rfl, by omega⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41_H3_R3
