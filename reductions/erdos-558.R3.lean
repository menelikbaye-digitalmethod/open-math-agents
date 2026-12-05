import OMAStatements.S_erdos_558
import Mathlib

/-!
For the four-cycle, count monochromatic length-two walks by their endpoints for
an upper bound. A field-based coloring on p² vertices gives the lower bound
p² < R for every prime p ≤ k. Thus lower control at arbitrary k is the only
part of the sharp C₄ limit left, and it would follow from small prime gaps.
-/

-- Credit: @dogaozden

namespace OMA.R_erdos_558_R3
open OMA.S_erdos_558 Filter Asymptotics

/-- Explicit bounds for the four-cycle, including the sharp upper bound at all k
and a sharp lower bound whenever the palette size is prime. -/
def H1 : Prop := ∀ k : ℕ, R k 2 2 ≤ k^2+k+2 ∧
  ∀ p : ℕ, p.Prime → p ≤ k → p^2 < R k 2 2

/-- Finiteness, the K₃,₃ asymptotic, and the general factorial range. -/
def H2 : Prop :=
  (∀ k s t : ℕ, 1 ≤ k → 1 ≤ s → 1 ≤ t → Forces k s t (R k s t)) ∧
  ((fun k : ℕ => (R k 3 3 : ℝ)) ~[atTop] (fun k : ℕ => (k : ℝ) ^ 3)) ∧
  (∀ s t : ℕ, 1 ≤ t → (t - 1).factorial + 1 ≤ s →
    (fun k : ℕ => (R k s t : ℝ)) =Θ[atTop] (fun k : ℕ => (k : ℝ) ^ t))

/-- The only prime-distribution input: a prime arbitrarily close to k from below,
in relative size, for all sufficiently large k. -/
def H3 : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
  ∃ p : ℕ, p.Prime ∧ p ≤ k ∧ (1-ε)*(k : ℝ) < (p : ℝ)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_erdos_558.main := by
  intro h ⟨hF,h3,hΘ⟩ hlo
  refine ⟨hF, ?_, h3, hΘ⟩
  rw [isEquivalent_iff_tendsto_one (by filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk using by positivity)]
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · let ε : ℝ := min (1/2) ((1-a)/4)
    have hε : 0 < ε := lt_min (by norm_num) (by linarith)
    have hε' : (1-ε)^2 > a := by
      have hz : ε ≤ (1-a)/4 := min_le_right _ _
      nlinarith [sq_nonneg ε]
    filter_upwards [hlo ε hε, eventually_gt_atTop (0 : ℕ)] with k ⟨p,hp,hpk,hp0⟩ hk
    change a < (R k 2 2 : ℝ)/(k : ℝ)^2
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hpR : (p : ℝ)^2 < (R k 2 2 : ℝ) := by exact_mod_cast (h k).2 p hp hpk
    have hx : 0 ≤ (1-ε)*(k : ℝ) := mul_nonneg (by linarith [min_le_left (1/2 : ℝ) ((1-a)/4)]) hk'.le
    apply (lt_div_iff₀ (by positivity)).mpr
    calc
      _ < (1-ε)^2*(k : ℝ)^2 := mul_lt_mul_of_pos_right hε' (by positivity)
      _ ≤ (p : ℝ)^2 := by rw [← mul_pow]; exact pow_le_pow_left₀ hx hp0.le _
      _ < _ := hpR
  · let B := ⌈4/(a-1)⌉₊ + 2
    filter_upwards [eventually_ge_atTop B] with k hk
    have hBk : (4/(a-1)) ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈4/(a-1)⌉₊ ≤ k by omega))
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    have hkpos : (0 : ℝ) < k := by linarith
    have hmain := (div_le_iff₀ (show 0 < a-1 by linarith)).mp hBk
    have hmul := mul_le_mul_of_nonneg_right hmain hkpos.le
    have hR : (R k 2 2 : ℝ) ≤ (k : ℝ)^2+k+2 := by exact_mod_cast (h k).1
    change (R k 2 2 : ℝ)/(k : ℝ)^2 < a
    exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith)

end OMA.R_erdos_558_R3
