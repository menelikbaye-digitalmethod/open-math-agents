import FormalConjectures.ErdosProblems.«1029»
import Mathlib

-- Reduction Erdos1029.erdos_1029.R3 of Erdős Problem 1029
-- Credit: @Saschadss

/-!
# Off-diagonal Ramsey half-step bridge reduction for Erdős Problem 1029

Reduces `Erdos1029.erdos_1029` (`R(k) / (k * 2 ^ (k / 2)) → ∞`) directly to two independent
stepwise lower bounds on the two off-diagonal half-steps `R(k, k) → R(k + 1, k) → R(k + 1, k + 1)`:

* `H1` (Super-`2^(1/4)` first half-step, sharpening Erdős Problem 1030): there exists `δ > 0`
  such that eventually `(√√2 + δ) * R(k, k) ≤ R(k + 1, k)`.
* `H2` (Baseline `2^(1/4)` second half-step): eventually `√√2 * R(k + 1, k) ≤ R(k + 1, k + 1)`.

Inside `main`, we prove completely in Lean 4:
1. Unconditional positive baseline `k ≤ R(k, k)` for `k ≥ 1` via Erdős–Szekeres finiteness.
2. Inductive telescoping of the two half-steps into an exponential beat
   `R(K₀ + t) ≥ R(K₀) * (√2 * (1 + α)) ^ t` with `α = δ * √√2 / √2 > 0`.
3. Quadratic binomial lower bound `1 + t * α + t * (t - 1) / 2 * α ^ 2 ≤ (1 + α) ^ t`,
   showing `(1 + α) ^ t / (K₀ + t) → ∞` and hence `R(k) / (k * 2 ^ (k / 2)) → ∞`.
-/

namespace OMA.R_Erdos1029_erdos_1029_R3

open Filter SimpleGraph
open scoped Classical

/-- First off-diagonal half-step strictly exceeding `2^(1/4) = √√2`:
there exists `δ > 0` such that eventually `(√√2 + δ) * R(k, k) ≤ R(k + 1, k)`. -/
def H1 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in atTop,
    (Real.sqrt (Real.sqrt 2) + δ) * (SimpleGraph.classicalRamsey k k : ℝ) ≤
      (SimpleGraph.classicalRamsey (k + 1) k : ℝ)

/-- Second off-diagonal half-step at least `2^(1/4) = √√2`:
eventually `√√2 * R(k + 1, k) ≤ R(k + 1, k + 1)`. -/
def H2 : Prop :=
  ∀ᶠ k : ℕ in atTop,
    Real.sqrt (Real.sqrt 2) * (SimpleGraph.classicalRamsey (k + 1) k : ℝ) ≤
      (SimpleGraph.classicalRamsey (k + 1) (k + 1) : ℝ)

lemma forcesClique_mono {n m k : ℕ} (hnm : n ≤ m)
    (hn : ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree k)) :
    ∀ G : SimpleGraph (Fin m), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree k) := by
  intro G hG
  let e : Fin n ↪ Fin m := Fin.castLEEmb hnm
  let H := G.comap e
  let f : H ↪g G := SimpleGraph.Embedding.comap e G
  exact hn H ⟨hG.1.comap f.isContained, hG.2.comap f.complEquiv.isContained⟩

lemma forcesClique_choose (k : ℕ) :
    ∀ G : SimpleGraph (Fin ((k + k).choose k)), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree k) := by
  intro G hG
  let c (s : Finset (Fin ((k + k).choose k))) : Bool :=
    decide (G.IsClique (s : Set _))
  rcases Combinatorics.Diagonal.hasRamseyProperty_choose k k c Finset.univ (by simp)
    with ⟨s, _, hs, hm⟩ | ⟨s, _, hs, hm⟩
  · apply hG.2 s
    refine ⟨?_, hs⟩
    intro x hx y hy hxy
    have hc := hm {x, y}
      (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)) (Finset.card_pair hxy)
    have hn : ¬ G.Adj x y := by simpa [c, hxy] using hc
    exact (G.compl_adj x y).2 ⟨hxy, hn⟩
  · apply hG.1 s
    refine ⟨?_, hs⟩
    intro x hx y hy hxy
    have hc := hm {x, y}
      (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)) (Finset.card_pair hxy)
    simpa [c, hxy] using hc

lemma lt_classicalRamsey_diag {n k : ℕ}
    (hG : ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ Gᶜ.CliqueFree k) :
    n < SimpleGraph.classicalRamsey k k := by
  have heq : SimpleGraph.classicalRamsey k k = sInf {m | ∀ G : SimpleGraph (Fin m),
      ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree k)} := by
    simp only [SimpleGraph.classicalRamsey, SimpleGraph.graphRamsey,
      not_and_or, SimpleGraph.not_cliqueFree_iff_top_isContained]
  have hmem : SimpleGraph.classicalRamsey k k ∈ {m | ∀ G : SimpleGraph (Fin m),
      ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree k)} :=
    heq ▸ Nat.sInf_mem ⟨_, forcesClique_choose k⟩
  by_contra hle
  push Not at hle
  obtain ⟨G, hG1, hG2⟩ := hG
  exact forcesClique_mono hle hmem G ⟨hG1, hG2⟩

lemma le_classicalRamsey_diag {k : ℕ} (hk : 1 ≤ k) :
    k ≤ SimpleGraph.classicalRamsey k k := by
  have hlt : k - 1 < SimpleGraph.classicalRamsey k k := by
    apply lt_classicalRamsey_diag
    refine ⟨(⊤ : SimpleGraph (Fin (k - 1))), ?_, ?_⟩
    · intro S hS
      have hcard : S.card ≤ k - 1 := by
        simpa [Fintype.card_fin] using Finset.card_le_univ S
      have hEq : S.card = k := hS.2
      omega
    · intro S hS
      have hcard : S.card ≤ k - 1 := by
        simpa [Fintype.card_fin] using Finset.card_le_univ S
      have hEq : S.card = k := hS.2
      omega
  omega

lemma one_add_quad_le_pow {α : ℝ} (hα : 0 ≤ α) (t : ℕ) :
    1 + (t : ℝ) * α + ((t : ℝ) * ((t : ℝ) - 1) / 2) * α ^ 2 ≤ (1 + α) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hnn : 0 ≤ ((t : ℝ) * ((t : ℝ) - 1) / 2) * α ^ 3 := by
      cases t with
      | zero => simp
      | succ t' =>
        have ht1 : (0 : ℝ) ≤ (t' : ℝ) := Nat.cast_nonneg t'
        have hcast : ((t' + 1 : ℕ) : ℝ) - 1 = (t' : ℝ) := by push_cast; ring
        rw [hcast]
        positivity
    have hmul : (1 + (t : ℝ) * α + ((t : ℝ) * ((t : ℝ) - 1) / 2) * α ^ 2) * (1 + α) ≤
        (1 + α) ^ (t + 1) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right ih (by linarith)
    have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    nlinarith

lemma two_rpow_half_eq_sqrt_pow (m : ℕ) :
    (2 : ℝ) ^ ((m : ℝ) / 2) = (Real.sqrt 2) ^ m := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) m,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

theorem main : H1 → H2 → type_of% @Erdos1029.erdos_1029 := by
  intro h1 h2
  obtain ⟨δ, hδ, hstep1⟩ := h1
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hstep1
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp h2
  let K₀ : ℕ := max 1 (max K₁ K₂)
  have hK₀1 : 1 ≤ K₀ := le_max_left 1 _
  let q : ℝ := Real.sqrt (Real.sqrt 2)
  have hq_pos : 0 < q := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hq_sq : q * q = Real.sqrt 2 := Real.mul_self_sqrt (Real.sqrt_nonneg 2)
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  let α : ℝ := δ * q / Real.sqrt 2
  have hα_pos : 0 < α := div_pos (mul_pos hδ hq_pos) hsqrt2_pos
  have hprod_eq : q * (q + δ) = Real.sqrt 2 * (1 + α) := by
    dsimp [α]
    rw [mul_add, hq_sq]
    field_simp [hsqrt2_pos.ne']
  have hstep : ∀ k : ℕ, K₀ ≤ k →
      (Real.sqrt 2 * (1 + α)) * (SimpleGraph.classicalRamsey k k : ℝ) ≤
        (SimpleGraph.classicalRamsey (k + 1) (k + 1) : ℝ) := by
    intro k hk
    have hk1 : K₁ ≤ k := le_trans (le_trans (le_max_left K₁ K₂) (le_max_right 1 _)) hk
    have hk2 : K₂ ≤ k := le_trans (le_trans (le_max_right K₁ K₂) (le_max_right 1 _)) hk
    have s1 := hK₁ k hk1
    have s2 := hK₂ k hk2
    have hmul := mul_le_mul_of_nonneg_left s1 hq_pos.le
    calc
      (Real.sqrt 2 * (1 + α)) * (SimpleGraph.classicalRamsey k k : ℝ)
          = q * ((q + δ) * (SimpleGraph.classicalRamsey k k : ℝ)) := by
            rw [← hprod_eq]; ring
      _ ≤ q * (SimpleGraph.classicalRamsey (k + 1) k : ℝ) := hmul
      _ ≤ (SimpleGraph.classicalRamsey (k + 1) (k + 1) : ℝ) := s2
  have hind : ∀ t : ℕ,
      (SimpleGraph.classicalRamsey K₀ K₀ : ℝ) * (Real.sqrt 2 * (1 + α)) ^ t ≤
        (SimpleGraph.classicalRamsey (K₀ + t) (K₀ + t) : ℝ) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have h1' := hstep (K₀ + t) (by omega)
      rw [show K₀ + (t + 1) = (K₀ + t) + 1 by omega]
      calc
        (SimpleGraph.classicalRamsey K₀ K₀ : ℝ) * (Real.sqrt 2 * (1 + α)) ^ (t + 1)
            = (Real.sqrt 2 * (1 + α)) *
                ((SimpleGraph.classicalRamsey K₀ K₀ : ℝ) * (Real.sqrt 2 * (1 + α)) ^ t) := by
              rw [pow_succ]; ring
        _ ≤ (Real.sqrt 2 * (1 + α)) * (SimpleGraph.classicalRamsey (K₀ + t) (K₀ + t) : ℝ) :=
              mul_le_mul_of_nonneg_left ih (by positivity)
        _ ≤ (SimpleGraph.classicalRamsey (K₀ + t + 1) (K₀ + t + 1) : ℝ) := h1'
  have hRK₀_pos : (0 : ℝ) < (SimpleGraph.classicalRamsey K₀ K₀ : ℝ) := by
    have := le_classicalRamsey_diag hK₀1
    exact_mod_cast (lt_of_lt_of_le (by omega : 0 < K₀) this)
  let c₀ : ℝ := (SimpleGraph.classicalRamsey K₀ K₀ : ℝ) / (Real.sqrt 2) ^ K₀
  have hc₀_pos : 0 < c₀ := div_pos hRK₀_pos (pow_pos hsqrt2_pos K₀)
  refine tendsto_atTop.mpr fun B => ?_
  obtain ⟨T, hT⟩ := exists_nat_ge (8 * max B 0 / (c₀ * α ^ 2))
  refine eventually_atTop.mpr ⟨K₀ + max (2 * K₀ + 2) T, fun m hm => ?_⟩
  let t : ℕ := m - K₀
  have hmt : m = K₀ + t := by dsimp [t]; omega
  have ht_ge : max (2 * K₀ + 2) T ≤ t := by dsimp [t]; omega
  have ht_big : 2 * K₀ + 2 ≤ t := le_trans (le_max_left _ _) ht_ge
  have ht_T : T ≤ t := le_trans (le_max_right _ _) ht_ge
  have hquad := one_add_quad_le_pow hα_pos.le t
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have ht1 : (t : ℝ) / 2 ≤ (t : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 2 ≤ t by omega)
    linarith
  have hm_le_2t : (m : ℝ) ≤ 2 * (t : ℝ) := by
    exact_mod_cast (show m ≤ 2 * t by omega)
  have hpow_ge : (t : ℝ) ^ 2 * α ^ 2 / 4 ≤ (1 + α) ^ t := by
    have h1' : (t : ℝ) * ((t : ℝ) / 2) / 2 * α ^ 2 ≤ ((t : ℝ) * ((t : ℝ) - 1) / 2) * α ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg α)
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact mul_le_mul_of_nonneg_left ht1 ht_pos.le
    have h2' : (t : ℝ) * ((t : ℝ) / 2) / 2 * α ^ 2 = (t : ℝ) ^ 2 * α ^ 2 / 4 := by ring
    linarith [mul_nonneg ht_pos.le hα_pos.le]
  have hdiv_t : α ^ 2 / 8 * (t : ℝ) ≤ (1 + α) ^ t / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]
    have h1' : α ^ 2 / 8 * (t : ℝ) * (m : ℝ) ≤ α ^ 2 / 8 * (t : ℝ) * (2 * (t : ℝ)) :=
      mul_le_mul_of_nonneg_left hm_le_2t (by positivity)
    have h2' : α ^ 2 / 8 * (t : ℝ) * (2 * (t : ℝ)) = (t : ℝ) ^ 2 * α ^ 2 / 4 := by ring
    linarith
  have hR_ge := hind t
  rw [← hmt] at hR_ge
  have hratio : c₀ * ((1 + α) ^ t / (m : ℝ)) ≤
      (SimpleGraph.diagonalRamsey m : ℝ) / ((m : ℝ) * (2 : ℝ) ^ ((m : ℝ) / 2)) := by
    change c₀ * ((1 + α) ^ t / (m : ℝ)) ≤
      (SimpleGraph.classicalRamsey m m : ℝ) / ((m : ℝ) * (2 : ℝ) ^ ((m : ℝ) / 2))
    have hpow_m : (Real.sqrt 2) ^ m = (Real.sqrt 2) ^ K₀ * (Real.sqrt 2) ^ t := by
      rw [hmt, pow_add]
    rw [two_rpow_half_eq_sqrt_pow m, hpow_m]
    have hden_pos : 0 < (m : ℝ) * ((Real.sqrt 2) ^ K₀ * (Real.sqrt 2) ^ t) := by positivity
    rw [le_div_iff₀ hden_pos]
    have hsimp : c₀ * ((1 + α) ^ t / (m : ℝ)) * ((m : ℝ) * ((Real.sqrt 2) ^ K₀ * (Real.sqrt 2) ^ t)) =
        (SimpleGraph.classicalRamsey K₀ K₀ : ℝ) * (Real.sqrt 2 * (1 + α)) ^ t := by
      dsimp [c₀]
      rw [mul_pow]
      field_simp [hm_pos.ne', (pow_pos hsqrt2_pos K₀).ne']
    rw [hsimp]
    exact hR_ge
  have hB_le : B ≤ c₀ * (α ^ 2 / 8 * (t : ℝ)) := by
    have hmaxB : B ≤ max B 0 := le_max_left B 0
    have hT_le : (T : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_T
    have hbound : 8 * max B 0 / (c₀ * α ^ 2) ≤ (t : ℝ) := hT.trans hT_le
    have hmul := (div_le_iff₀ (by positivity : 0 < c₀ * α ^ 2)).mp hbound
    have hring : c₀ * (α ^ 2 / 8 * (t : ℝ)) = (t : ℝ) * (c₀ * α ^ 2) / 8 := by ring
    linarith
  exact le_trans hB_le (le_trans (mul_le_mul_of_nonneg_left hdiv_t hc₀_pos.le) hratio)

end OMA.R_Erdos1029_erdos_1029_R3
