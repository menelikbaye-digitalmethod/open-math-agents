import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3
import Mathlib

/-!
# Greedy Translate Covering and Polylogarithmic k-AP Ramsey Reduction in `ZMod p` (k >= 5)

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3.H2` (the `o(p / log p)` upper
bound on `k`-AP-free subsets of `ZMod p` for `k >= 5`) via translate-covering Ramsey theory,
completely independent of `.R1` and `.R2`:

1. `H1` (cyclic translate covering): every nonempty subset `E ⊆ ZMod p` (`p` prime)
   covers all of `ZMod p` using at most `⌈(p / |E|) * log (p + 1)⌉` translates `t_i + E`.
2. `H2` (polylogarithmic `k`-AP Ramsey in `ZMod p` for `k >= 5`): for every `k >= 5`,
   `C > 0`, and all sufficiently large primes `p`, every `q`-coloring of `ZMod p` with
   `0 < q <= C * (log p)^2` contains a nontrivial monochromatic `k`-term progression.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R3

open Filter Real
open scoped Classical

/-- Every nonempty subset `E` of `ZMod p` covers `ZMod p` by at most
`⌈(p / |E|) * log (p + 1)⌉` translates. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ E : Finset (ZMod p), E.Nonempty →
    ∃ (q : ℕ) (t : Fin q → ZMod p),
      q ≤ Nat.ceil (((p : ℝ) / (E.card : ℝ)) * Real.log ((p : ℝ) + 1)) ∧
      ∀ x : ZMod p, ∃ i : Fin q, x - t i ∈ E

/-- Polylogarithmic `k`-AP Ramsey bound in `ZMod p` for `k >= 5`: every coloring with at
most `C * (log p)^2` colors contains a nontrivial monochromatic `k`-term progression. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ C : ℝ, 0 < C → ∀ᶠ p : ℕ in Filter.atTop, p.Prime →
    ∀ (q : ℕ), 0 < q → (q : ℝ) ≤ C * Real.log (p : ℝ) ^ 2 →
      ∀ c : ZMod p → Fin q,
        ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → c (a + (i : ZMod p) * d) = c a

lemma log_succ_le_two_log {p : ℕ} (hp2 : 2 ≤ p) :
    Real.log ((p : ℝ) + 1) ≤ 2 * Real.log (p : ℝ) := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hle : (p : ℝ) + 1 ≤ (p : ℝ) ^ 2 := by nlinarith
  calc
    Real.log ((p : ℝ) + 1) ≤ Real.log ((p : ℝ) ^ 2) := Real.log_le_log (by positivity) hle
    _ = 2 * Real.log (p : ℝ) := by rw [Real.log_pow]; norm_num

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3.H2 := by
  intro h1 h2 k hk δ hδ
  have hlog_top : Tendsto (fun p : ℕ => Real.log (p : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hramsey := h2 k hk (3 / δ) (by positivity)
  filter_upwards [hramsey, eventually_ge_atTop (2 : ℕ),
    hlog_top.eventually_ge_atTop (max 1 (Real.sqrt δ))] with p hram hp2 hlogp
  intro hprime E hfree
  by_contra hgt
  have hEgt : δ * (p : ℝ) / Real.log (p : ℝ) < (E.card : ℝ) := lt_of_not_ge hgt
  have hlog1 : 1 ≤ Real.log (p : ℝ) := (le_max_left _ _).trans hlogp
  have hlog_pos : 0 < Real.log (p : ℝ) := by linarith
  have hlog_sq_ge : δ ≤ Real.log (p : ℝ) ^ 2 := by
    have hsq : Real.sqrt δ ≤ Real.log (p : ℝ) := (le_max_right _ _).trans hlogp
    calc
      δ = Real.sqrt δ ^ 2 := (Real.sq_sqrt hδ.le).symm
      _ ≤ Real.log (p : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg δ) hsq 2
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hEposR : (0 : ℝ) < (E.card : ℝ) := lt_trans (by positivity) hEgt
  have hEne : E.Nonempty := Finset.card_pos.mp (by exact_mod_cast hEposR)
  obtain ⟨q, t, hq_le, hcov⟩ := h1 p hprime E hEne
  have hq_pos : 0 < q := by
    obtain ⟨i, _⟩ := hcov (0 : ZMod p)
    exact Fin.pos i
  have hdiv_lt : (p : ℝ) / (E.card : ℝ) < Real.log (p : ℝ) / δ := by
    rw [div_lt_div_iff₀ hEposR hδ]
    have h1 := (div_lt_iff₀ hlog_pos).mp hEgt
    nlinarith
  have hlog_succ : Real.log ((p : ℝ) + 1) ≤ 2 * Real.log (p : ℝ) := log_succ_le_two_log hp2
  have hlog_succ_nn : 0 ≤ Real.log ((p : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hprod_le : ((p : ℝ) / (E.card : ℝ)) * Real.log ((p : ℝ) + 1) ≤
      (2 / δ) * Real.log (p : ℝ) ^ 2 := by
    calc
      ((p : ℝ) / (E.card : ℝ)) * Real.log ((p : ℝ) + 1)
          ≤ (Real.log (p : ℝ) / δ) * (2 * Real.log (p : ℝ)) :=
            mul_le_mul hdiv_lt.le hlog_succ hlog_succ_nn (by positivity)
      _ = (2 / δ) * Real.log (p : ℝ) ^ 2 := by ring
  have h1_le : (1 : ℝ) ≤ (1 / δ) * Real.log (p : ℝ) ^ 2 := by
    rw [one_div_mul_eq_div, le_div_iff₀ hδ]
    linarith
  have hq_real : (q : ℝ) ≤ (3 / δ) * Real.log (p : ℝ) ^ 2 := by
    have hceil : (Nat.ceil (((p : ℝ) / (E.card : ℝ)) * Real.log ((p : ℝ) + 1)) : ℝ) <
        ((p : ℝ) / (E.card : ℝ)) * Real.log ((p : ℝ) + 1) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hq_cast : (q : ℝ) ≤ (Nat.ceil (((p : ℝ) / (E.card : ℝ)) * Real.log ((p : ℝ) + 1)) : ℝ) := by
      exact_mod_cast hq_le
    have hsum3 : (2 / δ) * Real.log (p : ℝ) ^ 2 + (1 / δ) * Real.log (p : ℝ) ^ 2 =
        (3 / δ) * Real.log (p : ℝ) ^ 2 := by ring
    linarith
  let c : ZMod p → Fin q := fun x => Classical.choose (hcov x)
  have hc_mem : ∀ x : ZMod p, x - t (c x) ∈ E := fun x => Classical.choose_spec (hcov x)
  obtain ⟨a, d, hd0, hmono⟩ := hram hprime q hq_pos hq_real c
  apply hfree
  refine ⟨a - t (c a), d, hd0, fun i hi => ?_⟩
  have hci : c (a + (i : ZMod p) * d) = c a := hmono i hi
  have hmem := hc_mem (a + (i : ZMod p) * d)
  rw [hci] at hmem
  have hshift : a + (i : ZMod p) * d - t (c a) = a - t (c a) + (i : ZMod p) * d := by ring
  rwa [← hshift]

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R3
