import FormalConjectures.GreensOpenProblems.«61»

/-!
# Frontier-reducer split of Green61.green_61 (template e)

H1 is the eventual fixed-exponent family (every ε > 0, all large n); H2 is the bound with exponent 0 on the whole range. H1 says nothing about small n, H2 nothing about growth; a diagonal choice of ε(n) -> 0 joins them.
-/
namespace OMA.R_Green61_green_61_R1

open Filter Asymptotics Green61 Pointwise

lemma fr_diag (B : ℕ → ℝ → Prop) (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, B n ε) :
    ∃ f : ℕ → ℝ, Tendsto f atTop (nhds 0) ∧ ∀ᶠ n : ℕ in atTop, B n (f n) := by
  have h' : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, B n (1 / ((k : ℝ) + 1)) := fun k =>
    eventually_atTop.mp (h _ (by positivity))
  choose N hN using h'
  let M : ℕ → ℕ := fun k => (Finset.range (k + 1)).sup N
  have hNM : ∀ k, N k ≤ M k := fun k => Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self k))
  let κ : ℕ → ℕ := fun n => Nat.findGreatest (fun k => M k ≤ n) n
  have hκ : Tendsto κ atTop atTop := by
    rw [tendsto_atTop]
    intro K
    filter_upwards [eventually_ge_atTop (max (M K) K)] with n hn
    exact Nat.le_findGreatest (le_of_max_le_right hn) (le_of_max_le_left hn)
  refine ⟨fun n => 1 / ((κ n : ℝ) + 1), tendsto_one_div_add_atTop_nhds_zero_nat.comp hκ, ?_⟩
  filter_upwards [eventually_ge_atTop (M 0)] with n hn
  have hs : M (κ n) ≤ n := Nat.findGreatest_spec (P := fun k => M k ≤ n) (Nat.zero_le n) hn
  exact hN (κ n) n ((hNM _).trans hs)

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ (A : Finset ℕ), (Finset.Icc 1 n).image (· ^ 2) ⊆ A + A → ((n : ℝ) ^ (1 - ε)) ≤ A.card

def H2 : Prop :=
  ∀ n : ℕ, n ≥ 1 → ∀ (A : Finset ℕ), (Finset.Icc 1 n).image (· ^ 2) ⊆ A + A → (1 : ℝ) ≤ A.card

theorem main : H1 → H2 → type_of% @Green61.green_61 := by
  intro h1 h2
  obtain ⟨g, hg, hev⟩ := fr_diag (fun n ee => ∀ (A : Finset ℕ), (Finset.Icc 1 n).image (· ^ 2) ⊆ A + A → ((n : ℝ) ^ (1 - ee)) ≤ A.card) (h1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨fun n => if n < N then (1) else g n, ?_, ?_⟩
  · refine hg.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    simp [not_lt.mpr hn]
  · intro n hn1
    by_cases hnN : n < N
    · simp only [hnN, if_true, if_false, sub_self, Real.rpow_zero]
      exact h2 n hn1
    · simp only [hnN, if_true, if_false, sub_self, Real.rpow_zero]
      exact hN n (not_lt.mp hnN)

end OMA.R_Green61_green_61_R1
