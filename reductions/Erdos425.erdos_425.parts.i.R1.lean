import FormalConjectures.ErdosProblems.«425»

/-!
# Frontier-reducer split of Erdos425.erdos_425.parts.i (template d)

H1: the limit exists (0 allowed). H2: the quantity is eventually bounded below by a positive constant (no limit needed). Neither implies the other; together the limit is positive.
-/
namespace OMA.R_Erdos425_erdos_425_parts_i_R1

open Filter Asymptotics Erdos425


def H1 : Prop :=
  ∃ L : ℝ, Tendsto (fun n : ℕ => ((pairProductExtremal n : ℝ) - (Nat.primeCounting n : ℝ)) / ((n : ℝ) ^ ((3 : ℝ) / 4) * (Real.log n) ^ (-(3 : ℝ) / 2))) atTop (nhds L)

def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop, c ≤ (fun n : ℕ => ((pairProductExtremal n : ℝ) - (Nat.primeCounting n : ℝ)) / ((n : ℝ) ^ ((3 : ℝ) / 4) * (Real.log n) ^ (-(3 : ℝ) / 2))) x

theorem main : H1 → H2 → type_of% @Erdos425.erdos_425.parts.i := by
  intro h1 h2
  obtain ⟨L, hL⟩ := h1
  obtain ⟨c, hc, hev⟩ := h2
  exact ⟨L, lt_of_lt_of_le hc (ge_of_tendsto hL hev), hL⟩

end OMA.R_Erdos425_erdos_425_parts_i_R1
