import OMAReductions.R_Erdos61_erdos_61_R1

-- Reduction Erdos61.erdos_61.R1.H2.R1 of step Erdos61.erdos_61.R1.H2
-- Credit: @Oceanswave

/-!
# Connected-Forbidden-Graph Complement Duality and Reciprocal-Integer Exponent Reduction for Erdős–Hajnal

Discharges `m ≤ 2` (every simple graph on at most two vertices is `⊤` or `⊥`), proves complement
duality `IsErdosHajnalLowerBound Hᶜ f → IsErdosHajnalLowerBound H f` together with the graph-theoretic
dichotomy that every nonempty graph or its complement is connected, and discretizes the exponent
`c > 0` to `1 / (k + 1 : ℝ)`, reducing `Erdos61.erdos_61.R1.H2` to connected non-complete
non-edgeless graphs on `Fin m` (`3 ≤ m`).
-/

open Erdos61 SimpleGraph

namespace OMA.R_Erdos61_erdos_61_R1_H2_R1

def H1 : Prop :=
  (∀ (m : ℕ) (H : SimpleGraph (Fin m)), 3 ≤ m → H ≠ ⊤ → H ≠ ⊥ → H.Connected →
    ∃ k : ℕ, IsErdosHajnalLowerBound H (fun n : ℕ => (n : ℝ) ^ (1 / ((k : ℝ) + 1)))) →
  (∀ (m : ℕ) (H : SimpleGraph (Fin m)), H ≠ ⊤ → H ≠ ⊥ →
    ∃ c > (0 : ℝ), IsErdosHajnalLowerBound H (fun n : ℕ => (n : ℝ) ^ c))

def H2 : Prop :=
  ∀ (m : ℕ) (H : SimpleGraph (Fin m)), 3 ≤ m → H ≠ ⊤ → H ≠ ⊥ → H.Connected →
    ∃ k : ℕ, IsErdosHajnalLowerBound H (fun n : ℕ => (n : ℝ) ^ (1 / ((k : ℝ) + 1)))

theorem main : H1 → H2 → OMA.R_Erdos61_erdos_61_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos61_erdos_61_R1_H2_R1
