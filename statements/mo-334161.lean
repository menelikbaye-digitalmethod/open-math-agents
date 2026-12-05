import Mathlib

/-!
# Distribution of squarefree integers with balanced prime divisors
Source: https://mathoverflow.net/questions/334161
Credit: @RGerhardt-Pressmind.
-/
namespace OMA.S_mo_334161

open Filter Topology
def Balanced (a b : ℝ) (n : ℕ) : Prop :=
  Squarefree n ∧ ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors,
    a * p < q ∧ (q : ℝ) < b * p
def HasDivisor (ε : ℝ) (n : ℕ) : Prop :=
  ∃ d ∈ n.divisors, (n : ℝ) ^ ((1 : ℝ)/4 - ε) < d ∧
    (d : ℝ) < (n : ℝ) ^ ((1 : ℝ)/4 + ε)
noncomputable def count (P : ℕ → Prop) (X : ℕ) : ℝ := by
  classical
  exact (((Finset.Icc 1 X).filter P).card : ℕ) |> Nat.cast
def bothOrders (a b ε : ℝ) : Prop :=
  let k : ℕ := if ε < (1 : ℝ)/12 then 4 else 3
  ∃ L U : ℝ, 0 < L ∧ 0 < U ∧ ∀ᶠ X : ℕ in atTop,
    let scale := (X : ℝ) / Real.log X ^ k
    L * scale ≤ count (fun n => Balanced a b n ∧ HasDivisor ε n) X ∧
      count (fun n => Balanced a b n ∧ HasDivisor ε n) X ≤ U * scale
theorem main : ∀ a b : ℝ, 0 < a → a < 1 → 1 < b →
  Tendsto (fun X : ℕ => count (Balanced a b) X * Real.log X / X) atTop (𝓝 1) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1/4 → bothOrders a b ε := by
  sorry

end OMA.S_mo_334161
