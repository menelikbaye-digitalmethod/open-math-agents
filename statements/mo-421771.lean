import Mathlib
/-! # Handling sums of correlated random variables with a directed path structure
https://mathoverflow.net/questions/421771 -/
namespace OMA.S_mo_421771
/-- Expectation over independent root-edge signs, generated one edge at a time. -/
def avg (q : ℝ) : (d : ℕ) → ((Fin d → ℤ) → ℝ) → ℝ
| 0, f => f (fun _ => 1)
| d+1, f => (1-q) * avg q d (fun s => f (Fin.cons 1 s)) + q * avg q d (fun s => f (Fin.cons (-1) s))
/-- The bottom-row path sum grouped by its first step; a is the vector of signed continuation path sums. -/
def win {d : ℕ} (a s : Fin d → ℤ) : ℝ := if 0 < ∑ i, s i * a i then 1 else 0
/-- Uniform obstruction for every fixed root degree, hence also four directed steps. The law of the continuation sums may vary arbitrarily with depth. -/
theorem main : ∀ (d : ℕ), 0 < d → ∀ q : ℝ, 0 < q → q < 1/2 → ∀ (Ω : ℕ → Type) [∀ n, Fintype (Ω n)] (w : (n : ℕ) → Ω n → ℝ), (∀ n x, 0 ≤ w n x) → (∀ n, ∑ x, w n x = 1) → ∀ a : (n : ℕ) → Ω n → Fin d → ℤ, ¬ Filter.Tendsto (fun n => ∑ x, w n x * avg q d (win (a n x))) Filter.atTop (nhds 1) := by sorry
end OMA.S_mo_421771
