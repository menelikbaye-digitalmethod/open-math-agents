import Mathlib

/-!
# Two solutions of the constrained equations

Source: https://math.stackexchange.com/questions/3163862
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

The two displayed pairs satisfy the constrained equations with their
specified floor and ceiling. The coefficients use exact rational arithmetic.
-/

namespace OMA.S_mse_3163862

def satisfies (N k : ℤ) : Prop :=
  let m := ⌊(((4*(k:ℚ)+5)^2-1)/(4*(k:ℚ)+5+(N:ℚ)))⌋
  let a := (N-3)/4 - 3*(k+1)+m
  let b := 16*k^2+(40-4*m)*k-m*(N+5)+24
  let c := 5*k-m
  let u : ℚ := (c:ℚ)^2 + 4*(k:ℚ)*(N:ℚ)-(((N:ℚ)^2-30*(N:ℚ)+609)/16)
  let v : ℚ := 10*(k:ℚ)-2*(m:ℚ)+((N:ℚ)+25)/2
  N % 4 = 3 ∧ 0 < k ∧ k ≤ (N-3)/4 ∧ v ≠ 0 ∧
    (a+1)^2 = 2*(N+1)-4*k-b ∧ c = ⌈u/v⌉

theorem main : satisfies 95 14 ∧ satisfies 119 19 := by
  sorry

end OMA.S_mse_3163862