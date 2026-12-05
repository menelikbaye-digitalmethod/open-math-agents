import Mathlib

/-!
# The sharp centered Littlewood–Offord bound for odd length

Source: https://mathoverflow.net/questions/371233
Credit: @marcusbuffett

A subset records which signs are positive. For an odd number 2k+1 of real
weights of absolute value at least one, the question asks whether the
count obtained by using one weight 2 and all other weights 1 is maximal.
That choice gives twice the number of (k+1)-subsets of a 2k-element set.
-/

namespace OMA.S_mo_371233

open Finset

noncomputable def score {n : ℕ} (a : Fin n → ℝ) (s : Finset (Fin n)) : ℝ :=
  ∑ i, if i ∈ s then a i else -a i

noncomputable def centered {n : ℕ} (a : Fin n → ℝ) : Finset (Finset (Fin n)) := by
  classical
  exact univ.filter fun s => |score a s| < 1

theorem main : ∀ k : ℕ,
    (∀ a : Fin (2 * k + 1) → ℝ, (∀ i, 1 ≤ |a i|) →
      (centered a).card ≤ 2 * (2 * k).choose (k + 1)) ∧
    (centered (fun i : Fin (2 * k + 1) => if i = 0 then 2 else 1)).card =
      2 * (2 * k).choose (k + 1) := by
  sorry

end OMA.S_mo_371233
