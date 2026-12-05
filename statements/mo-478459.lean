import Mathlib

/-! Source: https://mathoverflow.net/questions/478459 -/

open scoped BigOperators

namespace OMA.S_mo_478459

abbrev Position (N : ℕ) := ↥(Finset.Icc (-(N : ℤ)) (N : ℤ))

def zeroPosition (N : ℕ) : Position N :=
  ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

def close {N : ℕ} (K : ℕ) (x y : Position N) : Prop :=
  |(y : ℤ) - (x : ℤ)| ≤ (K : ℤ)

noncomputable def count (K N : ℕ) : ℕ → Position N → ℕ
  | 0, _ => 1
  | T + 1, x => by
    classical
    exact ∑ y : Position N, if close K x y then count K N T y else 0

def LipschitzWalk (K N T : ℕ) :=
  {f : Fin (T + 1) → Position N // f 0 = zeroPosition N ∧
    ∀ i j : Fin (T + 1), |(f j : ℤ) - (f i : ℤ)| ≤
      (K : ℤ) * |(j.val : ℤ) - (i.val : ℤ)|}

/-- Count bounded K-Lipschitz functions by conditioning on their first step. -/
theorem main : ∀ T K N : ℕ,
    Nat.card (LipschitzWalk K N T) = count K N T (zeroPosition N) := by sorry

end OMA.S_mo_478459
