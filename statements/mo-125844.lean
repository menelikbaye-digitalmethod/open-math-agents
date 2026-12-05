import Mathlib
/-! # Conjugacy classes of elements in free groups. One-variable equations.
Source: https://mathoverflow.net/questions/125844
The proposed bound is at most n distinct conjugates, for the stated integer exponents.
-/
namespace OMA.S_mo_125844
 def W {r : ℕ} (n : ℕ) (a : Fin (n+1) → FreeGroup (Fin r))
    (u x : FreeGroup (Fin r)) (k : Fin n → ℤ) : FreeGroup (Fin r) :=
  ((List.finRange n).map (fun i => a i.castSucc * x⁻¹ * u ^ (k i) * x)).prod * a (Fin.last n)
 theorem main : ∀ (r n : ℕ), 2 ≤ r → 0 < n →
    ∀ (a : Fin (n+1) → FreeGroup (Fin r)) (u : FreeGroup (Fin r)) (k : Fin n → ℤ),
    (∀ i, a i ≠ 1) → u ≠ 1 →
    ∀ S : Finset (FreeGroup (Fin r)),
    (∀ x ∈ S, ∃ l : ℤ, W n a u x k = u ^ l) →
    Set.InjOn (fun x => x⁻¹ * u * x) (↑S : Set (FreeGroup (Fin r))) → S.card ≤ n := by sorry
end OMA.S_mo_125844
