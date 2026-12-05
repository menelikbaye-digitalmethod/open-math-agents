import Mathlib
/-! # Szemerédi's regularity lemma for binary operations
https://mathoverflow.net/questions/372513
A simultaneous weak regularity decomposition into a bounded list of signed monochromatic rectangles. Their sides generate a common partition. -/
namespace OMA.S_mo_372513
abbrev Rect (n : ℕ) := Finset (Fin n) × Finset (Fin n) × Fin n × ℝ
noncomputable def valR {n : ℕ} (r : Rect n) (x y z : Fin n) : ℝ := if x ∈ r.1 ∧ y ∈ r.2.1 ∧ z = r.2.2.1 then r.2.2.2 else 0
noncomputable def err {n : ℕ} (op : Fin n → Fin n → Fin n) (L : List (Rect n)) (x y z : Fin n) : ℝ := (if op x y = z then 1 else 0) - (L.map (fun r => valR r x y z)).sum
theorem main : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ n : ℕ, 0 < n → ∀ op : Fin n → Fin n → Fin n, ∃ L : List (Rect n), L.length ≤ K ∧ ∀ X Y : Finset (Fin n), ∀ z, |∑ x ∈ X, ∑ y ∈ Y, err op L x y z| ≤ ε * (n : ℝ)^2 := by sorry
end OMA.S_mo_372513
