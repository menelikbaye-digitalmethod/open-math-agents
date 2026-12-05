import Mathlib
/-! # Using topological pressure to determine a subshift of finite type
https://mathoverflow.net/questions/149633 -/
namespace OMA.S_mo_149633
abbrev Graph (n : ℕ) := Finset (Fin n × Fin n)
def legal {n} (A : Graph n) (x : ℕ → Fin n) := ∀ t, (x t, x (t+1)) ∈ A
def seen {n} (x : ℕ → Fin n) (t k : ℕ) : Graph n := (Finset.range k).image (fun j => (x (t+j), x (t+j+1)))
/-- Closed-walk characterization of a strongly connected graph on the full vertex set. -/
def irreducible {n} (A : Graph n) := ∃ (x : ℕ → Fin n) (p : ℕ), 0 < p ∧ Function.Surjective x ∧ legal A x ∧ (∀ t, x (t+p) = x t) ∧ ∀ t, seen x t p = A
/-- Cylinder partition pressure, via subadditivity of log partition sums. -/
noncomputable def pressure {n} (A : Graph n) (f : (ℕ → Fin n) → ℝ) := sInf (Set.range fun m : {k : ℕ // 0 < k} => sSup {v : ℝ | ∃ (s : Finset (Fin m.val → Fin n)) (r : (Fin m.val → Fin n) → ℕ → Fin n), s.Nonempty ∧ (∀ w ∈ s, legal A (r w) ∧ ∀ i : Fin m.val, r w i = w i) ∧ v = Real.log (∑ w ∈ s, Real.exp (∑ j : Fin m.val, f (fun l => r w (j.val+l)))) / m.val})
theorem main : ∀ n : ℕ, 0 < n → ∃ (k : ℕ) (f : (ℕ → Fin n) → ℝ), (∀ x y, (∀ i < k, x i = y i) → f x = f y) ∧ Set.InjOn (fun A : Graph n => pressure A f) {A | irreducible A} := by sorry
end OMA.S_mo_149633
