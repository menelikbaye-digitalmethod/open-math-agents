import Mathlib
/-! # Bar constructions of A-infinity-algebras and rectifications
https://mathoverflow.net/questions/430059

Counterexample to the proposed topological monoid construction: act on the based real line by summing inputs weighted by reciprocal interval length. -/
namespace OMA.S_mo_430059
/-- Left endpoint and length of each of a family of little intervals. -/
abbrev Config (I : Type*) := {p : I → ℝ × ℝ // (∀ i, 0 ≤ (p i).1 ∧ 0 < (p i).2 ∧ (p i).1 + (p i).2 ≤ 1) ∧ ∀ i j, i ≠ j → (p i).1 + (p i).2 ≤ (p j).1 ∨ (p j).1 + (p j).2 ≤ (p i).1}
noncomputable def act {I : Type*} [Fintype I] (p : Config I) (x : I → ℝ) := ∑ i, x i / (p.val i).2
abbrev Moore := {p : ℝ × ℝ // 0 ≤ p.2 ∧ (p.2 = 0 → p.1 = 0)}
theorem main :
 (∀ (I : Type) [Fintype I], Continuous (fun a : Config I × (I → ℝ) => act a.1 a.2)) ∧
 (∀ (p : Config Unit) (h : (p.val ()).2 = 1) (x : Unit → ℝ), act p x = x ()) ∧
 (∀ (I J : Type) [Fintype I] [Fintype J] (e : I ≃ J) (p : Config I) (q : Config J) (h : ∀ i, q.val (e i) = p.val i) (x : J → ℝ), act p (x ∘ e) = act q x) ∧
 (∀ (I : Type) (J : I → Type) [Fintype I] [∀ i, Fintype (J i)] (p : Config I) (q : ∀ i, Config (J i)) (r : Config (Sigma J)) (hr : ∀ i j, (r.val ⟨i,j⟩).2 = (p.val i).2 * ((q i).val j).2) (x : Sigma J → ℝ), act r x = act p (fun i => act (q i) (fun j => x ⟨i,j⟩))) ∧
 ¬ ∃ m : Moore × Moore → Moore, Continuous m ∧ ∀ a b : Moore, 0 < a.val.2 → 0 < b.val.2 → (m (a,b)).val.1 = a.val.1 / (a.val.2 / (a.val.2 + b.val.2)) + b.val.1 / (b.val.2 / (a.val.2 + b.val.2)) := by sorry
end OMA.S_mo_430059
