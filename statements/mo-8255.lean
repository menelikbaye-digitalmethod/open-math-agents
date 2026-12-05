import Mathlib

/-!
# Area vectors of triangulated polytopes are not fixed by their boundary
Source: https://mathoverflow.net/questions/8255
Credit: @RGerhardt-Pressmind
-/
namespace OMA.S_mo_8255
abbrev V := Fin 3 → ℝ
/-- Oriented area-normal of a triangle, [(b-a)×(c-a)]/2. -/
noncomputable def face (a b c : V) (j : Fin 3) : ℝ :=
 ((b (j+1)-a (j+1))*(c (j+2)-a (j+2))-(b (j+2)-a (j+2))*(c (j+1)-a (j+1)))/2
def o : V := fun _ => 0
def e : V := ![1,0,0]
noncomputable def apex (t : ℝ) : V := ![1/4,1/4,t]

theorem main :
(∀ a b c d : V, face b c d - face a c d + face a b d - face a b c = 0) ∧
(∀ a b c p : V, face a b p + face b c p + face c a p = face a b c) ∧
(∀ a b c : V, face b a c = -face a b c) ∧
(∀ (n : ℕ) [NeZero n] (p x : Fin n → ℝ), (∀ i, 0<p i) →
 (∑ i, p i)=1 → (∀ i, 0≤x i) → (∑ i, x i)=1 → ∃ k : Fin n, ∃ t : ℝ,
  0≤t ∧ t≤1 ∧ x k-t*p k=0 ∧ (∀ i, 0≤x i-t*p i) ∧ (∑ i, (x i-t*p i))=1-t) ∧
(∀ t u : ℝ, 0<t → t<1/2 → 0<u → u<1/2 → t≠u → face o e (apex t) ≠ face o e (apex u)) := by
  sorry
end OMA.S_mo_8255
