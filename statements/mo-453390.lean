import Mathlib

/-! # The monoid of stably-free modules over integral group rings
https://mathoverflow.net/questions/453390 -/

namespace OMA.S_mo_453390

universe u

def collapse {M : Type u} [AddCommMonoid M] (N : AddSubmonoid M) : Setoid M where
  r x y := x = y ∨ (x ∈ N ∧ y ∈ N)
  iseqv := ⟨fun x => Or.inl rfl, fun h => h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm),
    fun h k => h.elim (fun e => e ▸ k) (fun e => k.elim (fun d => d.symm ▸ Or.inr e)
      (fun d => Or.inr ⟨e.1, d.2⟩))⟩

def Point {M : Type u} [AddCommMonoid M] (N : AddSubmonoid M) := Quotient (collapse N)

def project {M : Type u} [AddCommMonoid M] {N : AddSubmonoid M} (x : M) : Point N :=
  Quotient.mk _ x

theorem main : ∀ {M : Type u} [AddCommMonoid M] (N : AddSubmonoid M) (f : N),
    (∀ x : M, ∃ k l : ℕ, x + k • (f : M) = l • (f : M)) →
    ∃ act : N → Point N → Point N,
      (∀ n x, act n (project x) = project ((n : M) + x)) ∧
      (∀ q, act 0 q = q) ∧
      (∀ n m q, act (n + m) q = act n (act m q)) ∧
      (∀ n, act n (project (0 : M)) = project (0 : M)) ∧
      (∀ x : M, project x = (project 0 : Point N) ↔ x ∈ N) ∧
      (∀ x y : M, x ∉ N → (project x = (project y : Point N) ↔ x = y)) ∧
      (∀ q, ∃ k : ℕ, act (k • f) q = project (0 : M)) ∧
      (Subsingleton (Point N) ↔ N = ⊤) ∧
      (∀ (A : Type u) (g : M → A), (∀ x ∈ N, g x = g 0) →
        ∃! h : Point N → A, ∀ x, h (project x) = g x) := by sorry

end OMA.S_mo_453390
