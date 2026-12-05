import Mathlib

/-! # Integrable modules of the affine Lie algebra su(2)_k
https://mathoverflow.net/questions/429935

Coordinates of the extended Cartan are relative to H,c,d. The form is the basic invariant form; both simple roots have squared length two. -/
namespace OMA.S_mo_429935
abbrev Cartan := ℂ × ℂ × ℂ
def form (u v : Cartan) : ℂ := 2*u.1*v.1 + u.2.1*v.2.2 + u.2.2*v.2.1
def alpha (v : Cartan) : ℂ := 2*v.1
def delta (v : Cartan) : ℂ := v.2.2
def represents (a : Cartan → ℂ) (u : Cartan) : Prop := ∀ v, form u v = a v
def naturalLabel (z : ℂ) : Prop := ∃ n : ℕ, z = n

theorem main : (∀ u, represents (fun v => delta v - alpha v) u ↔ u = (-1,1,0)) ∧
    (∀ u, represents alpha u ↔ u = (1,0,0)) ∧
    (∀ (k : ℕ) (w : Cartan →ₗ[ℂ] ℂ), w (0,1,0) = k →
      w (-1,1,0) = k - w (1,0,0) ∧
      ((naturalLabel (w (-1,1,0)) ∧ naturalLabel (w (1,0,0))) ↔
        ∃ j : Fin (k+1), w (1,0,0) = (j.val : ℂ))) ∧
    ∀ (k : ℕ) (j : Fin (k+1)) (q : ℂ), ∃ w : Cartan →ₗ[ℂ] ℂ,
      w (0,1,0) = k ∧ w (1,0,0) = (j.val : ℂ) ∧ w (0,0,1) = q := by sorry
end OMA.S_mo_429935
