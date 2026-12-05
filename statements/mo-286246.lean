import Mathlib

/-! The connection between Lie algebroids and foliations
https://mathoverflow.net/questions/286246 -/
namespace OMA.S_mo_286246

def anchor (p : ℝ × ℝ) (a : ℝ) : ℝ × ℝ := (a, (2*p.1)*a)
def shear (p : ℝ × ℝ) : ℝ × ℝ := (p.1,p.2+p.1^2)
def leaf (c t : ℝ) : ℝ × ℝ := shear (t,c)
noncomputable def br (f g : ℝ → ℝ) (t : ℝ) := f t * deriv g t - g t * deriv f t
/-- Tangential vector-field bracket in ambient components along a parametrized leaf;
its x coordinate is the speed in the leaf parameter. -/
noncomputable def vbr (X Y : ℝ → ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  ((X t).1 * deriv (fun s => (Y s).1) t - (Y t).1 * deriv (fun s => (X s).1) t,
   (X t).1 * deriv (fun s => (Y s).2) t - (Y t).1 * deriv (fun s => (X s).2) t)
def push (c : ℝ) (f : ℝ → ℝ) (s : ℝ) := anchor (leaf c s) (f s)
def split (v : ℝ × ℝ) := v.1

theorem main :
    ContDiff ℝ (⊤ : ℕ∞) shear ∧ Function.Bijective shear ∧
    (∀ p : ℝ × ℝ, Function.Injective (anchor p)) ∧
    (∀ c t : ℝ, HasDerivAt (leaf c) (anchor (leaf c t) 1) t) ∧
    (∀ c t : ℝ, HasDerivAt (fun s => anchor (leaf c s) 1) (0,2) t) ∧
    (∀ p v, v ∈ Set.range (anchor p) → anchor p (split v) = v) ∧
    (∀ c t f g, DifferentiableAt ℝ f t → DifferentiableAt ℝ g t →
      push c (br f g) t = vbr (push c f) (push c g) t ∧
      br (split ∘ push c f) (split ∘ push c g) t - split (vbr (push c f) (push c g) t) = 0) := by sorry
end OMA.S_mo_286246
