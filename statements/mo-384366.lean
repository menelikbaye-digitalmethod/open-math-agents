import Mathlib

namespace OMA.S_mo_384366

abbrev Form := ℤ × ℤ × ℤ

def value (f : Form) (x y : ℤ) : ℤ := f.1*x^2 + f.2.1*x*y + f.2.2*y^2

def proper (f g : Form) : Prop :=
  ∃ p q r s : ℤ, p*s-q*r = 1 ∧
    g.1 = value f p r ∧
    g.2.1 = 2*f.1*p*q + f.2.1*(p*s+q*r) + 2*f.2.2*r*s ∧
    g.2.2 = value f q s

def nice (f : Form) : Prop := ∃ a m c : ℤ, proper f (a,m*c,a*c)

def orderFour (f : Form) : Prop :=
  ∃ u v w : ℤ, IsCoprime u v ∧ proper f (u,v,u*w) ∧
    let sq : Form := (u^2,v,w)
    proper sq (u^2,-v,w) ∧ ¬ ∃ x y : ℤ, value sq x y = 1

theorem main : orderFour (14,8,29) ∧ ¬ nice (14,8,29) ∧
    ∃ g : Form, (∀ x y : ℤ, x ≠ 0 ∨ y ≠ 0 → 0 < value g x y) ∧ orderFour g ∧ ¬ proper (14,8,29) g ∧ ¬ nice g := by
  sorry

end OMA.S_mo_384366
