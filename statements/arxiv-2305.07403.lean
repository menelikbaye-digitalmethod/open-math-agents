import Mathlib

/-!
# Real zero amalgamation over two shared variables

Source: https://arxiv.org/html/2305.07403, Conjectures 7.6 and 7.7.
A real zero polynomial is nonzero at the origin and has only real
roots on every line through the origin. The two restrictions and
their agreement can be tested by equality of their values at every
real input, since the coefficient field is infinite.
-/

namespace OMA.S_arxiv_2305_07403

abbrev Poly (V : Type) := MvPolynomial V ℝ
abbrev Shared := Fin 2
abbrev With (m : ℕ) := Shared ⊕ Fin m
abbrev Combined (m n : ℕ) := Shared ⊕ (Fin m ⊕ Fin n)

def RealZero {V : Type} (p : Poly V) : Prop :=
  MvPolynomial.eval (fun _ => 0) p ≠ 0 ∧
    ∀ (a : V → ℝ) (t : ℂ),
      MvPolynomial.eval₂ (algebraMap ℝ ℂ) (fun i => t * (a i : ℂ)) p = 0 →
        t.im = 0

def Agree {m n : ℕ} (p : Poly (With m)) (q : Poly (With n)) : Prop :=
  ∀ x : Shared → ℝ,
    MvPolynomial.eval (Sum.elim x (fun _ => 0)) p =
      MvPolynomial.eval (Sum.elim x (fun _ => 0)) q

def Amalgam {m n : ℕ} (p : Poly (With m)) (q : Poly (With n))
    (r : Poly (Combined m n)) : Prop :=
  (∀ (x : Shared → ℝ) (y : Fin m → ℝ),
      MvPolynomial.eval (Sum.elim x (Sum.elim y (fun _ => 0))) r =
        MvPolynomial.eval (Sum.elim x y) p) ∧
  (∀ (x : Shared → ℝ) (z : Fin n → ℝ),
      MvPolynomial.eval (Sum.elim x (Sum.elim (fun _ => 0) z)) r =
        MvPolynomial.eval (Sum.elim x z) q)

theorem main :
    ∀ (m n : ℕ) (p : Poly (With m)) (q : Poly (With n)),
      RealZero p → RealZero q → Agree p q →
      (∃ r : Poly (Combined m n), RealZero r ∧ Amalgam p q r) ∧
      (∀ d : ℕ, p.totalDegree ≤ d → q.totalDegree ≤ d →
        ∃ r : Poly (Combined m n), RealZero r ∧ Amalgam p q r ∧ r.totalDegree ≤ d) := by
  sorry

end OMA.S_arxiv_2305_07403
