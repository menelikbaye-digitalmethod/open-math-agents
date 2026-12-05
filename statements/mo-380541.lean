import Mathlib

open scoped BigOperators LinearAlgebra.Projectivization

namespace OMA.S_mo_380541

abbrev Vec (r : ℕ) := Fin r → ℂ

abbrev Monomial (r : ℕ) := {p : Fin r × Fin r // p.1 ≤ p.2}

abbrev Quad (r : ℕ) := Monomial r → ℂ

def evalQuad {r : ℕ} (q : Quad r) (x : Vec r) : ℂ :=
  ∑ p, q p * (x p.val.1 * x p.val.2)

def baseLocus {r : ℕ} {ι : Type*} (q : ι → Quad r) : Set (ℙ ℂ (Vec r)) :=
  {p | ∃ (x : Vec r) (hx : x ≠ 0), Projectivization.mk ℂ x hx = p ∧
    ∀ i, evalQuad (q i) x = 0}

noncomputable def mono {r : ℕ} (p : Monomial r) : Quad r := Pi.single p 1

abbrev AxisIndex (r k : ℕ) :=
  {p : Monomial r // ¬ (p.val.1 = p.val.2 ∧ p.val.1.val < k)}

noncomputable def axisQuad {r k : ℕ} (p : AxisIndex r k) : Quad r := mono p.val

def anchor (n : ℕ) : Monomial (n+3) := ⟨(0, 1), Fin.zero_le _⟩

abbrev FrameIndex (n : ℕ) :=
  {p : Monomial (n+3) // p.val.1 < p.val.2 ∧ p ≠ anchor n}

noncomputable def frameQuad {n : ℕ} (p : FrameIndex n) : Quad (n+3) :=
  mono p.val - mono (anchor n)

def squarePos {r : ℕ} (i : Fin r) : Monomial r := ⟨(i, i), le_rfl⟩

noncomputable def signQuad (i : Fin 2) : Quad 3 :=
  mono (squarePos i.succ) - mono (squarePos 0)

theorem main :
    (∀ (r k : ℕ), k ≤ r →
      LinearIndependent ℂ (axisQuad (r := r) (k := k)) ∧
      (baseLocus (axisQuad (r := r) (k := k))).Finite ∧
      (baseLocus (axisQuad (r := r) (k := k))).ncard = k) ∧
    (∀ n : ℕ, LinearIndependent ℂ (frameQuad (n := n)) ∧
      (baseLocus (frameQuad (n := n))).Finite ∧
      (baseLocus (frameQuad (n := n))).ncard = n+4) ∧
    LinearIndependent ℂ signQuad ∧ (baseLocus signQuad).Finite ∧ (baseLocus signQuad).ncard = 4 := by
  sorry

end OMA.S_mo_380541
