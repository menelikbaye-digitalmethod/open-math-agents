import Mathlib

namespace OMA.S_mo_25599

abbrev X := {p : ℂ × ℂ × ℂ // p.1 * p.2.1 = p.2.2 ^ 2 - 1}
def x (p : X) := p.val.1
def y (p : X) := p.val.2.1
def z (p : X) := p.val.2.2

def act (t : ℂ) (p : X) : X :=
  ⟨(x p, y p + 2*t*z p + t^2*x p, z p + t*x p), by
    change x p * (y p + 2*t*z p + t^2*x p) = (z p + t*x p)^2 - 1
    have hp : x p * y p = z p ^ 2 - 1 := p.property
    linear_combination hp⟩

def sign (i : Bool) : ℂ := if i then 1 else -1

def U (i : Bool) : Set X := {p | x p ≠ 0 ∨ z p = sign i}

def chart (i : Bool) (a u : ℂ) : X :=
  ⟨(a, 2 * sign i * u + a*u^2, sign i + a*u), by
    dsimp
    cases i <;> simp [sign] <;> ring⟩

def ZariskiClosedPlane (S : Set (ℂ × ℂ)) : Prop :=
  ∃ P : Set (MvPolynomial Bool ℂ), S = {q | ∀ f ∈ P,
    MvPolynomial.eval (fun i => if i then q.2 else q.1) f = 0}

def mixedDiagonal : Set (ℂ × ℂ) :=
  {q | ∃ t : ℂ, act t (chart false q.1 0) = chart true q.2 0}

/-- Quotient of variety by additive group separated?
https://mathoverflow.net/questions/25599
Counterexample in the affine chart `[1:x:y:z]` of the flag variety `ℙ³`:
`xy = z² - 1`. The two polynomial charts on the surface are equivariant
trivializations over affine lines. The last assertion tests separatedness
by restriction of the algebraic diagonal to the product of these lines. -/
theorem main :
    (∀ p : X, act 0 p = p) ∧
    (∀ t s : ℂ, ∀ p : X, act t (act s p) = act (t+s) p) ∧
    (∀ t : ℂ, ∀ p : X, act t p = p → t = 0) ∧
    (∀ p : X, p ∈ U false ∨ p ∈ U true) ∧
    (∀ i : Bool,
      Function.Injective (fun q : ℂ × ℂ => chart i q.1 q.2) ∧
      Set.range (fun q : ℂ × ℂ => chart i q.1 q.2) = U i ∧
      (∀ a u t : ℂ, act t (chart i a u) = chart i a (u+t)) ∧
      (∀ p ∈ U i, x p ≠ 0 ∨ z p + sign i ≠ 0) ∧
      (∀ a u : ℂ,
        (a ≠ 0 → (z (chart i a u) - sign i) / a = u) ∧
        (z (chart i a u) + sign i ≠ 0 →
          y (chart i a u) / (z (chart i a u) + sign i) = u))) ∧
    (U false ∩ U true = {p | x p ≠ 0}) ∧
    (mixedDiagonal = {q | q.1 = q.2 ∧ q.1 ≠ 0}) ∧
    ¬ ZariskiClosedPlane mixedDiagonal := by sorry

end OMA.S_mo_25599
