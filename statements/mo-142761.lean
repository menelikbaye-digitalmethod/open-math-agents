import Mathlib

/-!
# Neither Even Nor Odd Natural Numbers

Source: https://mathoverflow.net/questions/142761
Credit: @pankajarm

What is stated:
Direct resolution of both parts of the asker's question about first-order Peano arithmetic (PA)
and the 2-adic integers Z_2:
(1) In every model M of first-order PA, statement (2) holds: every element x in M is either
even (y + y = x) or odd ((y + y) + S(0) = x).
(2) No model M of first-order PA contains an element m (corresponding to -1 in Z_2) whose
initial segment I_m = {x in M | exists z, x + z = m}, equipped with modular addition mod S(m),
is isomorphic to the additive group of 2-adic integers Z_2 (sending 0 to 0 and m to -1).

Reading choices:
We formalize first-order Peano arithmetic in Mathlib's FirstOrder.Language over the signature
(0, S, +, *) via the six Robinson axioms (S(x) != 0, injectivity of S, and the recursive
definitions of + and *) together with the full first-order induction schema over arbitrary
L_PA-formulas with finitely many parameters. An initial segment bounded by m is formalized as
{x : M // exists z : M, paAdd x z = m}, and modular addition mod S(m) on this initial segment
is expressed via the compatibility condition that a + b = c or a + b = S(m) + c implies
e(a) + e(b) = e(c) in Z_2 (which covers both ordinary and wrap-around sums mod S(m)).
The 2-adic integers Z_2 are represented by Mathlib's PadicInt 2 (using Fact.mk Nat.prime_two).

Asks left out:
None; both questions asked (whether Z_2 is an initial segment of some model of PA, and whether
statement (2) holds in models of PA) are answered directly.

How it is settled:
Part (1) is proved in every model M of PA by applying the first-order induction schema to the
L_PA-formula (exists y, y + y = x) or (exists y, (y + y) + S(0) = x). Part (2) is proved by
combining part (1) with three elementary first-order PA inductions (0 + x = x, S(a) + x =
S(a + x), and every element is 0 or a successor): applying part (1) to S(m) produces either a
nonzero element y <= m with y + y = S(m) (yielding nonzero 2-torsion in Z_2, impossible since
Z_2 is a domain of characteristic 0) or an element S(y) <= m with S(y) + S(y) = S(m) + S(0)
(yielding an inverse of 2 in Z_2, impossible since ||2||_2 = 1/2 != 1).
-/

namespace OMA.S_mo_142761

inductive PAFunc : ℕ → Type
  | zero : PAFunc 0
  | succ : PAFunc 1
  | add : PAFunc 2
  | mul : PAFunc 2
  deriving DecidableEq

def L_PA : FirstOrder.Language :=
  { Functions := PAFunc
    Relations := fun _ => Empty }

def paZero (M : Type*) [L_PA.Structure M] : M :=
  FirstOrder.Language.Structure.funMap (L := L_PA) PAFunc.zero ![]

def paSucc {M : Type*} [L_PA.Structure M] (x : M) : M :=
  FirstOrder.Language.Structure.funMap (L := L_PA) PAFunc.succ ![x]

def paAdd {M : Type*} [L_PA.Structure M] (x y : M) : M :=
  FirstOrder.Language.Structure.funMap (L := L_PA) PAFunc.add ![x, y]

def paMul {M : Type*} [L_PA.Structure M] (x y : M) : M :=
  FirstOrder.Language.Structure.funMap (L := L_PA) PAFunc.mul ![x, y]

structure IsPAModel (M : Type*) [L_PA.Structure M] : Prop where
  succ_ne_zero : ∀ x : M, paSucc x ≠ paZero M
  succ_inj : ∀ x y : M, paSucc x = paSucc y → x = y
  add_zero : ∀ x : M, paAdd x (paZero M) = x
  add_succ : ∀ x y : M, paAdd x (paSucc y) = paSucc (paAdd x y)
  mul_zero : ∀ x : M, paMul x (paZero M) = paZero M
  mul_succ : ∀ x y : M, paMul x (paSucc y) = paAdd (paMul x y) x
  ind_schema : ∀ (k : ℕ) (φ : L_PA.Formula (Fin k ⊕ Unit)) (params : Fin k → M),
    φ.Realize (Sum.elim params (fun _ => paZero M)) →
    (∀ x : M, φ.Realize (Sum.elim params (fun _ => x)) →
      φ.Realize (Sum.elim params (fun _ => paSucc x))) →
    ∀ x : M, φ.Realize (Sum.elim params (fun _ => x))

theorem main :
    ∀ (M : Type) [L_PA.Structure M], IsPAModel M →
      (∀ x : M,
        (∃ y : M, paAdd y y = x) ∨
        (∃ y : M, paAdd (paAdd y y) (paSucc (paZero M)) = x)) ∧
      ¬ ∃ (m : M) (e : {x : M // ∃ z : M, paAdd x z = m} ≃ @PadicInt 2 ⟨Nat.prime_two⟩),
          (∀ h0 : ∃ z : M, paAdd (paZero M) z = m, e ⟨paZero M, h0⟩ = 0) ∧
          (∀ hm : ∃ z : M, paAdd m z = m, e ⟨m, hm⟩ = -1) ∧
          (∀ a b c : {x : M // ∃ z : M, paAdd x z = m},
            (paAdd a.1 b.1 = c.1 ∨ paAdd a.1 b.1 = paAdd (paSucc m) c.1) →
              e a + e b = e c) := by
  sorry

end OMA.S_mo_142761
