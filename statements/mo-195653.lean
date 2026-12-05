import Mathlib

/-!
# Ramified principal prime ideals in an Artin–Schreier extension

Source: https://mathoverflow.net/questions/195653
Credit: @Aryan-Poonacha

Can there exist principal prime ideals of O_K lying above ramified
irreducibles of F_q[T]? Here q is a power of two, K = F_q(T)[y] is
quadratic, and y² + y belongs to F_q(T). Ramification means that the
prime has ramification index greater than one.

The question had no accepted answer on 2026-11-29 UTC. The example and
proof here are this submission's own. There are no further mathematical asks.
-/

namespace OMA.S_mo_195653

theorem main :
    ∀ (k : Type) [Field k] [Fintype k] [CharP k 2],
      ∃ (K : Type) (_ : Field K) (_ : Algebra (RatFunc k) K)
        (_ : Algebra (Polynomial k) K) (_ : IsScalarTower (Polynomial k) (RatFunc k) K)
        (f : RatFunc k) (y : K),
        Module.finrank (RatFunc k) K = 2 ∧
        Algebra.adjoin (RatFunc k) ({y} : Set K) = ⊤ ∧
        y ^ 2 + y = algebraMap (RatFunc k) K f ∧
        ∃ (p : Polynomial k) (P : Ideal (integralClosure (Polynomial k) K)),
          Irreducible p ∧ P.IsPrime ∧ P.IsPrincipal ∧
          P.under (Polynomial k) = Ideal.span {p} ∧
          1 < (Ideal.span {p}).ramificationIdx' P := by
  sorry

end OMA.S_mo_195653
