import Mathlib

/-! # Gerstenhaber bracket for Hochschild cohomology with values in a module
https://mathoverflow.net/questions/453571

There is no universal extension of the right Gerstenhaber action to mixed
Hochschild cohomology that is compatible with the canonical change-of-
coefficients and restriction maps, even for a strict algebra map `A → M`.

(i) Take `A = k[X]`, `M = k`, and the augmentation at zero. On `HH⁰`
change of coefficients is evaluation at zero. The action of `HH¹(A,A)`
on `HH⁰(A,A)` is minus application of the derivation.

(ii) Take `A = k`, `M = k[X]`, and the unit map. Restriction on `HH¹`
sends a `k`-linear derivation to its composite with the inclusion of
constants. In degree zero restriction is the identity on `M`. Thus a
right action of `HH⁰(M,M)` on mixed `HH¹` that agrees with the usual
bracket after restriction would have to compute application of a
derivation from just its restriction to constants. In these commutative
examples degree-zero classes are central elements and degree-one classes
are derivations, with no quotient by any nonzero inner derivations. -/

namespace OMA.S_mo_453571

theorem main :
    ∀ (k : Type) [Field k],
      (¬ ∃ act : k → Derivation k (Polynomial k) (Polynomial k) → k,
        ∀ (p : Polynomial k) (D : Derivation k (Polynomial k) (Polynomial k)),
          act (p.eval 0) D = (-D p).eval 0) ∧
      (¬ ∃ act : Derivation k k (Polynomial k) → Polynomial k → Polynomial k,
        ∀ (D : Derivation k (Polynomial k) (Polynomial k)) (p : Polynomial k),
          ∀ (res : Derivation k k (Polynomial k)),
            (∀ c : k, res c = D (algebraMap k (Polynomial k) c)) →
            act res p = D p) := by
  sorry

end OMA.S_mo_453571
