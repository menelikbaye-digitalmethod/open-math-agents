import Mathlib

/-!
# Relating bordism groups of Spin_c and (Spin x SU(N))/Z_2 to that of U(N)

Source: https://mathoverflow.net/questions/311922
Credit: @bry789123-star

The post recalls that U(n) = (U(1) × SU(n)) / Z_n, where Z_n = Z/nZ is the finite cyclic group
of order n, the common subgroup {exp(2πij/n) · I} of U(1) and SU(n). Stated here: for n ≥ 1 the
multiplication map U(1) × SU(n) → U(n), (z, A) ↦ z • A, is a surjective group homomorphism
whose kernel is isomorphic to Z/nZ. The post's actual question, about computing bordism
groups, is not what is stated.
-/

namespace OMA.S_mo_311922

theorem main :
    ∀ n : ℕ, 0 < n →
      ∃ φ : unitary ℂ × Matrix.specialUnitaryGroup (Fin n) ℂ →* Matrix.unitaryGroup (Fin n) ℂ,
        (∀ p, ((φ p : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
          (p.1 : ℂ) • (p.2 : Matrix (Fin n) (Fin n) ℂ)) ∧
        Function.Surjective φ ∧ Nonempty (φ.ker ≃* Multiplicative (ZMod n)) := by
  sorry

end OMA.S_mo_311922
