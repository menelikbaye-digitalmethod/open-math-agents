import Mathlib

/-!
# Computing the action of the Frobenius on ℓ-adic cohomology
https://mathoverflow.net/questions/507569

Family: the zero-dimensional varieties X_n : t^n = 1 over F_p, p ∤ n.
Over the algebraic closure these are disjoint unions of reduced points.
Thus their geometric degree-zero cohomology with Q_ℓ coefficients is the
space of functions on these points (sections of the constant sheaf).
We compute pullback by the p-power Frobenius endomorphism in coordinates:
there is a numbering of the points in which output coordinate i is input
coordinate p*i mod n. This specifies the operator on every class.
-/
namespace OMA.S_mo_507569

abbrev Points (p n : ℕ) [Fact p.Prime] := {x : AlgebraicClosure (ZMod p) // x ^ n = 1}

noncomputable def frob (p n : ℕ) [Fact p.Prime] (x : Points p n) : Points p n :=
  ⟨x.val ^ p, by rw [← pow_mul, Nat.mul_comm, pow_mul, x.property, one_pow]⟩

theorem main : ∀ (p ℓ n : ℕ) [Fact p.Prime] [Fact ℓ.Prime] [NeZero n],
    ℓ ≠ p → ¬ p ∣ n → ∃ e : Fin n ≃ Points p n,
    ∀ (f : Points p n → Padic ℓ) (i : Fin n),
      (f ∘ frob p n) (e i) = f (e ⟨(i.val * p) % n, Nat.mod_lt _ (NeZero.pos n)⟩) := by
  sorry

end OMA.S_mo_507569
