import Mathlib
/-! # Is every irreducible representation of Sp(m) a representation of U(2m)?
https://mathoverflow.net/questions/455888

Highest-weight formulation (complex finite-dimensional representations). For U(2m)
we use decreasing partitions, up to tensoring by determinant powers, which are
trivial on Sp(m). With the torus coordinates ordered t₁,…,tₘ,tₘ⁻¹,…,t₁⁻¹,
the U-highest vector is an Sp-highest vector of weight given by paired
differences. Thus the desired irrep is the entire restriction exactly when
this weight matches and the two Weyl dimensions agree. The products below
are the type A and type C Weyl dimension products in orthogonal coordinates.
-/
namespace OMA.S_mo_455888

noncomputable def dimU {n : ℕ} (p : Fin n → ℕ) : ℚ :=
  ∏ i, ∏ j, if i < j then ((p i : ℚ) - p j + j.val - i.val) / (j.val - (i.val : ℚ)) else 1

noncomputable def dimSp {m : ℕ} (p : Fin m → ℕ) : ℚ :=
  let r : Fin m → ℚ := fun i => (m : ℚ) - i.val
  (∏ i, ((p i : ℚ) + r i) / r i) *
    ∏ i, ∏ j, if i < j then
      (((p i : ℚ) - p j + r i - r j) / (r i - r j)) *
      (((p i : ℚ) + p j + r i + r j) / (r i + r j)) else 1

theorem main : ∀ (m : ℕ), 0 < m → ∀ p : Fin m → ℕ, Antitone p →
    ∃ q : Fin (2*m) → ℕ, Antitone q ∧
      (∀ i : Fin m, let k : Fin (2*m) := ⟨i.val, by omega⟩
                    q k = p i + q (Fin.rev k)) ∧ dimU q = dimSp p := by sorry
end OMA.S_mo_455888
