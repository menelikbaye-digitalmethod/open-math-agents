import Mathlib

/-!
# Schur positivity of the refined meander matrix

Source: https://mathoverflow.net/questions/479341
Credit: @SantaDemolisher

Over the rationals the power sums are algebraically independent generators
of the ring of symmetric functions. The variable at index zero below is unused.
-/

namespace OMA.S_mo_479341

abbrev Sym := MvPolynomial ℕ ℚ

/-- Mathlib's cycle type omits fixed points. Stanley counts them as 1-cycles. -/
def cycles {d : ℕ} (w : Equiv.Perm (Fin d)) (i : ℕ) : ℕ :=
  if i = 1 then (Finset.univ.filter (fun x => w x = x)).card else w.cycleType.count i

abbrev Matching (n : ℕ) :=
  {w : Equiv.Perm (Fin (2*n)) //
    (∀ x, w (w x) = x ∧ w x ≠ x) ∧
    ∀ a b c d, a < b → b < c → c < d → ¬ (w a = c ∧ w b = d)}

noncomputable instance (n : ℕ) : Fintype (Matching n) :=
  Fintype.ofFinite _

noncomputable def meander (n : ℕ) : Matrix (Matching n) (Matching n) Sym :=
  fun u v => ∏ i ∈ Finset.Icc 1 n, MvPolynomial.X i ^ (cycles (u.val * v.val) i / 2)

/-- The cycle-index formula h_d = (1/d!) ∑_{w ∈ S_d} p_{type(w)}. -/
noncomputable def complete (d : ℕ) : Sym :=
  MvPolynomial.C ((d.factorial : ℚ)⁻¹) *
    ∑ w : Equiv.Perm (Fin d), ∏ i ∈ Finset.Icc 1 d, MvPolynomial.X i ^ cycles w i

/-- The Jacobi–Trudi determinant, with h_k = 0 for negative k. -/
noncomputable def schur (parts : List ℕ) : Sym :=
  Matrix.det (fun i j : Fin parts.length =>
    if i.val ≤ parts.get i + j.val then complete (parts.get i + j.val - i.val) else 0)

def SchurPositive (f : Sym) : Prop :=
  ∃ terms : List (ℚ × List ℕ),
    (∀ term ∈ terms, 0 ≤ term.1 ∧ term.2.Pairwise (· ≥ ·) ∧ ∀ k ∈ term.2, 0 < k) ∧
    f = (terms.map (fun term => MvPolynomial.C term.1 * schur term.2)).sum

/-- Stanley asks whether the irreducible factors and the sum of the entries
are Schur positive. Irreducible factors over ℚ are determined up to units,
so each factor may be given its positive sign. -/
theorem main : ∀ n : ℕ,
    (∀ g : Sym, Irreducible g → g ∣ (meander n).det →
      SchurPositive g ∨ SchurPositive (-g)) ∧
    SchurPositive (∑ u : Matching n, ∑ v : Matching n, meander n u v) := by
  sorry

end OMA.S_mo_479341
