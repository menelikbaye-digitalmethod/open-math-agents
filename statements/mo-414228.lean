import Mathlib

/-!
# Exact enumeration of labelled regular pseudographs

Source: https://mathoverflow.net/questions/414228.

A pseudograph on the labelled vertices `Fin n` is described by one
nonnegative multiplicity for each unordered pair (including loops).
A loop uses two degrees at its vertex. For degree `d`, every edge
multiplicity is at most `d`, so using `Fin (d+1)` loses no graphs.
The formula is the coefficient of `∏ v, X_v^d` in the product of
geometric factors `∑_{m=0}^d (X_i X_j)^m` for `i ≤ j`.
In the same formula `c^n` counts independent vertex colours, for
example `c=1` for ordinary vertex labels and `c=2` for binary colours.
-/
namespace OMA.S_mo_414228
open scoped BigOperators

abbrev PairIndex (n : ℕ) := {p : Fin n × Fin n // p.1 ≤ p.2}

noncomputable def edgeDegrees {n : ℕ} (e : PairIndex n) (m : ℕ) : Fin n →₀ ℕ :=
  Finsupp.single e.1.1 m + Finsupp.single e.1.2 m

abbrev RegPseudograph (n d : ℕ) :=
  {a : PairIndex n → Fin (d+1) //
    ∀ v : Fin n, (∑ e : PairIndex n, edgeDegrees e (a e).val) v = d}

noncomputable def slots (n d : ℕ) : MvPolynomial (Fin n) ℕ :=
  ∏ e : PairIndex n, ∑ m : Fin (d+1),
    (MvPolynomial.X e.1.1 * MvPolynomial.X e.1.2) ^ m.val

noncomputable def regularDegree (n d : ℕ) : Fin n →₀ ℕ :=
  ∑ v : Fin n, Finsupp.single v d

theorem main : ∀ n d c : ℕ,
    Nat.card (RegPseudograph n d × (Fin n → Fin c)) =
      c^n * MvPolynomial.coeff (regularDegree n d) (slots n d) := by
  sorry

end OMA.S_mo_414228
