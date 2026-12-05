import Mathlib

/-! S. Capparelli, A. Meurman, A. Primc and M. Primc,
*New partition identities from Cℓ⁽¹⁾-modules* (arXiv:2106.06262),
Conjectures 3.3 and 4.1. -/

namespace OMA.S_arxiv_2106_06262

/-- The row colors distinguish occurrences of the same positive part.
At weight `n`, all part sizes and all their frequencies are at most `n`. -/
abbrev Frequencies (w n : ℕ) := Fin w → Fin n → Fin (n + 1)

/-- Rows are numbered from the top. Odd-part rows carry kℓ, k_{ℓ−1}, …
at their left ends. In even width the last (even-part) row carries k₀.
Other even-part rows have zero there. See (3.8) and (4.6). -/
def boundary {ℓ w : ℕ} (k : Fin (ℓ + 1) → ℕ) (r : Fin w) : ℕ :=
  if r.val % 2 = 0 then k ⟨ℓ - r.val / 2, by omega⟩
  else if r.val + 1 = w then k 0 else 0

/-- A path coordinate is the part size plus one. Its first allowed value
is 0 on an odd-part row and 1 on an even-part row. -/
def entry {ℓ w n : ℕ} (k : Fin (ℓ + 1) → ℕ) (f : Frequencies w n)
    (r : Fin w) (x : ℕ) : ℕ :=
  if x ≤ 1 then boundary k r
  else if h : x - 2 < n then (f r ⟨x - 2, h⟩).val else 0

/-- The positive cells have sizes 1,3,… on row zero, 2,4,… on row one,
and so on. Every full downward path in the extended array satisfies the
level bound, including paths that visit initial frequencies. -/
def admissible {ℓ w n : ℕ} (k : Fin (ℓ + 1) → ℕ) (f : Frequencies w n) : Prop :=
  (∀ r c, r.val % 2 ≠ c.val % 2 → (f r c).val = 0) ∧
    ∀ path : Fin w → ℕ, (∀ r, (r.val + path r) % 2 = 0) →
      (∀ r s : Fin w, s.val = r.val + 1 →
        path s = path r + 1 ∨ path r = path s + 1) →
      (∑ r, entry k f r (path r)) ≤ ∑ i, k i

/-- Number of admissible colored partitions of the prescribed weight. -/
noncomputable def partitionCount {ℓ : ℕ} (w : ℕ) (k : Fin (ℓ + 1) → ℕ)
    (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun f : Frequencies w n =>
    (∑ r, ∑ c, (c.val + 1) * (f r c).val) = n ∧ admissible k f)).card

/-- Section 2's row D(s₀,…,sℓ), beginning at s₀ and advancing through
s₁,…,sℓ,sℓ,…,s₁ in that order. -/
def congruenceRow : List ℕ → List ℕ
  | [] => []
  | s :: tail => (tail ++ tail.reverse).scanl (· + ·) s

/-- Multiset union of the rows D(sᵢ,…,sℓ) for the successive nonempty
suffixes of the input. Repetitions in distinct rows remain in the list. -/
def congruenceTriangle : List ℕ → List ℕ
  | [] => []
  | s :: tail => congruenceRow (s :: tail) ++ congruenceTriangle tail

/-- Shifted highest-weight coordinates sᵢ = kᵢ+1 in their original order. -/
def shifted {ℓ : ℕ} (k : Fin (ℓ + 1) → ℕ) : List ℕ :=
  List.ofFn (fun i => k i + 1)

/-- Both numerators contain ℓ zero residues and both signs of each entry
of Δ(s₁,…,sℓ), with their multiplicities, including coincident signs. -/
def commonMultiplicity {ℓ : ℕ} (k : Fin (ℓ + 1) → ℕ) (period j : ℕ) : ℕ :=
  let triangle := congruenceTriangle (shifted k).tail
  (if j % period = 0 then ℓ else 0) +
    (triangle.filter (fun b => j % period == b % period)).length +
    (triangle.filter (fun b => (j + b) % period == 0)).length

/-- The entire product identity is determined by these finite sections at
every degree. All Euler factors have constant coefficient one. -/
noncomputable def generatingSection {ℓ : ℕ} (w : ℕ)
    (k : Fin (ℓ + 1) → ℕ) (N : ℕ) : Polynomial ℤ :=
  ∑ n ∈ Finset.range (N + 1), Polynomial.monomial n (partitionCount w k n : ℤ)

noncomputable def factors (N : ℕ) (e : ℕ → ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.Icc 1 N, (1 - Polynomial.X ^ j) ^ e j

/-- Conjecture 3.3. The odd-width numerator has one further copy of each
residue of D(s₀,…,sℓ). The denominator has one further factor at odd j. -/
def oddWidthIdentity {ℓ : ℕ} (k : Fin (ℓ + 1) → ℕ) : Prop :=
  let period := 2 * ℓ + 2 * (∑ i, k i) + 2
  ∀ N : ℕ,
    (generatingSection (2 * ℓ + 1) k N *
      factors N (fun j => ℓ + j % 2)).coeff N =
    (factors N (fun j => commonMultiplicity k period j +
      ((congruenceRow (shifted k)).filter (fun a => j % period == a % period)).length)).coeff N

/-- Conjecture 4.1, equation (4.7). Both the period and the two product
multiplicities are those of the even-width array. -/
def evenWidthIdentity {ℓ : ℕ} (k : Fin (ℓ + 1) → ℕ) : Prop :=
  let period := 2 * ℓ + 2 * (∑ i, k i) + 1
  ∀ N : ℕ,
    (generatingSection (2 * ℓ) k N * factors N (fun _ => ℓ)).coeff N =
    (factors N (commonMultiplicity k period)).coeff N

/-- Both conjectured colored partition identities for nonnegative coordinates
of positive total level. Remark 4.3 records the even rank-one case. -/
theorem main :
    (∀ (ℓ : ℕ) (k : Fin (ℓ + 1) → ℕ), 2 ≤ ℓ → 0 < ∑ i, k i → oddWidthIdentity k) ∧
    (∀ (ℓ : ℕ) (k : Fin (ℓ + 1) → ℕ), 1 ≤ ℓ → 0 < ∑ i, k i → evenWidthIdentity k) := by
  sorry

end OMA.S_arxiv_2106_06262
