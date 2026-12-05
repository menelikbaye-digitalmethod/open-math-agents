import Mathlib

namespace OMA.S_mo_452206

/-- The contribution from one conjugate part. Zero is padding. -/
def partWeight {R : Type*} [Semiring R] (a : ℕ → ℕ → R) (i v : ℕ) : R :=
  if v = 0 then 1 else a i v * (v.factorial : R)

/-- Generating polynomial for conjugate partitions with at most L parts
and each part at most M. The positive entries of an antitone vector
are the parts, in order, and the remaining entries are zero. -/
noncomputable def bounded {R : Type*} [CommSemiring R]
    (a : ℕ → ℕ → R) (L M : ℕ) : Polynomial R :=
  ∑ u ∈ (Finset.univ : Finset (Fin L → Fin (M + 1))).filter (fun u => Antitone u),
    Polynomial.monomial (∑ i, (u i).val) (∏ i, partWeight a i.val (u i).val)

/-- The formal generating function in the question with its constant term 1.
For degree n, the length and each part of a partition of n are at most n. -/
noncomputable def series {R : Type*} [CommSemiring R] (a : ℕ → ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun n => (bounded a n n).coeff n

/-- The coefficient with unrestricted weights on conjugate partitions. -/
def generalCoeff (f : (Σ n : ℕ, Nat.Partition n) → ℕ) (n : ℕ) : ℕ :=
  ∑ p : Nat.Partition n, f ⟨n, p⟩ * (p.parts.map Nat.factorial).prod

/-- Every partition is essential to the corresponding coefficient for arbitrary
weights. For position-dependent tensor weights, a two-index recurrence computes
the generating series without enumerating partitions. -/
theorem main :
    (∀ (n : ℕ), 0 < n → ∀ (p : Nat.Partition n)
      (f : (Σ m : ℕ, Nat.Partition m) → ℕ),
      ∃ g : (Σ m : ℕ, Nat.Partition m) → ℕ,
        (∀ q, q ≠ ⟨n, p⟩ → g q = f q) ∧ generalCoeff f n < generalCoeff g n) ∧
    (∀ (R : Type) [CommSemiring R] (a : ℕ → ℕ → R),
      (∀ M, bounded a 0 M = 1) ∧
      (∀ L, bounded a L 0 = 1) ∧
      (∀ L M, bounded a (L + 1) (M + 1) =
        bounded a (L + 1) M +
          Polynomial.monomial (M + 1) (partWeight a 0 (M + 1)) *
            bounded (fun i v => a (i + 1) v) L (M + 1))) := by
  sorry

end OMA.S_mo_452206
