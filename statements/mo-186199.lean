import Mathlib

/-!
# Counting valid coordinates

Source: https://mathoverflow.net/questions/186199
Credit: @jaredwilder

READING CHOICES:
- The source gives an n × n nonnegative integer distance matrix, symmetric,
  zero on the diagonal and satisfying the triangle inequality.
- Its n is positive; here n+1 is the number of coordinates.
- A good coordinate is an integer nonnegative vector with pairwise coordinate
  differences in absolute value at most d(i,j). This is equivalent to the two
  displayed inequalities in Good.
- Two vectors are equivalent iff they differ by a single integer constant in
  every coordinate; using an integer shift makes that a genuine equivalence
  relation on nonnegative vectors.
- The exact answer is the number of zero-minimum, bounded representatives:
  each coordinate is in Fin (B+1), B=max_{i,j} d(i,j), and the filter enforces
  the original pairwise distance bounds and at least one zero coordinate.
- This is a general finite enumeration algorithm for all input matrices,
  not a special example and not an asymptotic approximation.
-/
namespace OMA.S_mo_186199

variable {n : ℕ}

abbrev I (n : ℕ) := Fin (n+1)

def Good (d : I n → I n → ℕ) (t : I n → ℕ) : Prop :=
  ∀ i j, t i ≤ t j + d i j ∧ t j ≤ t i + d i j

abbrev GoodCoord (d : I n → I n → ℕ) :=
  {t : I n → ℕ // Good d t}

def shiftSetoid (d : I n → I n → ℕ) : Setoid (GoodCoord d) where
  r t u := ∃ c : ℤ, ∀ i, (t.1 i : ℤ) = (u.1 i : ℤ) + c
  iseqv := by
    constructor
    · intro t
      refine ⟨0, ?_⟩
      intro i
      omega
    · intro t u h
      obtain ⟨c,hc⟩ := h
      refine ⟨-c, ?_⟩
      intro i
      have hh := hc i
      omega
    · intro t u v htu huv
      obtain ⟨c1,hc1⟩ := htu
      obtain ⟨c2,hc2⟩ := huv
      refine ⟨c1+c2, ?_⟩
      intro i
      have h1 := hc1 i
      have h2 := hc2 i
      omega

def bound (d : I n → I n → ℕ) : ℕ :=
  (Finset.univ : Finset (I n × I n)).sup (fun p => d p.1 p.2)

abbrev Board (d : I n → I n → ℕ) :=
  I n → Fin (bound d + 1)

def Admissible (d : I n → I n → ℕ) (v : Board d) : Prop :=
  Good d (fun i => (v i).val) ∧ ∃ i, (v i).val = 0

noncomputable def answer (d : I n → I n → ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (Admissible d) : Finset (Board d)).card

/-- The number of translation classes of good coordinates is exactly the
cardinality of an explicitly enumerable finite filtered cube. -/
theorem main :
    ∀ (n : ℕ) (d : I n → I n → ℕ),
      (∀ i, d i i = 0) →
      (∀ i j, d i j = d j i) →
      (∀ i j k, d i k ≤ d i j + d j k) →
      Nat.card (Quotient (shiftSetoid d)) = answer d := by
  sorry

end OMA.S_mo_186199
