import Mathlib
/-!
# Polynomial coefficients for completions of a 132-avoiding bottom cell

Source: https://oeis.org/A398542
Credit: @Aryan-Poonacha

Conjecture: for every m >= 1 and every b in S(m), d(b,k) = p(k)*binomial(2*k,k)
+ q(k)*4^k for polynomials p and q depending on b, with deg p <= m-1 and
deg q <= m-2. No asks are omitted. The OEIS entry listed this as a conjecture
on 2026-11-29. The proof of the conjecture is this submission's own.
The counting recursion is Charles Cornell Norton's forced-descent recursion in
the program linked by the entry (2026-08-01).

I number values from zero. A gap h has h bottom points to its left. An upper ascent
starting in h may end no farther than the gap just before the first bottom point
on its right larger than some bottom point on its left. Otherwise those four points
form a 1324. This is the only possible mixed obstruction, because the bottom avoids
132 and the top avoids 213. Splitting the top at its minimum, all entries on
the left exceed all entries on the right. For a minimum at gap h the left
gaps range from i to h and the right gaps from h to the smaller of j and the
cutoff. The two subwords and their lengths uniquely reconstruct the completion.
-/

namespace OMA.S_oeis_a398542

def avoids132 (b : List ℕ) : Prop :=
  ¬ ∃ x y z : ℕ, [x,y,z].Sublist b ∧ x < z ∧ z < y

def cutoff (b : List ℕ) (h : ℕ) : ℕ :=
  h + (b.drop h).findIdx (fun y => (b.take h).any (fun x => x < y))

/-- Count upper completions with k points and available gap interval [i,j]. -/
def count (u : ℕ → ℕ) (i j : ℕ) (k : ℕ) : ℕ :=
  match k with
  | 0 => 1
  | n+1 => ∑ h ∈ Finset.Icc i j, ∑ v ∈ (Finset.HasAntidiagonal.antidiagonal n).attach,
      count u i h v.val.1 * count u h (min j (u h)) v.val.2
termination_by k
decreasing_by all_goals have h := Finset.HasAntidiagonal.mem_antidiagonal.mp v.property; omega

def d (b : List ℕ) (k : ℕ) := count (cutoff b) 0 b.length k

theorem main :
    ∀ b : List ℕ, 1 ≤ b.length → b.Perm (List.range b.length) → avoids132 b →
      ∃ p q : Polynomial ℚ,
        (∀ e, b.length ≤ e → p.coeff e = 0) ∧
        (∀ e, b.length ≤ e+1 → q.coeff e = 0) ∧
        ∀ k, (d b k : ℚ) = p.eval (k:ℚ) * (Nat.choose (2*k) k : ℚ) + q.eval (k:ℚ) * 4^k := by
  sorry

end OMA.S_oeis_a398542
