import OMAReductions.R_oeis_a000166_R1
import Mathlib

/-!
# Step `R1.H2` of problem `oeis-a000166`: the even-square case needs no cofactor structure

`R1.H2` asks that no even `n > 10000` with a square derangement number exists.  The
signed period of the derangement numbers turns that question into a statement about
Jacobi symbols only.  For every `r < n/2`, `D n = (-1)^r D r` modulo `n - r`; so if
`D n = a^2`, then `(-1)^r D r` is a square modulo every divisor of `n - r`, and the
Jacobi symbol `((-1)^r D r | d)` is never `-1` (battery, proved in
`proofs/oeis-a000166.R1.H2.R4.H1.lean`, using only the signed period).

So the even-square case follows from a single arithmetic statement with no derangement
cofactor content: at every even `n > 10000` the battery has a *witness*, an odd `r < n/2`
and a prime `q` dividing `n - r` against which `-D r` is a quadratic nonresidue.
-/

namespace OMA.R_oeis_a000166_R1_H2_R4

/-- The rivet battery: for every odd `r < n/2`, `-D r` is a quadratic-residue-compatible
modulus for every divisor of `n - r`. -/
def H1 : Prop := ∀ n a : ℕ, 10000 < n → Even n → numDerangements n = a ^ 2 →
  ∀ r : ℕ, Odd r → 2 * r < n → ∀ d : ℕ, d ∣ n - r →
    jacobiSym (-(numDerangements r : ℤ)) d ≠ -1

/-- Every even index above `10000` has a witness against the battery: an odd `r < n/2`
and a prime `q ∣ n - r` with `-D r` a quadratic nonresidue modulo `q`. -/
def H2 : Prop := ∀ n : ℕ, 10000 < n → Even n →
  ∃ r q : ℕ, Odd r ∧ 2 * r < n ∧ q.Prime ∧ q ∣ n - r ∧
    jacobiSym (-(numDerangements r : ℤ)) q = -1

theorem main : H1 → H2 → OMA.R_oeis_a000166_R1.H2 := by
  intro battery witness n a hn he h8 ha bits small henine
  obtain ⟨r, q, hr, hrn, hq, hqd, hsymbol⟩ := witness n hn he
  exact battery n a hn he henine r hr hrn q hqd hsymbol

end OMA.R_oeis_a000166_R1_H2_R4
