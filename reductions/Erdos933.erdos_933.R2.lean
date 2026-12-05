import FormalConjectures.ErdosProblems.«933»

/-! A constructive-exponent reduction of Erdős Problem 933, complementary to the amplification
reduction R1.  H1 isolates the required infinite supply of consecutive integers with a large
pure `2`- and `3`-adic part.  H2 is the valuation comparison passing from explicit exponent
witnesses to `2^k 3^l`; H3 is the filter/extended-real conversion from unbounded lower ratios to
`limsup = ⊤`. -/

namespace OMA.R_Erdos933_erdos_933_R2

open Filter
open scoped Topology

/-- Explicit construction core: for every prescribed ratio level, arbitrarily large `n` carry
pure powers `2^a` and `3^b` in the consecutive pair `n, n+1` whose product already beats
`C n log n`.  Each power may occur in either member of the coprime consecutive pair. -/
def H1 : Prop :=
  ∀ C : ℝ, ∃ᶠ n : ℕ in atTop, ∃ a b : ℕ,
    ((2 : ℕ) ^ a ∣ n ∨ (2 : ℕ) ^ a ∣ n + 1) ∧
    ((3 : ℕ) ^ b ∣ n ∨ (3 : ℕ) ^ b ∣ n + 1) ∧
    C * (n : ℝ) * Real.log (n : ℝ) < (((2 : ℕ) ^ a * (3 : ℕ) ^ b : ℕ) : ℝ)

/-- Arithmetic transfer: explicit exponent witnesses in the consecutive pair force the same
lower bound for the full `2`- and `3`-adic contribution `2^k 3^l` of `n(n+1)`. -/
def H2 : Prop :=
  (∀ C : ℝ, ∃ᶠ n : ℕ in atTop, ∃ a b : ℕ,
    ((2 : ℕ) ^ a ∣ n ∨ (2 : ℕ) ^ a ∣ n + 1) ∧
    ((3 : ℕ) ^ b ∣ n ∨ (3 : ℕ) ^ b ∣ n + 1) ∧
    C * (n : ℝ) * Real.log (n : ℝ) < (((2 : ℕ) ^ a * (3 : ℕ) ^ b : ℕ) : ℝ)) →
  ∀ C : ℝ, ∃ᶠ n : ℕ in atTop,
    C * (n : ℝ) * Real.log (n : ℝ) <
      (((2 : ℕ) ^ Erdos933.k n * (3 : ℕ) ^ Erdos933.l n : ℕ) : ℝ)

/-- Filter transfer: unboundedly large lower ratios occurring frequently force the extended-real
upper limit of the ratio sequence to be `⊤`. -/
def H3 : Prop :=
  (∀ C : ℝ, ∃ᶠ n : ℕ in atTop,
    C * (n : ℝ) * Real.log (n : ℝ) <
      (((2 : ℕ) ^ Erdos933.k n * (3 : ℕ) ^ Erdos933.l n : ℕ) : ℝ)) →
  atTop.limsup (fun n : ℕ ↦
    ((((2 ^ Erdos933.k n * 3 ^ Erdos933.l n : ℕ) : ℝ) /
      ((n : ℝ) * Real.log (n : ℝ))) : EReal)) = ⊤

theorem main : H1 → H2 → H3 → type_of% @Erdos933.erdos_933 := by
  intro h1 h2 h3
  exact h3 (h2 h1)

end OMA.R_Erdos933_erdos_933_R2
