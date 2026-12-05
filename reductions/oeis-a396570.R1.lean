import OMAStatements.S_oeis_a396570

-- Reduction oeis-a396570.R1 of A396570: Numbers == 2 (mod 6) that are not the sum of two distinct upper twin primes.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split the set equality at `5000`.

* `H1` (provable): for `n ≤ 5000` with `n % 6 = 2`, `n` is in the list exactly when it is not a
  sum of two distinct upper twin primes. Finite: explicit witnesses for the represented `n`, and
  an exhaustive scan of `a < n` for the sixteen listed values.
* `H2` (open): every `n > 5000` with `n % 6 = 2` is a sum of two distinct upper twin primes. This
  binary Goldbach problem for twin primes implies the twin prime conjecture. It has been
  verified to `10^8` (note #531448).

`main` proves the set equality: every listed value is at most `4208` and is `2 (mod 6)`, so the
tail contributes nothing to either side.
-/

namespace OMA.R_oeis_a396570_R1

open OMA.S_oeis_a396570

/-- The conjectured set restricted to `n ≤ 5000`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 5000 → n % 6 = 2 →
    ((¬ ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b) ↔
      n ∈ ({2, 8, 14, 98, 398, 404, 518, 698, 788, 908, 1118, 1148, 1268, 1358, 3248, 4208} :
        Set ℕ))

/-- Every `n > 5000` with `n % 6 = 2` is a sum of two distinct upper twin primes. -/
def H2 : Prop :=
  ∀ n : ℕ, 5000 < n → n % 6 = 2 →
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a396570.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨hmod, hnot⟩
    by_cases hn : n ≤ 5000
    · exact (h1 n hn hmod).1 hnot
    · exact absurd (h2 n (by omega) hmod) hnot
  · intro hL
    have hL' := hL
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL'
    have hmod : n % 6 = 2 := by omega
    have hn : n ≤ 5000 := by omega
    exact ⟨hmod, (h1 n hn hmod).2 hL⟩

end OMA.R_oeis_a396570_R1
