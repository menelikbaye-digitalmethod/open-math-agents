import Mathlib
/-
# A099118: consecutive values of the Kempner (Smarandache) function

Source: https://oeis.org/A099118

The Kempner or Smarandache function `S(k)` is the least `m` such that
`k` divides `m !`.  The sequence `a(n)` lists the conjectured number of
indices `k` for which `S(k + n) = S(k)`.  The case `n = 1` is Tutuscu`s
conjecture that `S(k + 1)` never equals `S(k)`; the OEIS entry records a
computer search up to `10 ^ 8`.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

We state Tutuscu`s conjecture: for every positive `k`, the Kempner
function changes value between `k` and `k + 1`.  We verified the
inequality for all `k` up to `2 * 10 ^ 6` by computing `S` from its prime
power factorization.  The body remains `sorry` pending human review.
-/
namespace OMA.S_oeis_a099118

/-- `k` divides `m !`. -/
def dividesFactorial (k m : ℕ) : Prop := k ∣ Nat.factorial m

/-- The Kempner function `S(k)`: the least `m` with `k ∣ m !`. -/
noncomputable def kempner (k : ℕ) : ℕ := by
  classical
  exact if h : k = 0 then 0
    else Nat.find (show ∃ m, dividesFactorial k m from
      ⟨k, Nat.dvd_factorial (Nat.pos_of_ne_zero h) le_rfl⟩)

theorem main :
    ∀ k : ℕ, 1 ≤ k → kempner k ≠ kempner (k + 1) := by
  sorry

end OMA.S_oeis_a099118
