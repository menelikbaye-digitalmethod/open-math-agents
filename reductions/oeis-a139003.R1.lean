import OMAStatements.S_oeis_a139003

-- Reduction oeis-a139003.R1 of A139003: Number of operations A000142 (i.e., x!) or A000196 (i.e., floor(sqrt(x))) needed to get n, starting with 3.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a139003_R1

open OMA.S_oeis_a139003 (Step)

/-- There are reachable doubling intervals beginning arbitrarily far out. -/
def H1 : Prop :=
  ∀ threshold : ℕ, ∃ start : ℕ, threshold ≤ start ∧
    ∀ m : ℕ, start ≤ m → m ≤ 2 * start → Relation.ReflTransGen Step 3 m

/-- Each sufficiently late doubling interval contains a factorial argument
whose value falls in a repeated integer square-root window for `n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ threshold : ℕ, ∀ start : ℕ, threshold ≤ start →
    ∃ m j : ℕ, start ≤ m ∧ m ≤ 2 * start ∧
      n ^ (2 ^ j) ≤ m.factorial ∧ m.factorial < (n + 1) ^ (2 ^ j)

theorem root_path {n m j : ℕ} (lower : n ^ (2 ^ j) ≤ m)
    (upper : m < (n + 1) ^ (2 ^ j)) : Relation.ReflTransGen Step m n := by
  induction j generalizing m with
  | zero =>
      simp only [pow_zero, pow_one] at lower upper
      have hm : m = n := by omega
      subst m
      exact .refl
  | succ j ih =>
      apply Relation.ReflTransGen.head (show Step m m.sqrt from Or.inr rfl)
      apply ih
      · apply Nat.le_sqrt'.mpr
        simpa only [pow_succ 2 j, pow_mul] using lower
      · apply Nat.sqrt_lt'.mpr
        simpa only [pow_succ 2 j, pow_mul] using upper

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a139003.main := by
  intro blocks windows n hn
  by_cases small : n = 1
  · subst n
    have lower : 1 ≤ Nat.sqrt 3 := Nat.le_sqrt'.mpr (by decide)
    have upper : Nat.sqrt 3 < 2 := Nat.sqrt_lt'.mpr (by decide)
    exact Relation.ReflTransGen.single (Or.inr (by omega))
  obtain ⟨threshold, hthreshold⟩ := windows n (by omega)
  obtain ⟨start, hstart, reach⟩ := blocks threshold
  obtain ⟨m, j, hm, hm', lower, upper⟩ := hthreshold start hstart
  exact (reach m hm hm').trans
    (Relation.ReflTransGen.head (Or.inl rfl : Step m m.factorial) (root_path lower upper))

end OMA.R_oeis_a139003_R1
