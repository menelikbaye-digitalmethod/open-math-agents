import OMAStatements.S_erdos_176

/-!
# Erdős 176: a core at the rationals `c = (m+1)/(m+2)`

The target asks, for every `c ∈ (0,1)`, for `C > 1` such that every `±1` sequence has a `k`-term progression in
`[1, N]` with discrepancy at least `c k` whenever `N ≥ Cᵏ`. `H2` is the integer core along `c = (m+1)/(m+2)`: a
natural `C > 1` with `(m+1)k ≤ (m+2)|∑ f(a+id)|`. `H1` is the bridge: every `c < 1` is at most some
`(m+1)/(m+2)`, and the statement is monotone in `c`.
-/

-- Credit: @dogaozden

namespace OMA.R_erdos_176_R2

open Filter Asymptotics

/-- Bridge: the `(m+1)/(m+2)` integer cores give the statement for every `c ∈ (0,1)`. -/
def H1 : Prop :=
  (∀ m : ℕ, ∃ C : ℕ, 1 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ N : ℕ, C ^ k ≤ N →
      ∀ f : ℕ → ℤ, (∀ n, f n = 1 ∨ f n = -1) →
        ∃ a d : ℕ, 1 ≤ a ∧ 1 ≤ d ∧ a + (k - 1) * d ≤ N ∧
          ((m : ℤ) + 1) * k ≤ ((m : ℤ) + 2) * |(∑ i ∈ Finset.range k, f (a + i * d) : ℤ)|) →
    ∀ c : ℝ, 0 < c → c < 1 → ∃ C : ℝ, 1 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ N : ℕ, C ^ k ≤ N →
      ∀ f : ℕ → ℤ, (∀ n, f n = 1 ∨ f n = -1) →
        ∃ a d : ℕ, 1 ≤ a ∧ 1 ≤ d ∧ a + (k - 1) * d ≤ N ∧
          c * k ≤ |(((∑ i ∈ Finset.range k, f (a + i * d) : ℤ)) : ℝ)|

/-- Integer core: for each `m`, a natural `C > 1` with progressions satisfying `(m+1)k ≤ (m+2)|∑ f(a+id)|`. -/
def H2 : Prop :=
  ∀ m : ℕ, ∃ C : ℕ, 1 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ N : ℕ, C ^ k ≤ N →
      ∀ f : ℕ → ℤ, (∀ n, f n = 1 ∨ f n = -1) →
        ∃ a d : ℕ, 1 ≤ a ∧ 1 ≤ d ∧ a + (k - 1) * d ≤ N ∧
          ((m : ℤ) + 1) * k ≤ ((m : ℤ) + 2) * |(∑ i ∈ Finset.range k, f (a + i * d) : ℤ)|

theorem main : H1 → H2 → type_of% @OMA.S_erdos_176.main := fun h1 h2 => h1 h2

end OMA.R_erdos_176_R2
