import OMAStatements.S_erdos_576

/-!
# Erdős 576: an integer fifth-power core for `ex(n; Q₃) ≍ n^{8/5}`

The target asks for real `c, C > 0` with `c n^{8/5} ≤ ex(n; Q₃) ≤ C n^{8/5}` eventually. `H2` is the integer
fifth-power core: naturals `a ≥ 1` and `b` with `n⁸ ≤ a⁵ ex(n)⁵` and `ex(n)⁵ ≤ b⁵ n⁸` eventually. `H1` is the bridge:
since `(n^{8/5})⁵ = n⁸`, taking fifth roots gives `n^{8/5} ≤ a ex(n)` and `ex(n) ≤ b n^{8/5}`, so `c = 1/a` and
`C = b + 1` work.
-/

-- Credit: @dogaozden

namespace OMA.R_erdos_576_R2

open Filter Asymptotics

/-- Bridge: fifth roots of the integer bounds give the `n^{8/5}` bounds with `c = 1/a`, `C = b + 1`. -/
def H1 : Prop :=
  (∃ a b : ℕ, 0 < a ∧ ∀ᶠ n : ℕ in Filter.atTop,
      n ^ 8 ≤ a ^ 5 * OMA.S_erdos_576.ex n ^ 5 ∧ OMA.S_erdos_576.ex n ^ 5 ≤ b ^ 5 * n ^ 8) →
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
    c * (n : ℝ) ^ ((8 : ℝ) / 5) ≤ (OMA.S_erdos_576.ex n : ℝ) ∧
      (OMA.S_erdos_576.ex n : ℝ) ≤ C * (n : ℝ) ^ ((8 : ℝ) / 5)

/-- Integer core: naturals `a ≥ 1`, `b` with `n⁸ ≤ a⁵ ex(n)⁵ ≤ a⁵ b⁵ n⁸`-type bounds eventually. -/
def H2 : Prop :=
  ∃ a b : ℕ, 0 < a ∧ ∀ᶠ n : ℕ in Filter.atTop,
      n ^ 8 ≤ a ^ 5 * OMA.S_erdos_576.ex n ^ 5 ∧ OMA.S_erdos_576.ex n ^ 5 ≤ b ^ 5 * n ^ 8

theorem main : H1 → H2 → type_of% @OMA.S_erdos_576.main := fun h1 h2 => h1 h2

end OMA.R_erdos_576_R2
