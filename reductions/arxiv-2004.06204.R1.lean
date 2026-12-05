import OMAStatements.S_arxiv_2004_06204

-- Credit: @JohannesDav
namespace OMA.R_arxiv_2004_06204_R1
open OMA.S_arxiv_2004_06204 PowerSeries Finset Filter Topology
open scoped PowerSeries.WithPiTopology

/-- The mod-two Euler product for partitions with odd multiplicities. -/
def H1 : Prop :=
  mk (fun n => (a n : ZMod 2)) *
    (∏' i : ℕ, ((1 : PowerSeries (ZMod 2)) - X^(i+1)))^3 =
    ∏' i : ℕ, ((1 : PowerSeries (ZMod 2)) - X^(3*(i+1)))

/-- Extract the eighth section of the Euler quotient in characteristic two. -/
def H2 : Prop :=
  let E (j : ℕ) := ∏' i : ℕ, ((1 : PowerSeries (ZMod 2)) - X^(j*(i+1)))
  ∀ F : PowerSeries (ZMod 2), F * E 1 ^ 3 = E 3 →
    mk (fun n => coeff (8*n+7) F) * E 1 ^ 3 = E 3 ^ 8

/-- The eta quotient has odd coefficients on every arithmetic progression. -/
def H3 : Prop :=
  let E (j : ℕ) := ∏' i : ℕ, ((1 : PowerSeries (ZMod 2)) - X^(j*(i+1)))
  ∀ F : PowerSeries (ZMod 2), F * E 1 ^ 3 = E 3 ^ 8 →
    ∀ m r : ℕ, 0 < m → r < m → ∃ n : ℕ, coeff (m*n+r) F = 1

/-- The density implication of the eta-quotient master conjecture for this quotient. -/
def H4 : Prop :=
  let E (j : ℕ) := ∏' i : ℕ, ((1 : PowerSeries (ZMod 2)) - X^(j*(i+1)))
  ∀ F : PowerSeries (ZMod 2), F * E 1 ^ 3 = E 3 ^ 8 →
    (∀ m r : ℕ, 0 < m → r < m → ∃ n : ℕ, coeff (m*n+r) F = 1) →
    Tendsto (fun N : ℕ => (((range N).filter fun n => coeff n F = 1).card : ℝ) / N)
      atTop (𝓝 (1/2 : ℝ))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2004_06204.main := by
  intro h1 h2 h3 h4
  let F := mk fun n => (a n : ZMod 2)
  have hf := h2 F (by simpa [H1,F] using h1)
  have h := h4 _ hf (h3 _ hf)
  simpa only [F, coeff_mk, ZMod.natCast_eq_one_iff_odd] using h

end OMA.R_arxiv_2004_06204_R1
