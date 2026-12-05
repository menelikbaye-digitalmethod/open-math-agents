import Mathlib

/-!
# Ternary construction for the three-term progression-free extremum

Source: https://en.wikipedia.org/wiki/Szemer%C3%A9di%27s_theorem
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

For the growth question for r_k(N), we verify an explicit lower
bound in the case k = 3. Among the first 3^n nonnegative integers,
the numbers using only ternary digits zero and one form a set of
size 2^n with no nonconstant three-term arithmetic progression.
Translation gives the same bound for the interval starting at one.

Restatement: identical content to the original submission, with every binder of `main` moved after the
colon (`∀ …, … →`), as the statement lint requires `theorem main : <statement> := by sorry`.
-/

namespace OMA.S_wp_determine_growth_rate_of_rk_n_see_szemeredi_s_theorem

def ternary : ℕ → Finset ℕ
  | 0 => {0}
  | n+1 => (ternary n).image (fun x => 3*x) ∪ (ternary n).image (fun x => 3*x+1)

theorem main : ∀ (n : ℕ),
    (ternary n).card = 2^n ∧ (ternary n ⊆ Finset.range (3^n)) ∧
    ∀ a ∈ ternary n, ∀ b ∈ ternary n, ∀ c ∈ ternary n, a+c=2*b → a=b ∧ b=c := by
  sorry

end OMA.S_wp_determine_growth_rate_of_rk_n_see_szemeredi_s_theorem
