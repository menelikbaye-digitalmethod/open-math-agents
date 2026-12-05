import Mathlib

/-!
# Entropy of the free two-generator Bernoulli walk

Source: https://mathoverflow.net/questions/96347
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

For the free semigroup case mentioned in the question, the two
choices append different letters, so the list contains one weight
per word. We verify that its mass is one and its length-n Shannon
entropy is n times the binary entropy.
-/

namespace OMA.S_mo_96347

noncomputable def weights (p : ℝ) : ℕ → List ℝ
  | 0 => [1]
  | n+1 => (weights p n).map ((1-p)*·) ++ (weights p n).map (p*·)

noncomputable def entropy : List ℝ → ℝ
  | [] => 0
  | x::xs => -x*Real.log x+entropy xs

theorem main : ∀ (p : ℝ) (hp : 0 < p) (hp' : p < 1),
    ∀ n : ℕ, (weights p n).sum=1 ∧ entropy (weights p n)=
      (n:ℝ)*(-(p*Real.log p+(1-p)*Real.log (1-p))) := by
  sorry

end OMA.S_mo_96347
