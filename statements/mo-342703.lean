import Mathlib

/-!
# Can the set of endomorphisms of (ℝ,+) have cardinality strictly between 𝔠 and 𝔠^𝔠?

Source: https://mathoverflow.net/questions/342703
Credit: @bry789123-star

The post recalls, as known background, that with the axiom of choice (ZFC, which is
Lean's ambient logic) there are 𝔠^𝔠 additive endomorphisms of (ℝ,+), that this cardinal
is the same as 𝔠! (the cardinality of the set of bijections of ℝ) and 2^𝔠, and that there
are 𝔠 continuous endomorphisms of (ℝ,+). All four facts are stated here. The post's actual
question (what the cardinality can be in ZF without choice) is not what is stated.
-/

namespace OMA.S_mo_342703

open Cardinal

theorem main :
    #(ℝ →+ ℝ) = 𝔠 ^ 𝔠 ∧ 𝔠 ^ 𝔠 = #(Equiv.Perm ℝ) ∧ 𝔠 ^ 𝔠 = 2 ^ 𝔠 ∧
      #{f : ℝ →+ ℝ // Continuous f} = 𝔠 := by
  sorry

end OMA.S_mo_342703
