import OMAReductions.R_OeisA231577_conjecture_R1

-- Reduction OeisA231577.conjecture.R1.H2.R1 of step OeisA231577.conjecture.R1.H2
-- Credit: @John-A-McMahon

/-!
Split of the open tail n > 20000 into
* H1: the four values 20001..20004, each with a small explicit prime witness (proved in step_H1.lean);
* H2: the finite range 20004 < n <= 100000. A probabilistic search (gmpy2) finds a witness for every
  such n; the largest least x needed is 7149 (at n = 61943), so certificates must be of Pratt/ECPP type;
* H3: the open tail n > 100000.
-/

namespace OMA.R_OeisA231577_conjecture_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 20000 < n → n ≤ 20004 → 0 < OeisA231577.a n

def H2 : Prop :=
  ∀ n : ℕ, 20004 < n → n ≤ 100000 → 0 < OeisA231577.a n

def H3 : Prop :=
  ∀ n : ℕ, 100000 < n → 0 < OeisA231577.a n

theorem main : H1 → H2 → H3 → OMA.R_OeisA231577_conjecture_R1.H2 := by
  intro c1 c2 c3 n hn
  by_cases h1 : n ≤ 20004
  · exact c1 n hn h1
  by_cases h2 : n ≤ 100000
  · exact c2 n (by omega) h2
  exact c3 n (by omega)

end OMA.R_OeisA231577_conjecture_R1_H2_R1
