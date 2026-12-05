import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H3_R1
import Mathlib

/-! The even branch `32 ∣ a` of #55808: `47` is forced into the residual support `U`, and the
case `47 ∈ U` remains.

Put `Q = U ∪ {11, 23}`. The balance becomes `(2^a+1) ∏ (q+1) = 2^(a-14) 3^9 ∏ q`, and `11 < 23`
are the two least primes of `Q`. Since `3 ∤ 2^a+1`, the shifts spend all nine units of `3`. The
seed has a charged prime `r ≡ 2 (mod 3)` with `r ≡ 1 (mod 2^7)`; it is no leaf and supplies no
shift.

Between `23` and `72`, only the leaves `47 = 2^4·3 - 1`, `53 = 2·3^3 - 1` and `71 = 2^3·3^2 - 1`
can occur. The primes `29, 37, 41, 59, 61, 67` would force `5, 19, 7, 5, 31, 17`, and `31, 43` are
excluded. A least-prime marked search above the prefix `{11, 23}` therefore opens at `47`, `53`
or `71`. Without `47`, it closes after 2054 nodes for every `a > 82` (`H1`, the support lemma).
The full search has 1,156,162 nodes, and `H2` keeps the branch at `47`. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R2

def H1 : Prop :=
  ∃ M : ℕ, ∀ (a : ℕ) (U : Finset ℕ), 16≤a →
    (∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), a%(2*d)≠d) →
    (∀ p∈U, p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠23 ∧ p≠43 ∧ p≠31 ∧ p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) →
    ¬11∣2^a+1 →
    (2^a+1)*2^20*(∏ p∈U,(p+1))=2^(a+1)*(3^7*11*23)*(∏ p∈U,p) →
    (∃! q : ℕ, q∈U ∧ 11∣q+1) → 
    (∀ d ∈ ({7, 8, 211, 251, 421, 443, 461, 499, 509, 541, 557, 569, 577, 607, 641, 659, 661, 669, 713, 727, 807, 809, 821, 877} : Finset ℕ), a % (2*d) ≠ d) →
    32 ∣ a → M < a → 47 ∈ U

def H2 : Prop :=
  ∃ M : ℕ, ∀ (a : ℕ) (U : Finset ℕ), 16≤a →
    (∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), a%(2*d)≠d) →
    (∀ p∈U, p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠23 ∧ p≠43 ∧ p≠31 ∧ p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) →
    ¬11∣2^a+1 →
    (2^a+1)*2^20*(∏ p∈U,(p+1))=2^(a+1)*(3^7*11*23)*(∏ p∈U,p) →
    (∃! q : ℕ, q∈U ∧ 11∣q+1) → 
    (∀ d ∈ ({7, 8, 211, 251, 421, 443, 461, 499, 509, 541, 557, 569, 577, 607, 641, 659, 661, 669, 713, 727, 807, 809, 821, 877} : Finset ℕ), a % (2*d) ≠ d) →
    32 ∣ a → 47 ∈ U → a ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H3_R1.H2 := by
  rintro ⟨A, forced⟩ ⟨B, with47⟩
  refine ⟨max A B, ?_⟩
  intro a U ha avoid pr seed eqn payer extra mult
  by_cases hA : a ≤ A
  · exact hA.trans (le_max_left _ _)
  · exact (with47 a U ha avoid pr seed eqn payer extra mult
      (forced a U ha avoid pr seed eqn payer extra mult (by omega))).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R2
