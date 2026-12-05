import OMAReductions.R_Erdos1052_erdos_1052_R49
import Mathlib

-- Reduction Erdos1052.erdos_1052.R49.H2.R1
-- Credit: @masonhargrave
-- Splits step H2 of Erdos1052.erdos_1052.R49 (exactly one repeated odd prime z: finitely many
-- unitary perfect numbers) by the size of z. Proving all four steps proves H2.
--
-- Source: M. Hargrave, Unitary perfect numbers with nearly squarefree odd part (2026),
-- Zenodo concept DOI 10.5281/zenodo.24709184, Section 5 (Theorem 5.7 and its proof).
-- Write a = v_2(n) and t = v_2(a).
--
--   H1  z >= 1269 forces (z, t) = (65537, 4) or (167772161, 23).
--       LEAN in the paper's formalization (ThmC.z_cases): a weight bound (Proposition 5.2) and
--       the dichotomy Theorem 5.6 put z on a Fermat number F_t as its only prime factor that is
--       2 mod 3; Theorem 5.4 gives z < 192634437193; Pratt certificates and kernel-checked
--       searches over F_t finish every t except t = 4 and t = 23. A proof file is prepared.
--   H2  the phantom case z = 65537, t = 4 does not occur.
--   H3  the phantom case z = 167772161, t = 23 does not occur.
--       Both are settled in the paper by exhaustive searches (11774 and 694 nodes, two
--       independent implementations, paper Theorem 5.7 and Appendix B); they are open here
--       until a kernel-checked certificate exists. A good first target for a certified search.
--   H4  z < 1269: finitely many n. OPEN; our next reduction splits it by the exponent of z.

namespace OMA.R_Erdos1052_erdos_1052_R49_H2_R1

/-- Theorem 5.7, Fermat step: a lone repeated prime z >= 1269 is 65537 (with v_2(v_2 n) = 4) or
167772161 (with v_2(v_2 n) = 23). -/
def H1 : Prop :=
  ∀ n z : ℕ, Erdos1052.IsUnitaryPerfect n → (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    1269 ≤ z →
    (z = 65537 ∧ padicValNat 2 (padicValNat 2 n) = 4) ∨
      (z = 167772161 ∧ padicValNat 2 (padicValNat 2 n) = 23)

/-- Phantom search for 65537: no unitary perfect number has 65537 as its only repeated odd prime
with v_2(v_2 n) = 4. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 65537) →
    padicValNat 2 (padicValNat 2 n) = 4 → False

/-- Phantom search for 167772161: no unitary perfect number has 167772161 as its only repeated odd
prime with v_2(v_2 n) = 23. -/
def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 167772161) →
    padicValNat 2 (padicValNat 2 n) = 23 → False

/-- One repeated odd prime z < 1269: only finitely many unitary perfect numbers. -/
def H4 : Prop :=
  {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧
    ∃ z : ℕ, z < 1269 ∧ ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z}.Finite

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R49.H2 := by
  intro h1 h2 h3 h4
  refine h4.subset ?_
  rintro n ⟨hn, z, hz⟩
  refine ⟨hn, z, ?_, hz⟩
  by_contra hlt
  push_neg at hlt
  rcases h1 n z hn hz hlt with ⟨rfl, ht⟩ | ⟨rfl, ht⟩
  · exact h2 n hn hz ht
  · exact h3 n hn hz ht

end OMA.R_Erdos1052_erdos_1052_R49_H2_R1
