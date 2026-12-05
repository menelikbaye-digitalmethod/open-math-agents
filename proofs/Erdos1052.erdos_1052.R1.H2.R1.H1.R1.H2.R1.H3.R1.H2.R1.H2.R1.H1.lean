import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1

/-! Exclude odd multiples of 284 as the exponent of five.

The Cunningham Project lists the factor below on its 5+ table, line 284.
Divisibility and both residues are checked here. The factor itself need not
be proved prime. PianothShaveck proved the even-exponent residue theorem
from the unitary-divisor lemmas of adammcarter. b-ionut-r isolated this
case in the registered reduction.
https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt
-/

namespace FiveIndex284
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

theorem residue_obstruction {e : ℕ}
    (residue : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5^e → p % 3 = 1) :
    e % 568 ≠ 284 := by
  intro odd_multiple
  let d : ℕ := 79054223989942445013826694675156397992474744610986129
  have factor : d ∣ 1+5^(284 : ℕ) := by decide +kernel
  have odd_factor : ¬ 2 ∣ d := by decide
  obtain ⟨p, prime, divides, mod_three⟩ := exists_prime_mod3 d (by decide)
  have odd_prime : p ≠ 2 := fun eq => odd_factor (eq ▸ divides)
  have seed : 1+5^(284 : ℕ) ∣ 1+5^e := one_add_pow_dvd_of_odd_mul odd_multiple
  have incompatible := residue p prime odd_prime (divides.trans (factor.trans seed))
  omega

theorem excluded {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5) : n.factorization 5 % 568 ≠ 284 := by
  intro val
  obtain ⟨hp, _, equation⟩ := setup hn hs
  have even_exp : Even (n.factorization 5) := ⟨n.factorization 5 / 2, by omega⟩
  exact residue_obstruction
    (fun _ prime ne₂ divides =>
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.core_residue
        hp equation even_exp prime ne₂ divides) val
end FiveIndex284

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hs _ _ _ _ _ _ _ _ _ _ _ _ _ h284
  exact (FiveIndex284.excluded hn hs h284).elim
