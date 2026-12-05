import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/- References:
Édouard Lucas, Lucas primality criterion (1876), as formalized in Mathlib.NumberTheory.LucasPrimality:
https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LucasPrimality.html
Repository proof of the exponent-499 case (2026), Lucas certificate pattern:
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H2.lean
-/
import Mathlib.NumberTheory.LucasPrimality

/-! The obstruction for the class 632 modulo 1264. -/

namespace OMA.Erdos1052Class632

open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

private theorem cast_ne_one {p r : ℕ} (hr : r % p ≠ 1 % p) : (r : ZMod p) ≠ 1 := by
  intro h
  have he : (r : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h
  rw [ZMod.natCast_eq_natCast_iff'] at he
  exact hr he

private theorem prime_root : Nat.Prime 286297736737 := by
  refine lucas_primality 286297736737 (7 : ZMod 286297736737) ?_ (fun q hq hd => ?_)
  · rw [show 286297736737 - 1 = 286297736736 by norm_num]
    reduce_mod_char
  · have hp : 286297736737 - 1 = [2 ^ 5, 3 ^ 1, 11 ^ 1, 79 ^ 2, 43441 ^ 1].prod := by norm_num
    rw [hp] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx) <;>
      subst q
    · rw [show (286297736737 - 1) / 2 = 143148868368 by norm_num]
      have hr : (7 : ZMod 286297736737) ^ 143148868368 = ((286297736736 : ℕ) : ZMod 286297736737) := by
        push_cast
        reduce_mod_char
      rw [hr]
      exact cast_ne_one (by norm_num)
    · rw [show (286297736737 - 1) / 3 = 95432578912 by norm_num]
      have hr : (7 : ZMod 286297736737) ^ 95432578912 = ((178026525535 : ℕ) : ZMod 286297736737) := by
        push_cast
        reduce_mod_char
      rw [hr]
      exact cast_ne_one (by norm_num)
    · rw [show (286297736737 - 1) / 11 = 26027066976 by norm_num]
      have hr : (7 : ZMod 286297736737) ^ 26027066976 = ((122434056610 : ℕ) : ZMod 286297736737) := by
        push_cast
        reduce_mod_char
      rw [hr]
      exact cast_ne_one (by norm_num)
    · rw [show (286297736737 - 1) / 79 = 3624021984 by norm_num]
      have hr : (7 : ZMod 286297736737) ^ 3624021984 = ((217095428881 : ℕ) : ZMod 286297736737) := by
        push_cast
        reduce_mod_char
      rw [hr]
      exact cast_ne_one (by norm_num)
    · rw [show (286297736737 - 1) / 43441 = 6590496 by norm_num]
      have hr : (7 : ZMod 286297736737) ^ 6590496 = ((180568610765 : ℕ) : ZMod 286297736737) := by
        push_cast
        reduce_mod_char
      rw [hr]
      exact cast_ne_one (by norm_num)

private theorem root_dvd : 286297736737 ∣ (2 : ℕ) ^ 632 + 1 := by
  rw [show (2 : ℕ) ^ 632 = (2 ^ 158) ^ 4 by rw [← pow_mul]]
  norm_num

private theorem no_balance {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hm : m % 1264 = 632) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  have outside {c : ℕ} (hc : c ≠ 3) : c ∉ ({3} : Finset ℕ) :=
    fun h => hc (Finset.mem_singleton.mp h)
  obtain ⟨step, fromTwo, uniqueSource, _, _, _, fromThree, _⟩ := facts hP hK E
  have hRoot : 286297736737 ∈ P :=
    fromTwo _ prime_root (by norm_num) (outside (by norm_num))
      (root_dvd.trans (two_pow_add_one_dvd_of_odd_mul (d := 632) hm))
  have h398581 : 398581 ∈ P :=
    fromThree _ (by norm_num) (by norm_num) (outside (by norm_num)) (by norm_num)
  have h617 : 617 ∈ P :=
    step _ (by norm_num) (by norm_num) (outside (by norm_num)) 398581 h398581 (by norm_num)
  have h103 : 103 ∈ P :=
    step _ (by norm_num) (by norm_num) (outside (by norm_num)) 617 h617 (by norm_num)
  have conflict := uniqueSource 13 (by norm_num) (by norm_num) (outside (by norm_num))
    286297736737 hRoot 103 h103 (by norm_num) (by norm_num)
  exact (by norm_num : 286297736737 ≠ 103) conflict

theorem impossible {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 13) (hm : padicValNat 2 n % 1264 = 632) : False := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := fun hge =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr hge⟩)
    exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.not_le.mp hlt)) hpos
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by simp [he])
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  exact no_balance hP E hm

end OMA.Erdos1052Class632

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n h hiff he _ _ _ hm
  exact (OMA.Erdos1052Class632.impossible h hiff he hm).elim
