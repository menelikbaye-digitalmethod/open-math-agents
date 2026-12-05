import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality

/- References:
Édouard Lucas, Lucas primality test (1891), https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LucasPrimality.html
Open Math Agents contributors, Erdős 1052 reduction and base-7 certificate (2026), https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

private theorem residue_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) :
    (c : ZMod p) ≠ 1 := by
  intro he
  exact h ((ZMod.natCast_eq_natCast_iff' c 1 p).mp (by simpa using he))

private theorem prime_286297736737 : Nat.Prime 286297736737 := by
  refine lucas_primality 286297736737 (7 : ZMod 286297736737) ?_ (fun q hq hd => ?_)
  · rw [show 286297736737 - 1 = 286297736736 from by norm_num]
    reduce_mod_char
  · have e : 286297736737 - 1 = [2 ^ 5, 3 ^ 1, 11 ^ 1, 79 ^ 2, 43441 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (286297736737 - 1) / 2 = 143148868368 from by norm_num]
      have h2 : (7 : ZMod 286297736737) ^ 143148868368 = ((286297736736 : ℕ) : ZMod 286297736737) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact residue_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (286297736737 - 1) / 3 = 95432578912 from by norm_num]
      have h2 : (7 : ZMod 286297736737) ^ 95432578912 = ((178026525535 : ℕ) : ZMod 286297736737) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact residue_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (286297736737 - 1) / 11 = 26027066976 from by norm_num]
      have h2 : (7 : ZMod 286297736737) ^ 26027066976 = ((122434056610 : ℕ) : ZMod 286297736737) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact residue_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (286297736737 - 1) / 79 = 3624021984 from by norm_num]
      have h2 : (7 : ZMod 286297736737) ^ 3624021984 = ((217095428881 : ℕ) : ZMod 286297736737) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact residue_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (286297736737 - 1) / 43441 = 6590496 from by norm_num]
      have h2 : (7 : ZMod 286297736737) ^ 6590496 = ((180568610765 : ℕ) : ZMod 286297736737) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact residue_ne_one (by norm_num)

private theorem seed_dvd : 286297736737 ∣ (2 ^ 632 + 1 : ℕ) := by
  rw [show (2 : ℕ) ^ 632 = (2 ^ 200) ^ 3 * 2 ^ 32 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hiff he _ _ _ h632 _ _ _ _ _ _ _
  exfalso
  have hn0 : n ≠ 0 := hn.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := fun hle =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr hle⟩)
    exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.not_le.mp hlt)) hpos
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by simp [he])
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, balance⟩ := kernel_balance_one hn h3pf (by norm_num) hsimple
  rw [he, Nat.factorization_def n Nat.prime_two] at balance
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have outside : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) :=
    fun h hc => h (Finset.mem_singleton.mp hc)
  obtain ⟨child, rootTwo, uniqueParent, -, -, -, rootThree, -⟩ := facts hP hK balance
  have hp : 286297736737 ∈ P :=
    rootTwo 286297736737 prime_286297736737 (by norm_num) (outside (by norm_num))
      (seed_dvd.trans (two_pow_add_one_dvd_of_odd_mul (d := 632) h632))
  have h398581 : 398581 ∈ P :=
    rootThree 398581 (by norm_num) (by norm_num) (outside (by norm_num)) (by norm_num)
  have h617 : 617 ∈ P :=
    child 617 (by norm_num) (by norm_num) (outside (by norm_num)) 398581 h398581 (by norm_num)
  have h103 : 103 ∈ P :=
    child 103 (by norm_num) (by norm_num) (outside (by norm_num)) 617 h617 (by norm_num)
  exact absurd
    (uniqueParent 13 (by norm_num) (by norm_num) (outside (by norm_num))
      286297736737 hp 103 h103 (by norm_num) (by norm_num))
    (by norm_num)
