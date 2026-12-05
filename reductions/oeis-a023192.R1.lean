import OMAStatements.S_oeis_a023192
import Mathlib

-- Reduction oeis-a023192.R1 of A023192: the prime patterns of length 3 that occur infinitely often
-- are exactly ccc, ccp, cpc, pcc and pcp.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A023192 to twin primes
Credit: @loopstudioapp

Proved here: ppp, ppc and cpp occur only finitely often (two consecutive primes are 2 and 3),
ccc occurs for every k = 6j + 8, and cpc occurs at k = p - 1 for every prime p >= 5.
Left: pcp occurs infinitely often, the twin prime conjecture (H1), and pcc and ccp occur
infinitely often (H2), which is elementary: among p, p + 2, p + 4 one is divisible by 3.
-/

namespace OMA.R_oeis_a023192_R1

open OMA.S_oeis_a023192

def H1 : Prop := Set.Infinite {p : ℕ | Nat.Prime p ∧ Nat.Prime (p + 2)}

def H2 : Prop :=
  Set.Infinite {p : ℕ | Nat.Prime p ∧ ¬ Nat.Prime (p + 1) ∧ ¬ Nat.Prime (p + 2)} ∧
    Set.Infinite {k : ℕ | ¬ Nat.Prime k ∧ ¬ Nat.Prime (k + 1) ∧ Nat.Prime (k + 2)}

lemma pat_iff (k : ℕ) (a b c : Bool) :
    pattern3 k = (a, b, c) ↔
      (decide (Nat.Prime k) = a ∧ decide (Nat.Prime (k + 1)) = b ∧
        decide (Nat.Prime (k + 2)) = c) := by
  simp [pattern3]

lemma np_of_dvd {n d : ℕ} (hd : d ∣ n) (h1 : 1 < d) (hlt : d < n) : ¬ Nat.Prime n := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d hd with h | h <;> omega

lemma consec {k : ℕ} (h1 : Nat.Prime k) (h2 : Nat.Prime (k + 1)) : k = 2 := by
  rcases h1.eq_two_or_odd' with h | h
  · exact h
  · exfalso
    have he : 2 ∣ k + 1 := by
      obtain ⟨j, hj⟩ := h
      exact ⟨j + 1, by omega⟩
    rcases h2.eq_one_or_self_of_dvd 2 he with h' | h'
    · omega
    · have : k = 1 := by omega
      subst this
      exact Nat.not_prime_one h1

lemma fin_pp (c : Bool) : Set.Finite {k : ℕ | pattern3 k = (true, true, c)} := by
  apply (Set.finite_Iic 2).subset
  intro k hk
  simp only [Set.mem_setOf_eq, pat_iff, decide_eq_true_eq] at hk
  simp only [Set.mem_Iic]
  have := consec hk.1 hk.2.1
  omega

lemma fin_cpp : Set.Finite {k : ℕ | pattern3 k = (false, true, true)} := by
  apply (Set.finite_Iic 2).subset
  intro k hk
  simp only [Set.mem_setOf_eq, pat_iff, decide_eq_true_eq] at hk
  simp only [Set.mem_Iic]
  have := consec hk.2.1 hk.2.2
  omega

lemma inf_ccc : Set.Infinite {k : ℕ | pattern3 k = (false, false, false)} := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  refine ⟨6 * a + 8, ?_, by omega⟩
  simp only [Set.mem_setOf_eq, pat_iff, decide_eq_false_iff_not]
  refine ⟨np_of_dvd (d := 2) ⟨3 * a + 4, by ring⟩ (by norm_num) (by omega),
    np_of_dvd (d := 3) ⟨2 * a + 3, by ring⟩ (by norm_num) (by omega),
    np_of_dvd (d := 2) ⟨3 * a + 5, by ring⟩ (by norm_num) (by omega)⟩

lemma inf_cpc : Set.Infinite {k : ℕ | pattern3 k = (false, true, false)} := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨p, hp5, hp⟩ := Nat.exists_infinite_primes (a + 5)
  rcases hp.eq_two_or_odd' with h2 | ⟨j, hj⟩
  · omega
  refine ⟨p - 1, ?_, by omega⟩
  simp only [Set.mem_setOf_eq, pat_iff, decide_eq_false_iff_not, decide_eq_true_eq]
  refine ⟨np_of_dvd (d := 2) ⟨j, by omega⟩ (by norm_num) (by omega), ?_,
    np_of_dvd (d := 2) ⟨j + 1, by omega⟩ (by norm_num) (by omega)⟩
  rwa [show p - 1 + 1 = p by omega]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a023192.main := by
  intro h1 h2
  obtain ⟨hpcc, hccp⟩ := h2
  have e : ∀ a b c : Bool, {k : ℕ | pattern3 k = (a, b, c)} =
      {k : ℕ | decide (Nat.Prime k) = a ∧ decide (Nat.Prime (k + 1)) = b ∧
        decide (Nat.Prime (k + 2)) = c} := by
    intro a b c
    ext k
    exact pat_iff k a b c
  ext ⟨a, b, c⟩
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  cases a <;> cases b <;> cases c
  · simp only [true_or, iff_true]
    exact inf_ccc
  · simp only [true_or, or_true, iff_true]
    rw [e]
    simpa [decide_eq_false_iff_not] using hccp
  · simp only [true_or, or_true, iff_true]
    exact inf_cpc
  · simp only [Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_false,
      and_true, or_self, iff_false, not_not]
    exact Set.not_infinite.mpr (fin_cpp)
  · simp only [true_or, or_true, iff_true]
    rw [e]
    simpa [decide_eq_false_iff_not] using hpcc
  · simp only [or_true, iff_true]
    rw [e]
    simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    apply Set.Infinite.mono _ h1
    rintro p ⟨hp, hp2⟩
    refine ⟨hp, ?_, hp2⟩
    rcases hp.eq_two_or_odd' with h | ⟨j, hj⟩
    · subst h
      norm_num at hp2
    · exact np_of_dvd (d := 2) ⟨j + 1, by omega⟩ (by norm_num) (by have := hp.two_le; omega)
  · simp only [Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_false,
      and_true, or_self, iff_false, not_not]
    exact Set.not_infinite.mpr (fin_pp false)
  · simp only [Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_false,
      and_true, or_self, iff_false, not_not]
    exact Set.not_infinite.mpr (fin_pp true)

end OMA.R_oeis_a023192_R1
