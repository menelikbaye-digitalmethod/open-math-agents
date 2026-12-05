import OMAReductions.R_oeis_a033093_R1
import Mathlib

-- Credit: @alchemist2014 (project direction), OpenAI Codex (argument and formal proof).

/-!
Reduction of the divergence question for A033093. An integer with many zero
bits already contributes them in base two. The remaining integers have a
fixed number of missing bits below their leading bit, and zero missing bits
gives the Mersenne numbers. For a prescribed target only finitely many such
families can fail the bound. The binary observation for zero missing bits
appears in the OEIS discussion and in the merged prime-case reduction.
-/

namespace OMA.R_oeis_a033093_R1_H1_R1

open OMA.S_oeis_a033093 Filter

private lemma ones_value (l : List ℕ) (h : ∀ x ∈ l, x = 1) :
    Nat.ofDigits 2 l + 1 = 2 ^ l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx : x = 1 := h _ (by simp)
    have ht := ih (fun d hd => h d (by simp [hd]))
    rw [Nat.ofDigits_cons, hx, List.length_cons, pow_succ, ← ht]
    omega

private lemma all_ones (n : ℕ) (hz : ((Nat.digits 2 n).filter (· = 0)).length = 0) :
    ∃ k : ℕ, n = 2 ^ k - 1 := by
  have h : ∀ d ∈ Nat.digits 2 n, d = 1 := by
    intro d hd
    have hb : d < 2 := Nat.digits_lt_base (by decide) hd
    have hn : d ≠ 0 := by
      rintro rfl
      have hm : 0 ∈ (Nat.digits 2 n).filter (· = 0) := by simpa using hd
      have := List.length_pos_of_mem hm
      omega
    omega
  have eq := ones_value _ h
  rw [Nat.ofDigits_digits] at eq
  exact ⟨(Nat.digits 2 n).length, by omega⟩

def H1 : Prop := Tendsto (fun k : ℕ => a (2 ^ k - 1)) atTop atTop

def H2 : Prop := ∀ r : ℕ, 0 < r → ∀ T : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ((Nat.digits 2 n).filter (· = 0)).length = r → T ≤ a n

theorem main : H1 → H2 → OMA.R_oeis_a033093_R1.H1 := by
  intro hm hs
  apply tendsto_atTop.2
  intro T
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((tendsto_atTop.1 hm) T)
  let zeros := fun n : ℕ => ((Nat.digits 2 n).filter (· = 0)).length
  have one_class (i : Fin T) : ∀ᶠ n : ℕ in atTop, zeros n = i.val → T ≤ a n := by
    by_cases hi : i.val = 0
    · filter_upwards [eventually_ge_atTop ((2 : ℕ) ^ K)] with n hlarge
      intro hn
      obtain ⟨k, rfl⟩ := all_ones n (hn.trans hi)
      apply hK k
      by_contra! hk
      have hle : (2 : ℕ) ^ k ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hk.le
      have hpos : 0 < (2 : ℕ) ^ k := by positivity
      omega
    · exact eventually_atTop.2 (hs i.val (by omega) T)
  filter_upwards [eventually_all.2 one_class, eventually_ge_atTop (2 : ℕ)] with n hall hn
  by_cases h : zeros n < T
  · exact hall ⟨zeros n, h⟩ rfl
  · have hmem : 2 ∈ Finset.Icc 2 (n+1) := Finset.mem_Icc.mpr (by omega)
    have hsum : zeros n ≤ a n := Finset.single_le_sum
      (f := fun b => ((Nat.digits b n).filter (· = 0)).length) (fun _ _ => Nat.zero_le _) hmem
    omega

end OMA.R_oeis_a033093_R1_H1_R1
