import OMAReductions.R_oeis_a055030_R1
import Mathlib

open Finset

private theorem sum_blocks (p e m : ℕ) :
    (∑ k ∈ range (p * m), (k : ZMod p) ^ e) =
      (m : ZMod p) * ∑ k ∈ range p, (k : ZMod p) ^ e := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    push_cast
    simp [add_mul]

theorem OMA.solution : OMA.R_oeis_a055030_R1.H1 := by
  intro n hn _ hsq hdvd
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push_neg at hsq
  obtain ⟨p, hp, m, hm⟩ := hsq
  haveI := Fact.mk hp
  have hpN : p ∣ n := ⟨p * m, by rw [hm, mul_assoc]⟩
  have hcast := (ZMod.natCast_eq_zero_iff _ p).2 (hpN.trans hdvd)
  have hRange : range n = insert 0 (Icc 1 (n - 1)) := by
    ext k
    simp
    omega
  have hSum : ∑ k ∈ Icc 1 (n - 1), k ^ (n - 1) = ∑ k ∈ range n, k ^ (n - 1) := by
    rw [hRange, sum_insert (by simp), zero_pow (by omega), zero_add]
  have hz : ((∑ k ∈ range n, k ^ (n - 1) : ℕ) : ZMod p) = 0 := by
    rw [hm, mul_assoc]
    push_cast
    rw [sum_blocks]
    push_cast
    simp
  rw [hSum, Nat.cast_add, hz] at hcast
  simpa using hcast
