import OMAReductions.R_opg_giugas_conjecture_on_primality_R1

-- Step opg-giugas-conjecture-on-primality.R1.H1: hypothesis H1 of reduction opg-giugas-conjecture-on-primality.R1
-- Credit: @loopstudioapp
-- If p^2 ∣ n, reduce the sum modulo p: the sum over k < n = p * (p * c) of k^(n-1) is (p * c) times the
-- sum over one period, hence 0 in ZMod p, while the hypothesis maps it to -1. So 0 = -1 in ZMod p.

namespace OMAStepGiugaH1

open Finset

theorem key (p e m : ℕ) :
    (∑ k ∈ range (p * m), ((k : ZMod p)) ^ e) = (m : ZMod p) * ∑ j ∈ range p, ((j : ZMod p)) ^ e := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, Nat.cast_succ]
    ring

end OMAStepGiugaH1

open Finset OMAStepGiugaH1 in
theorem OMA.solution : OMA.R_opg_giugas_conjecture_on_primality_R1.H1 := by
  intro n hn hsq h
  exfalso
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push Not at hsq
  obtain ⟨p, hp, c, hc⟩ := hsq
  have : Fact p.Prime := ⟨hp⟩
  have hpn : p ∣ n := ⟨p * c, by rw [hc]; ring⟩
  have h' := congrArg (ZMod.castHom hpn (ZMod p)) h
  simp only [map_sum, map_pow, map_natCast, map_neg, map_one] at h'
  have hIcc : Finset.Icc 1 (n - 1) = (Finset.range n).erase 0 := by grind
  have hsplit : (∑ k ∈ range n, ((k : ZMod p)) ^ (n - 1)) =
      ∑ k ∈ Finset.Icc 1 (n - 1), ((k : ZMod p)) ^ (n - 1) := by
    rw [hIcc, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < n))]
    simp [zero_pow (by omega : n - 1 ≠ 0)]
  have hn' : n = p * (p * c) := by rw [hc]; ring
  have hsum := key p (n - 1) (p * c)
  rw [← hn'] at hsum
  rw [← hsplit, hsum] at h'
  simp only [Nat.cast_mul, ZMod.natCast_self, zero_mul] at h'
  grind
