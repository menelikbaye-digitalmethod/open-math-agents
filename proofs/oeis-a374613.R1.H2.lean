import OMAReductions.R_oeis_a374613_R1
open Finset Nat

-- Proof of step H2 of reductions/oeis-a374613.R1.lean (elementary; does not use H1).
-- Credit: @m-miyawaki-m

theorem OMA.solution : OMA.R_oeis_a374613_R1.H2 := by
  intro m hm
  have hinf : (Set.ofPred Nat.Prime).Infinite := infinite_setOfPred_prime
  have hm0 : nth Nat.Prime m ≡ 1 [MOD 15] :=
    hm _ (mem_image.2 ⟨m, mem_Ico.2 ⟨le_refl _, by omega⟩, rfl⟩)
  have hm1 : nth Nat.Prime (m + 1) ≡ 1 [MOD 15] :=
    hm _ (mem_image.2 ⟨m + 1, mem_Ico.2 ⟨by omega, by omega⟩, rfl⟩)
  have hlt : nth Nat.Prime m < nth Nat.Prime (m + 1) :=
    nth_strictMono hinf (by omega)
  have hge : 2 < nth Nat.Prime m + nth Nat.Prime (m + 1) := by
    have := (nth_mem_of_infinite hinf m).two_le
    omega
  have hdvd : 3 ∣ 2 * (nth Nat.Prime m + nth Nat.Prime (m + 1)) - 1 ∧
      5 ∣ 2 * (nth Nat.Prime m + nth Nat.Prime (m + 1)) + 1 := by
    unfold Nat.ModEq at hm0 hm1
    omega
  refine ⟨nth Nat.Prime m, rfl, nth_mem_of_infinite hinf m, nth Nat.Prime (m + 1),
    nth_mem_of_infinite hinf (m + 1), hlt, ?_, ?_, ?_⟩
  · intro r hr1 hr2 hrp
    obtain ⟨n, rfl⟩ := subset_range_nth hrp
    have hmn : m < n := (nth_lt_nth hinf).mp hr1
    have hnm : n < m + 1 := (nth_lt_nth hinf).mp hr2
    omega
  · intro hp
    have := hp.eq_one_or_self_of_dvd 3 hdvd.1
    omega
  · intro hp
    have := hp.eq_one_or_self_of_dvd 5 hdvd.2
    omega
