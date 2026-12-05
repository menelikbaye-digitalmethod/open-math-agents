import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3

/-! Uses @Mapika's first-crossing and interval-subdivision argument from PR #37548.
Taking the integer logarithm of the reciprocal density gives both dyadic bounds. -/
open Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R2

theorem bound (k n : ℕ) : r k n ≤ n := by
  apply csSup_le'
  rintro _ ⟨S,h,_,rfl⟩
  simpa using Finset.card_le_card h

theorem positive {n : ℕ} (hn : 0<n) : 0<r 3 n := by
  have hs : ({1} : Finset ℕ) ⊆ Finset.Icc 1 n := by grind
  have hf := OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP
    (V := {1}) (by decide : 1<3) (by
      rintro ⟨a,d,hd,h⟩
      have := h 0 (by omega)
      have := h 1 (by omega)
      simp_all)
  have hp : 1 ≤ r 3 n := by simpa using card_le_maxCard hs hf
  omega

theorem blocks (k n q : ℕ) : r k (q*n) ≤ q*r k n := by
  induction' q with q ih
  · simpa using bound k 0
  · simpa only [Nat.succ_mul] using (maxCard_add_le k (q*n) n).trans (Nat.add_le_add_right ih _)

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3.H2 := by
  intro k N hN
  classical
  have hp := positive hN
  let m := Nat.log 2 (N/r 3 N)
  have hm : 2^m*r 3 N ≤ N := Nat.mul_le_of_le_div _ _ _
    (Nat.pow_log_le_self 2 (Nat.div_pos (bound 3 N) hp).ne')
  have hex : ∃ j, 0<j ∧ 2^m*r 3 j ≤ j := ⟨N,hN,hm⟩
  let n := Nat.find hex
  obtain ⟨hn,he⟩ := Nat.find_spec hex
  have hnN : n ≤ N := Nat.find_min' hex ⟨hN,hm⟩
  have small j (hj : 0<j) (hlt : j<n) : j < 2^m*r 3 j :=
    lt_of_not_ge fun h => Nat.find_min hex hlt ⟨hj,h⟩
  refine ⟨m,n,hn,hnN,le_antisymm he ?_,small,
    Nat.lt_mul_of_div_lt (Nat.lt_pow_succ_log_self (by omega) _) hp, ?_⟩
  · by_cases h : 1<n
    · have prev : n-1 < 2^m*r 3 n := (small (n-1) (by omega) (by omega)).trans_le
        (Nat.mul_le_mul_left _ (maxCard_monotone 3 (Nat.sub_le n 1)))
      simpa [Nat.sub_add_cancel (show 1≤n by omega)] using Nat.succ_le_of_lt prev
    · exact (show n ≤ 1 by omega).trans (mul_pos (Nat.pow_pos (by omega)) (positive hn))
  · let q := N/n+1
    have hr : r k N ≤ q*r k n := (maxCard_monotone k
      (Nat.lt_mul_of_div_lt (Nat.lt_succ_self (N/n)) hn).le).trans (blocks k n q)
    have hq : n*q ≤ 2*N := by
      dsimp [q]
      rw [Nat.mul_succ]
      have := Nat.mul_div_le N n
      omega
    nlinarith [Nat.mul_le_mul_left n hr,Nat.mul_le_mul_right (r k n) hq]
