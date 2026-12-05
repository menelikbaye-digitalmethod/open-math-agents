import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R3_H2_R1

/-!
Proof of `OMA.R_Erdos40_erdos_40_variants_weaker_R3_H2_R1.H1`: if `A` is an additive basis of
order `q` containing `0`, then `(q-1) • A` meets every interval `[n - n/q, n]`.

Write `n = f 0 + ... + f (q-1)` with all `f i ∈ A`. For each `i`, the complement
`n - f i = Σ_{j ≠ i} f j` lies in `(q-1) • A` and is at most `n`, so it is at most the largest
element `m` of `(q-1) • A` below `n`. Hence every summand is at least `n - m`, and
`n ≥ q * (n - m)`, which is exactly `q * (n - m) ≤ n`.

Credit: @joe-salamy-2
-/

open AdditiveCombinatorics Filter Real Set
open scoped Pointwise

namespace OMARelGap

variable {A : Set ℕ}

lemma zero_mem_nsmul (h0 : 0 ∈ A) : ∀ k : ℕ, 0 ∈ k • A
  | 0 => by simp
  | k + 1 => by
      rw [succ_nsmul]
      exact ⟨0, zero_mem_nsmul h0 k, 0, h0, by simp⟩

lemma sum_mem_nsmul : ∀ {k : ℕ} {f : Fin k → ℕ}, (∀ i, f i ∈ A) → (∑ i, f i) ∈ k • A
  | 0, f, _ => by simp
  | k + 1, f, hf => by
      rw [Fin.sum_univ_succ, succ_nsmul]
      refine ⟨∑ i : Fin k, f i.succ, sum_mem_nsmul (fun i : Fin k => hf i.succ), f 0, hf 0, ?_⟩
      exact (add_comm (f 0) (∑ i : Fin k, f i.succ)).symm

lemma sub_sum_mem_nsmul {k : ℕ} {f : Fin (k + 1) → ℕ} (hf : ∀ i, f i ∈ A) (i : Fin (k + 1)) :
    (∑ j, f j) - f i ∈ k • A := by
  rw [Fin.sum_univ_succAbove f i, Nat.add_sub_cancel_left]
  exact sum_mem_nsmul (fun j => hf _)

theorem rel_gap (h0 : 0 ∈ A) {q : ℕ} (hq : 0 < q) (hb : A.IsAddBasisOfOrder q) (n : ℕ) :
    ∃ m : ℕ, m ≤ n ∧ m ∈ (q - 1) • A ∧ q * (n - m) ≤ n := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, (Nat.succ_pred_eq_of_pos hq).symm⟩
  refine ⟨Nat.findGreatest (fun x => x ∈ k • A) n, Nat.findGreatest_le n, ?_, ?_⟩
  · exact Nat.findGreatest_spec (Nat.zero_le n) (zero_mem_nsmul h0 k)
  · by_contra hcon
    rw [not_le] at hcon
    set m := Nat.findGreatest (fun x => x ∈ k • A) n with hm
    have hmax : ∀ x : ℕ, x ∈ k • A → x ≤ n → x ≤ m := fun x hx hxn => Nat.le_findGreatest hxn hx
    obtain ⟨f, hf, hsum⟩ := (Set.isAddBasisOfOrder_iff (A := A)).mp hb n
    have hstep : ∀ i : Fin (k + 1), n - m ≤ f i := by
      intro i
      have hmem : n - f i ∈ k • A := by rw [← hsum]; exact sub_sum_mem_nsmul hf i
      have hle : f i ≤ n := by
        rw [← hsum]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have := hmax _ hmem (by omega)
      omega
    have hbig : (k + 1) * (n - m) ≤ n := by
      have h1 : ∑ _i : Fin (k + 1), (n - m) ≤ ∑ i : Fin (k + 1), f i :=
        Finset.sum_le_sum (fun i _ => hstep i)
      have h2 : ∑ _i : Fin (k + 1), (n - m) = (k + 1) * (n - m) := by
        simp [Finset.sum_const, mul_comm]
      rwa [h2, hsum] at h1
    omega

end OMARelGap

theorem OMA.solution : OMA.R_Erdos40_erdos_40_variants_weaker_R3_H2_R1.H1 := by
  intro j A h0 hbas n
  exact OMARelGap.rel_gap h0 (by omega) hbas n
