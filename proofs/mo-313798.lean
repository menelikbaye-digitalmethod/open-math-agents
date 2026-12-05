import OMAStatements.S_mo_313798
import Mathlib

private theorem digits (b : ℤ) (hb : 0 < b) (n : ℕ) (d : ℕ → ℤ)
    (hd : ∀ j, |d j| < b) (hs : (∑ j ∈ Finset.range n, d j * b^j) = 0) :
    ∀ j < n, d j = 0 := by
  induction n generalizing d with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ'] at hs
    simp only [pow_zero, mul_one] at hs
    have he : (∑ j ∈ Finset.range n, d (j+1) * b^(j+1)) = (∑ j ∈ Finset.range n, d (j+1) * b^j) * b := by simp [Finset.sum_mul, pow_succ, mul_assoc]
    rw [he] at hs
    have hz : d 0 = 0 := by
      by_contra hh
      have hdiv : b ∣ d 0 := ⟨-(∑ j ∈ Finset.range n, d (j+1) * b^j), by linear_combination hs⟩
      have hda : b ∣ |d 0| := by rcases abs_choice (d 0) with h|h <;> simp [h,hdiv]
      have := Int.le_of_dvd (abs_pos.mpr hh) hda
      linarith [hd 0]
    rw [hz, add_zero, mul_eq_zero] at hs
    intro j hj
    cases j with
    | zero => exact hz
    | succ j => exact ih (fun j => d (j+1)) (fun j => hd _) (hs.resolve_right (ne_of_gt hb)) j (by omega)

theorem OMA.solution : type_of% @OMA.S_mo_313798.main := by
  intro k N hk hN
  let b := 2*k+1
  have hb : 1 < b := by dsimp [b]; omega
  let n := Nat.log b N + 1
  let A := (Finset.range n).image (fun j => b^j)
  refine ⟨A, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
    apply Finset.mem_Icc.mpr
    refine ⟨Nat.one_le_pow _ _ (by omega), le_trans (Nat.pow_le_pow_right (by omega : 0 < b) (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) ?_⟩
    exact Nat.pow_log_le_self b (by omega)
  · have he : A.card = (Finset.range n).card := Finset.card_image_iff.mpr (by intro i hi j hj he; simpa [Nat.log_pow hb] using congrArg (Nat.log b) he)
    rw [he, Finset.card_range]
  · intro c x hc hcs hx hs t
    let d := fun j : ℕ => ∑ i, if x i = b^j then c i else 0
    have hd : ∀ j, |d j| < (b : ℤ) := by
      intro j
      have h0 := abs_le.mp (hc 0)
      have h1 := abs_le.mp (hc 1)
      have h2 := abs_le.mp (hc 2)
      have h3 := abs_le.mp (hc 3)
      simp [Fin.sum_univ_four] at hcs
      simp only [d, Fin.sum_univ_four,b,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,abs_lt]
      split_ifs <;> omega
    have he : (∑ j ∈ Finset.range n, d j * (b : ℤ)^j) = 0 := by
      simp only [d, Finset.sum_mul]
      rw [Finset.sum_comm]
      convert hs using 1
      apply Finset.sum_congr rfl
      intro i _
      obtain ⟨u,hu,he⟩ := Finset.mem_image.mp (hx i)
      rw [← he, Finset.sum_eq_single u]
      · simp
      · intro v hv hne
        have h : b^u ≠ b^v := by intro h; apply hne; simpa [Nat.log_pow hb] using congrArg (Nat.log b) h.symm
        simp [h]
      · simp [hu]
    by_cases ht : t ∈ A
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
      exact digits b (by exact_mod_cast (by omega : 0 < b)) n d hd he u (Finset.mem_range.mp hu)
    · apply Finset.sum_eq_zero
      intro i _
      have h : x i ≠ t := fun h => ht (h ▸ hx i)
      simp [h]
