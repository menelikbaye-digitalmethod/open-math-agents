import OMAReductions.R_oeis_a373646_R1

/-! A practical number must represent each m by divisors at most m. If all
such divisors together sum to less than m, then m witnesses a gap. -/

namespace PracticalGap

open OMA.S_oeis_a373646

private def smallDivisors (n m : ℕ) : Finset ℕ :=
  (Finset.range (m+1)).filter (fun d => d ∣ n)

private theorem sufficient (n m : ℕ) (hm : m ≤ n)
    (hgap : (∑ d ∈ smallDivisors n m, d) < m) : ¬ IsPractical n := by
  rintro ⟨_, h⟩
  obtain ⟨s, hs, hsum⟩ := h m hm
  have sub : s ⊆ smallDivisors n m := by
    intro d hd
    have hdm : d ≤ m := hsum ▸ Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (Nat.mem_divisors.mp (hs hd)).1⟩
  have hle := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) sub
  exact (not_lt_of_ge (hsum ▸ hle)) hgap

/-- Twice the two-part of the candidate suffices except at three indices,
where small odd divisors increase the first gap. -/
private def witness (k p : ℕ) : ℕ :=
  if k = 248 ∨ k = 792 then 559 else if k = 520 then 1135 else 2 * p.gcd 1024

private def gapAt (k : ℕ) : Prop :=
  let p := 8541224 - polygonal k
  let m := witness k p
  m ≤ p ∧ (∑ d ∈ smallDivisors p m, d) < m

private instance (k : ℕ) : Decidable (gapAt k) := by unfold gapAt; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem gaps : ∀ k : Fin 1034, gapAt k := by decide +kernel

theorem excluded : ¬ IsRepresentable 8541224 := by
  rintro ⟨p, k, hp, heq⟩
  have hk : k < 1034 := by
    by_contra! h
    have hk' : 16530 ≤ 16 * k - 14 := by omega
    have hlow := Nat.mul_le_mul h hk'
    unfold polygonal at heq
    omega
  have h := gaps ⟨k, hk⟩
  unfold gapAt at h
  change _ ∧ _ at h
  obtain rfl : p = 8541224 - polygonal k := by omega
  exact sufficient _ _ h.1 h.2 hp

end PracticalGap

theorem OMA.solution : OMA.R_oeis_a373646_R1.H1 := ⟨by decide, PracticalGap.excluded⟩
