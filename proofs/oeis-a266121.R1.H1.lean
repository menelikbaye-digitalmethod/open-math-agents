import OMAReductions.R_oeis_a266121_R1

-- Credit: @DTitovAI

open OMA.S_oeis_a266121

/-- Appending a base-four digit of zero or one preserves the spacing of the binary ones. -/
private theorem fibbinary_append (x : ℕ) (d : Bool) (hx : Fibbinary x) :
    Fibbinary (4 * x + d.toNat) := by
  have hbit : 4 * x + d.toNat = Nat.bit d (Nat.bit false x) := by
    simp only [Nat.bit_val, Bool.toNat_false]
    omega
  have hshift (n : ℕ) : 2 * n = Nat.bit false n := by simp [Nat.bit_val]
  unfold Fibbinary at hx ⊢
  rw [hbit, hshift (Nat.bit d (Nat.bit false x))]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_land, Nat.zero_testBit]
  rcases i with _ | i
  · simp only [Nat.testBit_bit_zero, Bool.and_false]
  rcases i with _ | i
  · simp only [Nat.testBit_bit_succ, Nat.testBit_bit_zero, Bool.false_and]
  simp only [Nat.testBit_bit_succ]
  have h := congrArg (fun n : ℕ => n.testBit i) hx
  rwa [Nat.testBit_land, hshift x, Nat.zero_testBit] at h

private def baseFourOnes : ℕ → ℕ
  | 0 => 0
  | n + 1 => 4 * baseFourOnes n + 1

private theorem baseFourOnes_add (m n : ℕ) :
    baseFourOnes (m + n) = 4 ^ n * baseFourOnes m + baseFourOnes n := by
  induction n with
  | zero => simp [baseFourOnes]
  | succ n ih =>
    change 4 * baseFourOnes (m + n) + 1 =
      4 ^ (n + 1) * baseFourOnes m + (4 * baseFourOnes n + 1)
    rw [ih, pow_succ]
    ring

private theorem baseFourOnes_pos {n : ℕ} (hn : 0 < n) : 0 < baseFourOnes n := by
  cases n with
  | zero => omega
  | succ n => simp [baseFourOnes]

private theorem fibbinary_baseFourOnes (n : ℕ) : Fibbinary (baseFourOnes n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact fibbinary_append (baseFourOnes n) true ih

private theorem fibbinary_shift {x : ℕ} (hx : Fibbinary x) (n : ℕ) :
    Fibbinary (4 ^ n * x) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ, mul_comm (4 ^ n) 4, mul_assoc]
    simpa using fibbinary_append (4 ^ n * x) false ih

/-- Two base-four repunits have the same remainder modulo the given number.
Subtracting the smaller one leaves a positive base-four repunit shifted by a power of four. -/
private theorem fibbinary_multiple (r : ℕ) (hr : 0 < r) :
    ∃ k : ℕ, 0 < k ∧ Fibbinary (r * k) := by
  let residue (i : Fin (r + 1)) : Fin r :=
    ⟨baseFourOnes i.val % r, Nat.mod_lt _ hr⟩
  have hni : ¬ Function.Injective residue := by
    intro hinj
    have h := Fintype.card_le_of_injective residue hinj
    simp at h
  obtain ⟨i, j, hij, he⟩ :
      ∃ i j : Fin (r + 1), i < j ∧ residue i = residue j := by
    obtain ⟨i, j, he, hne⟩ := Function.not_injective_iff.mp hni
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨i, j, hlt, he⟩
    · exact ⟨j, i, hgt, he.symm⟩
  have hij' : i.val < j.val := hij
  have hmod : baseFourOnes i.val ≡ baseFourOnes j.val [MOD r] :=
    congrArg Fin.val he
  have hsplit : baseFourOnes j.val =
      4 ^ i.val * baseFourOnes (j.val - i.val) + baseFourOnes i.val := by
    calc
      baseFourOnes j.val = baseFourOnes (j.val - i.val + i.val) :=
        congrArg baseFourOnes (Nat.sub_add_cancel hij'.le).symm
      _ = _ := baseFourOnes_add _ _
  have hle : baseFourOnes i.val ≤ baseFourOnes j.val := by rw [hsplit]; omega
  have hdvd := (Nat.modEq_iff_dvd' hle).mp hmod
  rw [hsplit, Nat.add_sub_cancel] at hdvd
  obtain ⟨k, hk⟩ := hdvd
  have hpos : 0 < 4 ^ i.val * baseFourOnes (j.val - i.val) :=
    Nat.mul_pos (by positivity) (baseFourOnes_pos (by omega))
  refine ⟨k, ?_, ?_⟩
  · by_contra! h
    have hk0 : k = 0 := by omega
    rw [hk0, mul_zero] at hk
    omega
  · rw [← hk]
    exact fibbinary_shift (fibbinary_baseFourOnes _) _

theorem OMA.solution : OMA.R_oeis_a266121_R1.H1 := by
  intro r hr N
  obtain ⟨k, hk, h⟩ := fibbinary_multiple r hr
  refine ⟨4 ^ (N + 1) * k, ?_, ?_⟩
  · have hN : N < 4 ^ (N + 1) :=
      (Nat.lt_succ_self N).trans_le (Nat.lt_pow_self (by decide : 1 < 4)).le
    exact hN.trans_le (Nat.le_mul_of_pos_right _ hk)
  · rw [show 1 + 4 ^ (N + 1) * k * r = 4 * (4 ^ N * (r * k)) + 1 by
      rw [pow_succ]
      ring]
    exact fibbinary_append _ true (fibbinary_shift h N)
