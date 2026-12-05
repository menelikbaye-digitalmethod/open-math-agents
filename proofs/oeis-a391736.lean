import OMAStatements.S_oeis_a391736

namespace OMA.S_oeis_a391736

private theorem product_bit (n j : ℕ) (e : Bool) :
    product n (Nat.bit e j) = (if e then n else 0) ^^^ (2 * product n j) := by
  unfold product
  apply Nat.binaryRec_eq
  exact Or.inl (by simp)

private theorem binary_split (i : ℕ) :
    i = Nat.bit (decide (i % 2 = 1)) (i / 2) := by
  rw [Nat.bit_val]
  by_cases h : i % 2 = 1 <;> simp [h] <;> omega

private theorem odd_witness (n m i : ℕ) (hi : 0 < i)
    (h : product n i = m * i) : m ∈ row n := by
  by_cases hodd : i % 2 = 1
  · exact ⟨i, hodd, h⟩
  · have he : i = 2 * (i / 2) := by omega
    have hp : product n i = 2 * product n (i / 2) := by
      calc
        product n i = product n (Nat.bit false (i / 2)) := by
          rw [Nat.bit_false_apply]
          exact congrArg (product n) he
        _ = _ := by rw [product_bit]; simp
    apply odd_witness n m (i / 2) (by omega)
    rw [hp, show m * i = 2 * (m * (i / 2)) by
      conv_lhs => rw [he]
      rw [← Nat.mul_assoc, Nat.mul_comm m 2, Nat.mul_assoc]] at h
    omega
termination_by i
decreasing_by omega

private theorem xor_le_sum (a b : ℕ) : a ^^^ b ≤ a + b := by
  by_cases ha : a = 0
  · simp [ha]
  · have h := xor_le_sum (a / 2) (b / 2)
    rw [← Nat.xor_div_two] at h
    have hx := Nat.xor_mod_two_eq_one (a := a) (b := b)
    omega
termination_by a
decreasing_by omega

private theorem product_le (n i : ℕ) : product n i ≤ n * i := by
  induction i using Nat.binaryRec with
  | zero => exact Nat.zero_le _
  | bit e j ih =>
    rw [product_bit, Nat.bit_val, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm n 2,
      Nat.mul_assoc]
    apply (xor_le_sum ..).trans
    cases e <;> simp <;> omega

/-- Search the next bits from least to most significant, tracking the arithmetic
carry `a` and the carryless remainder `b`. When `positive` is true, at least one
of the remaining bits must be set. -/
private def accepts : ℕ → Bool → ℕ → ℕ → Bool
  | 0, positive, a, b => !positive && (a == b)
  | k + 1, positive, a, b =>
    ((a % 2 == b % 2) && accepts k positive (a / 2) (b / 2)) ||
      (((a + 215) % 2 == (b ^^^ 239) % 2) &&
        accepts k false ((a + 215) / 2) ((b ^^^ 239) / 2))

private theorem accepts_of_eq (k i a b : ℕ) (positive : Bool) (hi : i < 2 ^ k)
    (hp : positive = true → 0 < i)
    (h : b ^^^ product 239 i = a + 215 * i) : accepts k positive a b = true := by
  induction k generalizing i a b positive with
  | zero =>
    have : i = 0 := by simpa using hi
    subst i
    change b ^^^ 0 = a + 215 * 0 at h
    have hp' : positive = false := by
      cases positive <;> simp_all
    simp [accepts, hp', show b = a by simpa using h]
  | succ k ih =>
    have hj : i / 2 < 2 ^ k := by rw [pow_succ] at hi; omega
    have step (c d : ℕ) (p : Bool) (hp' : p = true → 0 < i / 2)
        (he : c ^^^ (2 * product 239 (i / 2)) =
        d + 2 * (215 * (i / 2))) :
        c % 2 = d % 2 ∧ accepts k p (d / 2) (c / 2) = true := by
      have hm := congrArg (· % 2) he
      rw [Nat.xor_mod_two_pow (n := 1)] at hm
      simp at hm
      refine ⟨by omega, ih _ _ _ _ hj hp' ?_⟩
      have hd := congrArg (· / 2) he
      rw [Nat.xor_div_two] at hd
      have hd' : (d + 2 * (215 * (i / 2))) / 2 =
          d / 2 + 215 * (i / 2) := by omega
      simpa [hd'] using hd
    have hb := binary_split i
    conv at h => lhs; rhs; rw [hb, product_bit]
    by_cases ho : i % 2 = 1
    · have he : (b ^^^ 239) ^^^ (2 * product 239 (i / 2)) =
          (a + 215) + 2 * (215 * (i / 2)) := by
        rw [Nat.xor_assoc]
        simp only [ho, decide_true, if_true] at h
        rw [h]
        simp [ho, Nat.bit_true_apply] at hb
        omega
      obtain ⟨hm, hr⟩ := step _ _ false (by simp) he
      simp [accepts, hm, hr]
    · have he : b ^^^ (2 * product 239 (i / 2)) =
          a + 2 * (215 * (i / 2)) := by
        simp only [ho, decide_false, Bool.false_eq_true, if_false, Nat.zero_xor] at h
        rw [h]
        omega
      have hp' : positive = true → 0 < i / 2 := fun ht => by have := hp ht; omega
      obtain ⟨hm, hr⟩ := step _ _ positive hp' he
      simp [accepts, hm, hr]

private theorem absent : 215 ∉ bounded 239 := by
  rintro ⟨_, _, i, hp, hi, h⟩
  have hh : accepts 24 true 0 0 = true :=
    accepts_of_eq 24 i 0 0 true (by omega) (fun _ => hp) (by simpa using h)
  have hc : accepts 24 true 0 0 = false := by decide
  rw [hc] at hh
  contradiction

private theorem row_finite : (row 239).Finite := by
  refine (Set.finite_lt_nat 240).subset ?_
  rintro m ⟨i, hi, he⟩
  have hp := product_le 239 i
  rw [he] at hp
  have hm := Nat.le_of_mul_le_mul_right hp (by omega : 0 < i)
  change m < 240
  omega

end OMA.S_oeis_a391736

open OMA.S_oeis_a391736 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a391736.main) := by
  intro h
  have h239 : 239 ∈ row 239 := ⟨1, by decide, by decide⟩
  have h215 : 215 ∈ row 239 := ⟨302775165, by decide, by decide⟩
  have hsub : insert 239 (bounded 239) ⊆ row 239 := by
    intro m hm
    rcases Set.mem_insert_iff.mp hm with rfl | hm
    · exact h239
    · obtain ⟨_, _, i, hi, _, he⟩ := hm
      exact odd_witness 239 m i hi he
  have hstrict : insert 239 (bounded 239) ⊂ row 239 :=
    lt_of_le_not_ge hsub (fun hrev => by
      rcases Set.mem_insert_iff.mp (hrev h215) with he | hm
      · exact (by decide : (215 : ℕ) ≠ 239) he
      · exact absent hm)
  have hlt := Set.ncard_lt_ncard hstrict row_finite
  have hnot : 239 ∉ bounded 239 := fun hm => Nat.lt_irrefl _ hm.2.1
  rw [Set.ncard_insert_of_notMem hnot
    (row_finite.subset (fun _ hm => hsub (Set.mem_insert_of_mem _ hm)))] at hlt
  have he := h 239 (by decide)
  omega
