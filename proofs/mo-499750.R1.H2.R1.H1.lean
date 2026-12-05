import OMAReductions.R_mo_499750_R1_H2_R1

/-!
Finite verification of hypothesis H1 of reduction mo-499750.R1.H2.R1.

For every k with 78 < k < 438244 some odd prime p <= 73 satisfies p <= k % p + k / p % p
(the two lowest base-p digits of k sum to at least p). The local Giuga premise of H1 is not
needed. The check runs in the kernel (decide +kernel) over 44 chunks of at most 10000 values.
-/

namespace OMA.MO499750H1

/-- `w p k` holds when `p ≤ k % p + k / p % p`. -/
def w (p k : ℕ) : Bool := Nat.ble p (k % p + k / p % p)

/-- Some odd prime up to 73 is a witness for `k`. -/
def test (k : ℕ) : Bool :=
  w 3 k || (w 5 k || (w 7 k || (w 11 k || (w 13 k || (w 17 k || (
    w 19 k || (w 23 k || (w 29 k || (w 31 k || (w 37 k || (w 41 k || (
    w 43 k || (w 47 k || (w 53 k || (w 59 k || (w 61 k || (w 67 k || (
    w 71 k || (w 73 k)))))))))))))))))))

/-- `chk n k` tests `k, k + 1, ..., k + n - 1`. -/
def chk (n : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true) (fun _ ih k => test k && ih (k + 1)) n

theorem chk_spec : ∀ n k, chk n k = true → ∀ j, k ≤ j → j < k + n → test j = true := by
  intro n
  induction n with
  | zero => intro k _ j h1 h2; omega
  | succ n ih =>
    intro k h j h1 h2
    have h' : (test k && chk n (k + 1)) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · subst h3; exact h'.1
    · exact ih (k + 1) h'.2 j h3 (by omega)

theorem chk_join {a b k : ℕ} (h1 : chk a k = true) (h2 : chk b (k + a) = true) :
    chk (a + b) k = true := by
  induction a generalizing k with
  | zero => simpa using h2
  | succ a ih =>
    have h1' : (test k && chk a (k + 1)) = true := h1
    rw [Bool.and_eq_true] at h1'
    have h3 : chk (a + b) (k + 1) = true :=
      ih h1'.2 (by rw [show k + 1 + a = k + (a + 1) by omega]; exact h2)
    rw [show a + 1 + b = (a + b) + 1 by omega]
    show (test k && chk (a + b) (k + 1)) = true
    rw [h3, h1'.1]; rfl

theorem chunk0 : chk 10000 79 = true := by decide +kernel
theorem chunk1 : chk 10000 10079 = true := by decide +kernel
theorem chunk2 : chk 10000 20079 = true := by decide +kernel
theorem chunk3 : chk 10000 30079 = true := by decide +kernel
theorem chunk4 : chk 10000 40079 = true := by decide +kernel
theorem chunk5 : chk 10000 50079 = true := by decide +kernel
theorem chunk6 : chk 10000 60079 = true := by decide +kernel
theorem chunk7 : chk 10000 70079 = true := by decide +kernel
theorem chunk8 : chk 10000 80079 = true := by decide +kernel
theorem chunk9 : chk 10000 90079 = true := by decide +kernel
theorem chunk10 : chk 10000 100079 = true := by decide +kernel
theorem chunk11 : chk 10000 110079 = true := by decide +kernel
theorem chunk12 : chk 10000 120079 = true := by decide +kernel
theorem chunk13 : chk 10000 130079 = true := by decide +kernel
theorem chunk14 : chk 10000 140079 = true := by decide +kernel
theorem chunk15 : chk 10000 150079 = true := by decide +kernel
theorem chunk16 : chk 10000 160079 = true := by decide +kernel
theorem chunk17 : chk 10000 170079 = true := by decide +kernel
theorem chunk18 : chk 10000 180079 = true := by decide +kernel
theorem chunk19 : chk 10000 190079 = true := by decide +kernel
theorem chunk20 : chk 10000 200079 = true := by decide +kernel
theorem chunk21 : chk 10000 210079 = true := by decide +kernel
theorem chunk22 : chk 10000 220079 = true := by decide +kernel
theorem chunk23 : chk 10000 230079 = true := by decide +kernel
theorem chunk24 : chk 10000 240079 = true := by decide +kernel
theorem chunk25 : chk 10000 250079 = true := by decide +kernel
theorem chunk26 : chk 10000 260079 = true := by decide +kernel
theorem chunk27 : chk 10000 270079 = true := by decide +kernel
theorem chunk28 : chk 10000 280079 = true := by decide +kernel
theorem chunk29 : chk 10000 290079 = true := by decide +kernel
theorem chunk30 : chk 10000 300079 = true := by decide +kernel
theorem chunk31 : chk 10000 310079 = true := by decide +kernel
theorem chunk32 : chk 10000 320079 = true := by decide +kernel
theorem chunk33 : chk 10000 330079 = true := by decide +kernel
theorem chunk34 : chk 10000 340079 = true := by decide +kernel
theorem chunk35 : chk 10000 350079 = true := by decide +kernel
theorem chunk36 : chk 10000 360079 = true := by decide +kernel
theorem chunk37 : chk 10000 370079 = true := by decide +kernel
theorem chunk38 : chk 10000 380079 = true := by decide +kernel
theorem chunk39 : chk 10000 390079 = true := by decide +kernel
theorem chunk40 : chk 10000 400079 = true := by decide +kernel
theorem chunk41 : chk 10000 410079 = true := by decide +kernel
theorem chunk42 : chk 10000 420079 = true := by decide +kernel
theorem chunk43 : chk 8165 430079 = true := by decide +kernel

theorem chk_all : chk 438165 79 = true := by
  have j1 : chk 20000 79 = true :=
    chk_join (a := 10000) (b := 10000) (k := 79) chunk0 chunk1
  have j2 : chk 30000 79 = true :=
    chk_join (a := 20000) (b := 10000) (k := 79) j1 chunk2
  have j3 : chk 40000 79 = true :=
    chk_join (a := 30000) (b := 10000) (k := 79) j2 chunk3
  have j4 : chk 50000 79 = true :=
    chk_join (a := 40000) (b := 10000) (k := 79) j3 chunk4
  have j5 : chk 60000 79 = true :=
    chk_join (a := 50000) (b := 10000) (k := 79) j4 chunk5
  have j6 : chk 70000 79 = true :=
    chk_join (a := 60000) (b := 10000) (k := 79) j5 chunk6
  have j7 : chk 80000 79 = true :=
    chk_join (a := 70000) (b := 10000) (k := 79) j6 chunk7
  have j8 : chk 90000 79 = true :=
    chk_join (a := 80000) (b := 10000) (k := 79) j7 chunk8
  have j9 : chk 100000 79 = true :=
    chk_join (a := 90000) (b := 10000) (k := 79) j8 chunk9
  have j10 : chk 110000 79 = true :=
    chk_join (a := 100000) (b := 10000) (k := 79) j9 chunk10
  have j11 : chk 120000 79 = true :=
    chk_join (a := 110000) (b := 10000) (k := 79) j10 chunk11
  have j12 : chk 130000 79 = true :=
    chk_join (a := 120000) (b := 10000) (k := 79) j11 chunk12
  have j13 : chk 140000 79 = true :=
    chk_join (a := 130000) (b := 10000) (k := 79) j12 chunk13
  have j14 : chk 150000 79 = true :=
    chk_join (a := 140000) (b := 10000) (k := 79) j13 chunk14
  have j15 : chk 160000 79 = true :=
    chk_join (a := 150000) (b := 10000) (k := 79) j14 chunk15
  have j16 : chk 170000 79 = true :=
    chk_join (a := 160000) (b := 10000) (k := 79) j15 chunk16
  have j17 : chk 180000 79 = true :=
    chk_join (a := 170000) (b := 10000) (k := 79) j16 chunk17
  have j18 : chk 190000 79 = true :=
    chk_join (a := 180000) (b := 10000) (k := 79) j17 chunk18
  have j19 : chk 200000 79 = true :=
    chk_join (a := 190000) (b := 10000) (k := 79) j18 chunk19
  have j20 : chk 210000 79 = true :=
    chk_join (a := 200000) (b := 10000) (k := 79) j19 chunk20
  have j21 : chk 220000 79 = true :=
    chk_join (a := 210000) (b := 10000) (k := 79) j20 chunk21
  have j22 : chk 230000 79 = true :=
    chk_join (a := 220000) (b := 10000) (k := 79) j21 chunk22
  have j23 : chk 240000 79 = true :=
    chk_join (a := 230000) (b := 10000) (k := 79) j22 chunk23
  have j24 : chk 250000 79 = true :=
    chk_join (a := 240000) (b := 10000) (k := 79) j23 chunk24
  have j25 : chk 260000 79 = true :=
    chk_join (a := 250000) (b := 10000) (k := 79) j24 chunk25
  have j26 : chk 270000 79 = true :=
    chk_join (a := 260000) (b := 10000) (k := 79) j25 chunk26
  have j27 : chk 280000 79 = true :=
    chk_join (a := 270000) (b := 10000) (k := 79) j26 chunk27
  have j28 : chk 290000 79 = true :=
    chk_join (a := 280000) (b := 10000) (k := 79) j27 chunk28
  have j29 : chk 300000 79 = true :=
    chk_join (a := 290000) (b := 10000) (k := 79) j28 chunk29
  have j30 : chk 310000 79 = true :=
    chk_join (a := 300000) (b := 10000) (k := 79) j29 chunk30
  have j31 : chk 320000 79 = true :=
    chk_join (a := 310000) (b := 10000) (k := 79) j30 chunk31
  have j32 : chk 330000 79 = true :=
    chk_join (a := 320000) (b := 10000) (k := 79) j31 chunk32
  have j33 : chk 340000 79 = true :=
    chk_join (a := 330000) (b := 10000) (k := 79) j32 chunk33
  have j34 : chk 350000 79 = true :=
    chk_join (a := 340000) (b := 10000) (k := 79) j33 chunk34
  have j35 : chk 360000 79 = true :=
    chk_join (a := 350000) (b := 10000) (k := 79) j34 chunk35
  have j36 : chk 370000 79 = true :=
    chk_join (a := 360000) (b := 10000) (k := 79) j35 chunk36
  have j37 : chk 380000 79 = true :=
    chk_join (a := 370000) (b := 10000) (k := 79) j36 chunk37
  have j38 : chk 390000 79 = true :=
    chk_join (a := 380000) (b := 10000) (k := 79) j37 chunk38
  have j39 : chk 400000 79 = true :=
    chk_join (a := 390000) (b := 10000) (k := 79) j38 chunk39
  have j40 : chk 410000 79 = true :=
    chk_join (a := 400000) (b := 10000) (k := 79) j39 chunk40
  have j41 : chk 420000 79 = true :=
    chk_join (a := 410000) (b := 10000) (k := 79) j40 chunk41
  have j42 : chk 430000 79 = true :=
    chk_join (a := 420000) (b := 10000) (k := 79) j41 chunk42
  have j43 : chk 438165 79 = true :=
    chk_join (a := 430000) (b := 8165) (k := 79) j42 chunk43
  exact j43

theorem witness (k : ℕ) (h : test k = true) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≤ k % p + k / p % p := by
  simp only [test, Bool.or_eq_true] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals exact ⟨_, by norm_num, by norm_num, Nat.ble_eq.mp h⟩

end OMA.MO499750H1

theorem OMA.solution : OMA.R_mo_499750_R1_H2_R1.H1 := by
  intro k hk1 hk2 _
  exact OMA.MO499750H1.witness k
    (OMA.MO499750H1.chk_spec _ _ OMA.MO499750H1.chk_all k (by omega) (by omega))
