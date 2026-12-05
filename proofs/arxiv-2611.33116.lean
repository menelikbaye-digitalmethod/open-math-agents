import OMAStatements.S_arxiv_2611_33116
import Mathlib

-- Lemma 4.1 of arXiv:2611.33116. With h the class of 1/2: 2h = 0, h is nonzero and is the only
-- nonzero element killed by 2. If x + y = h then 2x = -2y, so 2x and 2y have a common order a, and
-- each of m, m' is a (if odd) or 2a (if even). Multiplying y = h - x by m or m/2 separates the cases.

namespace OMA.Proof_arxiv_2611_33116

abbrev C := AddCircle (1 : ℚ)

abbrev h : C := ((1 / 2 : ℚ) : C)

theorem two_h : (2 : ℕ) • h = 0 := by
  have : (2 : ℕ) • h = (((2 : ℕ) • (1 / 2 : ℚ) : ℚ) : C) := rfl
  rw [this, AddCircle.coe_eq_zero_iff]
  exact ⟨1, by norm_num⟩

theorem h_ne : h ≠ 0 := by
  intro H
  rw [AddCircle.coe_eq_zero_iff] at H
  obtain ⟨n, hn⟩ := H
  have h1 : (n : ℚ) = 1 / 2 := by simpa using hn
  have h2 : ((2 * n : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by push_cast; linarith
  have h3 : 2 * n = 1 := by exact_mod_cast h2
  omega

theorem uniq (z : C) (hz : (2 : ℕ) • z = 0) : z = 0 ∨ z = h := by
  induction z using QuotientAddGroup.induction_on with
  | H q =>
    have e : (2 : ℕ) • (q : C) = (((2 : ℕ) • q : ℚ) : C) := rfl
    rw [e, AddCircle.coe_eq_zero_iff] at hz
    obtain ⟨n, hn⟩ := hz
    have hq : (n : ℚ) = 2 * q := by simpa using hn
    rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
    · left
      rw [AddCircle.coe_eq_zero_iff]
      refine ⟨k, ?_⟩
      push_cast at hq
      simp only [zsmul_eq_mul, mul_one]
      linarith
    · right
      have : ((q - 1 / 2 : ℚ) : C) = 0 := by
        rw [AddCircle.coe_eq_zero_iff]
        refine ⟨k, ?_⟩
        push_cast at hq
        simp only [zsmul_eq_mul, mul_one]
        linarith
      have e2 : ((q - 1 / 2 : ℚ) : C) = (q : C) - h := rfl
      rw [e2] at this
      exact sub_eq_zero.mp this

theorem pos (z : C) : 0 < addOrderOf z := by
  induction z using QuotientAddGroup.induction_on with
  | H q =>
    apply addOrderOf_pos_iff.mpr
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    refine ⟨q.den, q.den_pos, ?_⟩
    have e : q.den • (q : C) = ((q.den • q : ℚ) : C) := rfl
    rw [e, AddCircle.coe_eq_zero_iff]
    refine ⟨q.num, ?_⟩
    simp only [zsmul_eq_mul, mul_one, nsmul_eq_mul]
    rw [mul_comm]
    exact (Rat.mul_den_eq_num q).symm

theorem ord_two (z : C) :
    (addOrderOf z % 2 = 1 → addOrderOf ((2 : ℕ) • z) = addOrderOf z) ∧
    (addOrderOf z % 2 = 0 → 2 * addOrderOf ((2 : ℕ) • z) = addOrderOf z) := by
  have key := addOrderOf_nsmul' z (n := 2) (by norm_num)
  constructor
  · intro hodd
    have g : Nat.gcd (addOrderOf z) 2 = 1 := by
      have := Nat.gcd_rec (addOrderOf z) 2
      rw [Nat.gcd_comm, Nat.gcd_rec, hodd]
      simp
    rw [key, g, Nat.div_one]
  · intro hev
    have g : Nat.gcd (addOrderOf z) 2 = 2 := by
      rw [Nat.gcd_comm, Nat.gcd_rec, hev]
      simp
    rw [key, g]
    omega

theorem odd_nsmul_h (k : ℕ) (hk : k % 2 = 1) : k • h = h := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
  rw [add_nsmul, mul_nsmul, two_h, nsmul_zero, zero_add, one_nsmul]

theorem half (x y : C) (hxy : x + y = h) :
    (addOrderOf x % 2 = 1 → addOrderOf y = 2 * addOrderOf x) ∧
    (addOrderOf x % 4 = 2 → 2 * addOrderOf y = addOrderOf x) ∧
    (4 ∣ addOrderOf x → addOrderOf y = addOrderOf x) := by
  have hy : y = h - x := by rw [← hxy]; abel
  have h2 : addOrderOf ((2 : ℕ) • x) = addOrderOf ((2 : ℕ) • y) := by
    have : (2 : ℕ) • y = -((2 : ℕ) • x) := by
      rw [hy, nsmul_sub, two_h, zero_sub]
    rw [this, addOrderOf_neg]
  have ox := ord_two x
  have oy := ord_two y
  have px := pos x
  have py := pos y
  have p2 := pos ((2 : ℕ) • x)
  refine ⟨?_, ?_, ?_⟩
  · intro hodd
    have hnd : ¬ addOrderOf y ∣ addOrderOf x := by
      rw [addOrderOf_dvd_iff_nsmul_eq_zero, hy, nsmul_sub, addOrderOf_nsmul_eq_zero, sub_zero,
        odd_nsmul_h _ hodd]
      exact h_ne
    have o1 := ox.1 hodd
    rcases Nat.mod_two_eq_zero_or_one (addOrderOf y) with e | e
    · have := oy.2 e
      omega
    · have := oy.1 e
      exact absurd (by rw [← this, ← h2, o1]) hnd
  · intro h4
    have o1 := ox.2 (by omega)
    obtain ⟨k, hk⟩ : ∃ k, addOrderOf x = 2 * k := ⟨addOrderOf x / 2, by omega⟩
    have hkodd : k % 2 = 1 := by omega
    have hkx : k • x = h := by
      have z2 : (2 : ℕ) • (k • x) = 0 := by
        rw [← mul_nsmul, mul_comm, ← hk, addOrderOf_nsmul_eq_zero]
      rcases uniq _ z2 with e | e
      · have := addOrderOf_dvd_of_nsmul_eq_zero e
        have := Nat.le_of_dvd (by omega) this
        omega
      · exact e
    have hd : addOrderOf y ∣ k := by
      rw [addOrderOf_dvd_iff_nsmul_eq_zero, hy, nsmul_sub, hkx, odd_nsmul_h _ hkodd, sub_self]
    have hle := Nat.le_of_dvd (by omega) hd
    rcases Nat.mod_two_eq_zero_or_one (addOrderOf y) with e | e
    · have := oy.2 e
      omega
    · have := oy.1 e
      omega
  · intro h4
    obtain ⟨k, hk⟩ := h4
    have o1 := ox.2 (by omega)
    rcases Nat.mod_two_eq_zero_or_one (addOrderOf y) with e | e
    · have := oy.2 e
      omega
    · have := oy.1 e
      omega

end OMA.Proof_arxiv_2611_33116

open OMA.Proof_arxiv_2611_33116 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_33116.main := by
  intro x y
  have h0 : x + y = 0 → addOrderOf y = addOrderOf x := by
    intro e
    rw [eq_neg_of_add_eq_zero_right e, addOrderOf_neg]
  refine ⟨h0, half x y, ?_⟩
  rintro (e | e)
  · have := h0 e
    exact ⟨by rw [this], Or.inl this⟩
  · obtain ⟨a, b, c⟩ := half x y e
    have px := pos x
    have two : ordCompl[2] 2 = 1 := by
      simp [Nat.Prime.factorization_self Nat.prime_two]
    have m4 : addOrderOf x % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have cases : addOrderOf x % 2 = 1 ∨ addOrderOf x % 4 = 2 ∨ 4 ∣ addOrderOf x := by omega
    rcases cases with o | o | o
    · have := a o
      refine ⟨?_, Or.inr (Or.inl this)⟩
      rw [this, Nat.ordCompl_mul, two, one_mul]
    · have := b o
      refine ⟨?_, Or.inr (Or.inr this)⟩
      rw [← this, Nat.ordCompl_mul, two, one_mul]
    · have := c o
      exact ⟨by rw [this], Or.inl this⟩
