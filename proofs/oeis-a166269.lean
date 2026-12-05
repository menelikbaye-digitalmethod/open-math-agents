import OMAStatements.S_oeis_a166269

/-! Proof of Antti Karttunen's conjecture for OEIS A166269. Let m = 24n+19 = 6q+1 (q = 4n+3) and let s1, s2, s3
be the sums of the character j ↦ J(j, m) over 1..q, q+1..2q, 2q+1..3q. Since m ≡ 3 (mod 4), J(m-j, m) = -J(j, m);
J(2, m) = -1 (m ≡ 3 mod 8) and J(3, m) = -1 (reciprocity, m ≡ 1 mod 3). Doubling 1..q and 2q+1..3q (the latter
reflected) gives s1 + s2 = J(2,m) (s1 - s3); tripling the three thirds gives s3 = -s1. Hence
A166271(n) = s1 + s2 = -2 s1 = -2 a(n) (the i = 0 terms vanish). -/

namespace OMA.P_oeis_a166269

open OMA.S_oeis_a166269

/-- The character j ↦ J(j, m). -/
def f (m j : ℕ) : ℤ := jacobiSym (j : ℤ) m

lemma f_mul (m a b : ℕ) : f m (a * b) = jacobiSym (a : ℤ) m * f m b := by
  unfold f; push_cast; exact jacobiSym.mul_left _ _ _

lemma f_periodic (m j : ℕ) : f m (j + m) = f m j := by
  unfold f
  rw [jacobiSym.mod_left]
  conv_rhs => rw [jacobiSym.mod_left]
  congr 1
  push_cast
  exact Int.add_emod_right _ _

lemma f_reflect (m j : ℕ) (hj : j ≤ m) (hm : m % 4 = 3) : f m (m - j) = - f m j := by
  unfold f
  have hodd : Odd m := by rw [Nat.odd_iff]; omega
  rw [Nat.cast_sub hj, jacobiSym.mod_left, show ((m : ℤ) - j) = -(j : ℤ) + (m : ℤ) * 1 by ring,
    Int.add_mul_emod_self_left, ← jacobiSym.mod_left, jacobiSym.neg _ hodd, ZMod.χ₄_nat_three_mod_four hm]
  ring

lemma f_zero (m : ℕ) (hm : 1 < m) : f m 0 = 0 := by
  unfold f; push_cast; exact jacobiSym.zero_left hm

lemma J3 (m : ℕ) (hm4 : m % 4 = 3) (hm3 : m % 3 = 1) : jacobiSym ((3 : ℕ) : ℤ) m = -1 := by
  rw [jacobiSym.quadratic_reciprocity_three_mod_four (by norm_num) hm4, jacobiSym.mod_left]
  have h : ((m : ℕ) : ℤ) % ((3 : ℕ) : ℤ) = 1 := by push_cast; omega
  rw [h, jacobiSym.one_left]

lemma split2 (g : ℕ → ℤ) (q : ℕ) :
    ∑ j ∈ Finset.range (2 * q), g (j + 1) = ∑ i ∈ Finset.range q, (g (2 * i + 1) + g (2 * i + 2)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring_nf

lemma split3 (g : ℕ → ℤ) (q : ℕ) :
    ∑ j ∈ Finset.range (3 * q), g (j + 1) =
      ∑ i ∈ Finset.range q, (g (3 * i + 1) + g (3 * i + 2) + g (3 * i + 3)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 3 * (q + 1) = 3 * q + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring_nf

lemma reflect_sum (g : ℕ → ℤ) (q c : ℕ) :
    ∑ i ∈ Finset.range q, g (c + q - i) = ∑ i ∈ Finset.range q, g (c + i + 1) := by
  rw [← Finset.sum_range_reflect (fun i => g (c + i + 1)) q]
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  congr 1
  omega

/-- The key relations: with m = 6q + 1, m ≡ 3 (mod 4), m ≡ 1 (mod 3), and s1, s2, s3 the sums of J(j, m) over
the thirds 1..q, q+1..2q, 2q+1..3q of 1..3q: s1 + s2 = J(2,m) (s1 - s3) and s3 = -s1. -/
lemma key (q : ℕ) (hm4 : (6 * q + 1) % 4 = 3) :
    (∑ i ∈ Finset.range q, f (6 * q + 1) (i + 1)) + (∑ i ∈ Finset.range q, f (6 * q + 1) (q + i + 1)) =
      jacobiSym ((2 : ℕ) : ℤ) (6 * q + 1) * ((∑ i ∈ Finset.range q, f (6 * q + 1) (i + 1)) -
        ∑ i ∈ Finset.range q, f (6 * q + 1) (q + q + i + 1)) ∧
    (∑ i ∈ Finset.range q, f (6 * q + 1) (q + q + i + 1)) = -(∑ i ∈ Finset.range q, f (6 * q + 1) (i + 1)) := by
  set m := 6 * q + 1 with hmdef
  have hm3 : m % 3 = 1 := by omega
  set g := f m with hg
  set s1 := ∑ i ∈ Finset.range q, g (i + 1)
  set s2 := ∑ i ∈ Finset.range q, g (q + i + 1)
  set s3 := ∑ i ∈ Finset.range q, g (q + q + i + 1)
  -- two thirds
  have hB1 : ∑ j ∈ Finset.range (2 * q), g (j + 1) = s1 + s2 := by
    rw [show 2 * q = q + q by ring, Finset.sum_range_add]
  have hB2 : ∑ j ∈ Finset.range (2 * q), g (j + 1) =
      jacobiSym ((2 : ℕ) : ℤ) m * s1 - jacobiSym ((2 : ℕ) : ℤ) m * s3 := by
    rw [split2, Finset.sum_add_distrib]
    have e1 : ∀ i ∈ Finset.range q, g (2 * i + 1) = -(jacobiSym ((2 : ℕ) : ℤ) m * g (q + q + (q - 1 - i) + 1)) := by
      intro i hi
      have := Finset.mem_range.mp hi
      have h1 : g (2 * i + 1) = - g (m - (2 * i + 1)) := by
        rw [hg, f_reflect m (2 * i + 1) (by omega) hm4]; ring
      rw [h1, show m - (2 * i + 1) = 2 * (q + q + (q - 1 - i) + 1) by omega, hg, f_mul]
    have e2 : ∀ i ∈ Finset.range q, g (2 * i + 2) = jacobiSym ((2 : ℕ) : ℤ) m * g (i + 1) := by
      intro i _
      rw [show 2 * i + 2 = 2 * (i + 1) by ring, hg, f_mul]
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_neg_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    rw [Finset.sum_range_reflect (fun i => g (q + q + i + 1)) q]
    ring
  -- all three thirds
  have hC1 : ∑ j ∈ Finset.range (3 * q), g (j + 1) = s1 + s2 + s3 := by
    rw [show 3 * q = q + q + q by ring, Finset.sum_range_add, Finset.sum_range_add]
  have hC2 : ∑ j ∈ Finset.range (3 * q), g (j + 1) = -s1 + s2 - s3 := by
    rw [split3, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have e1 : ∀ i ∈ Finset.range q, g (3 * i + 1) = g (q + (q - 1 - i) + 1) := by
      intro i hi
      have := Finset.mem_range.mp hi
      have h1 : g (3 * i + 1) = - g (m - (3 * i + 1)) := by
        rw [hg, f_reflect m (3 * i + 1) (by omega) hm4]; ring
      rw [h1, show m - (3 * i + 1) = 3 * (q + (q - 1 - i) + 1) by omega, hg, f_mul, J3 m hm4 hm3]
      ring
    have e2 : ∀ i ∈ Finset.range q, g (3 * i + 2) = -g (q + q + i + 1) := by
      intro i _
      rw [hg, ← f_periodic m (3 * i + 2), show 3 * i + 2 + m = 3 * (q + q + i + 1) by omega, f_mul, J3 m hm4 hm3]
      ring
    have e3 : ∀ i ∈ Finset.range q, g (3 * i + 3) = -g (i + 1) := by
      intro i _
      rw [show 3 * i + 3 = 3 * (i + 1) by ring, hg, f_mul, J3 m hm4 hm3]
      ring
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3, Finset.sum_neg_distrib,
      Finset.sum_neg_distrib]
    rw [Finset.sum_range_reflect (fun i => g (q + i + 1)) q]
    ring
  refine ⟨by rw [← hB1, hB2]; ring, ?_⟩
  have := hC1.symm.trans hC2
  linarith

lemma J2_eq (m : ℕ) (hm : m % 8 = 7 ∨ m % 8 = 3) :
    jacobiSym ((2 : ℕ) : ℤ) m = if m % 8 = 7 then 1 else -1 := by
  have hodd : Odd m := by rw [Nat.odd_iff]; omega
  push_cast
  rw [jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega)]
  rcases hm with h | h
  · rw [if_pos (Or.inr h), if_pos h]
  · rw [if_neg (by omega), if_neg (by omega)]

/-- Sum_(i=0..q) J(i, 6q+1) = s1. -/
lemma head (q : ℕ) (hq : 0 < q) :
    ∑ i ∈ Finset.range (q + 1), jacobiSym (i : ℤ) (6 * q + 1) = ∑ i ∈ Finset.range q, f (6 * q + 1) (i + 1) := by
  rw [Finset.sum_range_succ']
  have h0 := f_zero (6 * q + 1) (by omega)
  unfold f at h0 ⊢
  push_cast at h0 ⊢
  rw [h0, add_zero]

lemma head2 (q : ℕ) (hq : 0 < q) :
    ∑ i ∈ Finset.range (2 * q + 1), jacobiSym (i : ℤ) (6 * q + 1) =
      (∑ i ∈ Finset.range q, f (6 * q + 1) (i + 1)) + ∑ i ∈ Finset.range q, f (6 * q + 1) (q + i + 1) := by
  rw [Finset.sum_range_succ']
  have h0 := f_zero (6 * q + 1) (by omega)
  rw [show 2 * q = q + q by ring, Finset.sum_range_add]
  unfold f at h0 ⊢
  push_cast at h0 ⊢
  rw [h0, add_zero]

lemma head3 (q : ℕ) (hq : 0 < q) :
    ∑ i ∈ Finset.range (3 * q + 1), jacobiSym (i : ℤ) (6 * q + 1) =
      (∑ i ∈ Finset.range q, f (6 * q + 1) (i + 1)) + (∑ i ∈ Finset.range q, f (6 * q + 1) (q + i + 1)) +
        ∑ i ∈ Finset.range q, f (6 * q + 1) (q + q + i + 1) := by
  rw [Finset.sum_range_succ']
  have h0 := f_zero (6 * q + 1) (by omega)
  rw [show 3 * q = q + q + q by ring, Finset.sum_range_add, Finset.sum_range_add]
  unfold f at h0 ⊢
  push_cast at h0 ⊢
  rw [h0, add_zero]

theorem main_proof : ∀ n : ℕ, (a n : ℚ) = -(1 / 2) * (A166271 n : ℚ) := by
  intro n
  have hq : 0 < 4 * n + 3 := by omega
  have hm : 12 * (2 * n + 1) + 7 = 6 * (4 * n + 3) + 1 := by ring
  have ha : a n = ∑ i ∈ Finset.range (4 * n + 3), f (6 * (4 * n + 3) + 1) (i + 1) := by
    unfold a A166050
    rw [hm, show 2 * (2 * n + 1) + 2 = (4 * n + 3) + 1 by ring, head _ hq]
  have hB : A166271 n = (∑ i ∈ Finset.range (4 * n + 3), f (6 * (4 * n + 3) + 1) (i + 1)) +
      ∑ i ∈ Finset.range (4 * n + 3), f (6 * (4 * n + 3) + 1) ((4 * n + 3) + i + 1) := by
    unfold A166271 A165460
    rw [hm, show 4 * (2 * n + 1) + 3 = 2 * (4 * n + 3) + 1 by ring, head2 _ hq]
  obtain ⟨k1, k2⟩ := key (4 * n + 3) (by omega)
  rw [J2_eq _ (by omega), if_neg (by omega)] at k1
  rw [ha, hB]
  have : (∑ i ∈ Finset.range (4 * n + 3), f (6 * (4 * n + 3) + 1) ((4 * n + 3) + i + 1)) =
      -3 * ∑ i ∈ Finset.range (4 * n + 3), f (6 * (4 * n + 3) + 1) (i + 1) := by linarith
  rw [this]; push_cast; ring

end OMA.P_oeis_a166269

theorem OMA.solution : type_of% @OMA.S_oeis_a166269.main :=
  OMA.P_oeis_a166269.main_proof
