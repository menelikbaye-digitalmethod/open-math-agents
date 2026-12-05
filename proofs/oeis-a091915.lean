import OMAStatements.S_oeis_a091915
open Finset Nat Multiset

-- Problem: A091915: Maximum of even products of partitions of n.
-- Upstream: statements/oeis-a091915.lean (declaration OMA.S_oeis_a091915.main)
-- Credit: @coleman415
--
-- Proof idea. a(n+3) >= 3 a(n): add a part 3 to a partition of n with even product.
-- a(n+3) <= 3 a(n): from a partition p of n+3 >= 10 with even product, build a partition q of n
-- with even product and p.prod <= 3 * q.prod, by replacing a small sub-multiset s of p (sum S)
-- with a multiset t (sum S - 3) such that s.prod <= 3 * t.prod:
--   a part 3: remove it;  a part 5: replace by 2;  a part m >= 6: replace by 2 and m - 5;
--   otherwise all parts are 1, 2 or 4, and one of
--   {1,1,1} -> {},  {4,4} -> {2,3},  {4,1} -> {2},  {4,2,2} -> {2,3},  {2,2,2,2} -> {2,3}
--   applies because the sum is at least 10.

namespace OMA.A091915Proof

open OMA.S_oeis_a091915

/-- Replace the sub-multiset `s` of `p` by `t`. -/
lemma step (p s t : Multiset ℕ) (n : ℕ) (hpos : ∀ i ∈ p, 0 < i) (hsum : p.sum = n + 3)
    (hev : Even p.prod) (hs : s ≤ p) (ht : ∀ i ∈ t, 0 < i) (hst : t.sum + 3 = s.sum)
    (hprod : s.prod ≤ 3 * t.prod) (heven : Even t.prod ∨ Odd s.prod) :
    ∃ q : Multiset ℕ, (∀ i ∈ q, 0 < i) ∧ q.sum = n ∧ Even q.prod ∧ p.prod ≤ 3 * q.prod := by
  have h : s + (p - s) = p := add_tsub_cancel_of_le hs
  have e1 : p.sum = s.sum + (p - s).sum := by rw [← sum_add, h]
  have e2 : p.prod = s.prod * (p - s).prod := by rw [← Multiset.prod_add, h]
  refine ⟨t + (p - s), ?_, ?_, ?_, ?_⟩
  · intro i hi
    rcases mem_add.mp hi with hi | hi
    · exact ht i hi
    · exact hpos i (mem_of_le tsub_le_self hi)
  · rw [sum_add]
    omega
  · rw [Multiset.prod_add]
    rcases heven with he | ho
    · exact he.mul_right _
    · have h2 : Even (p - s).prod := by
        rw [e2] at hev
        rcases even_mul.mp hev with h1 | h1
        · exact absurd h1 (not_even_iff_odd.mpr ho)
        · exact h1
      exact h2.mul_left _
  · rw [Multiset.prod_add, e2]
    calc s.prod * (p - s).prod ≤ (3 * t.prod) * (p - s).prod := mul_le_mul_right _ hprod
      _ = 3 * (t.prod * (p - s).prod) := mul_assoc _ _ _

/-- A multiset made of ones, twos and fours is below `p` if the counts allow it. -/
lemma le_of_three (p : Multiset ℕ) (c1 c2 c4 : ℕ) (h1 : c1 ≤ p.count 1) (h2 : c2 ≤ p.count 2)
    (h4 : c4 ≤ p.count 4) :
    replicate c1 1 + replicate c2 2 + replicate c4 4 ≤ p := by
  rw [le_iff_count]
  intro a
  rw [Multiset.count_add, Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate,
    count_replicate]
  by_cases a1 : a = 1
  · subst a1
    simp
    exact h1
  by_cases a2 : a = 2
  · subst a2
    simp
    exact h2
  by_cases a4 : a = 4
  · subst a4
    simp
    exact h4
  · have b1 : ¬ (1 = a) := fun h => a1 h.symm
    have b2 : ¬ (2 = a) := fun h => a2 h.symm
    have b4 : ¬ (4 = a) := fun h => a4 h.symm
    simp [a1, a2, a4, b1, b2, b4]

/-- The sum of a multiset whose elements are 1, 2 or 4. -/
lemma sum_of_small (p : Multiset ℕ) (hsmall : ∀ i ∈ p, i = 1 ∨ i = 2 ∨ i = 4) :
    p.sum = p.count 1 + 2 * p.count 2 + 4 * p.count 4 := by
  induction p using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have ih' := ih (fun i hi => hsmall i (mem_cons_of_mem hi))
    have hx := hsmall x (mem_cons_self x s)
    rw [Multiset.sum_cons, ih']
    rcases hx with rfl | rfl | rfl
    · simp [count_cons]
      omega
    · simp [count_cons]
      omega
    · simp [count_cons]
      omega

/-- From a partition of `n + 3` with even product to a partition of `n` with even product,
losing at most a factor 3. -/
lemma descent (p : Multiset ℕ) (hpos : ∀ i ∈ p, 0 < i) (n : ℕ) (hn : 6 < n)
    (hsum : p.sum = n + 3) (hev : Even p.prod) :
    ∃ q : Multiset ℕ, (∀ i ∈ q, 0 < i) ∧ q.sum = n ∧ Even q.prod ∧ p.prod ≤ 3 * q.prod := by
  by_cases h3 : 3 ∈ p
  · exact step p {3} 0 n hpos hsum hev (singleton_le.mpr h3) (by simp) (by simp)
      (by simp) (Or.inr ⟨1, by simp⟩)
  by_cases h5 : ∃ m ∈ p, 5 ≤ m
  · obtain ⟨m, hm, hm5⟩ := h5
    rcases eq_or_lt_of_le hm5 with rfl | hm6
    · exact step p {5} {2} n hpos hsum hev (singleton_le.mpr hm) (by simp) (by simp)
        (by simp) (Or.inl ⟨1, by simp⟩)
    · refine step p {m} (2 ::ₘ {m - 5}) n hpos hsum hev (singleton_le.mpr hm) ?_ ?_ ?_
        (Or.inl ?_)
      · intro i hi
        rw [Multiset.mem_cons, Multiset.mem_singleton] at hi
        omega
      · rw [Multiset.sum_cons, Multiset.sum_singleton, Multiset.sum_singleton]
        omega
      · rw [Multiset.prod_cons, Multiset.prod_singleton, Multiset.prod_singleton]
        omega
      · rw [Multiset.prod_cons, Multiset.prod_singleton]
        exact even_two_mul _
  have hsmall : ∀ i ∈ p, i = 1 ∨ i = 2 ∨ i = 4 := by
    intro i hi
    have h0 := hpos i hi
    have hlt : i < 5 := by
      by_contra hc
      exact h5 ⟨i, hi, by omega⟩
    have hne : i ≠ 3 := fun h => h3 (h ▸ hi)
    omega
  have key : p.count 1 + 2 * p.count 2 + 4 * p.count 4 = n + 3 := by
    rw [← sum_of_small p hsmall, hsum]
  by_cases a1 : 3 ≤ p.count 1
  · exact step p (replicate 3 1 + replicate 0 2 + replicate 0 4) 0 n
      hpos hsum hev (le_of_three p 3 0 0 a1 (zero_le _) (zero_le _)) (by simp) (by simp)
      (by simp) (Or.inr ⟨0, by simp⟩)
  by_cases a2 : 2 ≤ p.count 4
  · exact step p (replicate 0 1 + replicate 0 2 + replicate 2 4)
      (2 ::ₘ {3}) n hpos hsum hev (le_of_three p 0 0 2 (zero_le _) (zero_le _) a2)
      (by simp) (by simp) (by simp) (Or.inl ⟨3, by simp⟩)
  by_cases a3 : 1 ≤ p.count 4 ∧ 1 ≤ p.count 1
  · exact step p (replicate 1 1 + replicate 0 2 + replicate 1 4)
      {2} n hpos hsum hev (le_of_three p 1 0 1 a3.2 (zero_le _) a3.1)
      (by simp) (by simp) (by simp) (Or.inl ⟨1, by simp⟩)
  by_cases a4 : 1 ≤ p.count 4
  · have c2 : 2 ≤ p.count 2 := by omega
    exact step p (replicate 0 1 + replicate 2 2 + replicate 1 4)
      (2 ::ₘ {3}) n hpos hsum hev (le_of_three p 0 2 1 (zero_le _) c2 a4)
      (by simp) (by simp) (by simp) (Or.inl ⟨3, by simp⟩)
  · have c2 : 4 ≤ p.count 2 := by omega
    exact step p (replicate 0 1 + replicate 4 2 + replicate 0 4)
      (2 ::ₘ {3}) n hpos hsum hev (le_of_three p 0 4 0 (zero_le _) c2 (zero_le _))
      (by simp) (by simp) (by simp) (Or.inl ⟨3, by simp⟩)

end OMA.A091915Proof

open OMA.S_oeis_a091915 OMA.A091915Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a091915.main := by
  intro n hn
  apply le_antisymm
  · unfold OMA.S_oeis_a091915.a
    apply Finset.sup_le
    intro P hP
    have hev : Even P.parts.prod := (mem_filter.mp hP).2
    obtain ⟨q, hq, hqs, hqe, hle⟩ :=
      descent P.parts (fun i hi => P.parts_pos hi) n hn P.parts_sum hev
    obtain ⟨Q, hQ⟩ : ∃ Q : Nat.Partition n, Q.parts = q :=
      ⟨{ parts := q, parts_pos := fun hi => hq _ hi, parts_sum := hqs }, rfl⟩
    exact le_trans (by show P.parts.prod ≤ 3 * Q.parts.prod; rw [hQ]; exact hle)
      (mul_le_mul_left 3
        (le_sup (f := fun p : Nat.Partition n => p.parts.prod) (b := Q)
          (mem_filter.mpr ⟨mem_univ Q, by show Even Q.parts.prod; rw [hQ]; exact hqe⟩)))
  · have h1 : a n ≤ a (n + 3) / 3 := by
      unfold OMA.S_oeis_a091915.a
      apply Finset.sup_le
      intro P hP
      have hev : Even P.parts.prod := (mem_filter.mp hP).2
      obtain ⟨Q, hQ⟩ : ∃ Q : Nat.Partition (n + 3), Q.parts = 3 ::ₘ P.parts :=
        ⟨{ parts := 3 ::ₘ P.parts
           parts_pos := fun hi => by
             rcases mem_cons.mp hi with h | h
             · omega
             · exact P.parts_pos h
           parts_sum := by rw [Multiset.sum_cons, P.parts_sum]; omega }, rfl⟩
      have hQp : Q.parts.prod = 3 * P.parts.prod := by rw [hQ, Multiset.prod_cons]
      have hQe : Even Q.parts.prod := by rw [hQp]; exact hev.mul_left 3
      rw [le_div_iff_mul_le (by norm_num)]
      exact le_trans (by show P.parts.prod * 3 ≤ Q.parts.prod; rw [hQp]; omega)
        (le_sup (f := fun p : Nat.Partition (n + 3) => p.parts.prod) (b := Q)
          (mem_filter.mpr ⟨mem_univ Q, hQe⟩))
    calc 3 * a n ≤ 3 * (a (n + 3) / 3) := mul_le_mul_left 3 h1
      _ ≤ a (n + 3) := mul_div_le _ _
