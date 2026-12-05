import OMAStatements.S_oeis_a274274

/-!
The tail for the unshifted clause reduces by scaling by 8 and by using
the cube 0 for sums of two squares. The two shifted clauses with
coefficient 1 need separate witnesses only when both inputs escape these
representations and the unshifted clause.
-/
-- Credit: @gblacher2

namespace OMA.R_oeis_a274274_R1

open OMA.S_oeis_a274274

private lemma pos_of_ordered_witness {n x y z : ℕ} (h : x ^ 3 + y ^ 2 + z ^ 2 = n)
    (hyz : y ≤ z) : 0 < a n := by
  unfold a
  refine Finset.card_pos.mpr ⟨(x, y, z), ?_⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨⟨?_, ?_, ?_⟩, h, hyz⟩
  · have := Nat.le_self_pow (by omega : 3 ≠ 0) x
    omega
  · have := Nat.le_self_pow (by omega : 2 ≠ 0) y
    omega
  · have := Nat.le_self_pow (by omega : 2 ≠ 0) z
    omega

private lemma pos_of_two_squares {n : ℕ} (h : ∃ y z : ℕ, n = y ^ 2 + z ^ 2) : 0 < a n := by
  obtain ⟨y, z, rfl⟩ := h
  rcases le_total y z with hyz | hzy
  · exact pos_of_ordered_witness (x := 0) (by simp) hyz
  · exact pos_of_ordered_witness (x := 0) (by simp [Nat.add_comm]) hzy

private lemma pos_scale {n : ℕ} (h : 0 < a n) : 0 < a (8 * n) := by
  unfold a at h
  obtain ⟨⟨x, y, z⟩, hxyz⟩ := Finset.card_pos.mp h
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hxyz
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hxyz.2.2
  refine pos_of_ordered_witness (x := 2 * x) (y := 2 * t) (z := 2 * (y + y + t)) ?_ (by omega)
  rw [← hxyz.2.1]
  ring

private lemma pos_scale_exception {n : ℕ}
    (h : n = 813 ∨ n = 4404 ∨ n = 6420 ∨ n = 28804) : 0 < a (8 * n) := by
  rcases h with rfl | rfl | rfl | rfl
  · exact pos_of_ordered_witness (x := 7) (y := 44) (z := 65) (by norm_num) (by omega)
  · exact pos_of_ordered_witness (x := 19) (y := 22) (z := 167) (by norm_num) (by omega)
  · exact pos_of_ordered_witness (x := 7) (y := 29) (z := 224) (by norm_num) (by omega)
  · exact pos_of_ordered_witness (x := 7) (y := 317) (z := 360) (by norm_num) (by omega)

private lemma odd_exception_neighbors {n : ℕ}
    (h : n = 807 ∨ n = 811 ∨ n = 815 ∨ n = 819) : 0 < a n := by
  rcases h with rfl | rfl | rfl | rfl
  · exact pos_of_ordered_witness (x := 7) (y := 8) (z := 20) (by norm_num) (by omega)
  · exact pos_of_ordered_witness (x := 1) (y := 9) (z := 27) (by norm_num) (by omega)
  · exact pos_of_ordered_witness (x := 3) (y := 2) (z := 28) (by norm_num) (by omega)
  · exact pos_of_ordered_witness (x := 1) (y := 17) (z := 23) (by norm_num) (by omega)

def H1 : Prop := ∀ n : ℕ, n ≤ 200 →
    (0 < a n ∨ (2 ≤ n ∧ 0 < a (n - 2))) ∧
    (0 < a n ∨ (6 ≤ n ∧ 0 < a (n - 6))) ∧
    (∀ k m : ℕ, n = 2^k * (4*m+1) →
        n ≠ 813 → n ≠ 4404 → n ≠ 6420 → n ≠ 28804 → 0 < a n) ∧
    (rep 3 n ∨ (3 ≤ n ∧ rep 3 (n - 3))) ∧
    (∀ d ∈ ({4, 5, 11, 12} : Finset ℕ), rep 2 n ∨ (d ≤ n ∧ rep 2 (n - d)))

def H2 : Prop := ∀ n : ℕ, 200 < n → n % 8 ≠ 0 →
    (¬ ∃ y z : ℕ, n = y ^ 2 + z ^ 2) →
    ∀ k m : ℕ, n = 2 ^ k * (4 * m + 1) →
      n ≠ 813 → n ≠ 4404 → n ≠ 6420 → n ≠ 28804 → 0 < a n

def H3 : Prop := ∀ n : ℕ, 200 < n → n % 2 = 0 → ∀ d ∈ ({2, 6} : Finset ℕ),
    (∀ t : ℕ, t = n ∨ t = n - d →
      (¬ ∃ y z : ℕ, t = y ^ 2 + z ^ 2) ∧
      (∀ k m : ℕ, t = 2 ^ k * (4 * m + 1) →
        t = 813 ∨ t = 4404 ∨ t = 6420 ∨ t = 28804)) →
    0 < a n ∨ (d ≤ n ∧ 0 < a (n - d))

def H4 : Prop := ∀ n : ℕ, 200 < n →
    (rep 3 n ∨ (3 ≤ n ∧ rep 3 (n - 3))) ∧
    (∀ d ∈ ({4, 5, 11, 12} : Finset ℕ), rep 2 n ∨ (d ≤ n ∧ rep 2 (n - d)))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a274274.main := by
  intro h1 h2 h3 h4
  have hform (n : ℕ) : ∀ k m : ℕ, n = 2 ^ k * (4 * m + 1) →
      n ≠ 813 → n ≠ 4404 → n ≠ 6420 → n ≠ 28804 → 0 < a n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro k m heq he1 he2 he3 he4
      by_cases hsmall : n ≤ 200
      · exact (h1 n hsmall).2.2.1 k m heq he1 he2 he3 he4
      by_cases hsq : ∃ y z : ℕ, n = y ^ 2 + z ^ 2
      · exact pos_of_two_squares hsq
      by_cases hmod : n % 8 = 0
      · have hk : 3 ≤ k := by
          by_contra! hlt
          interval_cases k <;> norm_num at heq <;> omega
        let q := 2 ^ (k - 3) * (4 * m + 1)
        have hpow : (2 : ℕ) ^ k = 2 ^ (k - 3) * 8 := by
          calc
            (2 : ℕ) ^ k = 2 ^ (k - 3 + 3) := congrArg (fun j : ℕ => 2 ^ j) (by omega)
            _ = _ := by rw [pow_add]; norm_num
        have hnq : n = 8 * q := by
          rw [heq, hpow]
          dsimp [q]
          ring
        have hq_lt : q < n := by omega
        rw [hnq]
        by_cases hqe : q = 813 ∨ q = 4404 ∨ q = 6420 ∨ q = 28804
        · exact pos_scale_exception hqe
        · exact pos_scale (ih q hq_lt (k - 3) m rfl (by tauto) (by tauto) (by tauto) (by tauto))
      · exact h2 n (by omega) hmod hsq k m heq he1 he2 he3 he4
  intro n
  by_cases hsmall : n ≤ 200
  · exact h1 n hsmall
  have hn : 200 < n := by omega
  have hshift (d : ℕ) (hd : d ∈ ({2, 6} : Finset ℕ)) :
      0 < a n ∨ (d ≤ n ∧ 0 < a (n - d)) := by
    by_cases hleft : 0 < a n
    · exact Or.inl hleft
    by_cases hright : 0 < a (n - d)
    · have hdle : d ≤ n := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        omega
      exact Or.inr ⟨hdle, hright⟩
    have hnone (t : ℕ) (ht : t = n ∨ t = n - d) :
        (¬ ∃ y z : ℕ, t = y ^ 2 + z ^ 2) ∧
        (∀ k m : ℕ, t = 2 ^ k * (4 * m + 1) →
          t = 813 ∨ t = 4404 ∨ t = 6420 ∨ t = 28804) := by
      have hnot : ¬ 0 < a t := by
        rcases ht with rfl | rfl
        · exact hleft
        · exact hright
      refine ⟨fun hs => hnot (pos_of_two_squares hs), ?_⟩
      intro k m heq
      by_contra hex
      exact hnot (hform t k m heq (by tauto) (by tauto) (by tauto) (by tauto))
    have hEven : n % 2 = 0 := by
      by_contra hOdd
      have hdCases : d = 2 ∨ d = 6 := by simpa using hd
      have hres : n % 4 = 1 ∨ (n - d) % 4 = 1 := by omega
      rcases hres with hres | hres
      · have hex := (hnone n (Or.inl rfl)).2 0 (n / 4) (by simp; omega)
        have he : n = 813 := by omega
        exact hright (odd_exception_neighbors (by omega))
      · have hex := (hnone (n - d) (Or.inr rfl)).2 0 ((n - d) / 4) (by simp; omega)
        have he : n - d = 813 := by omega
        exact hleft (odd_exception_neighbors (by omega))
    exact h3 n hn hEven d hd hnone
  exact ⟨hshift 2 (by simp), hshift 6 (by simp), hform n, h4 n hn⟩

end OMA.R_oeis_a274274_R1
