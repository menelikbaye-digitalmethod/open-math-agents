import OMAReductions.R_oeis_a292082_R1

-- Reduction oeis-a292082.R1.H2.R2 of step oeis-a292082.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a292082_R1_H2_R2

private def x (n : ℕ) : ℕ :=
  Nat.rec 3 (fun _ k => 2 * k^2 - 1) n

private lemma x_ge (n : ℕ) : 2 ≤ x n := by
  obtain ⟨_, h⟩ := OMA.R_oeis_a292082_R1.iterate_coordinates n
  exact h

private lemma x_succ_add_one (n : ℕ) : x (n + 1) + 1 = 2 * x n ^ 2 := by
  change 2 * x n ^ 2 - 1 + 1 = _
  have h : 1 ≤ x n ^ 2 := Nat.one_le_pow _ _ (by have := x_ge n; omega)
  omega

private lemma x_two_succ_sub_one (n : ℕ) :
    x (n + 2) - 1 = 4 * x n ^ 2 * (x (n + 1) - 1) := by
  have h₀ := x_succ_add_one n
  have h₁ := x_succ_add_one (n + 1)
  have hb : 1 ≤ x (n + 1) := (by decide : 1 ≤ 2).trans (x_ge _)
  have hc : 1 ≤ x (n + 2) := (by decide : 1 ≤ 2).trans (x_ge _)
  zify [hb, hc] at h₀ h₁ ⊢
  linear_combination 2 * ((x (n + 1) : ℤ) - 1) * h₀ + h₁

private lemma earlier_dvd_sub_one (i n : ℕ) (hi : i < n) : x i ∣ x (n + 1) - 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    change x i ∣ x (n + 2) - 1
    rw [x_two_succ_sub_one]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · exact (ih h).trans (dvd_mul_left _ _)
    · exact dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) 4) _

/-- Every small base eventually has a Lucas obstruction. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n → ∀ a : ℕ, 2 ≤ a → a ≤ n + 3 →
    let m := x (n + 1)
    (a : ZMod m) ^ (m - 1) ≠ 1 ∨
      ∃ q : ℕ, q.Prime ∧ (q = 2 ∨ ∃ i < n, q ∣ x i) ∧
        (a : ZMod m) ^ ((m - 1) / q) = 1

/-- Every sufficiently late prime term has a primitive root with a small representative. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, C ≤ n → (x (n + 1)).Prime →
    ∃ a : ℕ, 2 ≤ a ∧ a ≤ n + 3 ∧
      IsPrimitiveRoot (a : ZMod (x (n + 1))) (x (n + 1) - 1)

theorem main : H1 → H2 → OMA.R_oeis_a292082_R1.H2 := by
  rintro ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max B C + 1, ?_⟩
  intro j hj
  cases j with
  | zero => omega
  | succ n =>
    change ¬ (x (n + 1)).Prime
    intro hp
    have hBn : B ≤ n := (le_max_left B C).trans (by omega)
    have hCn : C ≤ n := (le_max_right B C).trans (by omega)
    obtain ⟨a, ha, ha', hroot⟩ := hC n hCn hp
    rcases hB n hBn a ha ha' with hfail | ⟨q, hq, hsource, hpow⟩
    · exact hfail hroot.pow_eq_one
    · have hd : q ∣ x (n + 1) - 1 := by
        rcases hsource with rfl | ⟨i, hin, hqi⟩
        · refine ⟨x n ^ 2 - 1, ?_⟩
          have h := x_succ_add_one n
          omega
        · exact hqi.trans (earlier_dvd_sub_one i n hin)
      have hpos : 0 < x (n + 1) - 1 := by
        have := x_ge (n + 1)
        omega
      have hdivpos := Nat.div_pos (Nat.le_of_dvd hpos hd) hq.pos
      have hlt := Nat.div_lt_self hpos hq.one_lt
      exact (not_le_of_gt hlt)
        (Nat.le_of_dvd hdivpos (hroot.dvd_of_pow_eq_one _ hpow))

end OMA.R_oeis_a292082_R1_H2_R2
