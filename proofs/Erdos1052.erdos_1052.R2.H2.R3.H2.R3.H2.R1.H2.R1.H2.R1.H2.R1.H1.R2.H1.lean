import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2

namespace A9E1052T

theorem s128 (a b : ℕ) (h : 1 + a = 128 * b) : b % 7 = 4 * (1 + a % 7) % 7 := by omega

theorem s2048 (a b : ℕ) (h : 1 + a = 2048 * b) : b % 7 = 2 * (1 + a % 7) % 7 := by omega

set_option maxHeartbeats 8000000 in
theorem trace : ∀ (L : ℕ) (g M : ℕ → ℕ), (∀ j < L, g j % 7 ≠ 0) →
    (∀ j < L, 1 + g j = M j * g (j + 1) ∧ (M j = 128 ∨ M j = 2048)) →
    ∀ i, i + 6 < L →
      M i ≠ M (i+1) → M (i+1) = M (i+2) → M (i+2) ≠ M (i+3) →
      M (i+3) ≠ M (i+4) →
      (M i = 128 ∧ g i % 7 = 2 ∧ g (i+1) % 7 = 5 ∧ g (i+2) % 7 = 5 ∧
        g (i+3) % 7 = 5 ∧ g (i+4) % 7 = 3 ∧ g (i+5) % 7 = 1) ∨
      (M i = 2048 ∧ g i % 7 = 4 ∧ g (i+1) % 7 = 3 ∧ g (i+2) % 7 = 2 ∧
        g (i+3) % 7 = 5 ∧ g (i+4) % 7 = 5 ∧ g (i+5) % 7 = 3) := by
  intro L g M hnz hstep i hi h01 h12 h23 h34
  have s0 : 1 + g i = M i * g (i + 1) ∧ (M i = 128 ∨ M i = 2048) := hstep i (by omega)
  have s1 : 1 + g (i + 1) = M (i + 1) * g (i + 2) ∧ (M (i + 1) = 128 ∨ M (i + 1) = 2048) :=
    hstep (i + 1) (by omega)
  have s2 : 1 + g (i + 2) = M (i + 2) * g (i + 3) ∧ (M (i + 2) = 128 ∨ M (i + 2) = 2048) :=
    hstep (i + 2) (by omega)
  have s3 : 1 + g (i + 3) = M (i + 3) * g (i + 4) ∧ (M (i + 3) = 128 ∨ M (i + 3) = 2048) :=
    hstep (i + 3) (by omega)
  have s4 : 1 + g (i + 4) = M (i + 4) * g (i + 5) ∧ (M (i + 4) = 128 ∨ M (i + 4) = 2048) :=
    hstep (i + 4) (by omega)
  have s5 : 1 + g (i + 5) = M (i + 5) * g (i + 6) ∧ (M (i + 5) = 128 ∨ M (i + 5) = 2048) :=
    hstep (i + 5) (by omega)
  have n0 := hnz i (by omega)
  have n1 := hnz (i + 1) (by omega)
  have n2 := hnz (i + 2) (by omega)
  have n3 := hnz (i + 3) (by omega)
  have n4 := hnz (i + 4) (by omega)
  have n5 := hnz (i + 5) (by omega)
  have n6 := hnz (i + 6) (by omega)
  obtain ⟨e0, m0⟩ := s0
  obtain ⟨e1, m1⟩ := s1
  obtain ⟨e2, m2⟩ := s2
  obtain ⟨e3, m3⟩ := s3
  obtain ⟨e4, m4⟩ := s4
  obtain ⟨e5, m5⟩ := s5
  clear hnz hstep
  generalize g i = a0 at *
  generalize g (i + 1) = a1 at *
  generalize g (i + 2) = a2 at *
  generalize g (i + 3) = a3 at *
  generalize g (i + 4) = a4 at *
  generalize g (i + 5) = a5 at *
  generalize g (i + 6) = a6 at *
  have l0 : (M i = 128 ∧ 1 + a0 = 128 * a1) ∨ (M i = 2048 ∧ 1 + a0 = 2048 * a1) := by
    rcases m0 with h | h
    · exact Or.inl ⟨h, by rw [← h]; exact e0⟩
    · exact Or.inr ⟨h, by rw [← h]; exact e0⟩
  have l1 : (M (i + 1) = 128 ∧ 1 + a1 = 128 * a2) ∨ (M (i + 1) = 2048 ∧ 1 + a1 = 2048 * a2) := by
    rcases m1 with h | h
    · exact Or.inl ⟨h, by rw [← h]; exact e1⟩
    · exact Or.inr ⟨h, by rw [← h]; exact e1⟩
  have l2 : (M (i + 2) = 128 ∧ 1 + a2 = 128 * a3) ∨ (M (i + 2) = 2048 ∧ 1 + a2 = 2048 * a3) := by
    rcases m2 with h | h
    · exact Or.inl ⟨h, by rw [← h]; exact e2⟩
    · exact Or.inr ⟨h, by rw [← h]; exact e2⟩
  have l3 : (M (i + 3) = 128 ∧ 1 + a3 = 128 * a4) ∨ (M (i + 3) = 2048 ∧ 1 + a3 = 2048 * a4) := by
    rcases m3 with h | h
    · exact Or.inl ⟨h, by rw [← h]; exact e3⟩
    · exact Or.inr ⟨h, by rw [← h]; exact e3⟩
  have l4 : (M (i + 4) = 128 ∧ 1 + a4 = 128 * a5) ∨ (M (i + 4) = 2048 ∧ 1 + a4 = 2048 * a5) := by
    rcases m4 with h | h
    · exact Or.inl ⟨h, by rw [← h]; exact e4⟩
    · exact Or.inr ⟨h, by rw [← h]; exact e4⟩
  have l5 : (M (i + 5) = 128 ∧ 1 + a5 = 128 * a6) ∨ (M (i + 5) = 2048 ∧ 1 + a5 = 2048 * a6) := by
    rcases m5 with h | h
    · exact Or.inl ⟨h, by rw [← h]; exact e5⟩
    · exact Or.inr ⟨h, by rw [← h]; exact e5⟩
  clear e0 e1 e2 e3 e4 e5 m0 m1 m2 m3 m4 m5
  rcases l0 with ⟨x0, y0⟩ | ⟨x0, y0⟩ <;> rcases l1 with ⟨x1, y1⟩ | ⟨x1, y1⟩ <;>
    rcases l2 with ⟨x2, y2⟩ | ⟨x2, y2⟩ <;> rcases l3 with ⟨x3, y3⟩ | ⟨x3, y3⟩ <;>
    rcases l4 with ⟨x4, y4⟩ | ⟨x4, y4⟩ <;> rcases l5 with ⟨x5, y5⟩ | ⟨x5, y5⟩ <;>
    first
    | (exfalso; clear y0 y1 y2 y3 y4 y5 n0 n1 n2 n3 n4 n5 n6; omega)
    | (first | have q0 := s128 _ _ y0 | have q0 := s2048 _ _ y0
       first | have q1 := s128 _ _ y1 | have q1 := s2048 _ _ y1
       first | have q2 := s128 _ _ y2 | have q2 := s2048 _ _ y2
       first | have q3 := s128 _ _ y3 | have q3 := s2048 _ _ y3
       first | have q4 := s128 _ _ y4 | have q4 := s2048 _ _ y4
       first | have q5 := s128 _ _ y5 | have q5 := s2048 _ _ y5
       clear y0 y1 y2 y3 y4 y5
       have b0 : a0 % 7 < 7 := Nat.mod_lt _ (by norm_num)
       generalize a0 % 7 = r0 at *
       interval_cases r0 <;> omega)

end A9E1052T

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2.H1 :=
  A9E1052T.trace
