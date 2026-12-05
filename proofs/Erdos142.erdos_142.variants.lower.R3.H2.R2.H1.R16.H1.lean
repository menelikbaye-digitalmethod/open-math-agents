import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R16
import Mathlib
/-!
Erdős 142, step lower.R3.H2.R2.H1.R16.H1: dilates of progression-free sets have no
quasi-progressions of diameter below the dilation factor.
Proof: pick preimages y i in S with m * y i = x i. Each gap y (i + 1) - y i = e i satisfies
d ≤ m * e i ≤ d + w. Two multiples of m in a window of w + 1 ≤ m consecutive integers coincide,
so all e i equal e 0, and y i = y 0 + i * e 0 is a k-term progression in S (with step e 0 > 0
when k ≥ 2, and step 1 when k ≤ 1).
-/

namespace E142Rigid

/-- Two multiples of `m` in a window `[d, d + w]` with `w < m` are equal. -/
lemma gap_unique {m w d e e' : ℕ} (hw : w < m) (h1 : d ≤ m * e) (h2 : m * e ≤ d + w)
    (h1' : d ≤ m * e') (h2' : m * e' ≤ d + w) : e = e' := by
  rcases lt_trichotomy e e' with h | h | h
  · have := Nat.mul_le_mul_left m (show e + 1 ≤ e' from h)
    rw [mul_add, mul_one] at this
    omega
  · exact h
  · have := Nat.mul_le_mul_left m (show e' + 1 ≤ e from h)
    rw [mul_add, mul_one] at this
    omega

theorem rigid : ∀ (k m w : ℕ) (S : Finset ℕ), w < m →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
    ¬ ∃ (x : ℕ → ℕ) (d : ℕ), 0 < d ∧ (∀ i < k, x i ∈ S.image (fun y => m * y)) ∧
      ∀ i, i + 1 < k → x i + d ≤ x (i + 1) ∧ x (i + 1) ≤ x i + d + w := by
  rintro k m w S hw hfree ⟨x, d, hd, hx, hgap⟩
  have hpre : ∀ i, ∃ y, i < k → y ∈ S ∧ m * y = x i := by
    intro i
    by_cases hi : i < k
    · obtain ⟨y, hy, he⟩ := Finset.mem_image.mp (hx i hi)
      exact ⟨y, fun _ => ⟨hy, he⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose y hy using hpre
  have hstep : ∀ i, i + 1 < k → y i ≤ y (i + 1) ∧ d ≤ m * (y (i + 1) - y i) ∧
      m * (y (i + 1) - y i) ≤ d + w := by
    intro i hi
    obtain ⟨-, hxi⟩ := hy i (by omega)
    obtain ⟨-, hxi1⟩ := hy (i + 1) hi
    obtain ⟨g1, g2⟩ := hgap i hi
    rw [← hxi, ← hxi1] at g1 g2
    have hle : y i ≤ y (i + 1) := by
      by_contra hlt
      push_neg at hlt
      have := Nat.mul_le_mul_left m hlt.le
      omega
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hle
    rw [he, mul_add] at g1 g2
    rw [he, Nat.add_sub_cancel_left]
    exact ⟨Nat.le_add_right _ _, by omega, by omega⟩
  have hconst : ∀ i, i + 1 < k → y (i + 1) - y i = y 1 - y 0 := by
    intro i hi
    obtain ⟨-, a1, a2⟩ := hstep i hi
    have b1 : d ≤ m * (y 1 - y 0) := (hstep 0 (by omega)).2.1
    have b2 : m * (y 1 - y 0) ≤ d + w := (hstep 0 (by omega)).2.2
    exact gap_unique hw a1 a2 b1 b2
  have hAP : ∀ i, i < k → y i = y 0 + i * (y 1 - y 0) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := hconst i hi
      have h3 := (hstep i hi).1
      rw [add_mul, one_mul]
      generalize i * (y 1 - y 0) = t at h1 ⊢
      omega
  by_cases hk2 : 2 ≤ k
  · refine hfree ⟨y 0, y 1 - y 0, ?_, fun i hi => ?_⟩
    · have h0 : d ≤ m * (y 1 - y 0) := (hstep 0 (by omega)).2.1
      rcases Nat.eq_zero_or_pos (y 1 - y 0) with h | h
      · rw [h, Nat.mul_zero] at h0
        omega
      · exact h
    · rw [← hAP i hi]
      exact (hy i hi).1
  · refine hfree ⟨y 0, 1, one_pos, fun i hi => ?_⟩
    have hi0 : i = 0 := by omega
    subst hi0
    simpa using (hy 0 hi).1

end E142Rigid

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R16.H1 :=
  E142Rigid.rigid
