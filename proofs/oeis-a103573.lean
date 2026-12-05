import OMAStatements.S_oeis_a103573
import Mathlib

namespace OMA.A103573Proof

open OMA.S_oeis_a103573

/-- The conjectured expression written in `t = n^(1/3)`. -/
noncomputable def F (t : ℝ) : ℝ :=
  t ^ 6 + 2 * t ^ 5 + 7 / 3 * t ^ 4 + 2 * t ^ 3 + 110 / 81 * t ^ 2 + 182 / 243 * t

lemma pA1 (y : ℝ) (hy : 0 ≤ y) :
    F (1 + y) * (72900 * (1 + y) ^ 5) ^ 6 ≤
      (72900 * (1 + y) ^ 6 + 24300 * (1 + y) ^ 5 + 8100 * (1 + y) ^ 4 + 1800 * (1 + y) ^ 3
        - 200 * (1 + y) - 729) ^ 6 := by
  unfold F; rw [← sub_nonneg]; ring_nf; positivity

lemma pA2 (y : ℝ) (hy : 0 ≤ y) :
    (72900 * (1 + y) ^ 6 + 24300 * (1 + y) ^ 5 + 8100 * (1 + y) ^ 4 + 1800 * (1 + y) ^ 3
        - 200 * (1 + y) - 729) ^ 3 -
      (72900 * (1 + y) ^ 6 + 24300 * (1 + y) ^ 5 + 8100 * (1 + y) ^ 4 + 1800 * (1 + y) ^ 3
        - 200 * (1 + y) - 729) ^ 2 * (72900 * (1 + y) ^ 5) <
      (1 + y) ^ 3 * (72900 * (1 + y) ^ 5) ^ 3 := by
  rw [← sub_pos]; ring_nf; positivity

lemma pA3 (y : ℝ) (hy : 0 ≤ y) :
    72900 * (1 + y) ^ 5 ≤ 72900 * (1 + y) ^ 6 + 24300 * (1 + y) ^ 5 + 8100 * (1 + y) ^ 4 +
      1800 * (1 + y) ^ 3 - 200 * (1 + y) - 729 := by
  rw [← sub_nonneg]; ring_nf; positivity

lemma pB1 (y : ℝ) (hy : 0 ≤ y) :
    (145800 * (1 + y) ^ 6 + 48600 * (1 + y) ^ 5 + 16200 * (1 + y) ^ 4 + 3600 * (1 + y) ^ 3
        - 400 * (1 + y) + 729) ^ 6 ≤ (F (1 + y) + 1) * (145800 * (1 + y) ^ 5) ^ 6 := by
  unfold F; rw [← sub_nonneg]; ring_nf; positivity

lemma pB2 (y : ℝ) (hy : 0 ≤ y) :
    (1 + y) ^ 3 * (145800 * (1 + y) ^ 5) ^ 3 ≤
    (145800 * (1 + y) ^ 6 + 48600 * (1 + y) ^ 5 + 16200 * (1 + y) ^ 4 + 3600 * (1 + y) ^ 3
        - 400 * (1 + y) + 729) ^ 3 -
      (145800 * (1 + y) ^ 6 + 48600 * (1 + y) ^ 5 + 16200 * (1 + y) ^ 4 + 3600 * (1 + y) ^ 3
        - 400 * (1 + y) + 729) ^ 2 * (145800 * (1 + y) ^ 5) := by
  rw [← sub_nonneg]; ring_nf; positivity

lemma mono {s r : ℝ} (hr : 1 ≤ r) (hrs : r ≤ s) : r ^ 3 - r ^ 2 ≤ s ^ 3 - s ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.2 hrs) (by nlinarith : (0:ℝ) ≤ s ^ 2 + s * r + r ^ 2 - s - r)]

lemma KA (t s : ℝ) (ht : 1 ≤ t) (hs : 0 ≤ s) (h : s ^ 6 ≤ F t) : s ^ 3 - s ^ 2 < t ^ 3 := by
  have ht3 : 1 ≤ t ^ 3 := one_le_pow₀ ht
  by_cases hs1 : s ≤ 1
  · nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.2 hs1)]
  push_neg at hs1
  obtain ⟨y, hy, rfl⟩ : ∃ y, 0 ≤ y ∧ t = 1 + y := ⟨t - 1, by linarith, by ring⟩
  set P := 72900 * (1 + y) ^ 6 + 24300 * (1 + y) ^ 5 + 8100 * (1 + y) ^ 4 + 1800 * (1 + y) ^ 3
        - 200 * (1 + y) - 729 with hP
  set D := 72900 * (1 + y) ^ 5 with hD
  have hD0 : 0 < D := by positivity
  have h1 : 1 ≤ P / D := by rw [le_div_iff₀ hD0]; linarith [pA3 y hy]
  have h6 : s ^ 6 ≤ (P / D) ^ 6 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith [pA1 y hy, pow_pos hD0 6]
  have hsσ : s ≤ P / D := le_of_pow_le_pow_left₀ (by norm_num) (by linarith) h6
  have h3 : (P / D) ^ 3 - (P / D) ^ 2 < (1 + y) ^ 3 := by
    have : (P / D) ^ 3 - (P / D) ^ 2 = (P ^ 3 - P ^ 2 * D) / D ^ 3 := by
      field_simp
    rw [this, div_lt_iff₀ (by positivity)]
    have := pA2 y hy
    rw [mul_pow] at this ⊢
    linarith
  linarith [mono hs1.le hsσ]

lemma KB (t s : ℝ) (ht : 1 ≤ t) (hs : 0 ≤ s) (h : F t + 1 ≤ s ^ 6) : t ^ 3 ≤ s ^ 3 - s ^ 2 := by
  obtain ⟨y, hy, rfl⟩ : ∃ y, 0 ≤ y ∧ t = 1 + y := ⟨t - 1, by linarith, by ring⟩
  set P := 145800 * (1 + y) ^ 6 + 48600 * (1 + y) ^ 5 + 16200 * (1 + y) ^ 4 + 3600 * (1 + y) ^ 3
        - 400 * (1 + y) + 729 with hP
  set D := 145800 * (1 + y) ^ 5 with hD
  have hD0 : 0 < D := by positivity
  have h1 : 1 ≤ P / D := by
    rw [le_div_iff₀ hD0]; rw [← sub_nonneg]; simp only [hP, hD]; ring_nf; positivity
  have h6 : (P / D) ^ 6 ≤ s ^ 6 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    nlinarith [pB1 y hy, pow_pos hD0 6]
  have hσs : P / D ≤ s := le_of_pow_le_pow_left₀ (by norm_num) hs h6
  have h3 : (1 + y) ^ 3 ≤ (P / D) ^ 3 - (P / D) ^ 2 := by
    have : (P / D) ^ 3 - (P / D) ^ 2 = (P ^ 3 - P ^ 2 * D) / D ^ 3 := by
      field_simp
    rw [this, le_div_iff₀ (by positivity)]
    have := pB2 y hy
    rw [mul_pow] at this ⊢
    linarith
  linarith [mono h1 hσs]

lemma rpow_pow (x : ℝ) (hx : 0 ≤ x) (r : ℝ) (k : ℕ) : (x ^ r) ^ k = x ^ (r * k) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]

lemma f_eq (n : ℕ) : f n = F ((n : ℝ) ^ ((1 : ℝ) / 3)) := by
  have hx : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold f F
  simp only [rpow_pow _ hx]
  norm_num

lemma h_eq (m : ℕ) : (m : ℝ) ^ ((1 : ℝ) / 2) - (m : ℝ) ^ ((1 : ℝ) / 3) =
    ((m : ℝ) ^ ((1 : ℝ) / 6)) ^ 3 - ((m : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 := by
  have hx : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  simp only [rpow_pow _ hx]; norm_num

lemma s6 (m : ℕ) : ((m : ℝ) ^ ((1 : ℝ) / 6)) ^ 6 = m := by
  rw [rpow_pow _ (Nat.cast_nonneg m)]; norm_num

lemma t3 (n : ℕ) : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = n := by
  rw [rpow_pow _ (Nat.cast_nonneg n)]; norm_num

lemma t1 (n : ℕ) (hn : 1 ≤ n) : 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 3) :=
  Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)

lemma f_succ (n : ℕ) : f n + 2 ≤ f (n + 1) := by
  have hx : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  have m1 := Real.rpow_le_rpow hx hle (by norm_num : (0 : ℝ) ≤ 5 / 3)
  have m2 := Real.rpow_le_rpow hx hle (by norm_num : (0 : ℝ) ≤ 4 / 3)
  have m3 := Real.rpow_le_rpow hx hle (by norm_num : (0 : ℝ) ≤ 2 / 3)
  have m4 := Real.rpow_le_rpow hx hle (by norm_num : (0 : ℝ) ≤ 1 / 3)
  unfold f
  push_cast at m1 m2 m3 m4 ⊢
  nlinarith

theorem solve : ∀ n : ℕ, a n = ⌈f n⌉₊ ∨ a n = 1 + ⌈f n⌉₊ := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · left
    have h0 : (0 : ℕ) ∈ {m : ℕ | ⌊(m : ℝ) ^ ((1 : ℝ) / 2) - (m : ℝ) ^ ((1 : ℝ) / 3)⌋ = ((0 : ℕ) : ℤ)} := by
      simp
    have ha : a 0 = 0 := Nat.sInf_eq_zero.2 (Or.inl h0)
    have hf : f 0 = 0 := by simp [f]
    rw [ha, hf]; simp
  set S := {m : ℕ | ⌊(m : ℝ) ^ ((1 : ℝ) / 2) - (m : ℝ) ^ ((1 : ℝ) / 3)⌋ = (n : ℤ)} with hS
  have ha : a n = sInf S := rfl
  have mem : ∀ m : ℕ, m ∈ S ↔ ((n : ℝ) ≤ ((m : ℝ) ^ ((1 : ℝ) / 6)) ^ 3 - ((m : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 ∧
      ((m : ℝ) ^ ((1 : ℝ) / 6)) ^ 3 - ((m : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 < n + 1) := by
    intro m
    rw [hS, Set.mem_setOf_eq, Int.floor_eq_iff, h_eq]
    push_cast; rfl
  have hn1 : 1 ≤ n := hn
  -- every m with m ≤ f (n+1) is below n + 1
  have up : ∀ m : ℕ, (m : ℝ) ≤ f (n + 1) →
      ((m : ℝ) ^ ((1 : ℝ) / 6)) ^ 3 - ((m : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 < n + 1 := by
    intro m hm
    have := KA _ ((m : ℝ) ^ ((1 : ℝ) / 6)) (t1 (n + 1) (by omega)) (by positivity) (by rw [s6, ← f_eq]; exact hm)
    rw [t3] at this; push_cast at this; exact this
  have low : ∀ m ∈ S, ⌈f n⌉₊ ≤ m := by
    intro m hm
    by_contra hlt
    push_neg at hlt
    have hmf : (m : ℝ) < f n := Nat.lt_ceil.1 hlt
    have := KA _ ((m : ℝ) ^ ((1 : ℝ) / 6)) (t1 n hn1) (by positivity) (by rw [s6, ← f_eq]; exact hmf.le)
    rw [t3] at this
    linarith [((mem m).1 hm).1]
  have hf0 : 0 ≤ f n := by unfold f; positivity
  have hc1 : (⌈f n⌉₊ : ℝ) < f n + 1 := Nat.ceil_lt_add_one hf0
  have hcf : f n ≤ ⌈f n⌉₊ := Nat.le_ceil _
  have hfs := f_succ n
  have hS1 : ⌈f n⌉₊ + 1 ∈ S := by
    rw [mem]
    constructor
    · have := KB _ (((⌈f n⌉₊ + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 6)) (t1 n hn1) (by positivity) (by rw [s6, ← f_eq]; push_cast; linarith)
      rw [t3] at this; exact this
    · exact up _ (by push_cast; linarith)
  by_cases hc : (n : ℝ) ≤ ((⌈f n⌉₊ : ℝ) ^ ((1 : ℝ) / 6)) ^ 3 - ((⌈f n⌉₊ : ℝ) ^ ((1 : ℝ) / 6)) ^ 2
  · left
    have hcS : ⌈f n⌉₊ ∈ S := (mem _).2 ⟨hc, up _ (by linarith)⟩
    rw [ha]
    exact le_antisymm (Nat.sInf_le hcS) (low _ (Nat.sInf_mem ⟨_, hcS⟩))
  · right
    have hcS : ⌈f n⌉₊ ∉ S := fun h => hc ((mem _).1 h).1
    have h1 := Nat.sInf_le hS1
    have h2 := low _ (Nat.sInf_mem ⟨_, hS1⟩)
    have h3 : sInf S ≠ ⌈f n⌉₊ := fun h => hcS (h ▸ Nat.sInf_mem ⟨_, hS1⟩)
    rw [ha]; omega

end OMA.A103573Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a103573.main :=
  OMA.A103573Proof.solve
