import OMAStatements.S_mo_331764
import Mathlib

open OMA.S_mo_331764

theorem Qpos {c d x y : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hx0 : 0 ≤ x) (hxd : x ≤ d)
    (hy0 : 0 ≤ y) (hyd : y ≤ d) :
    0 ≤ d ^ 2 - d * (c * y + (1 - c) * x) - c * (1 - c) / 4 * (x - y) ^ 2 := by
  rcases le_total x y with h | h
  · have h1 : (y - x) ^ 2 ≤ d * (d - x) := by nlinarith
    have h2 : 0 ≤ c * (d - y) := mul_nonneg hc0 (by linarith)
    have h3 : 0 ≤ c * (1 - c) := mul_nonneg hc0 (by linarith)
    nlinarith [mul_nonneg (mul_nonneg hc0 (by linarith : (0:ℝ) ≤ d)) (by linarith : (0:ℝ) ≤ d - y),
      mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ 1 - c),
      mul_nonneg (by linarith : (0:ℝ) ≤ 1 - c) (sq_nonneg (y - x)),
      mul_nonneg h3 (sq_nonneg (y - x))]
  · have h1 : (x - y) ^ 2 ≤ d * (d - y) := by nlinarith
    have h3 : 0 ≤ c * (1 - c) := mul_nonneg hc0 (by linarith)
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 1 - c) (by linarith : (0:ℝ) ≤ d))
        (by linarith : (0:ℝ) ≤ d - x),
      mul_le_mul_of_nonneg_left h1 hc0,
      mul_nonneg hc0 (sq_nonneg (x - y)),
      mul_nonneg h3 (sq_nonneg (x - y))]

theorem Qpos' {c d x y : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (h : (0 ≤ x ∧ x ≤ d ∧ 0 ≤ y ∧ y ≤ d) ∨ (d ≤ x ∧ x ≤ 0 ∧ d ≤ y ∧ y ≤ 0)) :
    0 ≤ d ^ 2 - d * (c * y + (1 - c) * x) - c * (1 - c) / 4 * (x - y) ^ 2 := by
  rcases h with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
  · exact Qpos hc0 hc1 a1 a2 a3 a4
  · have := Qpos (d := -d) (x := -x) (y := -y) hc0 hc1 (by linarith) (by linarith)
      (by linarith) (by linarith)
    nlinarith [this]

theorem mm (p q : ℝ) :
    (0 ≤ p → 0 ≤ minmod p q ∧ minmod p q ≤ p) ∧ (p ≤ 0 → p ≤ minmod p q ∧ minmod p q ≤ 0) ∧
    (0 ≤ q → 0 ≤ minmod p q ∧ minmod p q ≤ q) ∧ (q ≤ 0 → q ≤ minmod p q ∧ minmod p q ≤ 0) := by
  unfold minmod
  split_ifs with h1 h2
  · obtain ⟨a, b⟩ := h1
    rcases le_total p q with h | h
    · rw [min_eq_left h]
      refine ⟨fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> linarith
    · rw [min_eq_right h]
      refine ⟨fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> linarith
  · obtain ⟨a, b⟩ := h2
    rcases le_total p q with h | h
    · rw [max_eq_right h]
      refine ⟨fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> linarith
    · rw [max_eq_left h]
      refine ⟨fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> linarith
  · refine ⟨fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩ <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_331764.main := by
  intro n c hc0 hc1 u
  set G : ZMod (n + 1) → ℝ := fun i => c * u i ^ 2 + c * (1 - c) * u i * slope u i with hG
  set Q : ZMod (n + 1) → ℝ := fun i => jump u i ^ 2 -
      jump u i * (c * slope u i + (1 - c) * slope u (i - 1)) -
      c * (1 - c) / 4 * (slope u (i - 1) - slope u i) ^ 2 with hQ
  have hpt : ∀ i, step c u i ^ 2 = u i ^ 2 - c * (1 - c) * Q i + (G (i - 1) - G i) := by
    intro i
    simp only [hQ, hG, step, jump]
    ring
  have hQ0 : ∀ i, 0 ≤ Q i := by
    intro i
    simp only [hQ]
    have hs1 : slope u (i - 1) = minmod (jump u (i - 1)) (jump u i) := by
      show minmod _ _ = _
      rw [sub_add_cancel]
    have hs2 : slope u i = minmod (jump u i) (jump u (i + 1)) := rfl
    rw [hs1, hs2]
    set d := jump u i
    have A := (mm (jump u (i - 1)) d).2.2
    have B := mm d (jump u (i + 1))
    apply Qpos' hc0 hc1
    rcases le_total 0 d with hd | hd
    · exact Or.inl ⟨(A.1 hd).1, (A.1 hd).2, ((B.1) hd).1, ((B.1) hd).2⟩
    · exact Or.inr ⟨(A.2 hd).1, (A.2 hd).2, (B.2.1 hd).1, (B.2.1 hd).2⟩
  have hshift : ∑ i, G (i - 1) = ∑ i, G i := (Equiv.subRight (1 : ZMod (n + 1))).sum_comp G
  have hcc : 0 ≤ c * (1 - c) := mul_nonneg hc0 (by linarith)
  rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, hshift, sub_self, add_zero, ← Finset.mul_sum]
  have : 0 ≤ ∑ i, Q i := Finset.sum_nonneg (fun i _ => hQ0 i)
  nlinarith
