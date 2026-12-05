import OMAStatements.S_arxiv_2505_05329
import Mathlib

-- Proof of Theorem 6 of Nathanson, Explicit sumset sizes in additive number theory
-- (arXiv:2505.05329): the h-fold sumset of the progression of intervals b * [0, l-1] + [0, a-1]
-- is the grid { j b + i : j <= h(l-1), i <= h(a-1) }, which is an interval when
-- b <= (a-1)h + 1 and has distinct entries when b > h(a-1).

namespace OMA.Proof_arxiv_2505_05329

open OMA.S_arxiv_2505_05329

theorem mem_sumset_zero (A : Finset ℤ) (x : ℤ) : x ∈ sumset 0 A ↔ x = 0 := by
  unfold sumset
  simp

theorem mem_sumset_succ (h : ℕ) (A : Finset ℤ) (x : ℤ) :
    x ∈ sumset (h + 1) A ↔ ∃ y ∈ sumset h A, ∃ z ∈ A, x = y + z := by
  unfold sumset
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨∑ i, (Fin.init f i : ℤ), ⟨Fin.init f, rfl⟩, f (Fin.last h), (f (Fin.last h)).2, ?_⟩
    rw [Fin.sum_univ_castSucc]
    rfl
  · rintro ⟨y, ⟨g, rfl⟩, z, hz, rfl⟩
    refine ⟨Fin.snoc g ⟨z, hz⟩, ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp

theorem mem_ap (a b ℓ : ℕ) (x : ℤ) :
    x ∈ apOfIntervals a b ℓ ↔ ∃ j i : ℕ, j < ℓ ∧ i < a ∧ x = (j : ℤ) * b + i := by
  unfold apOfIntervals
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨j, i, ⟨hj, hi⟩, rfl⟩
    exact ⟨j, i, hj, hi, rfl⟩
  · rintro ⟨j, i, hj, hi, rfl⟩
    exact ⟨j, i, ⟨hj, hi⟩, rfl⟩

theorem mem_sumset_ap (a b ℓ : ℕ) (ha : 0 < a) (hl : 0 < ℓ) :
    ∀ h : ℕ, ∀ x : ℤ, x ∈ sumset h (apOfIntervals a b ℓ) ↔
      ∃ j i : ℕ, j ≤ h * (ℓ - 1) ∧ i ≤ h * (a - 1) ∧ x = (j : ℤ) * b + i := by
  intro h
  induction h with
  | zero =>
    intro x
    rw [mem_sumset_zero]
    constructor
    · rintro rfl
      exact ⟨0, 0, by simp, by simp, by simp⟩
    · rintro ⟨j, i, hj, hi, rfl⟩
      simp at hj hi
      simp [hj, hi]
  | succ h ih =>
    intro x
    rw [mem_sumset_succ]
    have e1 : (h + 1) * (ℓ - 1) = h * (ℓ - 1) + (ℓ - 1) := by ring
    have e2 : (h + 1) * (a - 1) = h * (a - 1) + (a - 1) := by ring
    rw [e1, e2]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      obtain ⟨j, i, hj, hi, rfl⟩ := (ih y).1 hy
      obtain ⟨j', i', hj', hi', rfl⟩ := (mem_ap a b ℓ z).1 hz
      refine ⟨j + j', i + i', by omega, by omega, ?_⟩
      push_cast
      ring
    · rintro ⟨J, I, hJ, hI, rfl⟩
      refine ⟨((J - min J (ℓ - 1) : ℕ) : ℤ) * b + ((I - min I (a - 1) : ℕ) : ℤ),
        (ih _).2 ⟨J - min J (ℓ - 1), I - min I (a - 1), by omega, by omega, rfl⟩,
        ((min J (ℓ - 1) : ℕ) : ℤ) * b + ((min I (a - 1) : ℕ) : ℤ),
        (mem_ap a b ℓ _).2 ⟨min J (ℓ - 1), min I (a - 1), by omega, by omega, rfl⟩, ?_⟩
      have h1 : ((J - min J (ℓ - 1) : ℕ) : ℤ) = (J : ℤ) - (min J (ℓ - 1) : ℕ) := by
        rw [Nat.cast_sub (Nat.min_le_left _ _)]
      have h2 : ((I - min I (a - 1) : ℕ) : ℤ) = (I : ℤ) - (min I (a - 1) : ℕ) := by
        rw [Nat.cast_sub (Nat.min_le_left _ _)]
      rw [h1, h2]
      ring

theorem inj_lemma (b j₁ i₁ j₂ i₂ : ℕ) (h₁ : i₁ < b) (h₂ : i₂ < b)
    (e : (j₁ : ℤ) * b + i₁ = (j₂ : ℤ) * b + i₂) : j₁ = j₂ ∧ i₁ = i₂ := by
  have e' : j₁ * b + i₁ = j₂ * b + i₂ := by exact_mod_cast e
  have hb : 0 < b := by omega
  have m1 : (j₁ * b + i₁) % b = i₁ := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h₁]
  have m2 : (j₂ * b + i₂) % b = i₂ := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h₂]
  have hi : i₁ = i₂ := by rw [← m1, ← m2, e']
  subst hi
  refine ⟨?_, rfl⟩
  have : j₁ * b = j₂ * b := by omega
  exact Nat.eq_of_mul_eq_mul_right hb this

theorem card_grid (b m n : ℕ) (hn : n ≤ b) :
    ((Finset.range m ×ˢ Finset.range n).image (fun p : ℕ × ℕ => (p.1 : ℤ) * b + p.2)).card
      = m * n := by
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
  rintro ⟨j₁, i₁⟩ hp₁ ⟨j₂, i₂⟩ hp₂ e
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hp₁ hp₂
  obtain ⟨hj, hi⟩ := inj_lemma b j₁ i₁ j₂ i₂ (by omega) (by omega) e
  simp [hj, hi]

theorem sumset_eq_grid (a b ℓ h : ℕ) (ha : 0 < a) (hl : 0 < ℓ) :
    sumset h (apOfIntervals a b ℓ) =
      (Finset.range (h * (ℓ - 1) + 1) ×ˢ Finset.range (h * (a - 1) + 1)).image
        (fun p : ℕ × ℕ => (p.1 : ℤ) * b + p.2) := by
  ext x
  rw [mem_sumset_ap a b ℓ ha hl]
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨j, i, hj, hi, rfl⟩
    exact ⟨j, i, ⟨by omega, by omega⟩, rfl⟩
  · rintro ⟨j, i, ⟨hj, hi⟩, rfl⟩
    exact ⟨j, i, by omega, by omega, rfl⟩

theorem sumset_eq_Icc (a b ℓ h : ℕ) (ha : 0 < a) (hl : 0 < ℓ) (hab : a ≤ b)
    (hb : b ≤ (a - 1) * h + 1) :
    sumset h (apOfIntervals a b ℓ) =
      Finset.Icc (0 : ℤ) ((h * (ℓ - 1) : ℕ) * b + (h * (a - 1) : ℕ)) := by
  ext x
  rw [mem_sumset_ap a b ℓ ha hl, Finset.mem_Icc]
  have hb0 : 0 < b := by omega
  constructor
  · rintro ⟨j, i, hj, hi, rfl⟩
    have hj' : (j : ℤ) ≤ ((h * (ℓ - 1) : ℕ) : ℤ) := by exact_mod_cast hj
    have hi' : (i : ℤ) ≤ ((h * (a - 1) : ℕ) : ℤ) := by exact_mod_cast hi
    have hb' : (0 : ℤ) ≤ b := by positivity
    constructor
    · positivity
    · nlinarith
  · rintro ⟨h0, hM⟩
    lift x to ℕ using h0
    set N := h * (ℓ - 1) with hN
    set R := h * (a - 1) with hR
    have hbR : b ≤ R + 1 := by rw [hR, Nat.mul_comm]; exact hb
    have hM' : x ≤ N * b + R := by exact_mod_cast hM
    by_cases hq : x / b ≤ N
    · refine ⟨x / b, x % b, hq, ?_, ?_⟩
      · have := Nat.mod_lt x hb0
        omega
      · have := Nat.div_add_mod x b
        rw [Nat.mul_comm] at this
        exact_mod_cast this.symm
    · rw [not_le] at hq
      have h1 : (N + 1) * b ≤ x := by
        have := (Nat.le_div_iff_mul_le hb0).1 hq
        exact this
      refine ⟨N, x - N * b, le_refl _, ?_, ?_⟩
      · have : N * b ≤ x := by nlinarith
        omega
      · have : N * b ≤ x := by nlinarith
        push_cast [this]
        ring

theorem main_proof : ∀ a b ℓ h : ℕ, 0 < a → 0 < ℓ → a ≤ b → 0 < h →
    (apOfIntervals a b ℓ).card = a * ℓ ∧
    (b ≤ (a - 1) * h + 1 →
      (sumset h (apOfIntervals a b ℓ)).card = (a + b * (ℓ - 1) - 1) * h + 1) ∧
    (h * (a - 1) + 1 ≤ b →
      (sumset h (apOfIntervals a b ℓ)).card =
        (a - 1) * (ℓ - 1) * h ^ 2 + (a + ℓ - 2) * h + 1) := by
  intro a b ℓ h ha hl hab hh
  refine ⟨?_, ?_, ?_⟩
  · unfold apOfIntervals
    rw [card_grid b ℓ a hab, Nat.mul_comm]
  · intro hb
    rw [sumset_eq_Icc a b ℓ h ha hl hab hb, Int.card_Icc]
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨l', rfl⟩ : ∃ l', ℓ = l' + 1 := ⟨ℓ - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have : a' + 1 + b * l' - 1 = a' + b * l' := by omega
    rw [this]
    have e : ((h * l' : ℕ) : ℤ) * b + ((h * a' : ℕ) : ℤ) + 1 - 0
        = (((a' + b * l') * h + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e, Int.toNat_natCast]
  · intro hb
    rw [sumset_eq_grid a b ℓ h ha hl, card_grid b _ _ (by omega)]
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨l', rfl⟩ : ∃ l', ℓ = l' + 1 := ⟨ℓ - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have : a' + 1 + (l' + 1) - 2 = a' + l' := by omega
    rw [this]
    ring

end OMA.Proof_arxiv_2505_05329

open OMA.Proof_arxiv_2505_05329 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2505_05329.main := main_proof
