import OMAStatements.S_mo_260740
import Mathlib

open OMA.S_mo_260740
theorem OMA.key (n i a : ℕ) (hi : 1 ≤ i) (hi2 : i ≤ n - 1) (ha : 2 ≤ a) (ha2 : a ≤ n + 1) :
    (i + a) % n = 0 ↔ (i + a = n ∨ i + a = 2 * n) := by
  rw [← Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨k, hk⟩
    have hk2 : k ≤ 2 := by
      by_contra h
      have : n * 3 ≤ n * k := Nat.mul_le_mul_left _ (by omega)
      omega
    interval_cases k <;> omega
  · rintro (h | h)
    · rw [h]
    · rw [h]; exact ⟨2, by ring⟩

theorem OMA.inner (n i : ℕ) (hn : 0 < n) (hi : 1 ≤ i) (hi2 : i ≤ n - 1) :
    ((Finset.Icc 2 (n + 1)).filter (fun a => ¬ (i + a = n ∨ i + a = 2 * n))).card = n - 1 := by
  have h1 := Finset.card_filter_add_card_filter_not
    (s := Finset.Icc 2 (n + 1)) (fun a => (i + a = n ∨ i + a = 2 * n))
  have h2 : ((Finset.Icc 2 (n + 1)).filter (fun a => (i + a = n ∨ i + a = 2 * n))) =
      {if i = n - 1 then n + 1 else n - i} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    split_ifs <;> omega
  rw [h2, Finset.card_singleton, Nat.card_Icc] at h1
  omega

theorem OMA.solution : type_of% @OMA.S_mo_260740.main := by
  intro n hn
  unfold countAtLeastTwo
  rw [Finset.filter_congr (q := fun p : ℕ × ℕ => ¬ (p.1 + p.2 = n ∨ p.1 + p.2 = 2 * n)) ?_]
  · rw [Finset.card_filter, Finset.sum_product]
    rw [Finset.sum_congr rfl (g := fun _ => n - 1)]
    · rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, sq]; congr 1
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      rw [← Finset.card_filter]
      exact OMA.inner n i hn hi.1 hi.2
  · rintro ⟨i, a⟩ hp
    simp only [Finset.mem_product, Finset.mem_Icc] at hp
    rw [← OMA.key n i a hp.1.1 hp.1.2 hp.2.1 hp.2.2]
    constructor
    · intro h
      have := h 1 (by norm_num)
      simpa [syzygy] using this
    · intro h k hk
      interval_cases k
      · simp; omega
      · simpa [syzygy] using h
