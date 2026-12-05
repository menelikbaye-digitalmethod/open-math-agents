import OMAStatements.S_mo_265784
import Mathlib

namespace OMA.P_mo_265784

open OMA.S_mo_265784

noncomputable def c (n : ℕ) : ℕ := ⌊(n : ℝ) ^ Real.log n⌋₊

noncomputable def d (n : ℕ) : ℕ := if n = 0 then 0 else c n

lemma c_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : c a ≤ c b := by
  unfold c
  apply Nat.floor_le_floor
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hl : 0 ≤ Real.log a := Real.log_nonneg ha'
  calc (a : ℝ) ^ Real.log a ≤ (b : ℝ) ^ Real.log a :=
        Real.rpow_le_rpow (by linarith) hab' hl
    _ ≤ (b : ℝ) ^ Real.log b :=
        Real.rpow_le_rpow_of_exponent_le (by linarith)
          (Real.log_le_log (by linarith) hab')

lemma c_big (h N₀ : ℕ) :
    (3 ^ (h + 1) * (N₀ + 2)) ^ (h + 1) ≤ c (3 ^ (h + 1) * (N₀ + 2)) := by
  unfold c
  apply Nat.le_floor
  set L : ℕ := 3 ^ (h + 1) * (N₀ + 2) with hL
  have hL3 : 3 ^ (h + 1) ≤ L := Nat.le_mul_of_pos_right _ (by omega)
  have hL3' : ((3 : ℝ) ^ (h + 1)) ≤ (L : ℝ) := by exact_mod_cast hL3
  have h3pos : (0 : ℝ) < 3 ^ (h + 1) := by positivity
  have hlog3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have hlogL : ((h + 1 : ℕ) : ℝ) ≤ Real.log L := by
    calc ((h + 1 : ℕ) : ℝ) ≤ (h + 1 : ℕ) * Real.log 3 := by
          have : (0 : ℝ) ≤ ((h + 1 : ℕ) : ℝ) := by positivity
          nlinarith
      _ = Real.log ((3 : ℝ) ^ (h + 1)) := by rw [Real.log_pow]
      _ ≤ Real.log L := Real.log_le_log h3pos hL3'
  have hL1 : (1 : ℝ) ≤ L := by
    have : (1 : ℝ) ≤ 3 ^ (h + 1) := one_le_pow₀ (by norm_num)
    linarith
  push_cast
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hL1 (by exact_mod_cast hlogL)

/-- Sums of exactly `k` elements of `T`. -/
def R (T : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | k + 1 => Finset.image₂ (· + ·) T (R T k)

lemma R_card (T : Finset ℕ) (k : ℕ) : (R T k).card ≤ T.card ^ k := by
  induction k with
  | zero => simp [R]
  | succ k ih =>
    simp only [R, pow_succ]
    calc (Finset.image₂ (· + ·) T (R T k)).card ≤ T.card * (R T k).card :=
          Finset.card_image₂_le _ _ _
      _ ≤ T.card * T.card ^ k := Nat.mul_le_mul_left _ ih
      _ = T.card ^ k * T.card := by ring

lemma zero_mem_R (T : Finset ℕ) (h0 : 0 ∈ T) (k : ℕ) : 0 ∈ R T k := by
  induction k with
  | zero => simp [R]
  | succ k ih => exact Finset.mem_image₂.2 ⟨0, h0, 0, ih, rfl⟩

lemma sum_mem_R (T : Finset ℕ) (h0 : 0 ∈ T) (l : List ℕ) (hl : ∀ x ∈ l, x ∈ T) :
    ∀ k, l.length ≤ k → l.sum ∈ R T k := by
  induction l with
  | nil => intro k _; simpa using zero_mem_R T h0 k
  | cons x l ih =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    simp only [List.length_cons, add_le_add_iff_right] at hk
    simp only [List.sum_cons]
    exact Finset.mem_image₂.2 ⟨x, hl x (by simp), l.sum,
      ih (fun y hy => hl y (by simp [hy])) k hk, rfl⟩

end OMA.P_mo_265784

open OMA.S_mo_265784 OMA.P_mo_265784 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_265784.main) := by
  rintro ⟨h, N₀, hb⟩
  set L : ℕ := 3 ^ (h + 1) * (N₀ + 2) with hL
  have hLN : N₀ + 2 ≤ L := Nat.le_mul_of_pos_left _ (by positivity)
  set T : Finset ℕ := (Finset.range L).image d with hT
  have h0 : 0 ∈ T := Finset.mem_image.2 ⟨0, by simp; omega, by simp [d]⟩
  have hTc : T.card ≤ L := by
    calc T.card ≤ (Finset.range L).card := Finset.card_image_le
      _ = L := Finset.card_range L
  have hsub : Finset.Ico N₀ (c L) ⊆ R T h := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    obtain ⟨l, hlen, hC, hsum⟩ := hb m hm.1
    rw [← hsum]
    apply sum_mem_R T h0 l _ h hlen
    intro x hx
    obtain ⟨n, hn1, rfl⟩ := hC x hx
    have hxle : ⌊(n : ℝ) ^ Real.log n⌋₊ ≤ m := hsum ▸ List.le_sum_of_mem hx
    have hnL : n < L := by
      by_contra hcon
      have := c_mono (a := L) (by omega) (not_lt.1 hcon)
      have hcn : c n = ⌊(n : ℝ) ^ Real.log n⌋₊ := rfl
      omega
    refine Finset.mem_image.2 ⟨n, Finset.mem_range.2 hnL, ?_⟩
    simp [d, c, show n ≠ 0 by omega]
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Ico] at hcard
  have h1 := R_card T h
  have h2 : T.card ^ h ≤ L ^ h := Nat.pow_le_pow_left hTc h
  have h3 := c_big h N₀
  rw [← hL] at h3
  have h4 : L ^ h + N₀ + 1 ≤ L ^ (h + 1) := by
    have hLh : 1 ≤ L ^ h := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    nlinarith
  omega
