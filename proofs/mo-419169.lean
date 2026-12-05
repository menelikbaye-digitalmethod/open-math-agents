import OMAStatements.S_mo_419169
import Mathlib

-- Let k = 2r+1 and χ the standard character of ZMod k. Then cos(2πx/k)^(2q+1) = ∑_j B_q(j) χ((2j+1)x), where
-- B_0 = (δ_0 + δ_{-1})/2 and B_{q+1}(j) = B_q(j-1)/4 + B_q(j)/2 + B_q(j+1)/4. Orthogonality turns the double sum into
-- k² ∑_j B_a(j) B_b(j) B_c(j). Each B_q is a probability vector and is a decreasing function of the distance
-- d(j) = min(j, k-1-j), so Chebyshev's sum inequality (twice) gives k² ∑ B_a B_b B_c ≥ 1.

namespace OMA.CosSum

open Finset

variable (r : ℕ)

/-- reflecting successor on `{0, …, r}` -/
def up (d : ℕ) : ℕ := if d < r then d + 1 else r - 1

noncomputable def b : ℕ → ℕ → ℝ
  | 0, d => if d = 0 then (if r = 0 then 1 else 1 / 2) else 0
  | q + 1, d => (1 / 4) * b q (d - 1) + (1 / 2) * b q d + (1 / 4) * b q (up r d)

lemma b_nonneg (q d : ℕ) : 0 ≤ b r q d := by
  induction q generalizing d with
  | zero => unfold b; split_ifs <;> norm_num
  | succ q ih => have := ih (d - 1); have := ih d; have := ih (up r d); unfold b; linarith

lemma b_step (q d : ℕ) (hd : d < r) : b r q (d + 1) ≤ b r q d := by
  induction q generalizing d with
  | zero =>
    have h : b r 0 (d + 1) = 0 := by simp [b]
    rw [h]; exact b_nonneg r 0 d
  | succ q ih =>
    have e1 : up r d = d + 1 := if_pos hd
    simp only [b, Nat.add_sub_cancel, e1]
    have h1 := ih d hd
    have h0 : b r q d ≤ b r q (d - 1) := by
      rcases Nat.eq_zero_or_pos d with rfl | h
      · exact le_rfl
      · have := ih (d - 1) (by omega)
        rwa [Nat.sub_add_cancel h] at this
    by_cases h : d + 1 < r
    · have e2 : up r (d + 1) = d + 1 + 1 := if_pos h
      have h2 := ih (d + 1) h
      rw [e2]; linarith
    · have e2 : up r (d + 1) = d := by unfold up; rw [if_neg h]; omega
      rw [e2]; linarith

lemma b_anti (q i j : ℕ) (hij : i ≤ j) (hj : j ≤ r) : b r q j ≤ b r q i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (b_step r q j (by omega)).trans (ih (by omega))

abbrev Z := ZMod (2 * r + 1)

def d (j : Z r) : ℕ := min j.val (2 * r - j.val)

lemma d_le (j : Z r) : d r j ≤ r := by unfold d; omega

lemma val_succ (j : Z r) : (j + 1).val = if j.val = 2 * r then 0 else j.val + 1 := by
  have hlt := ZMod.val_lt j
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have h1 := ZMod.val_lt (j + 1)
    split_ifs <;> omega
  · have h1 : (1 : Z r).val = 1 := by
      have : Fact (1 < 2 * r + 1) := ⟨by omega⟩
      exact ZMod.val_one _
    rw [ZMod.val_add, h1]
    split_ifs with h
    · rw [h]; exact Nat.mod_self _
    · exact Nat.mod_eq_of_lt (by omega)

noncomputable def B (q : ℕ) (j : Z r) : ℝ := b r q (d r j)

lemma B_succ (q : ℕ) (j : Z r) :
    B r (q + 1) j = (1 / 4) * B r q (j - 1) + (1 / 2) * B r q j + (1 / 4) * B r q (j + 1) := by
  have hlt := ZMod.val_lt j
  have hs := val_succ r j
  have hp := val_succ r (j - 1)
  rw [sub_add_cancel] at hp
  have hlt' := ZMod.val_lt (j - 1)
  have key : (d r (j - 1) = d r j - 1 ∧ d r (j + 1) = up r (d r j)) ∨
      (d r (j + 1) = d r j - 1 ∧ d r (j - 1) = up r (d r j)) := by
    unfold d up
    rw [hs]
    split_ifs at hp ⊢ <;> omega
  unfold B
  rw [b]
  rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]; ring

lemma d_symm (j : Z r) : d r (-1 - j) = d r j := by
  have hlt := ZMod.val_lt j
  have h : (-1 - j : Z r) = ((2 * r - j.val : ℕ) : Z r) := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val]
    have : ((2 * r + 1 : ℕ) : Z r) = 0 := ZMod.natCast_self _
    push_cast at this ⊢
    linear_combination (-1 : Z r) * this
  have hv : (-1 - j : Z r).val = 2 * r - j.val := by
    rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  unfold d
  rw [hv]
  omega

lemma B_symm (q : ℕ) (j : Z r) : B r q (-1 - j) = B r q j := by
  unfold B; rw [d_symm]

noncomputable abbrev χ : AddChar (Z r) ℂ := ZMod.stdAddChar

noncomputable def c (x : Z r) : ℂ := (χ r x + χ r (-x)) / 2

lemma B_zero_sum (f : Z r → ℂ) : ∑ j, (B r 0 j : ℂ) * f j = (f 0 + f (-1)) / 2 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hu : (univ : Finset (Z 0)) = {0} := by decide
    rw [hu, sum_singleton, show (-1 : Z 0) = 0 by decide]
    simp [B, b, d]
  · have hm : (-1 : Z r).val = 2 * r := by
      have h := ZMod.val_neg_one (2 * r)
      exact h
    have h01 : (0 : Z r) ≠ -1 := by
      intro h
      have := congrArg ZMod.val h
      rw [hm, ZMod.val_zero] at this
      omega
    have hB0 : B r 0 0 = 1 / 2 := by simp [B, b, d, hr.ne']
    have hB1 : B r 0 (-1) = 1 / 2 := by
      have h : d r (-1) = 0 := by unfold d; rw [hm]; omega
      simp [B, b, h, hr.ne']
    have hB : ∀ j : Z r, j ≠ 0 → j ≠ -1 → B r 0 j = 0 := by
      intro j h0 h1
      have hd : d r j ≠ 0 := by
        unfold d
        have hlt := ZMod.val_lt j
        have hv0 : j.val ≠ 0 := fun h => h0 ((ZMod.val_eq_zero j).1 h)
        have hv1 : j.val ≠ 2 * r := fun h => h1 (ZMod.val_injective _ (by rw [h, hm]))
        omega
      simp [B, b, hd]
    rw [← sum_subset (subset_univ ({0, -1} : Finset (Z r)))]
    · rw [sum_pair h01, hB0, hB1]; push_cast; ring
    · intro j _ hj
      simp only [mem_insert, mem_singleton, not_or] at hj
      rw [hB j hj.1 hj.2]; simp

lemma expand (q : ℕ) (x : Z r) : c r x ^ (2 * q + 1) = ∑ j, (B r q j : ℂ) * χ r ((2 * j + 1) * x) := by
  induction q with
  | zero =>
    rw [B_zero_sum]
    simp only [c, pow_one, mul_zero, zero_add, one_mul]
    norm_num
  | succ q ih =>
    have h1 : ∑ j, (B r q (j - 1) : ℂ) * χ r ((2 * j + 1) * x) =
        ∑ j, (B r q j : ℂ) * (χ r ((2 * j + 1) * x) * χ r (2 * x)) := by
      rw [← Equiv.sum_comp (Equiv.addRight (1 : Z r))]
      refine sum_congr rfl fun j _ => ?_
      simp only [Equiv.coe_addRight, add_sub_cancel_right]
      rw [← AddChar.map_add_eq_mul]
      congr 2; ring
    have h2 : ∑ j, (B r q (j + 1) : ℂ) * χ r ((2 * j + 1) * x) =
        ∑ j, (B r q j : ℂ) * (χ r ((2 * j + 1) * x) * χ r (-(2 * x))) := by
      rw [← Equiv.sum_comp (Equiv.subRight (1 : Z r))]
      refine sum_congr rfl fun j _ => ?_
      simp only [Equiv.subRight_apply, sub_add_cancel]
      rw [← AddChar.map_add_eq_mul]
      congr 2; ring
    have hc2 : c r x ^ 2 = (1 / 4) * χ r (2 * x) + 1 / 2 + (1 / 4) * χ r (-(2 * x)) := by
      have e1 : χ r (2 * x) = χ r x * χ r x := by rw [← AddChar.map_add_eq_mul]; congr 1; ring
      have e2 : χ r (-(2 * x)) = χ r (-x) * χ r (-x) := by rw [← AddChar.map_add_eq_mul]; congr 1; ring
      have e3 : χ r x * χ r (-x) = 1 := by rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
      rw [e1, e2]
      unfold c
      linear_combination (1 / 2 : ℂ) * e3
    rw [show 2 * (q + 1) + 1 = (2 * q + 1) + 2 by ring, pow_add, ih, hc2]
    have e : ∑ j, (B r (q + 1) j : ℂ) * χ r ((2 * j + 1) * x) =
        (1 / 4) * ∑ j, (B r q (j - 1) : ℂ) * χ r ((2 * j + 1) * x)
        + (1 / 2) * ∑ j, (B r q j : ℂ) * χ r ((2 * j + 1) * x)
        + (1 / 4) * ∑ j, (B r q (j + 1) : ℂ) * χ r ((2 * j + 1) * x) := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [B_succ]; push_cast; ring
    rw [e, h1, h2, sum_mul, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring

lemma B_total (q : ℕ) : ∑ j, B r q j = 1 := by
  have h := expand r q 0
  simpa [c, ← Complex.ofReal_sum] using h.symm

lemma orth (t : Z r) : ∑ x, χ r (t * x) = if t = 0 then ((2 * r + 1 : ℕ) : ℂ) else 0 := by
  simpa [mul_comm, χ, ZMod.card] using
    AddChar.sum_mulShift (R := Z r) t (ZMod.isPrimitive_stdAddChar (2 * r + 1))

lemma two_unit (u v : Z r) (h : 2 * u = 2 * v) : u = v := by
  have h2 : ((r + 1 : ℕ) : Z r) * 2 = 1 := by
    have : ((2 * r + 1 : ℕ) : Z r) = 0 := ZMod.natCast_self _
    push_cast at this ⊢
    linear_combination this
  calc u = ((r + 1 : ℕ) : Z r) * (2 * u) := by rw [← mul_assoc, h2, one_mul]
    _ = v := by rw [h, ← mul_assoc, h2, one_mul]

lemma idx (i l : Z r) : 2 * i + 1 + (2 * l + 1) = 0 ↔ i = -1 - l := by
  constructor
  · intro h
    apply two_unit
    linear_combination h
  · rintro rfl; ring

lemma double (p q t : ℕ) :
    ∑ x, ∑ y, c r x ^ (2 * p + 1) * c r y ^ (2 * q + 1) * c r (x + y) ^ (2 * t + 1) =
      ((2 * r + 1 : ℕ) : ℂ) ^ 2 * ∑ l, (B r p l : ℂ) * B r q l * B r t l := by
  have hinner : ∀ (q : ℕ) (l : Z r), ∑ y, c r y ^ (2 * q + 1) * χ r ((2 * l + 1) * y) =
      ((2 * r + 1 : ℕ) : ℂ) * B r q l := by
    intro q l
    simp only [expand, sum_mul]
    rw [sum_comm]
    have : ∀ i, ∑ y, (B r q i : ℂ) * χ r ((2 * i + 1) * y) * χ r ((2 * l + 1) * y) =
        if i = -1 - l then (B r q i : ℂ) * ((2 * r + 1 : ℕ) : ℂ) else 0 := by
      intro i
      have h1 : ∀ y, (B r q i : ℂ) * χ r ((2 * i + 1) * y) * χ r ((2 * l + 1) * y) =
          (B r q i : ℂ) * χ r ((2 * i + 1 + (2 * l + 1)) * y) := by
        intro y
        rw [mul_assoc, ← AddChar.map_add_eq_mul]
        congr 2; ring
      simp only [h1]
      rw [← mul_sum, orth]
      simp only [idx]
      split_ifs <;> simp
    simp only [this]
    rw [sum_ite_eq' univ (-1 - l), if_pos (mem_univ _), B_symm]
    ring
  have h : ∀ x y, c r x ^ (2 * p + 1) * c r y ^ (2 * q + 1) * c r (x + y) ^ (2 * t + 1) =
      ∑ l, (B r t l : ℂ) * ((c r x ^ (2 * p + 1) * χ r ((2 * l + 1) * x)) *
        (c r y ^ (2 * q + 1) * χ r ((2 * l + 1) * y))) := by
    intro x y
    rw [expand r t (x + y), mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [mul_add, AddChar.map_add_eq_mul]
    ring
  simp only [h]
  have h2 : ∀ x, ∑ y, ∑ l, (B r t l : ℂ) * ((c r x ^ (2 * p + 1) * χ r ((2 * l + 1) * x)) *
        (c r y ^ (2 * q + 1) * χ r ((2 * l + 1) * y))) =
      ∑ l, (B r t l : ℂ) * ((c r x ^ (2 * p + 1) * χ r ((2 * l + 1) * x)) * (((2 * r + 1 : ℕ) : ℂ) * B r q l)) := by
    intro x
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [← mul_sum, ← mul_sum, hinner]
  simp only [h2]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [← mul_sum, ← sum_mul, hinner]
  ring

lemma mono (p q : ℕ) : Monovary (B r p) (B r q) := by
  intro i j hij
  have : d r j ≤ d r i := by
    by_contra h
    exact absurd (b_anti r q (d r i) (d r j) (by omega) (d_le r j)) (not_le.2 hij)
  exact b_anti r p (d r j) (d r i) this (d_le r i)

lemma mono3 (p q t : ℕ) : Monovary (fun j => B r p j * B r q j) (B r t) :=
  (mono r p t).mul_left₀ (fun _ => b_nonneg r p _) (fun _ => b_nonneg r q _) (mono r q t)

lemma final (p q t : ℕ) : 1 ≤ ((2 * r + 1 : ℕ) : ℝ) ^ 2 * ∑ l, B r p l * B r q l * B r t l := by
  have h1 := (mono r p q).sum_mul_sum_le_card_mul_sum
  have h2 := (mono3 r p q t).sum_mul_sum_le_card_mul_sum
  rw [B_total, B_total, ZMod.card] at h1
  rw [B_total, ZMod.card] at h2
  nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (2 * r + 1) : (0 : ℝ) ≤ _)]

lemma c_cos (n : ℕ) : c r (n : Z r) = ((Real.cos (2 * Real.pi / ((2 * r + 1 : ℕ) : ℝ) * n) : ℝ) : ℂ) := by
  have h1 := ZMod.stdAddChar_coe (N := 2 * r + 1) (n : ℤ)
  have h2 := ZMod.stdAddChar_coe (N := 2 * r + 1) (-(n : ℤ))
  push_cast at h1 h2
  unfold c χ
  rw [h1, h2, Complex.ofReal_cos, Complex.cos]
  push_cast
  congr 3 <;> ring_nf

end OMA.CosSum

open OMA.CosSum in
theorem OMA.solution : type_of% @OMA.S_mo_419169.main := by
  rintro k a b' c' ⟨r, rfl⟩ ⟨p, rfl⟩ ⟨q, rfl⟩ ⟨t, rfl⟩
  have hsum : ∀ g : ℕ → ℂ, ∑ x ∈ Finset.range (2 * r + 1), g x = ∑ x : Z r, g x.val := fun g =>
    Finset.sum_range g
  convert final r p q t using 1
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sum,
    Complex.ofReal_natCast, hsum]
  rw [← double]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have h3 := c_cos r (x.val + y.val)
  push_cast at h3
  rw [← c_cos r x.val, ← c_cos r y.val]
  simp only [ZMod.natCast_zmod_val] at h3 ⊢
  rw [h3]
  push_cast
  rfl
