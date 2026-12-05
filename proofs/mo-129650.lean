import OMAStatements.S_mo_129650
import Mathlib

namespace OMA.B129650

open OMA.S_mo_129650

theorem sdev_self_pos {n : ℕ} (x : Fin n → ℝ) (h : Nonconst x) : 0 < sdev x x := by
  obtain ⟨i, j, hij⟩ := h
  unfold sdev
  by_contra hle
  push_neg at hle
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (x k - mean x))).mp
    (le_antisymm hle (Finset.sum_nonneg fun k _ => mul_self_nonneg _))
  have hi := sub_eq_zero.mp (mul_self_eq_zero.mp (hz i (Finset.mem_univ _)))
  have hj := sub_eq_zero.mp (mul_self_eq_zero.mp (hz j (Finset.mem_univ _)))
  exact hij (by rw [hi, hj])

theorem psd {n : ℕ} (x y z : Fin n → ℝ) (α β γ : ℝ) :
    0 ≤ α ^ 2 * sdev x x + β ^ 2 * sdev y y + γ ^ 2 * sdev z z + 2 * α * β * sdev x y +
      2 * α * γ * sdev x z + 2 * β * γ * sdev y z := by
  have : α ^ 2 * sdev x x + β ^ 2 * sdev y y + γ ^ 2 * sdev z z + 2 * α * β * sdev x y +
      2 * α * γ * sdev x z + 2 * β * γ * sdev y z =
      ∑ i, (α * (x i - mean x) + β * (y i - mean y) + γ * (z i - mean z)) ^ 2 := by
    unfold sdev
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [this]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

theorem scale (s11 s22 s33 s12 s13 s23 : ℝ) (p1 : 0 < s11) (p2 : 0 < s22) (p3 : 0 < s33)
    (H : ∀ α β γ : ℝ, 0 ≤ α ^ 2 * s11 + β ^ 2 * s22 + γ ^ 2 * s33 + 2 * α * β * s12 +
      2 * α * γ * s13 + 2 * β * γ * s23) :
    ∀ α β γ : ℝ, 0 ≤ α ^ 2 + β ^ 2 + γ ^ 2 + 2 * α * β * (s12 / (√s11 * √s22)) +
      2 * α * γ * (s13 / (√s11 * √s33)) + 2 * β * γ * (s23 / (√s22 * √s33)) := by
  intro α β γ
  obtain ⟨q1, hq1, rfl⟩ : ∃ q, 0 < q ∧ s11 = q ^ 2 :=
    ⟨√s11, Real.sqrt_pos.mpr p1, (Real.sq_sqrt p1.le).symm⟩
  obtain ⟨q2, hq2, rfl⟩ : ∃ q, 0 < q ∧ s22 = q ^ 2 :=
    ⟨√s22, Real.sqrt_pos.mpr p2, (Real.sq_sqrt p2.le).symm⟩
  obtain ⟨q3, hq3, rfl⟩ : ∃ q, 0 < q ∧ s33 = q ^ 2 :=
    ⟨√s33, Real.sqrt_pos.mpr p3, (Real.sq_sqrt p3.le).symm⟩
  rw [Real.sqrt_sq hq1.le, Real.sqrt_sq hq2.le, Real.sqrt_sq hq3.le]
  have := H (α / q1) (β / q2) (γ / q3)
  have e : α ^ 2 + β ^ 2 + γ ^ 2 + 2 * α * β * (s12 / (q1 * q2)) +
      2 * α * γ * (s13 / (q1 * q3)) + 2 * β * γ * (s23 / (q2 * q3)) =
      (α / q1) ^ 2 * q1 ^ 2 + (β / q2) ^ 2 * q2 ^ 2 + (γ / q3) ^ 2 * q3 ^ 2 +
        2 * (α / q1) * (β / q2) * s12 + 2 * (α / q1) * (γ / q3) * s13 +
        2 * (β / q2) * (γ / q3) * s23 := by
    field_simp
  rw [e]
  exact this

theorem key (a b c : ℝ)
    (Q : ∀ α β γ : ℝ, 0 ≤ α ^ 2 + β ^ 2 + γ ^ 2 + 2 * α * β * a + 2 * α * γ * b + 2 * β * γ * c) :
    (c - a * b) ^ 2 ≤ (1 - a ^ 2) * (1 - b ^ 2) := by
  have ha : a ^ 2 ≤ 1 := by have := Q (-a) 1 0; nlinarith
  have hb : b ^ 2 ≤ 1 := by have := Q (-b) 0 1; nlinarith
  have Q' : ∀ β γ : ℝ, 0 ≤ β ^ 2 * (1 - a ^ 2) + γ ^ 2 * (1 - b ^ 2) + 2 * β * γ * (c - a * b) := by
    intro β γ
    have := Q (-(a * β + b * γ)) β γ
    nlinarith
  rcases lt_or_eq_of_le ha with ha1 | ha1
  · have := Q' (c - a * b) (-(1 - a ^ 2))
    have hpos : 0 < 1 - a ^ 2 := by linarith
    have h2 : 0 ≤ ((1 - a ^ 2) * (1 - b ^ 2) - (c - a * b) ^ 2) * (1 - a ^ 2) := by nlinarith
    have h3 := nonneg_of_mul_nonneg_left h2 hpos
    linarith
  · by_contra hne
    have hd : c - a * b ≠ 0 := by
      intro h0
      apply hne
      rw [h0, ha1]
      nlinarith
    have := Q' (-1 / (c - a * b)) 1
    have hbd : (-1 / (c - a * b)) * (c - a * b) = -1 := by field_simp
    have e : (-1 / (c - a * b)) ^ 2 * (1 - a ^ 2) + 1 ^ 2 * (1 - b ^ 2) +
        2 * (-1 / (c - a * b)) * 1 * (c - a * b) =
        (-1 / (c - a * b)) ^ 2 * (1 - a ^ 2) + (1 - b ^ 2) + 2 * ((-1 / (c - a * b)) * (c - a * b)) := by
      ring
    rw [e, hbd, ha1] at this
    nlinarith [sq_nonneg b]

theorem part1 (n : ℕ) (a b : ℝ) :
    R n a b ⊆ Set.Icc (a * b - Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2)))
      (a * b + Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2))) := by
  rintro c ⟨x1, x2, x3, h1, h2, h3, ha, hb, hc⟩
  have p1 := sdev_self_pos x1 h1
  have p2 := sdev_self_pos x2 h2
  have p3 := sdev_self_pos x3 h3
  have ha' : a = sdev x1 x2 / (√(sdev x1 x1) * √(sdev x2 x2)) := by
    rw [← ha]; unfold cor; rw [Real.sqrt_mul p1.le]
  have hb' : b = sdev x1 x3 / (√(sdev x1 x1) * √(sdev x3 x3)) := by
    rw [← hb]; unfold cor; rw [Real.sqrt_mul p1.le]
  have hc' : c = sdev x2 x3 / (√(sdev x2 x2) * √(sdev x3 x3)) := by
    rw [← hc]; unfold cor; rw [Real.sqrt_mul p2.le]
  have Q : ∀ α β γ : ℝ, 0 ≤ α ^ 2 + β ^ 2 + γ ^ 2 + 2 * α * β * a + 2 * α * γ * b +
      2 * β * γ * c := by
    rw [ha', hb', hc']
    exact scale _ _ _ _ _ _ p1 p2 p3 (psd x1 x2 x3)
  have hk := key a b c Q
  have habs := Real.abs_le_sqrt hk
  rw [abs_le] at habs
  constructor <;> linarith [habs.1, habs.2]

def gg (p q r : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then p + q + r else if k = 1 then p - q - r else if k = 2 then -p + q - r
  else if k = 3 then -p - q + r else 0

def vv (n : ℕ) (p q r : ℝ) : Fin n → ℝ := fun k => gg p q r k.val

theorem sum4 (n : ℕ) (hn : 4 ≤ n) (h : ℕ → ℝ) (h0 : ∀ k, 4 ≤ k → h k = 0) :
    ∑ k : Fin n, h k.val = h 0 + h 1 + h 2 + h 3 := by
  rw [Fin.sum_univ_eq_sum_range h n]
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr hn)
    (fun k _ hk' => h0 k (by simp at hk'; omega))]
  simp [Finset.sum_range_succ]

theorem gg_big (p q r : ℝ) (k : ℕ) (hk : 4 ≤ k) : gg p q r k = 0 := by
  unfold gg
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem mean_vv (n : ℕ) (hn : 4 ≤ n) (p q r : ℝ) : mean (vv n p q r) = 0 := by
  unfold mean vv
  rw [sum4 n hn (gg p q r) (gg_big p q r)]
  have : gg p q r 0 + gg p q r 1 + gg p q r 2 + gg p q r 3 = 0 := by simp [gg]; ring
  rw [this, zero_div]

theorem sdev_vv (n : ℕ) (hn : 4 ≤ n) (p q r p1 q1 r1 : ℝ) :
    sdev (vv n p q r) (vv n p1 q1 r1) = 4 * (p * p1 + q * q1 + r * r1) := by
  unfold sdev
  rw [mean_vv n hn, mean_vv n hn]
  simp only [sub_zero]
  show ∑ k : Fin n, (fun m => gg p q r m * gg p1 q1 r1 m) k.val = _
  refine (sum4 n hn (fun m => gg p q r m * gg p1 q1 r1 m)
    (fun k hk => by simp only [gg_big p q r k hk, zero_mul])).trans ?_
  simp [gg]
  ring

theorem nonconst_vv (n : ℕ) (hn : 4 ≤ n) (p q r : ℝ) (h : p * p + q * q + r * r = 1) :
    Nonconst (vv n p q r) := by
  by_contra hc
  unfold Nonconst at hc
  push_neg at hc
  have e1 := hc ⟨0, by omega⟩ ⟨1, by omega⟩
  have e2 := hc ⟨0, by omega⟩ ⟨2, by omega⟩
  have e3 := hc ⟨0, by omega⟩ ⟨3, by omega⟩
  simp only [vv, gg] at e1 e2 e3
  norm_num at e1 e2 e3
  have hp : p = 0 := by linarith
  have hq : q = 0 := by linarith
  have hr : r = 0 := by linarith
  rw [hp, hq, hr] at h
  norm_num at h

theorem cor_vv (n : ℕ) (hn : 4 ≤ n) (p q r p1 q1 r1 : ℝ) (h : p * p + q * q + r * r = 1)
    (h1 : p1 * p1 + q1 * q1 + r1 * r1 = 1) :
    cor (vv n p q r) (vv n p1 q1 r1) = p * p1 + q * q1 + r * r1 := by
  unfold cor
  rw [sdev_vv n hn, sdev_vv n hn, sdev_vv n hn, h, h1]
  rw [show (4 : ℝ) * 1 * (4 * 1) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  ring

theorem part2 (n : ℕ) (hn : 4 ≤ n) (a : ℝ) (ha : a ∈ Set.Icc (-1 : ℝ) 1) (b : ℝ)
    (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    Set.Icc (a * b - Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2)))
      (a * b + Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2))) ⊆ R n a b := by
  intro c hc
  have ha2 : a ^ 2 ≤ 1 := by nlinarith [ha.1, ha.2]
  have hb2 : b ^ 2 ≤ 1 := by nlinarith [hb.1, hb.2]
  have hP : 0 ≤ (1 - a ^ 2) * (1 - b ^ 2) := mul_nonneg (by linarith) (by linarith)
  have hsq := Real.sq_sqrt hP
  have hsn := Real.sqrt_nonneg ((1 - a ^ 2) * (1 - b ^ 2))
  have hcb : (c - a * b) ^ 2 ≤ (1 - a ^ 2) * (1 - b ^ 2) := by
    nlinarith [hc.1, hc.2, mul_nonneg
      (by linarith [hc.2] : 0 ≤ a * b + Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2)) - c)
      (by linarith [hc.1] : 0 ≤ c - a * b + Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2)))]
  have hs := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 - a ^ 2)
  set s := Real.sqrt (1 - a ^ 2) with hs_def
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have u1 : (1 : ℝ) * 1 + 0 * 0 + 0 * 0 = 1 := by norm_num
  have u2 : a * a + s * s + 0 * 0 = 1 := by nlinarith
  rcases lt_or_eq_of_le ha2 with ha1 | ha1
  · have hspos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    set t := (c - a * b) / s with ht
    have ht2 : t ^ 2 ≤ 1 - b ^ 2 := by
      rw [ht, div_pow, hs, div_le_iff₀ (by linarith)]
      nlinarith
    have hw := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 - b ^ 2 - t ^ 2)
    set w := Real.sqrt (1 - b ^ 2 - t ^ 2)
    have u3 : b * b + t * t + w * w = 1 := by nlinarith
    refine ⟨vv n 1 0 0, vv n a s 0, vv n b t w, nonconst_vv n hn _ _ _ u1,
      nonconst_vv n hn _ _ _ u2, nonconst_vv n hn _ _ _ u3, ?_, ?_, ?_⟩
    · rw [cor_vv n hn _ _ _ _ _ _ u1 u2]; ring
    · rw [cor_vv n hn _ _ _ _ _ _ u1 u3]; ring
    · rw [cor_vv n hn _ _ _ _ _ _ u2 u3]
      have : s * t = c - a * b := by rw [ht]; field_simp
      linarith
  · have hs00 : s = 0 := by
      have : s ^ 2 = 0 := by rw [hs, ha1]; ring
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    have hc0 : c = a * b := by
      have : (c - a * b) ^ 2 ≤ 0 := by rw [ha1] at hcb; linarith
      nlinarith [sq_nonneg (c - a * b)]
    have hw := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 - b ^ 2)
    set t := Real.sqrt (1 - b ^ 2)
    have u3 : b * b + t * t + 0 * 0 = 1 := by nlinarith
    refine ⟨vv n 1 0 0, vv n a s 0, vv n b t 0, nonconst_vv n hn _ _ _ u1,
      nonconst_vv n hn _ _ _ u2, nonconst_vv n hn _ _ _ u3, ?_, ?_, ?_⟩
    · rw [cor_vv n hn _ _ _ _ _ _ u1 u2]; ring
    · rw [cor_vv n hn _ _ _ _ _ _ u1 u3]; ring
    · rw [cor_vv n hn _ _ _ _ _ _ u2 u3, hs00, hc0]; ring

end OMA.B129650

open OMA.S_mo_129650 OMA.B129650 in
theorem OMA.solution : type_of% @OMA.S_mo_129650.main := by
  refine ⟨fun n a b => part1 n a b, ?_⟩
  intro n hn a ha b hb
  exact Set.Subset.antisymm (part1 n a b) (part2 n hn a ha b hb)
