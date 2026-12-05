import OMAStatements.S_mo_279369
import Mathlib.Tactic

namespace MO279369

open OMA.S_mo_279369

private def binomQ (y : ℚ) (m : ℕ) : ℚ :=
  (∏ j ∈ Finset.range m, (y - (j : ℚ))) / (m.factorial : ℚ)

private lemma fact_ne_zero (m : ℕ) : (m.factorial : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)

private lemma binomQ_succ (y : ℚ) (m : ℕ) :
    ((m + 1 : ℕ) : ℚ) * binomQ y (m + 1) = (y - (m : ℚ)) * binomQ y m := by
  simp only [binomQ, Finset.prod_range_succ, Nat.factorial_succ]
  have hm : (m.factorial : ℚ) ≠ 0 := fact_ne_zero m
  have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  push_cast
  field_simp

private lemma binomQ_sub_binomQ (z : ℚ) (m : ℕ) :
    binomQ z (m + 1) - binomQ (z - 1) (m + 1) = binomQ (z - 1) m := by
  have h1 : ∏ j ∈ Finset.range (m + 1), (z - (j : ℚ)) =
      z * ∏ j ∈ Finset.range m, (z - 1 - (j : ℚ)) := by
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
    rw [mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    ring
  have h2 : ∏ j ∈ Finset.range (m + 1), (z - 1 - (j : ℚ)) =
      (∏ j ∈ Finset.range m, (z - 1 - (j : ℚ))) * (z - 1 - (m : ℚ)) :=
    Finset.prod_range_succ _ m
  simp only [binomQ, h1, h2, Nat.factorial_succ]
  have hm : (m.factorial : ℚ) ≠ 0 := fact_ne_zero m
  have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  push_cast
  field_simp
  ring

private lemma binomQ_nat (n m : ℕ) : binomQ (n : ℚ) m = (n.choose m : ℚ) := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp [binomQ]
    | succ m =>
      simp only [binomQ, Nat.cast_zero, Nat.choose_zero_succ]
      rw [Finset.prod_range_succ']
      simp
  | succ n ih =>
    cases m with
    | zero => simp [binomQ]
    | succ m =>
      have h := binomQ_sub_binomQ ((n + 1 : ℕ) : ℚ) m
      have hsub : ((n + 1 : ℕ) : ℚ) - 1 = (n : ℚ) := by push_cast; ring
      rw [hsub, ih (m + 1), ih m] at h
      rw [Nat.choose_succ_succ]
      push_cast at h ⊢
      linarith

private lemma binomQ_add (a b : ℚ) (d : ℕ) :
    binomQ (a + b) d = ∑ r ∈ Finset.range (d + 1), binomQ a r * binomQ b (d - r) := by
  induction d with
  | zero => simp [binomQ]
  | succ d ih =>
    have hd1 : ((d + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
    apply mul_left_cancel₀ hd1
    rw [binomQ_succ, ih, Finset.mul_sum]
    have hsplit : ∑ r ∈ Finset.range (d + 1), (a + b - (d : ℚ)) * (binomQ a r * binomQ b (d - r)) =
        (∑ r ∈ Finset.range (d + 1), ((r + 1 : ℕ) : ℚ) * binomQ a (r + 1) * binomQ b (d - r)) +
        (∑ r ∈ Finset.range (d + 1), binomQ a r * (((d - r + 1 : ℕ) : ℚ) * binomQ b (d - r + 1))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      have hrd : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have ha : (a - (r : ℚ)) * binomQ a r = ((r + 1 : ℕ) : ℚ) * binomQ a (r + 1) :=
        (binomQ_succ a r).symm
      have hb : (b - ((d - r : ℕ) : ℚ)) * binomQ b (d - r) =
          ((d - r + 1 : ℕ) : ℚ) * binomQ b (d - r + 1) :=
        (binomQ_succ b (d - r)).symm
      have hcast : (d : ℚ) = (r : ℚ) + ((d - r : ℕ) : ℚ) := by
        exact_mod_cast (Nat.add_sub_of_le hrd).symm
      calc (a + b - (d : ℚ)) * (binomQ a r * binomQ b (d - r))
          = ((a - (r : ℚ)) * binomQ a r) * binomQ b (d - r) +
              binomQ a r * ((b - ((d - r : ℕ) : ℚ)) * binomQ b (d - r)) := by
            rw [hcast]; ring
        _ = ((r + 1 : ℕ) : ℚ) * binomQ a (r + 1) * binomQ b (d - r) +
              binomQ a r * (((d - r + 1 : ℕ) : ℚ) * binomQ b (d - r + 1)) := by
            rw [ha, hb]
    have hs1 : ∑ r ∈ Finset.range (d + 1), ((r + 1 : ℕ) : ℚ) * binomQ a (r + 1) * binomQ b (d - r) =
        ∑ s ∈ Finset.range (d + 2), (s : ℚ) * binomQ a s * binomQ b (d + 1 - s) := by
      symm
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      apply Finset.sum_congr rfl
      intro r _
      have hsub : d + 1 - (r + 1) = d - r := by omega
      rw [hsub]
    have hs2 : ∑ r ∈ Finset.range (d + 1), binomQ a r * (((d - r + 1 : ℕ) : ℚ) * binomQ b (d - r + 1)) =
        ∑ s ∈ Finset.range (d + 2), ((d + 1 - s : ℕ) : ℚ) * (binomQ a s * binomQ b (d + 1 - s)) := by
      symm
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
      apply Finset.sum_congr rfl
      intro s hs
      have hsd : s ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hsub : d + 1 - s = d - s + 1 := by omega
      rw [hsub]
      ring
    rw [hsplit, hs1, hs2, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    have hsd1 : s ≤ d + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hcast : (s : ℚ) + ((d + 1 - s : ℕ) : ℚ) = ((d + 1 : ℕ) : ℚ) := by
      exact_mod_cast Nat.add_sub_of_le hsd1
    calc (s : ℚ) * binomQ a s * binomQ b (d + 1 - s) +
          ((d + 1 - s : ℕ) : ℚ) * (binomQ a s * binomQ b (d + 1 - s))
        = ((s : ℚ) + ((d + 1 - s : ℕ) : ℚ)) * (binomQ a s * binomQ b (d + 1 - s)) := by ring
      _ = ((d + 1 : ℕ) : ℚ) * (binomQ a s * binomQ b (d + 1 - s)) := by rw [hcast]

private lemma binomQ_mul_binomQ (y : ℚ) (d r : ℕ) :
    binomQ y d * binomQ (y - (d : ℚ)) r = ((d + r).choose d : ℚ) * binomQ y (d + r) := by
  simp only [binomQ]
  have hprod : (∏ j ∈ Finset.range d, (y - (j : ℚ))) *
      ∏ j ∈ Finset.range r, (y - (d : ℚ) - (j : ℚ)) =
      ∏ j ∈ Finset.range (d + r), (y - (j : ℚ)) := by
    rw [Finset.prod_range_add]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    push_cast
    ring
  have hfac : ((d + r).choose d : ℚ) * (d.factorial : ℚ) * (r.factorial : ℚ) =
      ((d + r).factorial : ℚ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right d r)
    rw [Nat.add_sub_cancel_left] at h
    exact_mod_cast h
  have hd : (d.factorial : ℚ) ≠ 0 := fact_ne_zero d
  have hr : (r.factorial : ℚ) ≠ 0 := fact_ne_zero r
  have hdr : ((d + r).factorial : ℚ) ≠ 0 := fact_ne_zero (d + r)
  rw [div_mul_div_comm, hprod, mul_div_assoc']
  rw [div_eq_div_iff (mul_ne_zero hd hr) hdr]
  calc (∏ j ∈ Finset.range (d + r), (y - (j : ℚ))) * ((d + r).factorial : ℚ)
      = (∏ j ∈ Finset.range (d + r), (y - (j : ℚ))) *
          (((d + r).choose d : ℚ) * (d.factorial : ℚ) * (r.factorial : ℚ)) := by rw [hfac]
    _ = ((d + r).choose d : ℚ) * (∏ j ∈ Finset.range (d + r), (y - (j : ℚ))) *
          ((d.factorial : ℚ) * (r.factorial : ℚ)) := by ring

private lemma binomQ_sq (y : ℚ) (d : ℕ) :
    (binomQ y d) ^ 2 =
      ∑ r ∈ Finset.range (d + 1), (d.choose r : ℚ) * ((d + r).choose r : ℚ) * binomQ y (d + r) := by
  have hy : y = (y - (d : ℚ)) + (d : ℚ) := by ring
  have hadd : binomQ y d = ∑ r ∈ Finset.range (d + 1), binomQ (y - (d : ℚ)) r * (d.choose r : ℚ) := by
    conv_lhs => rw [hy, binomQ_add]
    apply Finset.sum_congr rfl
    intro r hr
    have hrd : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [binomQ_nat, Nat.choose_symm hrd]
  rw [sq]
  conv_lhs => rhs; rw [hadd]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  have hsymm : (d + r).choose d = (d + r).choose r := by
    rw [← Nat.choose_symm (Nat.le_add_right d r), Nat.add_sub_cancel_left]
  calc binomQ y d * (binomQ (y - (d : ℚ)) r * (d.choose r : ℚ))
      = (d.choose r : ℚ) * (binomQ y d * binomQ (y - (d : ℚ)) r) := by ring
    _ = (d.choose r : ℚ) * (((d + r).choose d : ℚ) * binomQ y (d + r)) := by
          rw [binomQ_mul_binomQ]
    _ = (d.choose r : ℚ) * ((d + r).choose r : ℚ) * binomQ y (d + r) := by
          rw [hsymm]; ring

private lemma finDiff_binomQ (n m : ℕ) (hnm : n ≤ m) (y : ℚ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * (n.choose k : ℚ) * binomQ (y - (k : ℚ)) m =
      binomQ (y - (n : ℚ)) (m - n) := by
  induction n generalizing m y with
  | zero => simp
  | succ n ih =>
    have hm1 : 1 ≤ m := by omega
    have hnm1 : n ≤ m - 1 := by omega
    have hsplit : ∑ k ∈ Finset.range (n + 2),
        (-1 : ℚ) ^ k * ((n + 1).choose k : ℚ) * binomQ (y - (k : ℚ)) m =
        (∑ k ∈ Finset.range (n + 2), (-1 : ℚ) ^ k * (n.choose k : ℚ) * binomQ (y - (k : ℚ)) m) +
        (∑ k ∈ Finset.range (n + 2),
          (-1 : ℚ) ^ k * (if k = 0 then (0 : ℚ) else (n.choose (k - 1) : ℚ)) *
            binomQ (y - (k : ℚ)) m) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      cases k with
      | zero => simp
      | succ k =>
        rw [Nat.choose_succ_succ]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
        push_cast
        ring
    have hs1 : ∑ k ∈ Finset.range (n + 2), (-1 : ℚ) ^ k * (n.choose k : ℚ) * binomQ (y - (k : ℚ)) m =
        ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * (n.choose k : ℚ) * binomQ (y - (k : ℚ)) m := by
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
      simp
    have hs2 : ∑ k ∈ Finset.range (n + 2),
        (-1 : ℚ) ^ k * (if k = 0 then (0 : ℚ) else (n.choose (k - 1) : ℚ)) *
          binomQ (y - (k : ℚ)) m =
        - ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * (n.choose k : ℚ) *
          binomQ (y - 1 - (k : ℚ)) m := by
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, mul_zero, zero_mul, add_zero]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        pow_succ']
      have hcast : y - ((k + 1 : ℕ) : ℚ) = y - 1 - (k : ℚ) := by push_cast; ring
      rw [hcast]
      ring
    rw [hsplit, hs1, hs2, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    have hdiff : ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℚ) ^ k * (n.choose k : ℚ) * binomQ (y - (k : ℚ)) m -
          (-1 : ℚ) ^ k * (n.choose k : ℚ) * binomQ (y - 1 - (k : ℚ)) m) =
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ k * (n.choose k : ℚ) * binomQ (y - 1 - (k : ℚ)) (m - 1) := by
      apply Finset.sum_congr rfl
      intro k _
      have hm_eq : m = (m - 1) + 1 := by omega
      have hsub := binomQ_sub_binomQ (y - (k : ℚ)) (m - 1)
      have hsub2 : y - (k : ℚ) - 1 = y - 1 - (k : ℚ) := by ring
      rw [hsub2] at hsub
      calc (-1 : ℚ) ^ k * (n.choose k : ℚ) * binomQ (y - (k : ℚ)) m -
            (-1 : ℚ) ^ k * (n.choose k : ℚ) * binomQ (y - 1 - (k : ℚ)) m
          = (-1 : ℚ) ^ k * (n.choose k : ℚ) *
              (binomQ (y - (k : ℚ)) ((m - 1) + 1) - binomQ (y - 1 - (k : ℚ)) ((m - 1) + 1)) := by
            conv_lhs => rw [hm_eq]
            ring
        _ = (-1 : ℚ) ^ k * (n.choose k : ℚ) * binomQ (y - 1 - (k : ℚ)) (m - 1) := by
            rw [hsub]
    rw [hdiff]
    have h2 : ∑ k ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ k * (n.choose k : ℚ) * binomQ (y - 1 - (k : ℚ)) (m - 1) =
        binomQ ((y - 1) - (n : ℚ)) ((m - 1) - n) := by
      simpa only [sub_sub] using ih (m - 1) hnm1 (y - 1)
    rw [h2]
    have hy1 : (y - 1) - (n : ℚ) = y - ((n + 1 : ℕ) : ℚ) := by push_cast; ring
    have hm2 : (m - 1) - n = m - (n + 1) := by omega
    rw [hy1, hm2]

private noncomputable def A (m : ℕ) (x : ℚ) : ℚ :=
  ∑ r ∈ Finset.range (m + 1), (m.choose r : ℚ) * ((m + r).choose r : ℚ) * binomQ x (r + 1)

private lemma hookSum_eq (d : ℕ) (hd : 1 ≤ d) (h : ℚ) (hh : h ≠ 0) :
    hookSum d h = h ^ (d + 1) * ((d - 1).factorial : ℚ) * A d h⁻¹ := by
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac0 : (d.factorial : ℚ) ≠ 0 := fact_ne_zero d
  have hhpow : h ^ (d - 1) ≠ 0 := pow_ne_zero (d - 1) hh
  have hprod_eq : ∀ k : ℕ, ∏ i ∈ Finset.range d, (1 + ((i : ℚ) - (k : ℚ)) * h) ^ 2 =
      h ^ (2 * d) * (d.factorial : ℚ) ^ 2 * (binomQ (h⁻¹ + ((d - 1 : ℕ) : ℚ) - (k : ℚ)) d) ^ 2 := by
    intro k
    rw [Finset.prod_pow]
    have hlin : ∏ i ∈ Finset.range d, (1 + ((i : ℚ) - (k : ℚ)) * h) =
        h ^ d * (d.factorial : ℚ) * binomQ (h⁻¹ + ((d - 1 : ℕ) : ℚ) - (k : ℚ)) d := by
      have h1 : ∏ i ∈ Finset.range d, (1 + ((i : ℚ) - (k : ℚ)) * h) =
          ∏ i ∈ Finset.range d, (h * (h⁻¹ + (i : ℚ) - (k : ℚ))) := by
        apply Finset.prod_congr rfl
        intro i _
        field_simp
        ring
      rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      have h2 : ∏ i ∈ Finset.range d, (h⁻¹ + (i : ℚ) - (k : ℚ)) =
          ∏ j ∈ Finset.range d, (h⁻¹ + ((d - 1 : ℕ) : ℚ) - (k : ℚ) - (j : ℚ)) := by
        rw [← Finset.prod_range_reflect (fun i => h⁻¹ + (i : ℚ) - (k : ℚ)) d]
        apply Finset.prod_congr rfl
        intro j hj
        have hjd : j ≤ d - 1 := by
          have := Finset.mem_range.mp hj
          omega
        have hcast : ((d - 1 - j : ℕ) : ℚ) = ((d - 1 : ℕ) : ℚ) - (j : ℚ) := by
          have hq : ((d - 1 - j + j : ℕ) : ℚ) = ((d - 1 : ℕ) : ℚ) := by
            rw [Nat.sub_add_cancel hjd]
          push_cast at hq
          linarith
        rw [hcast]
        ring
      rw [h2]
      simp only [binomQ]
      field_simp
    rw [hlin, mul_pow, mul_pow, ← pow_mul]
    ring
  have hsum_eq : ∑ k ∈ Finset.range d, (-1 : ℚ) ^ k * ((d - 1).choose k : ℚ) *
      ∏ i ∈ Finset.range d, (1 + ((i : ℚ) - (k : ℚ)) * h) ^ 2 =
      h ^ (2 * d) * (d.factorial : ℚ) ^ 2 * A d h⁻¹ := by
    have hinner : ∀ k : ℕ, (-1 : ℚ) ^ k * ((d - 1).choose k : ℚ) *
        ∏ i ∈ Finset.range d, (1 + ((i : ℚ) - (k : ℚ)) * h) ^ 2 =
        h ^ (2 * d) * (d.factorial : ℚ) ^ 2 *
          ((-1 : ℚ) ^ k * ((d - 1).choose k : ℚ) *
            (binomQ (h⁻¹ + ((d - 1 : ℕ) : ℚ) - (k : ℚ)) d) ^ 2) := by
      intro k
      rw [hprod_eq k]
      ring
    simp_rw [hinner, ← Finset.mul_sum]
    congr 1
    have hsq_sum : ∑ k ∈ Finset.range d, (-1 : ℚ) ^ k * ((d - 1).choose k : ℚ) *
        (binomQ (h⁻¹ + ((d - 1 : ℕ) : ℚ) - (k : ℚ)) d) ^ 2 =
        ∑ k ∈ Finset.range ((d - 1) + 1), (-1 : ℚ) ^ k * ((d - 1).choose k : ℚ) *
          ∑ r ∈ Finset.range (d + 1), (d.choose r : ℚ) * ((d + r).choose r : ℚ) *
            binomQ (h⁻¹ + ((d - 1 : ℕ) : ℚ) - (k : ℚ)) (d + r) := by
      have hd_eq : d = (d - 1) + 1 := by omega
      conv_lhs => rw [hd_eq]
      apply Finset.sum_congr rfl
      intro k _
      rw [binomQ_sq]
      rw [← hd_eq]
    rw [hsq_sum]
    have hpull : ∀ k ∈ Finset.range ((d - 1) + 1),
        (-1 : ℚ) ^ k * ((d - 1).choose k : ℚ) *
          ∑ r ∈ Finset.range (d + 1), (d.choose r : ℚ) * ((d + r).choose r : ℚ) *
            binomQ (h⁻¹ + ((d - 1 : ℕ) : ℚ) - (k : ℚ)) (d + r) =
        ∑ r ∈ Finset.range (d + 1),
          (d.choose r : ℚ) * ((d + r).choose r : ℚ) *
            ((-1 : ℚ) ^ k * ((d - 1).choose k : ℚ) *
              binomQ (h⁻¹ + ((d - 1 : ℕ) : ℚ) - (k : ℚ)) (d + r)) := by
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    rw [Finset.sum_congr rfl hpull, Finset.sum_comm]
    simp only [A]
    apply Finset.sum_congr rfl
    intro r _
    rw [← Finset.mul_sum]
    congr 1
    have hfd := finDiff_binomQ (d - 1) (d + r) (by omega) (h⁻¹ + ((d - 1 : ℕ) : ℚ))
    have hy : h⁻¹ + ((d - 1 : ℕ) : ℚ) - ((d - 1 : ℕ) : ℚ) = h⁻¹ := by ring
    have hm : (d + r) - (d - 1) = r + 1 := by omega
    rw [hy, hm] at hfd
    exact hfd
  unfold hookSum
  rw [hsum_eq]
  have hfac_rel : (d.factorial : ℚ) = (d : ℚ) * ((d - 1).factorial : ℚ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : d ≠ 0)).symm
  have hpow_rel : h ^ (2 * d) = h ^ (d + 1) * h ^ (d - 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hfac_rel, hpow_rel]
  have hdm1fac : ((d - 1).factorial : ℚ) ≠ 0 := fact_ne_zero (d - 1)
  field_simp

private lemma choose_eq_fact_div (n k : ℕ) (hk : k ≤ n) :
    (n.choose k : ℚ) = (n.factorial : ℚ) / ((k.factorial : ℚ) * ((n - k).factorial : ℚ)) := by
  have h := Nat.choose_mul_factorial_mul_factorial hk
  have hq : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast h
  have hk0 : (k.factorial : ℚ) ≠ 0 := fact_ne_zero k
  have hnk0 : ((n - k).factorial : ℚ) ≠ 0 := fact_ne_zero (n - k)
  rw [eq_div_iff (mul_ne_zero hk0 hnk0)]
  linarith

private lemma fact_one_step (n : ℕ) (hn : 1 ≤ n) :
    (n.factorial : ℚ) = (n : ℚ) * ((n - 1).factorial : ℚ) := by
  exact_mod_cast (Nat.mul_factorial_pred (n := n) (by omega)).symm

private lemma fact_two_step (n : ℕ) (hn : 2 ≤ n) :
    (n.factorial : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n - 2).factorial : ℚ) := by
  have e1 : n.factorial = n * (n - 1).factorial :=
    (Nat.mul_factorial_pred (n := n) (by omega)).symm
  have e2 : (n - 1).factorial = (n - 1) * (n - 2).factorial := by
    have := (Nat.mul_factorial_pred (n := n - 1) (by omega)).symm
    rwa [show n - 1 - 1 = n - 2 by omega] at this
  have c1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  rw [e1, e2, Nat.cast_mul, Nat.cast_mul, c1]; ring

private lemma coeff_dm1_alg (dq F1 F2 : ℚ) (hd : dq ≠ 0) (hd1 : dq - 1 ≠ 0)
    (hF1 : F1 ≠ 0) (hF2 : F2 ≠ 0) :
    dq * (dq + 1) * dq *
        (((2 * dq - 1) * (2 * dq - 2) * F2) / (((dq - 1) * F1) * (dq * ((dq - 1) * F1)))) =
      2 * (2 * dq - 1) * dq *
        (((2 * dq - 2) * F2) / (((dq - 1) * F1) * ((dq - 1) * F1)) +
          (dq - 1) * (F2 / (F1 * ((dq - 1) * F1)))) := by
  field_simp
  ring

private lemma coeff_gen_alg (dq rq F1 F2 F3 F4 : ℚ)
    (_hd : dq ≠ 0) (hd1 : dq - 1 ≠ 0) (hr : rq ≠ 0)
    (hdr : dq - rq ≠ 0) (hd1r : dq - 1 - rq ≠ 0)
    (hF1 : F1 ≠ 0) (hF2 : F2 ≠ 0) (hF3 : F3 ≠ 0) (hF4 : F4 ≠ 0) :
    dq * (dq + 1) *
        ((dq * (dq - 1) * F1) / ((rq * F3) * ((dq - rq) * (dq - 1 - rq) * F2))) *
        (((dq + rq) * (dq + rq - 1) * F4) / ((rq * F3) * (dq * (dq - 1) * F1))) -
      (dq - 1) * (dq - 2) *
        (F1 / ((rq * F3) * F2)) *
        (F4 / ((rq * F3) * F1)) =
    2 * (2 * dq - 1) * (rq + 1) *
      ((((dq - 1) * F1) / ((rq * F3) * ((dq - 1 - rq) * F2))) *
        (((dq + rq - 1) * F4) / ((rq * F3) * ((dq - 1) * F1))) +
       (((dq - 1) * F1) / (F3 * ((dq - rq) * (dq - 1 - rq) * F2))) *
        (F4 / (F3 * ((dq - 1) * F1)))) := by
  field_simp
  ring

private lemma coeff_zero (d : ℕ) (hd : 3 ≤ d) :
    ((d * (d + 1) : ℕ) : ℚ) * (d.choose 0 : ℚ) * ((d + 0).choose 0 : ℚ) -
      (((d - 1) * (d - 2) : ℕ) : ℚ) * ((d - 2).choose 0 : ℚ) * ((d - 2 + 0).choose 0 : ℚ) =
    2 * (2 * (d : ℚ) - 1) * ((0 + 1 : ℕ) : ℚ) *
      (((d - 1).choose 0 : ℚ) * ((d - 1 + 0).choose 0 : ℚ) + (0 : ℚ)) := by
  simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero]
  have hd2 : ((d - 1 : ℕ) : ℚ) = (d : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hd3 : ((d - 2 : ℕ) : ℚ) = (d : ℚ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  push_cast
  rw [hd2, hd3]
  ring

private lemma coeff_d (d : ℕ) (hd : 3 ≤ d) :
    ((d * (d + 1) : ℕ) : ℚ) * (d.choose d : ℚ) * ((d + d).choose d : ℚ) -
      (((d - 1) * (d - 2) : ℕ) : ℚ) * ((d - 2).choose d : ℚ) * ((d - 2 + d).choose d : ℚ) =
    2 * (2 * (d : ℚ) - 1) * ((d + 1 : ℕ) : ℚ) *
      (((d - 1).choose d : ℚ) * ((d - 1 + d).choose d : ℚ) +
        ((d - 1).choose (d - 1) : ℚ) * ((d - 2 + d).choose (d - 1) : ℚ)) := by
  have h1 : (d - 2).choose d = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have h2 : (d - 1).choose d = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have h3 : (d - 1).choose (d - 1) = 1 := Nat.choose_self _
  have h4 : d.choose d = 1 := Nat.choose_self _
  simp only [h1, h2, h3, h4, Nat.cast_zero, Nat.cast_one, mul_zero,
    zero_mul, sub_zero, zero_add, one_mul]
  have hadd1 : d - 2 + d = 2 * d - 2 := by omega
  have hadd2 : d + d = 2 * d := by omega
  rw [hadd1, hadd2]
  rw [choose_eq_fact_div (2 * d) d (by omega),
      choose_eq_fact_div (2 * d - 2) (d - 1) (by omega)]
  have hsub1 : 2 * d - d = d := by omega
  have hsub2 : 2 * d - 2 - (d - 1) = d - 1 := by omega
  rw [hsub1, hsub2]
  have hf2d : ((2 * d).factorial : ℚ) =
      (2 * (d : ℚ)) * (2 * (d : ℚ) - 1) * ((2 * d - 2).factorial : ℚ) := by
    have h := fact_two_step (2 * d) (by omega)
    rw [Nat.cast_mul] at h
    exact h
  have hfd : (d.factorial : ℚ) = (d : ℚ) * ((d - 1).factorial : ℚ) :=
    fact_one_step d (by omega)
  have hfdm1_ne : ((d - 1).factorial : ℚ) ≠ 0 := fact_ne_zero (d - 1)
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hf2d, hfd]
  push_cast
  field_simp

private lemma coeff_dm1 (d : ℕ) (hd : 3 ≤ d) :
    ((d * (d + 1) : ℕ) : ℚ) * (d.choose (d - 1) : ℚ) * ((d + (d - 1)).choose (d - 1) : ℚ) -
      (((d - 1) * (d - 2) : ℕ) : ℚ) * ((d - 2).choose (d - 1) : ℚ) *
        ((d - 2 + (d - 1)).choose (d - 1) : ℚ) =
    2 * (2 * (d : ℚ) - 1) * ((d - 1 + 1 : ℕ) : ℚ) *
      (((d - 1).choose (d - 1) : ℚ) * ((d - 1 + (d - 1)).choose (d - 1) : ℚ) +
        ((d - 1).choose (d - 1 - 1) : ℚ) * ((d - 2 + (d - 1)).choose (d - 1 - 1) : ℚ)) := by
  have h1 : (d - 2).choose (d - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have hc_d : d.choose (d - 1) = d := by
    rw [← Nat.choose_symm (by omega), Nat.sub_sub_self (by omega), Nat.choose_one_right]
  have hc_dm1 : (d - 1).choose (d - 1) = 1 := Nat.choose_self _
  have hc_dm2 : (d - 1).choose (d - 1 - 1) = d - 1 := by
    rw [← Nat.choose_symm (by omega), show d - 1 - (d - 1 - 1) = 1 by omega, Nat.choose_one_right]
  simp only [h1, hc_d, hc_dm1, hc_dm2, Nat.cast_zero, Nat.cast_one,
    mul_zero, zero_mul, sub_zero, one_mul]
  rw [choose_eq_fact_div (d + (d - 1)) (d - 1) (by omega),
      choose_eq_fact_div (d - 1 + (d - 1)) (d - 1) (by omega),
      choose_eq_fact_div (d - 2 + (d - 1)) (d - 1 - 1) (by omega)]
  have s2 : d + (d - 1) - (d - 1) = d := by omega
  have s4 : d - 1 + (d - 1) - (d - 1) = d - 1 := by omega
  have s6 : d - 2 + (d - 1) - (d - 1 - 1) = d - 1 := by omega
  have s7 : d - 1 - 1 = d - 2 := by omega
  have s8 : d + (d - 1) = 2 * d - 1 := by omega
  have s9 : d - 1 + (d - 1) = 2 * d - 2 := by omega
  have s10 : d - 2 + (d - 1) = 2 * d - 3 := by omega
  rw [s2, s4, s6, s7, s8, s9, s10]
  have c_2dm1 : ((2 * d - 1 : ℕ) : ℚ) = 2 * (d : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
  have c_2dm2 : ((2 * d - 2 : ℕ) : ℚ) = 2 * (d : ℚ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
  have f1 : ((2 * d - 1).factorial : ℚ) =
      (2 * (d : ℚ) - 1) * (2 * (d : ℚ) - 2) * ((2 * d - 3).factorial : ℚ) := by
    have h := fact_two_step (2 * d - 1) (by omega)
    rw [show 2 * d - 1 - 2 = 2 * d - 3 by omega, c_2dm1] at h
    rw [h]; ring
  have f2 : ((2 * d - 2).factorial : ℚ) =
      (2 * (d : ℚ) - 2) * ((2 * d - 3).factorial : ℚ) := by
    have h := fact_one_step (2 * d - 2) (by omega)
    rw [show 2 * d - 2 - 1 = 2 * d - 3 by omega, c_2dm2] at h
    exact h
  have c_dm1 : ((d - 1 : ℕ) : ℚ) = (d : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have fd : (d.factorial : ℚ) = (d : ℚ) * ((d - 1).factorial : ℚ) :=
    fact_one_step d (by omega)
  have fdm1 : ((d - 1).factorial : ℚ) = ((d : ℚ) - 1) * ((d - 2).factorial : ℚ) := by
    have h := fact_one_step (d - 1) (by omega)
    rw [show d - 1 - 1 = d - 2 by omega, c_dm1] at h
    exact h
  have c_dm1p1 : ((d - 1 + 1 : ℕ) : ℚ) = (d : ℚ) := by rw [show d - 1 + 1 = d by omega]
  have hc1 : ((d * (d + 1) : ℕ) : ℚ) = (d : ℚ) * ((d : ℚ) + 1) := by push_cast; ring
  have hdm2_ne : ((d - 2).factorial : ℚ) ≠ 0 := fact_ne_zero (d - 2)
  have h2dm3_ne : ((2 * d - 3).factorial : ℚ) ≠ 0 := fact_ne_zero (2 * d - 3)
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdm1_ne : (d : ℚ) - 1 ≠ 0 := by
    intro h0
    have : d = 1 := Nat.cast_injective (sub_eq_zero.mp h0)
    omega
  rw [f1, f2, fd, fdm1, c_dm1, c_dm1p1, hc1]
  exact coeff_dm1_alg (d : ℚ) ((d - 2).factorial : ℚ) ((2 * d - 3).factorial : ℚ)
    hd_ne hdm1_ne hdm2_ne h2dm3_ne

private lemma coeff_gen (d r : ℕ) (hd : 3 ≤ d) (hr1 : 1 ≤ r) (hrle : r ≤ d - 2) :
    ((d * (d + 1) : ℕ) : ℚ) * (d.choose r : ℚ) * ((d + r).choose r : ℚ) -
      (((d - 1) * (d - 2) : ℕ) : ℚ) * ((d - 2).choose r : ℚ) * ((d - 2 + r).choose r : ℚ) =
    2 * (2 * (d : ℚ) - 1) * ((r + 1 : ℕ) : ℚ) *
      (((d - 1).choose r : ℚ) * ((d - 1 + r).choose r : ℚ) +
        ((d - 1).choose (r - 1) : ℚ) * ((d - 2 + r).choose (r - 1) : ℚ)) := by
  rw [choose_eq_fact_div d r (by omega),
      choose_eq_fact_div (d + r) r (by omega),
      choose_eq_fact_div (d - 2) r (by omega),
      choose_eq_fact_div (d - 2 + r) r (by omega),
      choose_eq_fact_div (d - 1) r (by omega),
      choose_eq_fact_div (d - 1 + r) r (by omega),
      choose_eq_fact_div (d - 1) (r - 1) (by omega),
      choose_eq_fact_div (d - 2 + r) (r - 1) (by omega)]
  have s1 : d + r - r = d := by omega
  have s2 : d - 2 + r - r = d - 2 := by omega
  have s3 : d - 1 + r - r = d - 1 := by omega
  have s4 : d - 1 - (r - 1) = d - r := by omega
  have s5 : d - 2 + r - (r - 1) = d - 1 := by omega
  rw [s1, s2, s3, s4, s5]
  have cdm1 : ((d - 1 : ℕ) : ℚ) = (d : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have cdm2 : ((d - 2 : ℕ) : ℚ) = (d : ℚ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have cdr : ((d - r : ℕ) : ℚ) = (d : ℚ) - (r : ℚ) := Nat.cast_sub (by omega)
  have cdm1r : ((d - 1 - r : ℕ) : ℚ) = (d : ℚ) - 1 - (r : ℚ) := by
    rw [Nat.cast_sub (by omega), cdm1]
  have cdm1pr : ((d - 1 + r : ℕ) : ℚ) = (d : ℚ) + (r : ℚ) - 1 := by
    rw [Nat.cast_add, cdm1]; ring
  have fd : (d.factorial : ℚ) = (d : ℚ) * ((d : ℚ) - 1) * ((d - 2).factorial : ℚ) :=
    fact_two_step d (by omega)
  have fdm1 : ((d - 1).factorial : ℚ) = ((d : ℚ) - 1) * ((d - 2).factorial : ℚ) := by
    rw [fact_one_step (d - 1) (by omega), show d - 1 - 1 = d - 2 by omega, cdm1]
  have fdr : ((d - r).factorial : ℚ) =
      ((d : ℚ) - (r : ℚ)) * ((d : ℚ) - 1 - (r : ℚ)) * ((d - 2 - r).factorial : ℚ) := by
    have h := fact_two_step (d - r) (by omega)
    rw [show d - r - 2 = d - 2 - r by omega, cdr] at h
    rw [h]; ring
  have fdm1r : ((d - 1 - r).factorial : ℚ) =
      ((d : ℚ) - 1 - (r : ℚ)) * ((d - 2 - r).factorial : ℚ) := by
    have h := fact_one_step (d - 1 - r) (by omega)
    rw [show d - 1 - r - 1 = d - 2 - r by omega, cdm1r] at h
    exact h
  have fr : (r.factorial : ℚ) = (r : ℚ) * ((r - 1).factorial : ℚ) :=
    fact_one_step r hr1
  have fapr : ((d + r).factorial : ℚ) =
      ((d : ℚ) + (r : ℚ)) * ((d : ℚ) + (r : ℚ) - 1) * ((d - 2 + r).factorial : ℚ) := by
    have h := fact_two_step (d + r) (by omega)
    rw [show d + r - 2 = d - 2 + r by omega, Nat.cast_add] at h
    exact h
  have fdm1pr : ((d - 1 + r).factorial : ℚ) =
      ((d : ℚ) + (r : ℚ) - 1) * ((d - 2 + r).factorial : ℚ) := by
    have h := fact_one_step (d - 1 + r) (by omega)
    rw [show d - 1 + r - 1 = d - 2 + r by omega, cdm1pr] at h
    exact h
  have hdm2_ne : ((d - 2).factorial : ℚ) ≠ 0 := fact_ne_zero (d - 2)
  have hdm2r_ne : ((d - 2 - r).factorial : ℚ) ≠ 0 := fact_ne_zero (d - 2 - r)
  have hrm1_ne : ((r - 1).factorial : ℚ) ≠ 0 := fact_ne_zero (r - 1)
  have hdm2pr_ne : ((d - 2 + r).factorial : ℚ) ≠ 0 := fact_ne_zero (d - 2 + r)
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdm1_ne : (d : ℚ) - 1 ≠ 0 := by
    intro h0
    have : d = 1 := Nat.cast_injective (sub_eq_zero.mp h0)
    omega
  have hr_ne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdr_ne : (d : ℚ) - (r : ℚ) ≠ 0 := by
    intro h0
    have : d = r := Nat.cast_injective (sub_eq_zero.mp h0)
    omega
  have hdm1r_ne : (d : ℚ) - 1 - (r : ℚ) ≠ 0 := by
    intro h0
    have : (d : ℚ) = (r + 1 : ℕ) := by push_cast; linarith
    have : d = r + 1 := Nat.cast_injective this
    omega
  have hcast1 : ((d * (d + 1) : ℕ) : ℚ) = (d : ℚ) * ((d : ℚ) + 1) := by push_cast; ring
  have hcast2 : (((d - 1) * (d - 2) : ℕ) : ℚ) = ((d : ℚ) - 1) * ((d : ℚ) - 2) := by
    push_cast; rw [cdm1, cdm2]
  have hcast3 : ((r + 1 : ℕ) : ℚ) = (r : ℚ) + 1 := by push_cast; ring
  rw [fd, fdm1, fdr, fdm1r, fr, fapr, fdm1pr, hcast1, hcast2, hcast3]
  exact coeff_gen_alg (d : ℚ) (r : ℚ) ((d - 2).factorial : ℚ)
    ((d - 2 - r).factorial : ℚ) ((r - 1).factorial : ℚ) ((d - 2 + r).factorial : ℚ)
    hd_ne hdm1_ne hr_ne hdr_ne hdm1r_ne hdm2_ne hdm2r_ne hrm1_ne hdm2pr_ne

private lemma coeff_identity (d r : ℕ) (hd : 3 ≤ d) (hr : r ≤ d) :
    ((d * (d + 1) : ℕ) : ℚ) * (d.choose r : ℚ) * ((d + r).choose r : ℚ) -
      (((d - 1) * (d - 2) : ℕ) : ℚ) * ((d - 2).choose r : ℚ) * ((d - 2 + r).choose r : ℚ) =
    2 * (2 * (d : ℚ) - 1) * ((r + 1 : ℕ) : ℚ) *
      (((d - 1).choose r : ℚ) * ((d - 1 + r).choose r : ℚ) +
        (if r = 0 then (0 : ℚ) else ((d - 1).choose (r - 1) : ℚ) * ((d - 2 + r).choose (r - 1) : ℚ))) := by
  by_cases hr0 : r = 0
  · subst r; simpa only [↓reduceIte] using coeff_zero d hd
  · by_cases hrd : r = d
    · subst r; simpa only [hr0, ↓reduceIte] using coeff_d d hd
    · by_cases hrd1 : r = d - 1
      · subst r; simpa only [hr0, ↓reduceIte] using coeff_dm1 d hd
      · simp only [hr0, ↓reduceIte]
        exact coeff_gen d r hd (Nat.pos_of_ne_zero hr0) (by omega)

private lemma A_rec (d : ℕ) (hd : 3 ≤ d) (x : ℚ) :
    ((d * (d + 1) : ℕ) : ℚ) * A d x =
      2 * (2 * (d : ℚ) - 1) * x * A (d - 1) x + (((d - 1) * (d - 2) : ℕ) : ℚ) * A (d - 2) x := by
  have hx_absorb : ∀ s : ℕ, x * binomQ x (s + 1) =
      ((s + 2 : ℕ) : ℚ) * binomQ x (s + 2) + ((s + 1 : ℕ) : ℚ) * binomQ x (s + 1) := by
    intro s
    have h := binomQ_succ x (s + 1)
    push_cast at h ⊢
    linarith
  have hRHS1 : x * A (d - 1) x =
      ∑ r ∈ Finset.range (d + 1),
        ((r + 1 : ℕ) : ℚ) *
          (((d - 1).choose r : ℚ) * ((d - 1 + r).choose r : ℚ) +
            (if r = 0 then (0 : ℚ) else ((d - 1).choose (r - 1) : ℚ) * ((d - 2 + r).choose (r - 1) : ℚ))) *
          binomQ x (r + 1) := by
    simp only [A, Finset.mul_sum]
    have h1 : ∑ s ∈ Finset.range (d - 1 + 1),
        x * ((d - 1).choose s : ℚ) * ((d - 1 + s).choose s : ℚ) * binomQ x (s + 1) =
        (∑ s ∈ Finset.range (d - 1 + 1),
          ((s + 2 : ℕ) : ℚ) * ((d - 1).choose s : ℚ) * ((d - 1 + s).choose s : ℚ) * binomQ x (s + 2)) +
        (∑ s ∈ Finset.range (d - 1 + 1),
          ((s + 1 : ℕ) : ℚ) * ((d - 1).choose s : ℚ) * ((d - 1 + s).choose s : ℚ) * binomQ x (s + 1)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      calc x * ((d - 1).choose s : ℚ) * ((d - 1 + s).choose s : ℚ) * binomQ x (s + 1)
          = ((d - 1).choose s : ℚ) * ((d - 1 + s).choose s : ℚ) * (x * binomQ x (s + 1)) := by ring
        _ = ((d - 1).choose s : ℚ) * ((d - 1 + s).choose s : ℚ) *
              (((s + 2 : ℕ) : ℚ) * binomQ x (s + 2) + ((s + 1 : ℕ) : ℚ) * binomQ x (s + 1)) := by
            rw [hx_absorb]
        _ = ((s + 2 : ℕ) : ℚ) * ((d - 1).choose s : ℚ) * ((d - 1 + s).choose s : ℚ) * binomQ x (s + 2) +
              ((s + 1 : ℕ) : ℚ) * ((d - 1).choose s : ℚ) * ((d - 1 + s).choose s : ℚ) * binomQ x (s + 1) := by
            ring
    have hd_eq : d - 1 + 1 = d := by omega
    rw [hd_eq] at h1
    have hshift : ∑ s ∈ Finset.range d,
        ((s + 2 : ℕ) : ℚ) * ((d - 1).choose s : ℚ) * ((d - 1 + s).choose s : ℚ) * binomQ x (s + 2) =
        ∑ r ∈ Finset.range (d + 1),
          ((r + 1 : ℕ) : ℚ) *
            (if r = 0 then (0 : ℚ) else ((d - 1).choose (r - 1) : ℚ) * ((d - 2 + r).choose (r - 1) : ℚ)) *
            binomQ x (r + 1) := by
      symm
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, mul_zero, zero_mul, add_zero]
      apply Finset.sum_congr rfl
      intro s _
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hs2 : d - 2 + (s + 1) = d - 1 + s := by omega
      rw [hs2]
      ring
    have hext : ∑ s ∈ Finset.range d,
        ((s + 1 : ℕ) : ℚ) * ((d - 1).choose s : ℚ) * ((d - 1 + s).choose s : ℚ) * binomQ x (s + 1) =
        ∑ r ∈ Finset.range (d + 1),
          ((r + 1 : ℕ) : ℚ) * ((d - 1).choose r : ℚ) * ((d - 1 + r).choose r : ℚ) * binomQ x (r + 1) := by
      symm
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega)]
      simp
    have h1' : ∑ s ∈ Finset.range d,
        x * (((d - 1).choose s : ℚ) * ((d - 1 + s).choose s : ℚ) * binomQ x (s + 1)) =
        ∑ s ∈ Finset.range d,
          x * ((d - 1).choose s : ℚ) * ((d - 1 + s).choose s : ℚ) * binomQ x (s + 1) := by
      apply Finset.sum_congr rfl
      intro s _
      ring
    rw [hd_eq, h1', h1, hshift, hext, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    ring
  have hAm2 : A (d - 2) x =
      ∑ r ∈ Finset.range (d + 1), ((d - 2).choose r : ℚ) * ((d - 2 + r).choose r : ℚ) * binomQ x (r + 1) := by
    simp only [A]
    have hle : d - 2 + 1 ≤ d + 1 := by omega
    rw [← Finset.sum_subset (Finset.range_mono hle)]
    intro r hr1 hr2
    rw [Finset.mem_range] at hr1 hr2
    have hzero : (d - 2).choose r = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hzero]
  rw [show 2 * (2 * (d : ℚ) - 1) * x * A (d - 1) x = 2 * (2 * (d : ℚ) - 1) * (x * A (d - 1) x) by ring]
  rw [hRHS1, hAm2]
  simp only [A, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  have hrd : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hc := coeff_identity d r hd hrd
  linear_combination (binomQ x (r + 1)) * hc

end MO279369

theorem OMA.solution : type_of% @OMA.S_mo_279369.main := by
  intro d hd h hh
  have hd1 : 1 ≤ d := by omega
  have hd2 : 1 ≤ d - 1 := by omega
  have hd3 : 1 ≤ d - 2 := by omega
  rw [MO279369.hookSum_eq d hd1 h hh,
      MO279369.hookSum_eq (d - 1) hd2 h hh,
      MO279369.hookSum_eq (d - 2) hd3 h hh]
  have hrec := MO279369.A_rec d hd h⁻¹
  have hfac1 : ((d - 1).factorial : ℚ) = ((d : ℚ) - 1) * ((d - 2).factorial : ℚ) := by
    have e := (Nat.mul_factorial_pred (n := d - 1) (by omega)).symm
    rw [show d - 1 - 1 = d - 2 by omega] at e
    have c1 : ((d - 1 : ℕ) : ℚ) = (d : ℚ) - 1 := by
      have hq : ((1 + (d - 1) : ℕ) : ℚ) = (d : ℚ) := by rw [Nat.add_sub_of_le hd1]
      push_cast at hq; linarith
    have eq : ((d - 1).factorial : ℚ) = ((d - 1 : ℕ) : ℚ) * ((d - 2).factorial : ℚ) := by exact_mod_cast e
    rw [eq, c1]
  have hfac2 : ((d - 2).factorial : ℚ) = ((d : ℚ) - 2) * ((d - 3).factorial : ℚ) := by
    have e := (Nat.mul_factorial_pred (n := d - 2) (by omega)).symm
    rw [show d - 2 - 1 = d - 3 by omega] at e
    have c2 : ((d - 2 : ℕ) : ℚ) = (d : ℚ) - 2 := by
      have hq : ((2 + (d - 2) : ℕ) : ℚ) = (d : ℚ) := by rw [Nat.add_sub_of_le (by omega)]
      push_cast at hq; linarith
    have eq : ((d - 2).factorial : ℚ) = ((d - 2 : ℕ) : ℚ) * ((d - 3).factorial : ℚ) := by exact_mod_cast e
    rw [eq, c2]
  have hp1 : h ^ (d + 1) = h * h ^ (d - 1 + 1) := by
    rw [show d - 1 + 1 = d by omega, pow_succ']
  have hp2 : h ^ (d + 1) = h ^ 2 * h ^ (d - 2 + 1) := by
    rw [show d - 2 + 1 = d - 1 by omega, ← pow_add, show 2 + (d - 1) = d + 1 by omega]
  have hcast_lhs : ((d * (d + 1) : ℕ) : ℚ) = (d : ℚ) * ((d : ℚ) + 1) := by push_cast; ring
  have hcast_rhs : (((d - 1) * (d - 2) : ℕ) : ℚ) = ((d : ℚ) - 1) * ((d : ℚ) - 2) := by
    have c1 : ((d - 1 : ℕ) : ℚ) = (d : ℚ) - 1 := by
      have hq : ((1 + (d - 1) : ℕ) : ℚ) = (d : ℚ) := by rw [Nat.add_sub_of_le hd1]
      push_cast at hq; linarith
    have c2 : ((d - 2 : ℕ) : ℚ) = (d : ℚ) - 2 := by
      have hq : ((2 + (d - 2) : ℕ) : ℚ) = (d : ℚ) := by rw [Nat.add_sub_of_le (by omega)]
      push_cast at hq; linarith
    push_cast; rw [c1, c2]
  rw [hcast_lhs, hcast_rhs] at hrec
  calc (d : ℚ) * ((d : ℚ) + 1) * (h ^ (d + 1) * ((d - 1).factorial : ℚ) * MO279369.A d h⁻¹)
      = h ^ (d + 1) * ((d - 1).factorial : ℚ) * ((d : ℚ) * ((d : ℚ) + 1) * MO279369.A d h⁻¹) := by ring
    _ = h ^ (d + 1) * ((d - 1).factorial : ℚ) *
          (2 * (2 * (d : ℚ) - 1) * h⁻¹ * MO279369.A (d - 1) h⁻¹ +
            ((d : ℚ) - 1) * ((d : ℚ) - 2) * MO279369.A (d - 2) h⁻¹) := by rw [hrec]
    _ = h ^ (d + 1) * ((d - 1).factorial : ℚ) * (2 * (2 * (d : ℚ) - 1) * h⁻¹ * MO279369.A (d - 1) h⁻¹) +
          h ^ (d + 1) * ((d - 1).factorial : ℚ) * (((d : ℚ) - 1) * ((d : ℚ) - 2) * MO279369.A (d - 2) h⁻¹) := by
          ring
    _ = ((d : ℚ) - 1) * (4 * (d : ℚ) - 2) *
          (h ^ (d - 1 + 1) * ((d - 2).factorial : ℚ) * MO279369.A (d - 1) h⁻¹) +
          h ^ 2 * ((d : ℚ) - 1) ^ 2 * ((d : ℚ) - 2) ^ 2 *
            (h ^ (d - 2 + 1) * ((d - 3).factorial : ℚ) * MO279369.A (d - 2) h⁻¹) := by
          nth_rw 1 [hp1]
          rw [hp2, hfac1]
          have hhh : h * h⁻¹ = 1 := mul_inv_cancel₀ hh
          have e1 : h * h ^ (d - 1 + 1) * (((d : ℚ) - 1) * ((d - 2).factorial : ℚ)) *
              (2 * (2 * (d : ℚ) - 1) * h⁻¹ * MO279369.A (d - 1) h⁻¹) =
              ((d : ℚ) - 1) * (4 * (d : ℚ) - 2) *
                (h ^ (d - 1 + 1) * ((d - 2).factorial : ℚ) * MO279369.A (d - 1) h⁻¹) := by
            calc h * h ^ (d - 1 + 1) * (((d : ℚ) - 1) * ((d - 2).factorial : ℚ)) *
                  (2 * (2 * (d : ℚ) - 1) * h⁻¹ * MO279369.A (d - 1) h⁻¹)
                = (h * h⁻¹) * (((d : ℚ) - 1) * (4 * (d : ℚ) - 2) *
                    (h ^ (d - 1 + 1) * ((d - 2).factorial : ℚ) * MO279369.A (d - 1) h⁻¹)) := by ring
              _ = ((d : ℚ) - 1) * (4 * (d : ℚ) - 2) *
                    (h ^ (d - 1 + 1) * ((d - 2).factorial : ℚ) * MO279369.A (d - 1) h⁻¹) := by
                  rw [hhh, one_mul]
          have e2 : h ^ 2 * h ^ (d - 2 + 1) *
              (((d : ℚ) - 1) * ((d - 2).factorial : ℚ)) *
              (((d : ℚ) - 1) * ((d : ℚ) - 2) * MO279369.A (d - 2) h⁻¹) =
              h ^ 2 * ((d : ℚ) - 1) ^ 2 * ((d : ℚ) - 2) ^ 2 *
                (h ^ (d - 2 + 1) * ((d - 3).factorial : ℚ) * MO279369.A (d - 2) h⁻¹) := by
            rw [hfac2]; ring
          rw [e1, e2]
