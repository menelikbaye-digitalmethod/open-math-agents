import OMAStatements.S_oeis_a177260
import Mathlib

namespace OMA.S_oeis_a177260_Proof

open Finset

private lemma factorial_mul_dvd {n s t : ℕ} (h : s + 4 * t ≤ n) :
    s.factorial * t.factorial ∣ (n - 3 * t).factorial := by
  have hst : s + t ≤ n - 3 * t := by omega
  have h1 : s.factorial * t.factorial ∣ (s + t).factorial :=
    Nat.factorial_mul_factorial_dvd_factorial_add s t
  have h2 : (s + t).factorial ∣ (n - 3 * t).factorial :=
    Nat.factorial_dvd_factorial hst
  exact dvd_trans h1 h2

private lemma term_cast_eq {n s t : ℕ} (h : s + 4 * t ≤ n) :
    (((n - 3 * t).factorial / (s.factorial * t.factorial) : ℕ) : ℚ) =
      ((n - 3 * t).factorial : ℚ) / ((s.factorial : ℚ) * (t.factorial : ℚ)) := by
  have hdvd : s.factorial * t.factorial ∣ (n - 3 * t).factorial := factorial_mul_dvd h
  have hmul : (n - 3 * t).factorial / (s.factorial * t.factorial) * (s.factorial * t.factorial) =
      (n - 3 * t).factorial := Nat.div_mul_cancel hdvd
  have hpos : ((s.factorial : ℚ) * (t.factorial : ℚ)) ≠ 0 := by positivity
  rw [eq_div_iff hpos]
  exact_mod_cast hmul

private noncomputable def B (n t : ℕ) : ℚ :=
  if 4 * t ≤ n then
    ∑ s ∈ range (n - 4 * t + 1), (-1 : ℚ) ^ s * ((n - 3 * t).factorial : ℚ) / (s.factorial : ℚ)
  else 0

private noncomputable def Q (n : ℕ) : ℚ :=
  ∑ t ∈ range (n / 4 + 1), (-1 : ℚ) ^ t * (((n - 3 * t).choose t : ℕ) : ℚ)

private noncomputable def R (n : ℕ) : ℚ :=
  (-1 : ℚ) ^ n * Q n

private lemma a_eq_sum_B (n : ℕ) :
    (OMA.S_oeis_a177260.a n : ℚ) = ∑ t ∈ range (n / 4 + 1), (-1 : ℚ) ^ t / (t.factorial : ℚ) * B n t := by
  unfold OMA.S_oeis_a177260.a
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  let f : ℕ → ℕ → ℚ := fun s t =>
    if s + 4 * t ≤ n then
      (-1 : ℚ) ^ (s + t) * (((n - 3 * t).factorial : ℚ) / ((s.factorial : ℚ) * (t.factorial : ℚ)))
    else 0
  have hL :
      ∑ s ∈ range (n + 1), ∑ t ∈ range ((n - s) / 4 + 1),
          (-1 : ℚ) ^ (s + t) * (((n - 3 * t).factorial / (s.factorial * t.factorial) : ℕ) : ℚ) =
        ∑ s ∈ range (n + 1), ∑ t ∈ range (n / 4 + 1), f s t := by
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsn : s ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
    have hsub : range ((n - s) / 4 + 1) ⊆ range (n / 4 + 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun t ht => ?_
      have hst : s + 4 * t ≤ n := by have := Finset.mem_range.mp ht; omega
      simp only [f, if_pos hst, term_cast_eq hst]
    · intro t ht1 ht2
      have hgt : ¬ (s + 4 * t ≤ n) := by
        simp only [Finset.mem_range] at ht1 ht2
        omega
      simp only [f, if_neg hgt]
  have hR :
      ∑ t ∈ range (n / 4 + 1), (-1 : ℚ) ^ t / (t.factorial : ℚ) * B n t =
        ∑ t ∈ range (n / 4 + 1), ∑ s ∈ range (n + 1), f s t := by
    refine Finset.sum_congr rfl fun t ht => ?_
    have htn : 4 * t ≤ n := by have := Finset.mem_range.mp ht; omega
    unfold B
    rw [if_pos htn, Finset.mul_sum]
    have hsub : range (n - 4 * t + 1) ⊆ range (n + 1) := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun s hs => ?_
      have hst : s + 4 * t ≤ n := by have := Finset.mem_range.mp hs; omega
      simp only [f, if_pos hst, pow_add]
      ring
    · intro s hs1 hs2
      have hgt : ¬ (s + 4 * t ≤ n) := by
        simp only [Finset.mem_range] at hs1 hs2
        omega
      simp only [f, if_neg hgt]
  rw [hL, hR, Finset.sum_comm]

private lemma B_rec {n t : ℕ} (hn : 1 ≤ n) (ht : 4 * t ≤ n) :
    B n t = ((n : ℚ) - 3 * (t : ℚ)) * B (n - 1) t +
      (-1 : ℚ) ^ n * ((n - 3 * t).factorial : ℚ) / ((n - 4 * t).factorial : ℚ) := by
  have hsign : (-1 : ℚ) ^ (n - 4 * t) = (-1 : ℚ) ^ n := by
    have h4 : (n - 4 * t) + 4 * t = n := Nat.sub_add_cancel ht
    calc (-1 : ℚ) ^ (n - 4 * t)
        = (-1 : ℚ) ^ (n - 4 * t) * ((-1 : ℚ) ^ 4) ^ t := by norm_num
      _ = (-1 : ℚ) ^ ((n - 4 * t) + 4 * t) := by rw [← pow_mul, ← pow_add]
      _ = (-1 : ℚ) ^ n := by rw [h4]
  by_cases hlt : 4 * t ≤ n - 1
  · unfold B
    rw [if_pos ht, if_pos hlt]
    have hsub1 : n - 4 * t = (n - 1 - 4 * t) + 1 := by omega
    have hfac : ((n - 3 * t).factorial : ℚ) =
        ((n : ℚ) - 3 * (t : ℚ)) * ((n - 1 - 3 * t).factorial : ℚ) := by
      have hnat : n - 3 * t = (n - 1 - 3 * t) + 1 := by omega
      have hf : (n - 3 * t).factorial = (n - 3 * t) * (n - 1 - 3 * t).factorial := by
        conv_lhs => rw [hnat]
        rw [Nat.factorial_succ, ← hnat]
      have hcast : ((n - 3 * t : ℕ) : ℚ) = (n : ℚ) - 3 * (t : ℚ) := by
        rw [Nat.cast_sub (by omega : 3 * t ≤ n), Nat.cast_mul, Nat.cast_ofNat]
      have hq : ((n - 3 * t).factorial : ℚ) = ((n - 3 * t : ℕ) : ℚ) * ((n - 1 - 3 * t).factorial : ℚ) := by
        exact_mod_cast hf
      rw [hq, hcast]
    rw [hsub1, Finset.sum_range_succ, Finset.mul_sum]
    have hsum_eq :
        ∑ s ∈ range (n - 1 - 4 * t + 1),
            (-1 : ℚ) ^ s * ((n - 3 * t).factorial : ℚ) / (s.factorial : ℚ) =
          ∑ s ∈ range (n - 1 - 4 * t + 1),
            ((n : ℚ) - 3 * (t : ℚ)) *
              ((-1 : ℚ) ^ s * ((n - 1 - 3 * t).factorial : ℚ) / (s.factorial : ℚ)) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hfac]
      ring
    rw [hsum_eq, ← hsub1, hsign]
  · have heq : n = 4 * t := by omega
    unfold B
    rw [if_pos ht, if_neg hlt, mul_zero, zero_add]
    have hsub0 : n - 4 * t = 0 := by omega
    have hsign4 : (-1 : ℚ) ^ n = 1 := by
      rw [heq, pow_mul]; norm_num
    rw [hsub0, hsign4]
    simp

private lemma B_shift {n u : ℕ} (hn : 4 ≤ n) (hu : 4 * u ≤ n - 4) :
    B (n - 1) (u + 1) =
      B (n - 4) u -
        (-1 : ℚ) ^ (n - 4) * ((n - 4 - 3 * u).factorial : ℚ) / ((n - 4 - 4 * u).factorial : ℚ) := by
  have hsign : (-1 : ℚ) ^ (n - 4 - 4 * u) = (-1 : ℚ) ^ (n - 4) := by
    have h4 : (n - 4 - 4 * u) + 4 * u = n - 4 := Nat.sub_add_cancel hu
    calc (-1 : ℚ) ^ (n - 4 - 4 * u)
        = (-1 : ℚ) ^ (n - 4 - 4 * u) * ((-1 : ℚ) ^ 4) ^ u := by norm_num
      _ = (-1 : ℚ) ^ ((n - 4 - 4 * u) + 4 * u) := by rw [← pow_mul, ← pow_add]
      _ = (-1 : ℚ) ^ (n - 4) := by rw [h4]
  by_cases hlt : 4 * (u + 1) ≤ n - 1
  · unfold B
    rw [if_pos hlt, if_pos hu]
    have hsub1 : n - 4 - 4 * u = (n - 1 - 4 * (u + 1)) + 1 := by omega
    have hsub3 : n - 1 - 3 * (u + 1) = n - 4 - 3 * u := by omega
    rw [hsub3]
    conv_rhs =>
      arg 1
      rw [Finset.sum_range_succ]
      arg 1
      rw [hsub1]
    rw [hsign]
    ring
  · have heq : n - 4 = 4 * u := by omega
    unfold B
    rw [if_neg hlt, if_pos hu]
    have hsub0 : n - 4 - 4 * u = 0 := by omega
    have hsign4 : (-1 : ℚ) ^ (n - 4) = 1 := by
      rw [heq, pow_mul]; norm_num
    rw [hsub0, hsign4]
    simp

private lemma choose_term_eq {m t : ℕ} (ht : 4 * t ≤ m) :
    ((m - 3 * t).factorial : ℚ) / ((t.factorial : ℚ) * ((m - 4 * t).factorial : ℚ)) =
      (((m - 3 * t).choose t : ℕ) : ℚ) := by
  have hle : t ≤ m - 3 * t := by omega
  have hsub : (m - 3 * t) - t = m - 4 * t := by omega
  have hnat := Nat.choose_mul_factorial_mul_factorial hle
  rw [hsub] at hnat
  have hq : (((m - 3 * t).choose t : ℕ) : ℚ) * (t.factorial : ℚ) * ((m - 4 * t).factorial : ℚ) =
      ((m - 3 * t).factorial : ℚ) := by exact_mod_cast hnat
  have hden : (t.factorial : ℚ) * ((m - 4 * t).factorial : ℚ) ≠ 0 := by positivity
  rw [div_eq_iff hden]
  linarith

private lemma a_step {n : ℕ} (hn : 4 ≤ n) :
    (OMA.S_oeis_a177260.a n : ℚ) - (n : ℚ) * (OMA.S_oeis_a177260.a (n - 1) : ℚ) -
      3 * (OMA.S_oeis_a177260.a (n - 4) : ℚ) = R n - 3 * R (n - 4) := by
  rw [a_eq_sum_B n, a_eq_sum_B (n - 1), a_eq_sum_B (n - 4)]
  have hsplit :
      ∑ t ∈ range (n / 4 + 1), (-1 : ℚ) ^ t / (t.factorial : ℚ) * B n t =
        (n : ℚ) * (∑ t ∈ range (n / 4 + 1), (-1 : ℚ) ^ t / (t.factorial : ℚ) * B (n - 1) t) +
        (∑ t ∈ range (n / 4 + 1),
          (-1 : ℚ) ^ t / (t.factorial : ℚ) * (-(3 * (t : ℚ)) * B (n - 1) t)) +
        R n := by
    unfold R Q
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htn : 4 * t ≤ n := by have := Finset.mem_range.mp ht; omega
    rw [B_rec (by omega) htn, ← choose_term_eq htn]
    ring
  have hB_ext :
      ∑ t ∈ range (n / 4 + 1), (-1 : ℚ) ^ t / (t.factorial : ℚ) * B (n - 1) t =
        ∑ t ∈ range ((n - 1) / 4 + 1), (-1 : ℚ) ^ t / (t.factorial : ℚ) * B (n - 1) t := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro t ht1 ht2
    have hgt : ¬ (4 * t ≤ n - 1) := by
      simp only [Finset.mem_range] at ht1 ht2
      omega
    unfold B
    rw [if_neg hgt, mul_zero]
  have hshift_sum :
      ∑ t ∈ range (n / 4 + 1),
          (-1 : ℚ) ^ t / (t.factorial : ℚ) * (-(3 * (t : ℚ)) * B (n - 1) t) =
        3 * (∑ u ∈ range ((n - 4) / 4 + 1), (-1 : ℚ) ^ u / (u.factorial : ℚ) * B (n - 4) u) -
          3 * R (n - 4) := by
    have hdiv : n / 4 = (n - 4) / 4 + 1 := by omega
    rw [hdiv, Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, neg_zero, zero_mul, add_zero]
    unfold R Q
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hun : 4 * u ≤ n - 4 := by have := Finset.mem_range.mp hu; omega
    rw [B_shift hn hun, ← choose_term_eq hun]
    have hfac : ((u + 1).factorial : ℚ) = ((u : ℚ) + 1) * (u.factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hu1 : ((u : ℚ) + 1) ≠ 0 := by positivity
    have huf : (u.factorial : ℚ) ≠ 0 := by positivity
    rw [hfac, pow_succ]
    push_cast
    field_simp [hu1, huf]
  rw [hsplit, hB_ext, hshift_sum]
  ring

private lemma Q_rec {n : ℕ} (hn : 4 ≤ n) : Q n = Q (n - 1) - Q (n - 4) := by
  unfold Q
  have h1 :
      ∑ t ∈ range (n / 4 + 1), (-1 : ℚ) ^ t * (((n - 3 * t).choose t : ℕ) : ℚ) =
        (∑ t ∈ range (n / 4 + 1), (-1 : ℚ) ^ t * (((n - 1 - 3 * t).choose t : ℕ) : ℚ)) +
        (∑ u ∈ range ((n - 4) / 4 + 1), (-1 : ℚ) ^ (u + 1) * (((n - 4 - 3 * u).choose u : ℕ) : ℚ)) := by
    have hdiv : n / 4 = (n - 4) / 4 + 1 := by omega
    conv_lhs => rw [hdiv, Finset.sum_range_succ']
    conv_rhs =>
      arg 1
      rw [hdiv, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one]
    have hrearr : ∀ a b c : ℚ, (a + 1) + c = (a + c) + 1 := fun a b c => by ring
    rw [hrearr _ 0 _, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun u hu => ?_
    have hun : 4 * u ≤ n - 4 := by have := Finset.mem_range.mp hu; omega
    have hsub : n - 3 * (u + 1) = (n - 1 - 3 * (u + 1)) + 1 := by omega
    have hsub4 : n - 1 - 3 * (u + 1) = n - 4 - 3 * u := by omega
    have hpas : (n - 3 * (u + 1)).choose (u + 1) =
        (n - 1 - 3 * (u + 1)).choose u + (n - 1 - 3 * (u + 1)).choose (u + 1) := by
      conv_lhs => rw [hsub]
      exact Nat.choose_succ_succ _ _
    rw [hpas, hsub4, Nat.cast_add]
    ring
  have h2 :
      ∑ t ∈ range (n / 4 + 1), (-1 : ℚ) ^ t * (((n - 1 - 3 * t).choose t : ℕ) : ℚ) =
        ∑ t ∈ range ((n - 1) / 4 + 1), (-1 : ℚ) ^ t * (((n - 1 - 3 * t).choose t : ℕ) : ℚ) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro t ht1 ht2
    have hlt : n - 1 - 3 * t < t := by
      simp only [Finset.mem_range] at ht1 ht2
      omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
  have h3 :
      ∑ u ∈ range ((n - 4) / 4 + 1), (-1 : ℚ) ^ (u + 1) * (((n - 4 - 3 * u).choose u : ℕ) : ℚ) =
        -(∑ u ∈ range ((n - 4) / 4 + 1), (-1 : ℚ) ^ u * (((n - 4 - 3 * u).choose u : ℕ) : ℚ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [pow_succ]
    ring
  rw [h1, h2, h3]
  ring

private lemma R_rec {n : ℕ} (hn : 4 ≤ n) : R n + R (n - 1) + R (n - 4) = 0 := by
  unfold R
  rw [Q_rec hn]
  have h1 : (-1 : ℚ) ^ n = -((-1 : ℚ) ^ (n - 1)) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  have h4 : (-1 : ℚ) ^ n = (-1 : ℚ) ^ (n - 4) := by
    have : n = (n - 4) + 4 := by omega
    conv_lhs => rw [this, pow_add]
    norm_num
  rw [mul_sub]
  have h1a : (-1 : ℚ) ^ n * Q (n - 1) = -((-1 : ℚ) ^ (n - 1) * Q (n - 1)) := by rw [h1]; ring
  have h4a : (-1 : ℚ) ^ n * Q (n - 4) = (-1 : ℚ) ^ (n - 4) * Q (n - 4) := by rw [h4]
  linarith

private lemma main_proof (n : ℕ) (hn : 8 ≤ n) :
    OMA.S_oeis_a177260.a n =
      ((n : ℤ) - 1) * OMA.S_oeis_a177260.a (n - 1) +
      ((n : ℤ) - 1) * OMA.S_oeis_a177260.a (n - 2) +
      2 * OMA.S_oeis_a177260.a (n - 4) +
      ((n : ℤ) - 1) * OMA.S_oeis_a177260.a (n - 5) +
      3 * OMA.S_oeis_a177260.a (n - 8) := by
  have hq :
      (OMA.S_oeis_a177260.a n : ℚ) =
        ((n : ℚ) - 1) * (OMA.S_oeis_a177260.a (n - 1) : ℚ) +
        ((n : ℚ) - 1) * (OMA.S_oeis_a177260.a (n - 2) : ℚ) +
        2 * (OMA.S_oeis_a177260.a (n - 4) : ℚ) +
        ((n : ℚ) - 1) * (OMA.S_oeis_a177260.a (n - 5) : ℚ) +
        3 * (OMA.S_oeis_a177260.a (n - 8) : ℚ) := by
    have hs0 := a_step (n := n) (by omega)
    have hs1 := a_step (n := n - 1) (by omega)
    have hs4 := a_step (n := n - 4) (by omega)
    have hr0 := R_rec (n := n) (by omega)
    have hr4 := R_rec (n := n - 4) (by omega)
    have hn1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hn4 : ((n - 4 : ℕ) : ℚ) = (n : ℚ) - 4 := by
      rw [Nat.cast_sub (by omega : 4 ≤ n), Nat.cast_ofNat]
    have hsub11 : n - 1 - 1 = n - 2 := by omega
    have hsub14 : n - 1 - 4 = n - 5 := by omega
    have hsub41 : n - 4 - 1 = n - 5 := by omega
    have hsub44 : n - 4 - 4 = n - 8 := by omega
    rw [hn1, hsub11, hsub14] at hs1
    rw [hn4, hsub41, hsub44] at hs4
    rw [hsub41, hsub44] at hr4
    linarith
  exact_mod_cast hq

end OMA.S_oeis_a177260_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a177260.main :=
  OMA.S_oeis_a177260_Proof.main_proof
