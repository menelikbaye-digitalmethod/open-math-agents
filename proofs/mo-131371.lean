import OMAStatements.S_mo_131371
import Mathlib


namespace OMA.Disp131371
open Real
open OMA.S_mo_131371 (a)

set_option maxRecDepth 100000 in
lemma a_eq : a = (3 + √5) / 2 := by
  unfold OMA.S_mo_131371.a
  rw [Real.cos_pi_div_five]
  have := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  nlinarith

set_option maxRecDepth 100000 in
lemma a_lo : (610/233 : ℝ) ≤ a := by
  rw [a_eq]
  have := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have := Real.sqrt_nonneg 5
  nlinarith

set_option maxRecDepth 100000 in
lemma a_hi : a ≤ (377/144 : ℝ) := by
  rw [a_eq]
  have := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have := Real.sqrt_nonneg 5
  nlinarith

set_option maxRecDepth 100000 in
lemma lo_pow (y c : ℝ) (hy : 1 ≤ y) (hc : 0 ≤ c) (h : c ^ 233 ≤ y ^ 610) : c ≤ y ^ a := by
  have hy0 : 0 ≤ y := by linarith
  calc c = (c ^ (233:ℕ)) ^ (1/233 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hc]; norm_num
    _ ≤ (y ^ (610:ℕ)) ^ (1/233 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)
    _ = y ^ (610/233 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy0]; norm_num
    _ ≤ y ^ a := Real.rpow_le_rpow_of_exponent_le hy a_lo

set_option maxRecDepth 100000 in
lemma hi_pow (y c : ℝ) (hy : 1 ≤ y) (hc : 0 ≤ c) (h : y ^ 377 ≤ c ^ 144) : y ^ a ≤ c := by
  have hy0 : 0 ≤ y := by linarith
  calc y ^ a ≤ y ^ (377/144 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy a_hi
    _ = (y ^ (377:ℕ)) ^ (1/144 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy0]; norm_num
    _ ≤ (c ^ (144:ℕ)) ^ (1/144 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)
    _ = c := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hc]; norm_num

set_option maxRecDepth 100000 in
lemma cmpQ {x y : ℝ} (m k xn xd yn yd : ℕ) (hx : x = (xn:ℝ) / (xd:ℝ)) (hy : y = (yn:ℝ) / (yd:ℝ))
    (hxd : 0 < xd) (hyd : 0 < yd) (h : Nat.ble (xn ^ m * yd ^ k) (yn ^ k * xd ^ m) = true) :
    x ^ m ≤ y ^ k := by
  subst hx hy
  have h1 : (0:ℝ) < xd := by exact_mod_cast hxd
  have h2 : (0:ℝ) < yd := by exact_mod_cast hyd
  rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast Nat.le_of_ble_eq_true h

set_option maxRecDepth 100000 in
noncomputable def s : ℕ → ℝ
  | 0 => 2
  | 1 => 1
  | (n+2) => ((if Even (n+1) then s (n+1) ^ a else s (n+1) ^ (1:ℝ)) + 1) / s n

set_option maxRecDepth 100000 in
lemma s_succ (n : ℕ) : s (n+2) = ((if Even (n+1) then s (n+1) ^ a else s (n+1) ^ (1:ℝ)) + 1) / s n := by
  rw [s]

set_option maxRecDepth 100000 in
lemma s_pos2 (n : ℕ) : 0 < s n ∧ 0 < s (n+1) := by
  induction n with
  | zero => simp [s]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [s_succ]
    have h1 := ih.1
    have h2 := ih.2
    split_ifs
    · positivity
    · positivity

set_option maxRecDepth 100000 in
lemma s_pos (n : ℕ) : 0 < s n := (s_pos2 n).1

set_option maxRecDepth 100000 in
lemma s_even (n : ℕ) (h : Even (n+1)) : s (n+2) = (s (n+1) ^ a + 1) / s n := by
  rw [s_succ, if_pos h]

set_option maxRecDepth 100000 in
lemma s_odd (n : ℕ) (h : ¬ Even (n+1)) : s (n+2) = (s (n+1) + 1) / s n := by
  rw [s_succ, if_neg h, Real.rpow_one]

set_option maxRecDepth 100000 in
lemma stepE {p q r l1 u1 l2 u2 cl cu : ℝ} (hq : 0 < q) (hr : r = (q ^ a + 1) / p)
    (h1 : l1 ≤ p) (h1' : p ≤ u1) (hl1 : 0 < l1) (h2 : l2 ≤ q) (h2' : q ≤ u2)
    (hcl : cl ≤ l2 ^ a) (hcu : u2 ^ a ≤ cu) (hl2 : 0 ≤ l2 := by norm_num) : (cl + 1) / u1 ≤ r ∧ r ≤ (cu + 1) / l1 := by
  have hp : 0 < p := by linarith
  have e1 : l2 ^ a ≤ q ^ a := Real.rpow_le_rpow hl2 h2 (by rw [a_eq]; positivity)
  have e2 : q ^ a ≤ u2 ^ a := Real.rpow_le_rpow hq.le h2' (by rw [a_eq]; positivity)
  have hqa : 0 < q ^ a := Real.rpow_pos_of_pos hq _
  rw [hr]
  constructor
  · calc (cl + 1) / u1 ≤ (q ^ a + 1) / u1 := by gcongr <;> linarith
      _ ≤ (q ^ a + 1) / p := by gcongr <;> linarith
  · calc (q ^ a + 1) / p ≤ (cu + 1) / p := by gcongr <;> linarith
      _ ≤ (cu + 1) / l1 := by gcongr <;> linarith

set_option maxRecDepth 100000 in
lemma stepO {p q r l1 u1 l2 u2 : ℝ} (hr : r = (q + 1) / p)
    (h1 : l1 ≤ p) (h1' : p ≤ u1) (hl1 : 0 < l1) (h2 : l2 ≤ q) (h2' : q ≤ u2) (hl2 : 0 ≤ l2 := by norm_num)
    : (l2 + 1) / u1 ≤ r ∧ r ≤ (u2 + 1) / l1 := by
  have hp : 0 < p := by linarith
  rw [hr]
  constructor
  · calc (l2 + 1) / u1 ≤ (q + 1) / u1 := by gcongr <;> linarith
      _ ≤ (q + 1) / p := by gcongr <;> linarith
  · calc (q + 1) / p ≤ (u2 + 1) / p := by gcongr <;> linarith
      _ ≤ (u2 + 1) / l1 := by gcongr <;> linarith

end OMA.Disp131371

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
open OMA.Disp131371 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_131371.main) := by
  intro H
  have hpos : ∀ i, 0 < s i := s_pos
  have hrec : ∀ i, 1 ≤ i → s (i - 1) * s (i + 1) =
      (if Even i then s i ^ OMA.S_mo_131371.a else s i ^ (1:ℝ)) + 1 := by
    intro i hi
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
    have := s_pos n
    rw [show n + 1 - 1 = n by omega, show n + 1 + 1 = n + 2 by omega, s_succ]
    field_simp
  have hP := H s hpos hrec 0
  have e2 : s 2 = 1 := by rw [s_odd 0 (by decide)]; norm_num [s]
  have e3 : s 3 = 2 := by rw [s_even 1 (by decide), e2, Real.one_rpow]; norm_num [s]
  have e4 : s 4 = 3 := by rw [s_odd 2 (by decide), e3, e2]; norm_num
  have h3 : (2:ℝ) ≤ s 3 ∧ s 3 ≤ 2 := by rw [e3]; norm_num
  have h4 : (3:ℝ) ≤ s 4 ∧ s 4 ≤ 3 := by rw [e4]; norm_num
  have h5 : (937331/100000:ℝ) ≤ s 5 ∧ s 5 ≤ (937361/100000:ℝ) := by
    have := stepE (s_pos 4) (s_even 3 (by decide)) h3.1 h3.2 (by norm_num) h4.1 h4.2
      (lo_pow _ (887331/50000:ℝ) (by norm_num) (by norm_num) (cmpQ 233 610 887331 50000 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl)) (hi_pow _ (1774721/100000:ℝ) (by norm_num) (by norm_num) (cmpQ 377 144 3 1 1774721 100000 (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl))
    exact ⟨le_trans (by norm_num) this.1, le_trans this.2 (by norm_num)⟩
  have h6 : (345777/100000:ℝ) ≤ s 6 ∧ s 6 ≤ (345787/100000:ℝ) := by
    have := stepO (s_odd 4 (by decide)) h4.1 h4.2 (by norm_num) h5.1 h5.2
    exact ⟨le_trans (by norm_num) this.1, le_trans this.2 (by norm_num)⟩
  have h7 : (71313/25000:ℝ) ≤ s 7 ∧ s 7 ≤ (285293/100000:ℝ) := by
    have := stepE (s_pos 6) (s_even 5 (by decide)) h5.1 h5.2 (by norm_num) h6.1 h6.2
      (lo_pow _ (2573843/100000:ℝ) (by norm_num) (by norm_num) (cmpQ 233 610 2573843 100000 345777 100000 (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl)) (hi_pow _ (1287067/50000:ℝ) (by norm_num) (by norm_num) (cmpQ 377 144 345787 100000 1287067 50000 (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl))
    exact ⟨le_trans (by norm_num) this.1, le_trans this.2 (by norm_num)⟩
  have h8 : (111413/100000:ℝ) ≤ s 8 ∧ s 8 ≤ (111429/100000:ℝ) := by
    have := stepO (s_odd 6 (by decide)) h6.1 h6.2 (by norm_num) h7.1 h7.2
    exact ⟨le_trans (by norm_num) this.1, le_trans this.2 (by norm_num)⟩
  have h9 : (16313/20000:ℝ) ≤ s 9 ∧ s 9 ≤ (20399/25000:ℝ) := by
    have := stepE (s_pos 8) (s_even 7 (by decide)) h7.1 h7.2 (by norm_num) h8.1 h8.2
      (lo_pow _ (66351/50000:ℝ) (by norm_num) (by norm_num) (cmpQ 233 610 66351 50000 111413 100000 (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl)) (hi_pow _ (132753/100000:ℝ) (by norm_num) (by norm_num) (cmpQ 377 144 111429 100000 132753 100000 (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl))
    exact ⟨le_trans (by norm_num) this.1, le_trans this.2 (by norm_num)⟩
  have h10 : (81471/50000:ℝ) ≤ s 10 ∧ s 10 ≤ (81497/50000:ℝ) := by
    have := stepO (s_odd 8 (by decide)) h8.1 h8.2 (by norm_num) h9.1 h9.2
    exact ⟨le_trans (by norm_num) this.1, le_trans this.2 (by norm_num)⟩
  have h11 : (562541/100000:ℝ) ≤ s 11 ∧ s 11 ≤ (563131/100000:ℝ) := by
    have := stepE (s_pos 10) (s_even 9 (by decide)) h9.1 h9.2 (by norm_num) h10.1 h10.2
      (lo_pow _ (359011/100000:ℝ) (by norm_num) (by norm_num) (cmpQ 233 610 359011 100000 81471 50000 (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl)) (hi_pow _ (359317/100000:ℝ) (by norm_num) (by norm_num) (cmpQ 377 144 81497 50000 359317 100000 (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl))
    exact ⟨le_trans (by norm_num) this.1, le_trans this.2 (by norm_num)⟩
  have h12 : (406481/100000:ℝ) ≤ s 12 ∧ s 12 ≤ (203487/50000:ℝ) := by
    have := stepO (s_odd 10 (by decide)) h10.1 h10.2 (by norm_num) h11.1 h11.2
    exact ⟨le_trans (by norm_num) this.1, le_trans this.2 (by norm_num)⟩
  have h13 : (715787/100000:ℝ) ≤ s 13 ∧ s 13 ≤ (718789/100000:ℝ) := by
    have := stepE (s_pos 12) (s_even 11 (by decide)) h11.1 h11.2 (by norm_num) h12.1 h12.2
      (lo_pow _ (3930819/100000:ℝ) (by norm_num) (by norm_num) (cmpQ 233 610 3930819 100000 406481 100000 (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl)) (hi_pow _ (1971739/50000:ℝ) (by norm_num) (by norm_num) (cmpQ 377 144 203487 50000 1971739 50000 (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl))
    exact ⟨le_trans (by norm_num) this.1, le_trans this.2 (by norm_num)⟩
  have h14 : (200451/100000:ℝ) ≤ s 14 ∧ s 14 ≤ (100717/50000:ℝ) := by
    have := stepO (s_odd 12 (by decide)) h12.1 h12.2 (by norm_num) h13.1 h13.2
    exact ⟨le_trans (by norm_num) this.1, le_trans this.2 (by norm_num)⟩
  have : s 0 = 2 := rfl
  linarith [h14.1, hP]
