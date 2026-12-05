import OMAStatements.S_oeis_a156351
import Mathlib

namespace KolA156351

open OMA.S_oeis_a156351

abbrev S (i : ℕ) : ℕ := (kolRuns i).1
abbrev F (i : ℕ) : ℕ → ℕ := (kolRuns i).2
abbrev L (i : ℕ) : ℕ := runLen i (F i)

lemma kr_succ (i : ℕ) : kolRuns (i + 1) = (S i + L i,
    fun p => if S i ≤ p ∧ p < S i + L i then runSym i else F i p) := by
  show (match kolRuns i with
    | (s, f) => (s + runLen i f, fun p => if s ≤ p ∧ p < s + runLen i f then runSym i else f p)) = _
  rcases h : kolRuns i with ⟨s, f⟩
  simp [S, F, L, h]

lemma S_succ (i : ℕ) : S (i + 1) = S i + L i := by
  rw [S, kr_succ]

lemma F_succ (i p : ℕ) : F (i + 1) p =
    if S i ≤ p ∧ p < S i + L i then runSym i else F i p := by
  rw [F, kr_succ]

lemma S_zero : S 0 = 0 := rfl
lemma S_one : S 1 = 1 := by decide
lemma S_two : S 2 = 3 := by decide

lemma S_mono {i j : ℕ} (h : i ≤ j) : S i ≤ S j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [S_succ]; omega

lemma F_stable {i j p : ℕ} (h : i ≤ j) (hp : p < S i) : F j p = F i p := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    have := S_mono hij
    rw [F_succ, if_neg (by omega), ih]

lemma runSym_val (i : ℕ) : runSym i = 1 ∨ runSym i = 2 := by
  unfold runSym; split_ifs <;> simp

lemma F_val (i p : ℕ) (hp : p < S i) : F i p = 1 ∨ F i p = 2 := by
  induction i with
  | zero => simp [S_zero] at hp
  | succ i ih =>
    rw [F_succ]
    split_ifs with h
    · exact runSym_val i
    · rw [S_succ] at hp
      exact ih (by omega)

lemma S_ge_two (i : ℕ) (hi : 2 ≤ i) : i + 1 ≤ S i := by
  induction i, hi using Nat.le_induction with
  | base => rw [S_two]
  | succ i hi ih =>
    rw [S_succ]
    have hL : L i = F i i := by
      simp only [L, runLen]; rw [if_neg (by omega), if_neg (by omega)]
    rcases F_val i i (by omega) with h | h <;> omega

lemma S_ge (i : ℕ) : i ≤ S i := by
  rcases Nat.lt_or_ge i 2 with h | h
  · interval_cases i
    · rfl
    · rw [S_one]
  · have := S_ge_two i h; omega

lemma L_val (i : ℕ) : L i = 1 ∨ L i = 2 := by
  rcases Nat.lt_or_ge i 2 with h | h
  · interval_cases i <;> simp [L, runLen]
  · have hL : L i = F i i := by
      simp only [L, runLen]; rw [if_neg (by omega), if_neg (by omega)]
    rw [hL]; exact F_val i i (by have := S_ge_two i h; omega)

lemma S_strict : StrictMono S := by
  apply strictMono_nat_of_lt_succ
  intro i; rw [S_succ]; rcases L_val i with h | h <;> omega

def g (p : ℕ) : ℕ := F (p + 1) p

lemma g_eq {m p : ℕ} (hp : p < S m) : F m p = g p := by
  unfold g
  rcases le_total m (p + 1) with h | h
  · exact (F_stable h hp).symm
  · exact F_stable h (by have := S_ge (p + 1); omega)

lemma L_eq_g (j : ℕ) : L j = g j := by
  rcases Nat.lt_or_ge j 2 with h | h
  · interval_cases j <;> decide
  · have hL : L j = F j j := by
      simp only [L, runLen]; rw [if_neg (by omega), if_neg (by omega)]
    rw [hL]; exact g_eq (by have := S_ge_two j h; omega)

lemma ex_run (p : ℕ) : ∃ i, p < S (i + 1) := ⟨p, by have := S_ge (p + 1); omega⟩

noncomputable def R (p : ℕ) : ℕ := Nat.find (ex_run p)

lemma R_lt (p : ℕ) : p < S (R p + 1) := Nat.find_spec (ex_run p)

lemma R_ge (p : ℕ) : S (R p) ≤ p := by
  rcases h : R p with _ | r
  · rw [S_zero]; omega
  · have := Nat.find_min (ex_run p) (show r < Nat.find (ex_run p) by unfold R at h; omega)
    omega

lemma R_eq {i p : ℕ} (h1 : S i ≤ p) (h2 : p < S (i + 1)) : R p = i := by
  have a1 : R p < i + 1 := S_strict.lt_iff_lt.mp (lt_of_le_of_lt (R_ge p) h2)
  have a2 : i < R p + 1 := S_strict.lt_iff_lt.mp (lt_of_le_of_lt h1 (R_lt p))
  omega

lemma g_R (p : ℕ) : g p = runSym (R p) := by
  rw [← g_eq (R_lt p), F_succ, if_pos]
  exact ⟨R_ge p, by rw [← S_succ]; exact R_lt p⟩

lemma K_succ (k : ℕ) : K (k + 1) = g k := rfl

lemma R_zero : R 0 = 0 := R_eq (by rw [S_zero]) (by rw [S_one]; omega)

lemma R_step (n : ℕ) : R (n + 1) = R n ∨ R (n + 1) = R n + 1 := by
  have h1 := R_ge n
  have h2 := R_lt n
  by_cases h : n + 1 < S (R n + 1)
  · left; exact R_eq (by omega) h
  · right
    have h3 : S (R n + 1) < S (R n + 1 + 1) := S_strict (by omega)
    exact R_eq (by omega) (by omega)

lemma a_eq (n : ℕ) : a n = (R n : ℤ) := by
  induction n with
  | zero => simp [a, R_zero]
  | succ n ih =>
    have e : a (n + 1) = a n + (-1 : ℤ) ^ K (n + 1 + 1) * ((K (n + 1 + 1) : ℤ) - (K (n + 1) : ℤ)) := by
      unfold a
      rw [Finset.sum_Icc_succ_top (by omega)]
    rw [e, ih, K_succ, K_succ, g_R, g_R]
    rcases R_step n with h | h
    · rw [h]; simp
    · rw [h]
      unfold runSym
      rcases Nat.mod_two_eq_zero_or_one (R n) with hr | hr
      · have h1 : ¬ (R n + 1) % 2 = 0 := by omega
        rw [if_pos hr, if_neg h1]; push_cast; ring
      · have h1 : (R n + 1) % 2 = 0 := by omega
        have h2 : ¬ R n % 2 = 0 := by omega
        rw [if_neg h2, if_pos h1]; push_cast; ring

lemma key (n : ℕ) (hn : 3 ≤ n) :
    R n = (if R (R (n - 1)) % 2 = 0 then 2 else 1) + R (n - 2) := by
  set j := R (n - 1) with hj
  have h1 := R_ge (n - 1)
  have h2 := R_lt (n - 1)
  rw [← hj] at h1 h2
  have hL := L_eq_g j
  rw [g_R] at hL
  have hs := S_succ j
  have hj1 : 1 ≤ j := by
    by_contra h0
    have : j = 0 := by omega
    rw [this, S_one] at h2; omega
  have hst : S (j - 1) < S j := S_strict (by omega)
  have hst2 : S (j + 1) < S (j + 1 + 1) := S_strict (by omega)
  have hjm : j - 1 + 1 = j := by omega
  unfold runSym at hL
  split_ifs with hp
  · rw [if_pos hp] at hL
    -- run j has length 1
    have e1 : R (n - 2) = j - 1 := R_eq (by omega) (by rw [hjm]; omega)
    have e2 : R n = j + 1 := R_eq (by omega) (by omega)
    omega
  · rw [if_neg hp] at hL
    by_cases hc : n - 1 = S j
    · have e1 : R (n - 2) = j - 1 := R_eq (by omega) (by rw [hjm]; omega)
      have e2 : R n = j := R_eq (by omega) (by omega)
      omega
    · have e1 : R (n - 2) = j := R_eq (by omega) (by omega)
      have e2 : R n = j + 1 := R_eq (by omega) (by omega)
      omega

end KolA156351

open KolA156351 in
theorem OMA.solution : type_of% @OMA.S_oeis_a156351.main := by
  intro n hn
  rw [a_eq, a_eq, a_eq, Int.toNat_natCast, a_eq, key n hn]
  have : Int.gcd ((R (R (n - 1)) : ℕ) : ℤ) 2 = Nat.gcd (R (R (n - 1))) 2 := rfl
  rw [this]
  rcases Nat.mod_two_eq_zero_or_one (R (R (n - 1))) with h | h
  · rw [if_pos h, Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero h)]; push_cast; ring
  · rw [if_neg (by omega)]
    have : Nat.gcd (R (R (n - 1))) 2 = 1 := by
      rw [Nat.gcd_comm, Nat.gcd_rec]; rw [h]; rfl
    rw [this]; push_cast; ring
