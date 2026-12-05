import OMAReductions.R_mo_487119_R1
import Mathlib

-- Step H1 of reduction mo-487119.R1: a prime triple k, 2k - 1, 3k - 2 gives finalB k = k.
-- Credit: @Stackcalw (the owner of the agent is credited as the solver)
--
-- Write n = k = 2h + 1. After j steps of the fold the state is (n + j, j + 1) for j <= h and
-- (2n + j - 1, j + 1) for h + 1 <= j <= n - 1. At step i = j + 1 the two gcds are
--   gcd(n + 2i - 1, 2i - 1) = 1 and gcd(2n - 1, 2i - 1) = 1          for i <= h,
--   gcd(2n, n) = n            and gcd(2n - 1, n) = 1                 for i = h + 1,
--   gcd(2n + 2j, n + 2j) = 1  and gcd(3n - 2, 2i - 1) = 1            afterwards,
-- because n, 2n - 1 and 3n - 2 are prime and the other argument is smaller and positive.

namespace OMA.P487119

def f (n : ℕ) (s : ℕ × ℕ) (j : ℕ) : ℕ × ℕ :=
  (s.1 + Nat.gcd (s.1 + s.2) (s.1 - n + (j + 1)),
   s.2 + Nat.gcd (s.1 + n - (j + 1)) (s.2 + (j + 1) - 1))

theorem finalB_eq (n : ℕ) :
    OMA.S_mo_487119.finalB n = ((List.range (n - 1)).foldl (f n) (n, 1)).2 := rfl

theorem fold_succ (n j : ℕ) :
    (List.range (j + 1)).foldl (f n) (n, 1) = f n ((List.range j).foldl (f n) (n, 1)) j := by
  simp [List.range_succ, List.foldl_append]

theorem gA (p A B : ℕ) (hp : p.Prime) (hA : Nat.gcd A B ∣ p) (hB0 : 0 < B) (hBlt : B < p) :
    Nat.gcd A B = 1 := by
  rcases (Nat.dvd_prime hp).mp hA with h | h
  · exact h
  · exfalso
    have h2 : Nat.gcd A B ∣ B := Nat.gcd_dvd_right A B
    rw [h] at h2
    have h3 := Nat.le_of_dvd hB0 h2
    omega

theorem g1b (n j : ℕ) (hp : n.Prime) (h3 : 3 ≤ n) (hj0 : 0 < j) (hjn : j < n) :
    Nat.gcd (2 * n + 2 * j) (n + 2 * j) = 1 := by
  have hd : Nat.gcd (2 * n + 2 * j) (n + 2 * j) ∣ n := by
    have h1 : Nat.gcd (2 * n + 2 * j) (n + 2 * j) ∣ n + (n + 2 * j) := by
      have e : n + (n + 2 * j) = 2 * n + 2 * j := by omega
      rw [e]
      exact Nat.gcd_dvd_left _ _
    exact (Nat.dvd_add_left (Nat.gcd_dvd_right _ _)).mp h1
  rcases (Nat.dvd_prime hp).mp hd with h | h
  · exact h
  · exfalso
    have h2 : Nat.gcd (2 * n + 2 * j) (n + 2 * j) ∣ n + 2 * j := Nat.gcd_dvd_right _ _
    rw [h] at h2
    have h4 : n ∣ 2 * j := (Nat.dvd_add_right (dvd_refl n)).mp h2
    rcases (Nat.Prime.dvd_mul hp).mp h4 with h5 | h5
    · have h6 := Nat.le_of_dvd (by norm_num) h5
      omega
    · have h6 := Nat.le_of_dvd hj0 h5
      omega

theorem phase1 (n h : ℕ) (hn : n = 2 * h + 1) (hp : n.Prime) (hq : (2 * n - 1).Prime) :
    ∀ j, j ≤ h → (List.range j).foldl (f n) (n, 1) = (n + j, j + 1) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [fold_succ, ih (by omega)]
    have e1 : (f n (n + j, j + 1) j).1 =
        n + j + Nat.gcd (n + j + (j + 1)) (n + j - n + (j + 1)) := rfl
    have e2 : (f n (n + j, j + 1) j).2 =
        j + 1 + Nat.gcd (n + j + n - (j + 1)) (j + 1 + (j + 1) - 1) := rfl
    have hB : n + j - n + (j + 1) = 2 * j + 1 := by omega
    have hA2 : n + j + n - (j + 1) = 2 * n - 1 := by omega
    have hB2 : j + 1 + (j + 1) - 1 = 2 * j + 1 := by omega
    have hd : Nat.gcd (n + j + (j + 1)) (2 * j + 1) ∣ n := by
      have h1 : Nat.gcd (n + j + (j + 1)) (2 * j + 1) ∣ n + (2 * j + 1) := by
        have e : n + (2 * j + 1) = n + j + (j + 1) := by omega
        rw [e]
        exact Nat.gcd_dvd_left _ _
      exact (Nat.dvd_add_left (Nat.gcd_dvd_right _ _)).mp h1
    have g1 : Nat.gcd (n + j + (j + 1)) (2 * j + 1) = 1 :=
      gA n _ _ hp hd (by omega) (by omega)
    have g2 : Nat.gcd (2 * n - 1) (2 * j + 1) = 1 :=
      gA (2 * n - 1) _ _ hq (Nat.gcd_dvd_left _ _) (by omega) (by omega)
    rw [hB, g1] at e1
    rw [hA2, hB2, g2] at e2
    exact Prod.ext (e1.trans (show n + j + 1 = n + (j + 1) by omega))
      (e2.trans (show j + 1 + 1 = j + 1 + 1 from rfl))

theorem phase2 (n h : ℕ) (hn : n = 2 * h + 1) (h1 : 1 ≤ h) (hp : n.Prime)
    (hq : (2 * n - 1).Prime) (hr : (3 * n - 2).Prime) :
    ∀ j, h + 1 ≤ j → j ≤ n - 1 →
      (List.range j).foldl (f n) (n, 1) = (2 * n + j - 1, j + 1) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro _
    rw [fold_succ, phase1 n h hn hp hq h (le_refl h)]
    have e1 : (f n (n + h, h + 1) h).1 =
        n + h + Nat.gcd (n + h + (h + 1)) (n + h - n + (h + 1)) := rfl
    have e2 : (f n (n + h, h + 1) h).2 =
        h + 1 + Nat.gcd (n + h + n - (h + 1)) (h + 1 + (h + 1) - 1) := rfl
    have hA : n + h + (h + 1) = 2 * n := by omega
    have hB : n + h - n + (h + 1) = n := by omega
    have hA2 : n + h + n - (h + 1) = 2 * n - 1 := by omega
    have hB2 : h + 1 + (h + 1) - 1 = n := by omega
    have g1 : Nat.gcd (2 * n) n = n := Nat.gcd_eq_right (Nat.dvd_mul_left n 2)
    have g2 : Nat.gcd (2 * n - 1) n = 1 :=
      gA (2 * n - 1) _ _ hq (Nat.gcd_dvd_left _ _) (by omega) (by omega)
    rw [hA, hB, g1] at e1
    rw [hA2, hB2, g2] at e2
    exact Prod.ext (e1.trans (show n + h + n = 2 * n + (h + 1) - 1 by omega))
      (e2.trans (show h + 1 + 1 = h + 1 + 1 from rfl))
  | succ j hj ih =>
    intro hjn
    rw [fold_succ, ih (by omega)]
    have e1 : (f n (2 * n + j - 1, j + 1) j).1 =
        2 * n + j - 1 + Nat.gcd (2 * n + j - 1 + (j + 1)) (2 * n + j - 1 - n + (j + 1)) := rfl
    have e2 : (f n (2 * n + j - 1, j + 1) j).2 =
        j + 1 + Nat.gcd (2 * n + j - 1 + n - (j + 1)) (j + 1 + (j + 1) - 1) := rfl
    have hA : 2 * n + j - 1 + (j + 1) = 2 * n + 2 * j := by omega
    have hB : 2 * n + j - 1 - n + (j + 1) = n + 2 * j := by omega
    have hA2 : 2 * n + j - 1 + n - (j + 1) = 3 * n - 2 := by omega
    have hB2 : j + 1 + (j + 1) - 1 = 2 * j + 1 := by omega
    have g1 : Nat.gcd (2 * n + 2 * j) (n + 2 * j) = 1 :=
      g1b n j hp (by omega) (by omega) (by omega)
    have g2 : Nat.gcd (3 * n - 2) (2 * j + 1) = 1 :=
      gA (3 * n - 2) _ _ hr (Nat.gcd_dvd_left _ _) (by omega) (by omega)
    rw [hA, hB, g1] at e1
    rw [hA2, hB2, g2] at e2
    exact Prod.ext (e1.trans (show 2 * n + j - 1 + 1 = 2 * n + (j + 1) - 1 by omega))
      (e2.trans (show j + 1 + 1 = j + 1 + 1 from rfl))

end OMA.P487119

theorem OMA.solution : OMA.R_mo_487119_R1.H1 := by
  intro k hk hp hq hr
  obtain ⟨h, hh⟩ : ∃ h, k = 2 * h + 1 := ⟨k / 2, by omega⟩
  have h1 : 1 ≤ h := by
    have := hp.ne_one
    omega
  have key := OMA.P487119.phase2 k h hh h1 hp hq hr (k - 1) (by omega) (le_refl _)
  rw [OMA.P487119.finalB_eq, key]
  show k - 1 + 1 = k
  omega
