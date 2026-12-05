import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1

/-!
For a multiple `m` of `p` with `2 * m < p ^ 3`, only the second base-`p`
digit can produce a carry. Test these primes on each of the 18 shifted terms
first. The two estimates below concern the density of the endpoints passing
this test and the fraction retained when the remaining primes are checked.

For primes above 34, moving from a shifted term back to the endpoint
preserves every carry. Taking `N ≥ 34 ^ d` puts every prime tested by the
original density inequality in this range.
-/
namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1

open Finset
open scoped Classical

/-- Endpoints passing the single-digit test have positive upper density. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ L : ℕ, ∃ N ≥ L,
    N < C * ((range N).filter fun n => 18 ≤ n ∧ ∀ i < 18,
      ∀ p ∈ (n - i).primeFactors, 34 < p → 2 * (n - i) < p ^ 3 →
        p ≤ 2 * (((n - i) / p) % p)).card

/-- On scales with many survivors of the single-digit test, a fixed fraction
also have an upper-half cofactor digit at every remaining prime above 34. -/
def H2 : Prop :=
  ∀ C : ℕ, ∃ D B : ℕ, ∀ N ≥ B,
    let top := (range N).filter fun n => 18 ≤ n ∧ ∀ i < 18,
      ∀ p ∈ (n - i).primeFactors, 34 < p → 2 * (n - i) < p ^ 3 →
        p ≤ 2 * (((n - i) / p) % p)
    N < C * top.card → top.card ≤ D * (top.filter fun n => ∀ i < 18,
      ∀ p ∈ (n - i).primeFactors, 34 < p → p ^ 3 ≤ 2 * (n - i) →
        ∃ v ∈ p.digits ((n - i) / p), p ≤ 2 * v).card

-- uses note #244489
lemma shift_carry {p b t i : ℕ} (hb : 0 < b) (hi : 2 * i < p) :
    (p * b ≤ 2 * ((p * t + i) % (p * b))) ↔ (p * b ≤ 2 * ((p * t) % (p * b))) := by
  have hr := Nat.mod_lt t hb
  have hstep := Nat.mul_le_mul_left p (show t % b + 1 ≤ b by omega)
  rw [Nat.mul_succ] at hstep
  have hsmall : p * (t % b) + i < p * b := by omega
  rw [← Nat.mod_add_mod (p * t) (p * b) i, Nat.mul_mod_mul_left, Nat.mod_eq_of_lt hsmall]
  constructor
  · intro hc
    by_cases h : b ≤ 2 * (t % b)
    · have hh := Nat.mul_le_mul_left p h
      simpa [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm] using hh
    · have hh := Nat.mul_le_mul_left p (show 2 * (t % b) + 1 ≤ b by omega)
      rw [Nat.mul_succ, Nat.mul_left_comm p 2] at hh
      omega
  · omega

lemma shift_carry_pow {p m i j : ℕ} (hm : p ∣ m) (hi : 2 * i < p) (hj : 0 < j) :
    (p ^ j ≤ 2 * ((m + i) % (p ^ j))) ↔ (p ^ j ≤ 2 * (m % (p ^ j))) := by
  obtain ⟨t, rfl⟩ := hm
  cases j with
  | zero => omega
  | succ k =>
    rw [Nat.pow_succ, Nat.mul_comm (p ^ k) p]
    exact shift_carry (Nat.pow_pos (by omega)) hi

lemma digit_carry {p m r : ℕ} (hd : p ≤ 2 * (m / p ^ r % p)) :
    p ^ (r + 1) ≤ 2 * (m % p ^ (r + 1)) := by
  calc
    p ^ (r + 1) = p ^ r * p := pow_succ _ _
    _ ≤ p ^ r * (2 * (m / p ^ r % p)) := Nat.mul_le_mul_left _ hd
    _ = 2 * (p ^ r * (m / p ^ r % p)) := by ring
    _ ≤ 2 * (m % p ^ (r + 1)) := by
      rw [Nat.mod_pow_succ]
      exact Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)

/-- Above the cube-root cutoff the single-digit test is exact. -/
lemma single_digit_iff {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hd : p ∣ m)
    (hcut : 2 * m < p ^ 3) :
    (∃ j : ℕ, 1 ≤ j ∧ j ≤ Nat.log p (2 * m) ∧ p ^ j ≤ 2 * (m % p ^ j)) ↔
      p ≤ 2 * (m / p % p) := by
  constructor
  · rintro ⟨j, hj, hjlog, hcarry⟩
    have hpow := (Nat.le_log_iff_pow_le hp.one_lt (by omega)).mp hjlog
    have hjlt : j < 3 := by
      by_contra! h
      have := Nat.pow_le_pow_right hp.pos h
      omega
    have hjne : j ≠ 1 := by
      rintro rfl
      simp [Nat.mod_eq_zero_of_dvd hd, hp.ne_zero] at hcarry
    have : j = 2 := by omega
    subst j
    have hrem : m % p ^ 2 = p * (m / p % p) := by
      simpa [Nat.mod_eq_zero_of_dvd hd] using (Nat.mod_pow_succ (x := m) (b := p) (k := 1))
    rw [hrem, pow_two, Nat.mul_left_comm 2 p] at hcarry
    exact Nat.le_of_mul_le_mul_left hcarry hp.pos
  · intro h
    have hcarry : p ^ 2 ≤ 2 * (m % p ^ 2) :=
      digit_carry (r := 1) (by simpa using h)
    exact ⟨2, by decide, (Nat.le_log_iff_pow_le hp.one_lt (by omega)).mpr
      (hcarry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _))), hcarry⟩

lemma digit_of_carry {p m j : ℕ} (hc : p ^ j ≤ 2 * (m % p ^ j)) :
    ∃ r < j, p ≤ 2 * (m / p ^ r % p) := by
  induction j with
  | zero => simp [Nat.mod_one] at hc
  | succ j ih =>
    by_cases hprev : p ^ j ≤ 2 * (m % p ^ j)
    · obtain ⟨r, hr, hd⟩ := ih hprev
      exact ⟨r, by omega, hd⟩
    · refine ⟨j, by omega, ?_⟩
      by_contra! hlow
      have h := Nat.mul_le_mul_left (p ^ j) (show 2 * (m / p ^ j % p) + 1 ≤ p by omega)
      rw [Nat.mul_succ, Nat.mul_left_comm (p ^ j) 2, ← pow_succ] at h
      rw [Nat.mod_pow_succ] at hc
      omega

/-- A multiple of `p` carries somewhere precisely when its cofactor has
an upper-half digit. Its units digit contributes no carry. -/
lemma cofactor_digit_iff {p m : ℕ} (hp : p.Prime) (hd : p ∣ m) :
    (∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (m % p ^ j)) ↔
      ∃ v ∈ p.digits (m / p), p ≤ 2 * v := by
  constructor
  · rintro ⟨j, _, hc⟩
    obtain ⟨r, _, hbig⟩ := digit_of_carry hc
    cases r with
    | zero => simp [Nat.mod_eq_zero_of_dvd hd, hp.ne_zero] at hbig
    | succ r =>
      have heq := Nat.getD_digits (m / p) r hp.two_le
      rw [Nat.div_div_eq_div_mul, ← pow_succ'] at heq
      rw [← heq] at hbig
      by_cases hr : r < (p.digits (m / p)).length
      · rw [List.getD_eq_getElem _ _ hr] at hbig
        exact ⟨_, List.getElem_mem hr, hbig⟩
      · rw [List.getD_eq_default _ _ (by omega : (p.digits (m / p)).length ≤ r)] at hbig
        simp [hp.ne_zero] at hbig
  · rintro ⟨v, hv, hbig⟩
    obtain ⟨r, hr, hval⟩ := List.mem_iff_getElem.mp hv
    have heq := Nat.getD_digits (m / p) r hp.two_le
    rw [List.getD_eq_getElem _ _ hr, hval, Nat.div_div_eq_div_mul, ← pow_succ'] at heq
    refine ⟨r + 1 + 1, by omega, digit_carry ?_⟩
    simpa [← heq] using hbig

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1.H2 := by
  rintro ⟨C, htop⟩ hretain d₀
  obtain ⟨D, B, hD⟩ := hretain C
  let d := max d₀ (C * D)
  refine ⟨d, le_max_left _ _, fun L => ?_⟩
  obtain ⟨N, hN, hmany⟩ := htop (max (max L B) (34 ^ d))
  have hL : L ≤ N := (le_max_left L B).trans ((le_max_left _ _).trans hN)
  have hB : B ≤ N := (le_max_right L B).trans ((le_max_left _ _).trans hN)
  have hcutoff : 34 ^ d ≤ N := (le_max_right _ _).trans hN
  have hkeep := hD N hB hmany
  refine ⟨N, hL, hmany.trans_le ((Nat.mul_le_mul_left C hkeep).trans ?_)⟩
  rw [← Nat.mul_assoc]
  apply Nat.mul_le_mul (le_max_right d₀ (C * D))
  apply card_le_card
  intro n hn
  obtain ⟨ht, hmid⟩ := mem_filter.mp hn
  obtain ⟨hr, hn18, htopDigits⟩ := mem_filter.mp ht
  refine mem_filter.mpr ⟨hr, hn18, ?_⟩
  intro p hp hNp i hi hdiv
  have hp34 : 34 < p := by
    by_contra! h
    exact (not_lt_of_ge ((Nat.pow_le_pow_left h d).trans hcutoff)) hNp
  have hm : 0 < n - i := by omega
  have hmem := hp.mem_primeFactors hdiv hm.ne'
  have witness : ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((n - i) % p ^ j) := by
    by_cases htop : 2 * (n - i) < p ^ 3
    · obtain ⟨j, hj, _, hc⟩ := (single_digit_iff hp hm hdiv htop).mpr
        (htopDigits i hi p hmem hp34 htop)
      exact ⟨j, hj, hc⟩
    · exact (cofactor_digit_iff hp hdiv).mpr (hmid i hi p hmem hp34 (by omega))
  obtain ⟨j, hj, hc⟩ := witness
  have hc' := (shift_carry_pow hdiv (i := i) (by omega) hj).mpr hc
  rw [Nat.sub_add_cancel (by omega : i ≤ n)] at hc'
  exact ⟨j, hj, (Nat.le_log_iff_pow_le hp.one_lt (by omega)).mpr
    (hc'.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _))), hc'⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1
