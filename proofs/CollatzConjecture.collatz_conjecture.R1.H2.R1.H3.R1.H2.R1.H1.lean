import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1

-- Proof of CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R1.H2.R1.H1
-- Credit: @Twalways

open CollatzConjecture

private def cstep (x : ℕ) : ℕ :=
  if Nat.beq (x % 2) 0 then x / 2 else 3 * x + 1

private lemma cstep_eq (x : ℕ) : cstep x = CollatzConjecture.collatzStep x := by
  unfold cstep CollatzConjecture.collatzStep
  cases h : Nat.beq (x % 2) 0
  · have hne : x % 2 ≠ 0 := by intro he; rw [he] at h; simp at h
    have ho : ¬ Even x := by rw [Nat.even_iff]; omega
    simp [ho]
  · have he : Even x := Nat.even_iff.mpr (Nat.beq_eq.mp h)
    simp [he]

private lemma affine_even {a b q : ℕ} (ha : a % 2 = 0) (hb : b % 2 = 0) :
    collatzStep (a * q + b) = (a / 2) * q + b / 2 := by
  have hev : (a * q + b) % 2 = 0 := by
    have ha' : a = 2 * (a / 2) := by omega
    rw [ha', show 2 * (a / 2) * q + b = 2 * ((a / 2) * q) + b by ring]
    omega
  rw [← cstep_eq, cstep]
  have hbeq : Nat.beq ((a * q + b) % 2) 0 = true := Nat.beq_eq.mpr hev
  rw [hbeq]
  simp only [↓reduceIte]
  have ha' : a = 2 * (a / 2) := by omega
  have hb' : b = 2 * (b / 2) := by omega
  have hmul : a * q + b = 2 * ((a / 2) * q + b / 2) := by
    conv_lhs => rw [ha', hb']
    ring
  rw [hmul, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]

private lemma affine_odd {a b q : ℕ} (ha : a % 2 = 0) (hb : b % 2 = 1) :
    collatzStep (a * q + b) = (3 * a) * q + (3 * b + 1) := by
  have hodd : (a * q + b) % 2 ≠ 0 := by
    have ha' : a = 2 * (a / 2) := by omega
    rw [ha', show 2 * (a / 2) * q + b = 2 * ((a / 2) * q) + b by ring]
    omega
  rw [← cstep_eq, cstep]
  have hbeq : Nat.beq ((a * q + b) % 2) 0 = false := by
    cases hc : Nat.beq ((a * q + b) % 2) 0
    · rfl
    · exact absurd (Nat.beq_eq.mp hc) hodd
  rw [hbeq]
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

private def checkAffine1024 (r q0 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a, b => Nat.ble a 1024 && Nat.blt (a * q0 + b) (1024 * q0 + r)
  | fuel + 1, a, b =>
    if Nat.ble a 1024 && Nat.blt (a * q0 + b) (1024 * q0 + r) then true
    else if Nat.beq (a % 2) 0 then
      if Nat.beq (b % 2) 0 then checkAffine1024 r q0 fuel (a / 2) (b / 2)
      else checkAffine1024 r q0 fuel (3 * a) (3 * b + 1)
    else false

private lemma checkAffine1024_sound (r q0 q : ℕ) (hq : q0 ≤ q) : ∀ fuel a b s : ℕ,
    collatzStep^[s] (1024 * q + r) = a * q + b →
    checkAffine1024 r q0 fuel a b = true →
    ∃ t : ℕ, collatzStep^[t] (1024 * q + r) < 1024 * q + r
  | 0, a, b, s, hval, h => by
    simp only [checkAffine1024, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    refine ⟨s, ?_⟩
    rw [hval]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq
    have hm : a * d ≤ 1024 * d := Nat.mul_le_mul_right d h.1
    linarith
  | fuel + 1, a, b, s, hval, h => by
    simp only [checkAffine1024] at h
    cases hok : (Nat.ble a 1024 && Nat.blt (a * q0 + b) (1024 * q0 + r))
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : Nat.beq (a % 2) 0
      · simp [ha] at h
      · simp only [ha, ↓reduceIte] at h
        have ha0 : a % 2 = 0 := Nat.beq_eq.mp ha
        cases hb : Nat.beq (b % 2) 0
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
          have hb1 : b % 2 = 1 := by
            have hne : b % 2 ≠ 0 := by intro he; rw [he] at hb; simp at hb
            omega
          have hnext : collatzStep^[s + 1] (1024 * q + r) = (3 * a) * q + (3 * b + 1) := by
            rw [Function.iterate_succ_apply', hval, affine_odd ha0 hb1]
          exact checkAffine1024_sound r q0 q hq fuel (3 * a) (3 * b + 1) (s + 1) hnext h
        · simp only [hb, ↓reduceIte] at h
          have hb0 : b % 2 = 0 := Nat.beq_eq.mp hb
          have hnext : collatzStep^[s + 1] (1024 * q + r) = (a / 2) * q + b / 2 := by
            rw [Function.iterate_succ_apply', hval, affine_even ha0 hb0]
          exact checkAffine1024_sound r q0 q hq fuel (a / 2) (b / 2) (s + 1) hnext h
    · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hok
      refine ⟨s, ?_⟩
      rw [hval]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq
      have hm : a * d ≤ 1024 * d := Nat.mul_le_mul_right d hok.1
      linarith

private def memNat (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => if Nat.beq x y then true else memNat x ys

private lemma memNat_false_of_not_mem (x : ℕ) : ∀ l : List ℕ, x ∉ l → memNat x l = false
  | [], _ => rfl
  | y :: ys, h => by
    have hxy : x ≠ y := fun heq => h (heq ▸ List.mem_cons_self)
    have hys : x ∉ ys := fun hmem => h (List.mem_cons_of_mem y hmem)
    simp only [memNat]
    have hbeq : Nat.beq x y = false := by
      cases hc : Nat.beq x y
      · rfl
      · exact absurd (Nat.beq_eq.mp hc) hxy
    rw [hbeq]
    exact memNat_false_of_not_mem x ys hys

private def surv64 : List ℕ :=
  [27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231,
   239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495,
   511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763,
   767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023]

private def checkBlock (f : ℕ → Bool) : ℕ → ℕ → Bool
  | lo, 0 => f lo
  | lo, d + 1 => checkBlock f lo d && checkBlock f (lo + 2 ^ d) d

private lemma checkBlock_sound {f : ℕ → Bool} : ∀ d lo q : ℕ,
    checkBlock f lo d = true → lo ≤ q → q < lo + 2 ^ d → f q = true
  | 0, lo, q, h, h1, h2 => by
    have hq : q = lo := by omega
    simpa [checkBlock, hq] using h
  | d + 1, lo, q, h, h1, h2 => by
    simp only [checkBlock, Bool.and_eq_true] at h
    by_cases hlt : q < lo + 2 ^ d
    · exact checkBlock_sound d lo q h.1 h1 hlt
    · exact checkBlock_sound d (lo + 2 ^ d) q h.2 (by omega) (by rw [pow_succ'] at h2; omega)

private def checkR (r : ℕ) : Bool :=
  if Nat.beq (r % 4) 3 then
    if memNat r surv64 then true
    else checkAffine1024 r (if Nat.blt r 1000 then 1 else 0) 16 1024 r
  else true

private lemma checkAll_ok : checkBlock checkR 0 10 = true := by decide +kernel

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro n hn hmod hnot64
  set r := n % 1024
  set q := n / 1024
  have hr_lt : r < 1024 := Nat.mod_lt n (by omega)
  have hr_ok : checkR r = true := checkBlock_sound 10 0 r checkAll_ok (by omega) (by omega)
  have hr4 : r % 4 = 3 := by omega
  have hbeq4 : Nat.beq (r % 4) 3 = true := Nat.beq_eq.mpr hr4
  have hmem : memNat r surv64 = false := memNat_false_of_not_mem r surv64 hnot64
  dsimp only [checkR] at hr_ok
  rw [hbeq4, hmem] at hr_ok
  simp only [↓reduceIte, Bool.false_eq_true] at hr_ok
  have hq_ge : (if Nat.blt r 1000 then 1 else 0) ≤ q := by
    cases hb : Nat.blt r 1000
    · simp
    · simp only [↓reduceIte]
      have hlt : r < 1000 := Nat.blt_eq.mp hb
      omega
  obtain ⟨s, hlt⟩ :=
    checkAffine1024_sound r (if Nat.blt r 1000 then 1 else 0) q hq_ge 16 1024 r 0 (by simp) hr_ok
  have hdiv : 1024 * q + r = n := Nat.div_add_mod n 1024
  rw [hdiv] at hlt
  exact ⟨s, hlt⟩
