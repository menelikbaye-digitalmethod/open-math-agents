import OMAReductions.R_oeis_a078466_R1

-- Reduction oeis-a078466.R1.H1.R1 of step oeis-a078466.R1.H1
-- Credit: @zukhriddingit

namespace OMA.R_oeis_a078466_R1_H1_R1

open OMA.S_oeis_a078466

/-- The set of times at which the rule adds the two terms is eventually periodic. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → ∃ s p : ℕ, 0 < p ∧ ∀ i ≥ s,
  ((x n (i+1) + x n (i+2)) % 2 = 1 ↔
    (x n (i+p+1) + x n (i+p+2)) % 2 = 1)

/-- The set of times at which the rule halves the second term minus the first is eventually periodic. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → ∃ s p : ℕ, 0 < p ∧ ∀ i ≥ s,
  (((x n (i+1) + x n (i+2)) % 2 = 0 ∧ x n (i+1) ≤ x n (i+2)) ↔
   ((x n (i+p+1) + x n (i+p+2)) % 2 = 0 ∧ x n (i+p+1) ≤ x n (i+p+2)))

lemma repeat_multiple {P : ℕ → Prop} {s p : ℕ}
    (h : ∀ i ≥ s, P i ↔ P (i+p)) (k i : ℕ) (hi : s ≤ i) :
    P i ↔ P (i + k*p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simpa only [Nat.succ_mul, ← Nat.add_assoc] using ih.trans (h (i+k*p) (by omega))

lemma twice_up {a b : ℕ} (h : (a+b)%2 ≠ 1) (hab : a ≤ b) :
    2*(step a b : ℤ) = (b : ℤ)-a := by
  simp only [step, if_neg h, max_eq_right hab, min_eq_left hab]
  omega

lemma twice_down {a b : ℕ} (h : (a+b)%2 ≠ 1) (hab : b ≤ a) :
    2*(step a b : ℤ) = (a : ℤ)-b := by
  simp only [step, if_neg h, max_eq_left hab, min_eq_right hab]
  omega

/-- Two pairs using the same branch preserve the absolute determinant on addition
and halve it on either subtraction. -/
lemma determinant_step {a b c d : ℕ}
    (hp : (a+b)%2 = 1 ↔ (c+d)%2 = 1)
    (hu : ((a+b)%2 = 0 ∧ a ≤ b) ↔ ((c+d)%2 = 0 ∧ c ≤ d)) :
    (if (a+b)%2 = 1 then 1 else 2) *
      Int.natAbs ((b:ℤ)*step c d - (step a b:ℤ)*d) =
      Int.natAbs ((a:ℤ)*d - (b:ℤ)*c) := by
  by_cases ha : (a+b)%2 = 1
  · have hc := hp.mp ha
    have e : (b:ℤ)*step c d - (step a b:ℤ)*d = -((a:ℤ)*d - (b:ℤ)*c) := by
      simp only [step, if_pos ha, if_pos hc, Nat.cast_add]
      ring
    rw [if_pos ha, one_mul, e, Int.natAbs_neg]
  · have hc : (c+d)%2 ≠ 1 := fun h => ha (hp.mpr h)
    have ha0 : (a+b)%2 = 0 := by omega
    have hc0 : (c+d)%2 = 0 := by omega
    have expand : 2*((b:ℤ)*step c d - (step a b:ℤ)*d) =
        (b:ℤ)*(2*(step c d:ℤ)) - (2*(step a b:ℤ))*d := by ring
    by_cases hab : a ≤ b
    · have hcd := (hu.mp ⟨ha0, hab⟩).2
      have e : 2*((b:ℤ)*step c d - (step a b:ℤ)*d) = (a:ℤ)*d - (b:ℤ)*c := by
        rw [expand, twice_up ha hab, twice_up hc hcd]
        ring
      simpa only [if_neg ha, Int.natAbs_mul, show (2:ℤ).natAbs = 2 by rfl] using congrArg Int.natAbs e
    · have hcd : ¬ c ≤ d := fun h => hab (hu.mpr ⟨hc0,h⟩).2
      have e : 2*((b:ℤ)*step c d - (step a b:ℤ)*d) = -((a:ℤ)*d - (b:ℤ)*c) := by
        rw [expand, twice_down ha (by omega), twice_down hc (by omega)]
        ring
      simpa only [if_neg ha, Int.natAbs_mul, Int.natAbs_neg, show (2:ℤ).natAbs = 2 by rfl]
        using congrArg Int.natAbs e

lemma subtraction_often (y : ℕ → ℕ) (r : ∀ i, y (i+2) = step (y i) (y (i+1)))
    (i : ℕ) : ∃ j ≥ i, (y j + y (j+1))%2 ≠ 1 := by
  by_cases h0 : (y i + y (i+1))%2 = 1
  · by_cases h1 : (y (i+1) + y (i+2))%2 = 1
    · have h2 : y (i+2) = y i + y (i+1) := by simpa [step, h0] using r i
      have h3 : y (i+3) = y (i+1) + y (i+2) := by simpa [step, h1] using r (i+1)
      exact ⟨i+2, by omega, by change (y (i+2) + y (i+3))%2 ≠ 1; omega⟩
    · exact ⟨i+1, by omega, h1⟩
  · exact ⟨i, le_rfl, h0⟩

lemma determinant_vanishes (D C : ℕ → ℕ) (rate : ∀ i, C i * D (i+1) = D i)
    (rates : ∀ i, C i = 1 ∨ C i = 2) (halves : ∀ i, ∃ j ≥ i, C j = 2) :
    ∃ i, D i = 0 := by
  classical
  have attained : ∃ z, ∃ i, D i = z := ⟨D 0, 0, rfl⟩
  obtain ⟨i, hi⟩ := Nat.find_spec attained
  have floor (j : ℕ) : Nat.find attained ≤ D j := Nat.find_min' attained ⟨j,rfl⟩
  have dec : Antitone D := antitone_nat_of_succ_le fun j => by
    have h := rate j
    rcases rates j with h' | h' <;> rw [h'] at h <;> omega
  obtain ⟨j, hij, hj⟩ := halves i
  have h := rate j
  rw [hj] at h
  have hle := dec hij
  have hb := floor (j+1)
  exact ⟨j+1, by omega⟩

lemma primitive_left {a b c d : ℕ} (hab : Nat.Coprime a b) (hcd : Nat.Coprime c d)
    (h : a*d = b*c) : a = c := by
  apply Nat.dvd_antisymm
  · exact hab.dvd_mul_left.mp ⟨d,h.symm⟩
  · exact hcd.dvd_mul_right.mp ⟨b, h.trans (Nat.mul_comm b c)⟩

lemma bounded_of_repeat (y : ℕ → ℕ) (r : ∀ i, y (i+2) = step (y i) (y (i+1)))
    {s p : ℕ} (hp : 0 < p) (ha : y s = y (s+p)) (hb : y (s+1) = y (s+p+1)) :
    ∃ B, ∀ i, y i ≤ B := by
  have per (j : ℕ) : y (s+j) = y (s+p+j) := by
    induction j using Nat.twoStepInduction with
    | zero => exact ha
    | one => exact hb
    | more j h0 h1 =>
      simpa only [← Nat.add_assoc, r] using congrArg₂ step h0 h1
  refine ⟨(Finset.range (s+p)).sup y, ?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hsmall : i < s+p
    · exact Finset.le_sup (f := y) (Finset.mem_range.mpr hsmall)
    · have h := per (i-p-s)
      rw [show s + (i-p-s) = i-p by omega, show s+p+(i-p-s) = i by omega] at h
      rw [← h]
      exact ih (i-p) (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a078466_R1.H1 := by
  intro addTimes upTimes n hn
  obtain ⟨s₁,p₁,hp₁,h₁⟩ := addTimes n hn
  obtain ⟨s₂,p₂,hp₂,h₂⟩ := upTimes n hn
  let s := max s₁ s₂
  let p := p₁*p₂
  let y := fun i => x n (i+1)
  have r (i) : y (i+2) = step (y i) (y (i+1)) := rfl
  let D := fun i => Int.natAbs ((y (s+i):ℤ)*y (s+i+p+1) - (y (s+i+1):ℤ)*y (s+i+p))
  let C := fun i => if (y (s+i) + y (s+i+1))%2 = 1 then 1 else 2
  have rate (i) : C i * D (i+1) = D i := by
    have hs₁ : s₁ ≤ s+i := (le_max_left _ _).trans (Nat.le_add_right s i)
    have hs₂ : s₂ ≤ s+i := (le_max_right _ _).trans (Nat.le_add_right s i)
    have hp := repeat_multiple (P := fun j => (y j + y (j+1))%2 = 1) h₁ p₂ (s+i) hs₁
    have hu := repeat_multiple (P := fun j => (y j + y (j+1))%2 = 0 ∧ y j ≤ y (j+1))
      h₂ p₁ (s+i) hs₂
    rw [Nat.mul_comm p₂ p₁] at hp
    have h := determinant_step hp hu
    change C i * Int.natAbs ((y (s+i+1):ℤ)*y (s+i+1+p+1) -
      (y (s+i+2):ℤ)*y (s+i+1+p)) = D i
    rw [show s+i+1+p+1 = s+i+p+2 by omega, show s+i+1+p = s+i+p+1 by omega, r, r]
    exact h
  have rates (i) : C i = 1 ∨ C i = 2 := by dsimp [C]; split <;> simp
  have halves (i) : ∃ j ≥ i, C j = 2 := by
    obtain ⟨k,hk,h⟩ := subtraction_often y r (s+i)
    refine ⟨k-s, by omega, ?_⟩
    simp [C, show s+(k-s)=k by omega, h]
  obtain ⟨i,hi⟩ := determinant_vanishes D C rate rates halves
  have e : (y (s+i):ℤ)*y (s+i+p+1) - (y (s+i+1):ℤ)*y (s+i+p) = 0 := Int.natAbs_eq_zero.mp hi
  have cross : y (s+i)*y (s+i+p+1) = y (s+i+1)*y (s+i+p) := by exact_mod_cast sub_eq_zero.mp e
  have hleft := OMA.R_oeis_a078466_R1.x_coprime n (s+i)
  have hright := OMA.R_oeis_a078466_R1.x_coprime n (s+i+p)
  exact bounded_of_repeat y r (Nat.mul_pos hp₁ hp₂)
    (primitive_left hleft hright cross) (primitive_left hleft.symm hright.symm cross.symm)

end OMA.R_oeis_a078466_R1_H1_R1
