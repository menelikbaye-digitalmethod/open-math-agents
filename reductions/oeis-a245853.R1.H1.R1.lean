import OMAReductions.R_oeis_a245853_R1

namespace OMA.R_oeis_a245853_R1_H1_R1

/- After twelve initial factors the cube of the increment over 500 exponents
vanishes modulo 10^12. The second binomial term recovers four more digits
than the linear approximation. -/
private theorem quadratic (k : ℕ) (hk : 12 ≤ k) :
    12^k % 1000000000000 =
      (12^(12+(k-12)%500)*(1+(k-12)/500*802739429375+Nat.choose ((k-12)/500) 2*802739429375^2)) % 1000000000000 := by
  let A : ZMod 1000000000000 := 12^500
  have inc : A = 1+802739429375 := by decide +kernel
  have nil : (12 : ZMod 1000000000000)^12 * (802739429375 : ZMod 1000000000000)^3 = 0 := by decide +kernel
  have lin (t : ℕ) : (12 : ZMod 1000000000000)^12*A^t =
      12^12*(1+(t : ZMod 1000000000000)*802739429375+(t.choose 2 : ZMod 1000000000000)*802739429375^2) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ A t, ← mul_assoc, ih, inc, Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, Nat.cast_succ]
      push_cast
      linear_combination (t.choose 2 : ZMod 1000000000000) * nil
  let r := (k-12)%500
  let t := (k-12)/500
  have eqn : k = 12+r+500*t := by dsimp [t,r]; omega
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  push_cast
  change (12 : ZMod 1000000000000)^k = 12^(12+r)*(1+(t : ZMod 1000000000000)*802739429375+(t.choose 2 : ZMod 1000000000000)*802739429375^2)
  conv_lhs => rw [eqn, pow_add, pow_mul, pow_add]
  change (12 : ZMod 1000000000000)^12*12^r*A^t = _
  rw [show (12 : ZMod 1000000000000)^12*12^r*A^t = 12^r*(12^12*A^t) by ring, lin]
  rw [pow_add]
  ring

private theorem digitMod (x i : ℕ) (hi : i < 12) :
    x / 10^i % 10 = x % 1000000000000 / 10^i % 10 := by
  have hd : 10^i*10 ∣ 10^12 := by rw [← pow_succ]; exact Nat.pow_dvd_pow 10 (by omega)
  change x / 10^i % 10 = x % 10^12 / 10^i % 10
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x % 10^12),
    Nat.mod_mod_of_dvd x hd]

private theorem early0 (t : Fin 64) :
    0 ∈ Nat.digits 10 (12^(27+t.val)) := by
  let positions : List ℕ := [1, 3, 15, 9, 2, 2, 3, 2, 5, 10, 25, 1, 6, 12, 13, 38, 18, 4, 2, 13, 1, 5, 6, 9, 4, 15, 4, 27, 28, 2, 11, 1, 31, 16, 5, 26, 14, 4, 5, 23, 1, 2, 9, 5, 17, 12, 21, 4, 19, 3, 6, 1, 2, 3, 4, 9, 10, 9, 10, 11, 1, 12, 10, 2]
  have cert : ∀ j : Fin 64, let x := 12^(27+j.val); let i := positions.getD j.val 0;
      10^(i+1) ≤ x ∧ x/10^i%10 = 0 := by decide +kernel
  exact OMA.R_oeis_a245853_R1.digit_mem _ _ (cert t).1 (cert t).2

private theorem early1 (t : Fin 64) :
    0 ∈ Nat.digits 10 (12^(91+t.val)) := by
  let positions : List ℕ := [28, 44, 20, 16, 26, 7, 4, 1, 10, 11, 3, 21, 6, 25, 9, 11, 1, 13, 4, 3, 4, 17, 2, 7, 11, 3, 6, 1, 22, 18, 34, 4, 13, 11, 7, 9, 1, 8, 5, 8, 2, 2, 4, 2, 19, 37, 16, 1, 10, 9, 5, 12, 3, 4, 2, 6, 1, 9, 10, 8, 6, 5, 3, 12]
  have cert : ∀ j : Fin 64, let x := 12^(91+j.val); let i := positions.getD j.val 0;
      10^(i+1) ≤ x ∧ x/10^i%10 = 0 := by decide +kernel
  exact OMA.R_oeis_a245853_R1.digit_mem _ _ (cert t).1 (cert t).2

private theorem early2 (t : Fin 64) :
    0 ∈ Nat.digits 10 (12^(155+t.val)) := by
  let positions : List ℕ := [46, 2, 3, 1, 13, 6, 13, 22, 4, 4, 10, 9, 1, 2, 7, 8, 26, 14, 9, 4, 5, 7, 6, 1, 2, 8, 13, 9, 12, 20, 8, 4, 1, 3, 3, 2, 6, 16, 31, 5, 10, 13, 23, 1, 8, 5, 6, 12, 7, 5, 6, 17, 1, 13, 6, 9, 7, 5, 2, 3, 3, 5, 5, 1]
  have cert : ∀ j : Fin 64, let x := 12^(155+j.val); let i := positions.getD j.val 0;
      10^(i+1) ≤ x ∧ x/10^i%10 = 0 := by decide +kernel
  exact OMA.R_oeis_a245853_R1.digit_mem _ _ (cert t).1 (cert t).2

private theorem early3 (t : Fin 64) :
    0 ∈ Nat.digits 10 (12^(219+t.val)) := by
  let positions : List ℕ := [3, 3, 4, 13, 4, 6, 6, 8, 1, 11, 10, 4, 2, 2, 9, 2, 3, 4, 3, 1, 9, 4, 6, 12, 7, 3, 2, 5, 1, 12, 28, 3, 6, 4, 6, 10, 20, 2, 22, 1, 8, 11, 28, 14, 3, 15, 13, 4, 1, 2, 17, 6, 7, 7, 6, 11, 14, 6, 9, 1, 2, 8, 6, 24]
  have cert : ∀ j : Fin 64, let x := 12^(219+j.val); let i := positions.getD j.val 0;
      10^(i+1) ≤ x ∧ x/10^i%10 = 0 := by decide +kernel
  exact OMA.R_oeis_a245853_R1.digit_mem _ _ (cert t).1 (cert t).2

private theorem early4 (t : Fin 64) :
    0 ∈ Nat.digits 10 (12^(283+t.val)) := by
  let positions : List ℕ := [8, 15, 5, 6, 1, 6, 26, 2, 3, 21, 9, 18, 26, 12, 11, 1, 4, 4, 5, 13, 8, 18, 12, 6, 1, 13, 24, 25, 5, 3, 2, 20, 9, 4, 3, 1, 24, 12, 3, 6, 15, 7, 13, 4, 1, 9, 10, 7, 2, 2, 27, 2, 15, 19, 10, 1, 10, 12, 4, 24, 14, 10, 2, 13]
  have cert : ∀ j : Fin 64, let x := 12^(283+j.val); let i := positions.getD j.val 0;
      10^(i+1) ≤ x ∧ x/10^i%10 = 0 := by decide +kernel
  exact OMA.R_oeis_a245853_R1.digit_mem _ _ (cert t).1 (cert t).2

private theorem early5 (t : Fin 64) :
    0 ∈ Nat.digits 10 (12^(347+t.val)) := by
  let positions : List ℕ := [1, 5, 17, 26, 15, 6, 7, 20, 6, 2, 7, 1, 11, 6, 6, 4, 16, 17, 27, 21, 1, 2, 11, 5, 19, 3, 4, 5, 9, 4, 20, 1, 2, 35, 3, 3, 9, 5, 6, 5, 1, 11, 12, 2, 5, 43, 10, 11, 4, 14, 12, 1, 3, 29, 13, 5, 16, 5, 3, 7, 1, 11, 5, 4]
  have cert : ∀ j : Fin 64, let x := 12^(347+j.val); let i := positions.getD j.val 0;
      10^(i+1) ≤ x ∧ x/10^i%10 = 0 := by decide +kernel
  exact OMA.R_oeis_a245853_R1.digit_mem _ _ (cert t).1 (cert t).2

private theorem early6 (t : Fin 64) :
    0 ∈ Nat.digits 10 (12^(411+t.val)) := by
  let positions : List ℕ := [9, 8, 2, 7, 22, 29, 17, 1, 12, 7, 12, 5, 24, 12, 3, 5, 1, 36, 24, 11, 2, 2, 16, 2, 4, 5, 11, 1, 6, 3, 7, 3, 13, 13, 2, 3, 1, 11, 13, 4, 31, 13, 6, 8, 9, 2, 5, 1, 21, 22, 5, 5, 7, 25, 5, 29, 1, 2, 27, 25, 15, 22, 25, 3]
  have cert : ∀ j : Fin 64, let x := 12^(411+j.val); let i := positions.getD j.val 0;
      10^(i+1) ≤ x ∧ x/10^i%10 = 0 := by decide +kernel
  exact OMA.R_oeis_a245853_R1.digit_mem _ _ (cert t).1 (cert t).2

private theorem early7 (t : Fin 64) :
    0 ∈ Nat.digits 10 (12^(475+t.val)) := by
  let positions : List ℕ := [51, 13, 6, 1, 2, 16, 5, 17, 56, 11, 19, 3, 1, 14, 15, 2, 11, 16, 16, 11, 23, 25, 21, 1, 16, 10, 15, 3, 27, 3, 6, 11, 1, 4, 3, 5, 3, 14, 2, 5, 11, 6, 10, 1, 6, 15, 4, 10, 3, 10, 23, 10, 1, 3, 9, 10, 2, 2, 3, 2, 17, 6, 18, 1]
  have cert : ∀ j : Fin 64, let x := 12^(475+j.val); let i := positions.getD j.val 0;
      10^(i+1) ≤ x ∧ x/10^i%10 = 0 := by decide +kernel
  exact OMA.R_oeis_a245853_R1.digit_mem _ _ (cert t).1 (cert t).2

private theorem early (k : ℕ) (lo : 26 < k) (hi : k < 539) :
    0 ∈ Nat.digits 10 (12^k) := by
  let t : Fin 64 := ⟨(k-27)%64,by omega⟩
  have hx : k = 27+((k-27)/64)*64+t.val := by dsimp [t]; omega
  generalize he : (k-27)/64 = b at hx
  have hb : b < 8 := by omega
  interval_cases b <;> rw [hx]
  · exact early0 t
  · exact early1 t
  · exact early2 t
  · exact early3 t
  · exact early4 t
  · exact early5 t
  · exact early6 t
  · exact early7 t

/-- The remaining exponents in the lower part of the parent residue interval. -/
def H1 : Prop := ∀ k : ℕ, 539 ≤ k → k % 500 ∈ ([0, 1, 3, 5, 6, 8, 10, 12, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 29, 30, 35, 36, 37, 39, 40, 41, 42, 43, 44, 46, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 62, 63, 64, 65, 66, 69, 70, 71, 72, 73, 74, 75, 77, 81, 82, 83, 84, 85, 86, 88, 89, 91, 92, 93, 94, 95, 96, 97, 99, 100, 102, 103, 104, 105, 106, 108, 109, 111, 112, 114, 115, 117, 119, 120, 121, 122, 123, 124] : List ℕ) →
  k % 500 < 62 →
  (∀ i : ℕ, 4 ≤ i → i < 12 →
    (12^(12+(k-12)%500)*(1+(k-12)/500*802739429375+Nat.choose ((k-12)/500) 2*802739429375^2)) % 1000000000000 / 10^i % 10 ≠ 0) →
  0 ∈ Nat.digits 10 (12^k)

/-- The remaining exponents in the upper part of the parent residue interval. -/
def H2 : Prop := ∀ k : ℕ, 539 ≤ k → k % 500 ∈ ([0, 1, 3, 5, 6, 8, 10, 12, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 29, 30, 35, 36, 37, 39, 40, 41, 42, 43, 44, 46, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 62, 63, 64, 65, 66, 69, 70, 71, 72, 73, 74, 75, 77, 81, 82, 83, 84, 85, 86, 88, 89, 91, 92, 93, 94, 95, 96, 97, 99, 100, 102, 103, 104, 105, 106, 108, 109, 111, 112, 114, 115, 117, 119, 120, 121, 122, 123, 124] : List ℕ) →
  62 ≤ k % 500 →
  (∀ i : ℕ, 4 ≤ i → i < 12 →
    (12^(12+(k-12)%500)*(1+(k-12)/500*802739429375+Nat.choose ((k-12)/500) 2*802739429375^2)) % 1000000000000 / 10^i % 10 ≠ 0) →
  0 ∈ Nat.digits 10 (12^k)

theorem main : H1 → H2 → OMA.R_oeis_a245853_R1.H1 := by
  intro h1 h2 k hk hclass
  by_cases small : k < 539
  · exact early k hk small
  by_cases hit : ∃ i : ℕ, 4 ≤ i ∧ i < 12 ∧
      (12^(12+(k-12)%500)*(1+(k-12)/500*802739429375+Nat.choose ((k-12)/500) 2*802739429375^2)) % 1000000000000 / 10^i % 10 = 0
  · obtain ⟨i,_,hi,hd⟩ := hit
    apply OMA.R_oeis_a245853_R1.digit_mem i _
    · calc
        10^(i+1) ≤ 10^(12:ℕ) := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ 12^(40:ℕ) := by decide
        _ ≤ 12^k := Nat.pow_le_pow_right (by decide) (by omega)
    · rwa [digitMod _ _ hi,quadratic _ (by omega)]
  · have miss := fun i l u h => hit ⟨i,l,u,h⟩
    by_cases lower : k % 500 < 62
    · exact h1 k (by omega) hclass lower miss
    · exact h2 k (by omega) hclass (by omega) miss

end OMA.R_oeis_a245853_R1_H1_R1
