import OMAReductions.R_oeis_a238940_R1

namespace OMA.R_oeis_a238940_R1_H1_R1

/- After eight initial factors the square of the increment over 500 exponents
vanishes modulo 10^8. This makes all eight trailing digits computable with
one affine expression in the block number, even for a nonunit base. -/
private theorem affine (k : ℕ) (hk : 8 ≤ k) :
    4^k % 100000000 =
      (4^(8+(k-8)%500)*(1+(k-8)/500*68069375)) % 100000000 := by
  let A : ZMod 100000000 := 4^500
  have inc : A = 1+68069375 := by decide +kernel
  have nil : (4 : ZMod 100000000)^8 * (68069375 : ZMod 100000000)^2 = 0 := by decide +kernel
  have lin (t : ℕ) : (4 : ZMod 100000000)^8*A^t =
      4^8*(1+(t : ZMod 100000000)*68069375) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ A t, ← mul_assoc, ih, inc, Nat.cast_succ]
      linear_combination (t : ZMod 100000000) * nil
  let r := (k-8)%500
  let t := (k-8)/500
  have eqn : k = 8+r+500*t := by dsimp [t,r]; omega
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  push_cast
  change (4 : ZMod 100000000)^k = 4^(8+r)*(1+(t : ZMod 100000000)*68069375)
  conv_lhs => rw [eqn, pow_add, pow_mul, pow_add]
  change (4 : ZMod 100000000)^8*4^r*A^t = _
  rw [show (4 : ZMod 100000000)^8*4^r*A^t = 4^r*(4^8*A^t) by ring, lin]
  rw [pow_add]
  ring

private theorem digitMod (x i : ℕ) (hi : i < 8) :
    x / 10^i % 10 = x % 100000000 / 10^i % 10 := by
  have hd : 10^i*10 ∣ 10^8 := by rw [← pow_succ]; exact Nat.pow_dvd_pow 10 (by omega)
  change x / 10^i % 10 = x % 10^8 / 10^i % 10
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x % 10^8),
    Nat.mod_mod_of_dvd x hd]

private theorem early0 (t : Fin 64) :
    0 ∈ Nat.digits 10 (4^(44+t.val)) := by
  let positions : List ℕ := [2, 12, 11, 14, 3, 4, 4, 1, 2, 2, 6, 2, 2, 3, 17, 5, 6, 1, 15, 5, 13, 8, 10, 26, 13, 3, 12, 1, 3, 8, 8, 26, 6, 29, 20, 15, 14, 1, 6, 3, 4, 4, 5, 14, 38, 3, 4, 1, 25, 6, 2, 7, 8, 5, 4, 7, 4, 1, 2, 2, 16, 2, 2, 18]
  have cert : ∀ j : Fin 64, let x := 4^(44+j.val); let i := positions.getD j.val 0;
      10^(i+1) ≤ x ∧ x/10^i%10 = 0 := by decide +kernel
  exact OMA.R_oeis_a238940_R1.digit_mem _ _ (cert t).1 (cert t).2

private theorem early1 (t : Fin 64) :
    0 ∈ Nat.digits 10 (4^(108+t.val)) := by
  let positions : List ℕ := [6, 3, 3, 1, 6, 6, 21, 8, 21, 11, 6, 9, 10, 1, 9, 26, 6, 3, 4, 4, 13, 14, 8, 1, 14, 11, 7, 6, 8, 15, 19, 7, 7, 1, 3, 30, 2, 7, 7, 8, 13, 15, 10, 1, 2, 2, 29, 2, 2, 4, 6, 9, 8, 1, 6, 3, 16, 5, 8, 12, 16, 7, 7, 1]
  have cert : ∀ j : Fin 64, let x := 4^(108+j.val); let i := positions.getD j.val 0;
      10^(i+1) ≤ x ∧ x/10^i%10 = 0 := by decide +kernel
  exact OMA.R_oeis_a238940_R1.digit_mem _ _ (cert t).1 (cert t).2

private theorem early2 (t : Fin 64) :
    0 ∈ Nat.digits 10 (4^(172+t.val)) := by
  let positions : List ℕ := [17, 4, 19, 12, 10, 9, 11, 27, 8, 1, 6, 8, 15, 7, 7, 12, 6, 10, 12, 1, 4, 26, 2, 17, 17, 8, 25, 26, 16, 1, 2, 2, 4, 2, 2, 13, 13, 7, 19, 1, 10, 6, 15, 16, 52, 42, 3, 4, 23, 1, 7, 7, 10, 10, 8, 10, 11, 4, 3, 1, 5, 6, 52, 10]
  have cert : ∀ j : Fin 64, let x := 4^(172+j.val); let i := positions.getD j.val 0;
      10^(i+1) ≤ x ∧ x/10^i%10 = 0 := by decide +kernel
  exact OMA.R_oeis_a238940_R1.digit_mem _ _ (cert t).1 (cert t).2

private theorem early3 (t : Fin 64) :
    0 ∈ Nat.digits 10 (4^(236+t.val)) := by
  let positions : List ℕ := [24, 3, 24, 11, 3, 1, 6, 7, 2, 3, 3, 26, 8, 28, 14, 1, 2, 2, 3, 2, 2, 8, 8, 21, 14, 1, 6, 13, 19, 7, 5, 12, 14, 5, 4, 1, 11, 15, 3, 9, 3, 4, 4, 12, 14, 1, 9, 6, 4, 9, 36, 8, 13, 11, 13, 1, 8, 9, 2, 31, 24, 4, 3, 6]
  have cert : ∀ j : Fin 64, let x := 4^(236+j.val); let i := positions.getD j.val 0;
      10^(i+1) ≤ x ∧ x/10^i%10 = 0 := by decide +kernel
  exact OMA.R_oeis_a238940_R1.digit_mem _ _ (cert t).1 (cert t).2

private theorem early4 (t : Fin 64) :
    0 ∈ Nat.digits 10 (4^(300+t.val)) := by
  let positions : List ℕ := [10, 1, 2, 2, 8, 2, 2, 3, 4, 4, 10, 1, 13, 10, 5, 10, 42, 10, 8, 3, 4, 1, 3, 10, 6, 9, 5, 15, 5, 6, 5, 1, 35, 3, 8, 27, 4, 6, 16, 3, 5, 1, 34, 11, 2, 16, 12, 8, 21, 21, 57, 1, 2, 2, 5, 2, 2, 5, 20, 3, 3, 1, 8, 27]
  have cert : ∀ j : Fin 64, let x := 4^(300+j.val); let i := positions.getD j.val 0;
      10^(i+1) ≤ x ∧ x/10^i%10 = 0 := by decide +kernel
  exact OMA.R_oeis_a238940_R1.digit_mem _ _ (cert t).1 (cert t).2

private theorem early5 (t : Fin 64) :
    0 ∈ Nat.digits 10 (4^(364+t.val)) := by
  let positions : List ℕ := [38, 9, 15, 7, 5, 20, 5, 1, 7, 7, 9, 3, 7, 13, 35, 17, 8, 1, 4, 5, 5, 19, 8, 4, 6, 10, 9, 1, 3, 4, 2, 10, 4, 10, 9, 6, 20, 1, 2, 2, 4, 2, 2, 20, 20, 6, 40, 1, 26, 3, 23, 19, 10, 24, 10, 25, 22, 1, 19, 20, 13, 5, 9, 25]
  have cert : ∀ j : Fin 64, let x := 4^(364+j.val); let i := positions.getD j.val 0;
      10^(i+1) ≤ x ∧ x/10^i%10 = 0 := by decide +kernel
  exact OMA.R_oeis_a238940_R1.digit_mem _ _ (cert t).1 (cert t).2

private theorem early6 (t : Fin 64) :
    0 ∈ Nat.digits 10 (4^(428+t.val)) := by
  let positions : List ℕ := [9, 4, 6, 1, 9, 32, 12, 10, 10, 27, 27, 15, 10, 1, 7, 7, 2, 12, 7, 37, 12, 9, 7, 1, 2, 2, 17, 2, 2, 15, 16, 11, 6, 1, 4, 4, 14, 14, 15, 19, 3, 20, 5, 1, 27, 13, 7, 14, 23, 25, 26, 18, 3, 1, 9, 4, 4, 8, 9, 3, 11, 7, 3, 1]
  have cert : ∀ j : Fin 64, let x := 4^(428+j.val); let i := positions.getD j.val 0;
      10^(i+1) ≤ x ∧ x/10^i%10 = 0 := by decide +kernel
  exact OMA.R_oeis_a238940_R1.digit_mem _ _ (cert t).1 (cert t).2

private theorem early7 (t : Fin 64) :
    0 ∈ Nat.digits 10 (4^(492+t.val)) := by
  let positions : List ℕ := [22, 17, 2, 3, 3, 14, 17, 5, 5, 1, 2, 2, 3, 2, 2, 15, 12, 4, 4, 1, 22, 53, 16, 9, 10, 4, 5, 16, 8, 1, 4, 13, 3, 21, 3, 18, 21, 18, 4, 1, 6, 14, 35, 24, 22, 8, 12, 21, 21, 1, 17, 13, 2, 10, 8, 31, 3, 5, 12, 1, 2, 2, 7, 2]
  have cert : ∀ j : Fin 64, let x := 4^(492+j.val); let i := positions.getD j.val 0;
      10^(i+1) ≤ x ∧ x/10^i%10 = 0 := by decide +kernel
  exact OMA.R_oeis_a238940_R1.digit_mem _ _ (cert t).1 (cert t).2

private theorem early (k : ℕ) (lo : 43 < k) (hi : k < 556) :
    0 ∈ Nat.digits 10 (4^k) := by
  let t : Fin 64 := ⟨(k-44)%64,by omega⟩
  have hx : k = 44+((k-44)/64)*64+t.val := by dsimp [t]; omega
  generalize he : (k-44)/64 = b at hx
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
def H1 : Prop := ∀ k : ℕ, 556 ≤ k → k % 500 ∈ ([0, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 45, 46, 47, 49, 50, 54, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 70, 73, 74, 75, 76, 77, 78, 79, 80, 82, 84, 85, 86, 87, 88, 90, 92, 93, 95, 96, 97, 98, 99, 100, 104, 107, 108, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 126, 127, 128] : List ℕ) →
  k % 500 < 64 →
  (∀ i : ℕ, 4 ≤ i → i < 8 →
    (4^(8+(k-8)%500)*(1+(k-8)/500*68069375)) % 100000000 / 10^i % 10 ≠ 0) →
  0 ∈ Nat.digits 10 (4^k)

/-- The remaining exponents in the upper part of the parent residue interval. -/
def H2 : Prop := ∀ k : ℕ, 556 ≤ k → k % 500 ∈ ([0, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 45, 46, 47, 49, 50, 54, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 70, 73, 74, 75, 76, 77, 78, 79, 80, 82, 84, 85, 86, 87, 88, 90, 92, 93, 95, 96, 97, 98, 99, 100, 104, 107, 108, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 126, 127, 128] : List ℕ) →
  64 ≤ k % 500 →
  (∀ i : ℕ, 4 ≤ i → i < 8 →
    (4^(8+(k-8)%500)*(1+(k-8)/500*68069375)) % 100000000 / 10^i % 10 ≠ 0) →
  0 ∈ Nat.digits 10 (4^k)

theorem main : H1 → H2 → OMA.R_oeis_a238940_R1.H1 := by
  intro h1 h2 k hk hclass
  by_cases small : k < 556
  · exact early k hk small
  by_cases hit : ∃ i : ℕ, 4 ≤ i ∧ i < 8 ∧
      (4^(8+(k-8)%500)*(1+(k-8)/500*68069375)) % 100000000 / 10^i % 10 = 0
  · obtain ⟨i,_,hi,hd⟩ := hit
    apply OMA.R_oeis_a238940_R1.digit_mem i _
    · calc
        10^(i+1) ≤ 10^(8:ℕ) := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ 4^(40:ℕ) := by decide
        _ ≤ 4^k := Nat.pow_le_pow_right (by decide) (by omega)
    · rwa [digitMod _ _ hi,affine _ (by omega)]
  · have miss := fun i l u h => hit ⟨i,l,u,h⟩
    by_cases lower : k % 500 < 64
    · exact h1 k (by omega) hclass lower miss
    · exact h2 k (by omega) hclass (by omega) miss

end OMA.R_oeis_a238940_R1_H1_R1
