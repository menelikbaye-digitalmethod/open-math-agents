import OMAReductions.R_oeis_a238939_R1

namespace OMA.R_oeis_a238939_R1_H2_R1

/- After eight initial factors the square of the increment over 500 exponents
vanishes modulo 10^8. This makes all eight trailing digits computable with
one affine expression in the block number, even for a nonunit base. -/
private theorem affine (k : ℕ) (hk : 8 ≤ k) :
    3^k % 100000000 =
      (3^(8+(k-8)%500)*(1+(k-8)/500*77610000)) % 100000000 := by
  let A : ZMod 100000000 := 3^500
  have inc : A = 1+77610000 := by decide +kernel
  have nil : (3 : ZMod 100000000)^8 * (77610000 : ZMod 100000000)^2 = 0 := by decide +kernel
  have lin (t : ℕ) : (3 : ZMod 100000000)^8*A^t =
      3^8*(1+(t : ZMod 100000000)*77610000) := by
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
  change (3 : ZMod 100000000)^k = 3^(8+r)*(1+(t : ZMod 100000000)*77610000)
  conv_lhs => rw [eqn, pow_add, pow_mul, pow_add]
  change (3 : ZMod 100000000)^8*3^r*A^t = _
  rw [show (3 : ZMod 100000000)^8*3^r*A^t = 3^r*(3^8*A^t) by ring, lin]
  rw [pow_add]
  ring

private theorem digitMod (x i : ℕ) (hi : i < 8) :
    x / 10^i % 10 = x % 100000000 / 10^i % 10 := by
  have hd : 10^i*10 ∣ 10^8 := by rw [← pow_succ]; exact Nat.pow_dvd_pow 10 (by omega)
  change x / 10^i % 10 = x % 10^8 / 10^i % 10
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x % 10^8),
    Nat.mod_mod_of_dvd x hd]

private theorem early0 (t : Fin 64) :
    0 ∈ Nat.digits 10 (3^(69+t.val)) := by
  let positions : List ℕ := [18, 5, 16, 12, 12, 9, 1, 14, 17, 7, 10, 1, 1, 1, 5, 4, 2, 12, 9, 3, 3, 5, 6, 2, 23, 22, 1, 6, 6, 8, 3, 1, 1, 1, 2, 2, 20, 16, 6, 15, 15, 2, 12, 12, 3, 3, 1, 4, 17, 7, 5, 1, 1, 1, 23, 12, 26, 11, 9, 5, 3, 15, 10, 29]
  have cert : ∀ j : Fin 64, let x := 3^(69+j.val); let i := positions.getD j.val 0;
      10^(i+1) ≤ x ∧ x/10^i%10 = 0 := by decide +kernel
  exact OMA.R_oeis_a238939_R1.digit_mem _ _ (cert t).1 (cert t).2

private theorem early1 (t : Fin 64) :
    0 ∈ Nat.digits 10 (3^(133+t.val)) := by
  let positions : List ℕ := [6, 14, 1, 56, 9, 2, 3, 1, 1, 1, 10, 24, 12, 5, 4, 4, 2, 7, 7, 22, 4, 4, 1, 23, 3, 6, 2, 1, 1, 1, 3, 6, 11, 51, 6, 23, 23, 24, 17, 6, 10, 8, 1, 6, 5, 16, 27, 1, 1, 1, 8, 8, 2, 11, 41, 4, 4, 8, 8, 2, 18, 18, 1, 23]
  have cert : ∀ j : Fin 64, let x := 3^(133+j.val); let i := positions.getD j.val 0;
      10^(i+1) ≤ x ∧ x/10^i%10 = 0 := by decide +kernel
  exact OMA.R_oeis_a238939_R1.digit_mem _ _ (cert t).1 (cert t).2

private theorem early2 (t : Fin 64) :
    0 ∈ Nat.digits 10 (3^(197+t.val)) := by
  let positions : List ℕ := [6, 4, 5, 1, 1, 1, 2, 2, 18, 5, 3, 3, 5, 2, 16, 26, 4, 10, 1, 3, 18, 16, 4, 1, 1, 1, 8, 3, 4, 4, 19, 15, 12, 3, 13, 9, 44, 4, 1, 19, 81, 2, 7, 1, 1, 1, 11, 15, 3, 8, 14, 15, 2, 6, 32, 10, 4, 9, 1, 12, 4, 8, 2, 1]
  have cert : ∀ j : Fin 64, let x := 3^(197+j.val); let i := positions.getD j.val 0;
      10^(i+1) ≤ x ∧ x/10^i%10 = 0 := by decide +kernel
  exact OMA.R_oeis_a238939_R1.digit_mem _ _ (cert t).1 (cert t).2

private theorem early3 (t : Fin 64) :
    0 ∈ Nat.digits 10 (3^(261+t.val)) := by
  let positions : List ℕ := [1, 1, 8, 22, 20, 5, 7, 35, 16, 21, 15, 12, 19, 16, 1, 4, 16, 9, 19, 1, 1, 1, 5, 5, 2, 15, 31, 7, 7, 8, 8, 2, 10, 40, 1, 3, 3, 5, 24, 1, 1, 1, 2, 2, 11, 21, 40, 20, 9, 2, 8, 6, 6, 9, 1, 30, 26, 6, 6, 1, 1, 1, 3, 20]
  have cert : ∀ j : Fin 64, let x := 3^(261+j.val); let i := positions.getD j.val 0;
      10^(i+1) ≤ x ∧ x/10^i%10 = 0 := by decide +kernel
  exact OMA.R_oeis_a238939_R1.digit_mem _ _ (cert t).1 (cert t).2

private theorem early4 (t : Fin 64) :
    0 ∈ Nat.digits 10 (3^(325+t.val)) := by
  let positions : List ℕ := [13, 5, 8, 3, 14, 8, 8, 9, 9, 3, 1, 13, 6, 2, 5, 1, 1, 1, 50, 21, 11, 4, 9, 29, 2, 4, 20, 24, 5, 5, 1, 15, 9, 12, 2, 1, 1, 1, 17, 9, 4, 17, 10, 9, 6, 7, 7, 22, 6, 4, 1, 7, 4, 23, 11, 1, 1, 1, 15, 9, 2, 7, 13, 6]
  have cert : ∀ j : Fin 64, let x := 3^(325+j.val); let i := positions.getD j.val 0;
      10^(i+1) ≤ x ∧ x/10^i%10 = 0 := by decide +kernel
  exact OMA.R_oeis_a238939_R1.digit_mem _ _ (cert t).1 (cert t).2

private theorem early5 (t : Fin 64) :
    0 ∈ Nat.digits 10 (3^(389+t.val)) := by
  let positions : List ℕ := [5, 25, 13, 2, 7, 6, 1, 4, 4, 3, 17, 1, 1, 1, 2, 2, 9, 6, 6, 15, 29, 2, 15, 8, 5, 5, 1, 13, 7, 14, 16, 1, 1, 1, 8, 27, 41, 3, 3, 5, 5, 4, 17, 8, 12, 7, 1, 9, 6, 2, 7, 1, 1, 1, 11, 3, 8, 12, 11, 8, 2, 25, 5, 3]
  have cert : ∀ j : Fin 64, let x := 3^(389+j.val); let i := positions.getD j.val 0;
      10^(i+1) ≤ x ∧ x/10^i%10 = 0 := by decide +kernel
  exact OMA.R_oeis_a238939_R1.digit_mem _ _ (cert t).1 (cert t).2

private theorem early6 (t : Fin 64) :
    0 ∈ Nat.digits 10 (3^(453+t.val)) := by
  let positions : List ℕ := [3, 28, 1, 21, 5, 13, 2, 1, 1, 1, 10, 9, 17, 8, 5, 17, 8, 7, 6, 3, 36, 6, 1, 11, 11, 6, 5, 1, 1, 1, 5, 5, 2, 4, 4, 10, 9, 49, 3, 2, 19, 15, 1, 6, 19, 19, 25, 1, 1, 1, 2, 2, 3, 3, 5, 16, 23, 2, 25, 25, 7, 21, 1, 11]
  have cert : ∀ j : Fin 64, let x := 3^(453+j.val); let i := positions.getD j.val 0;
      10^(i+1) ≤ x ∧ x/10^i%10 = 0 := by decide +kernel
  exact OMA.R_oeis_a238939_R1.digit_mem _ _ (cert t).1 (cert t).2

private theorem early7 (t : Fin 64) :
    0 ∈ Nat.digits 10 (3^(517+t.val)) := by
  let positions : List ℕ := [3, 3, 12, 1, 1, 1, 7, 8, 8, 12, 17, 39, 15, 6, 22, 17, 7, 13, 1, 4, 10, 2, 6, 1, 1, 1, 16, 7, 9, 6, 16, 5, 2, 3, 3, 11, 13, 3, 1, 24, 29, 17, 2, 1, 1, 1, 18, 18, 59, 10, 3, 8, 16, 10, 6, 17, 23, 5, 1, 33, 15, 15, 24, 1]
  have cert : ∀ j : Fin 64, let x := 3^(517+j.val); let i := positions.getD j.val 0;
      10^(i+1) ≤ x ∧ x/10^i%10 = 0 := by decide +kernel
  exact OMA.R_oeis_a238939_R1.digit_mem _ _ (cert t).1 (cert t).2

private theorem early (k : ℕ) (lo : 68 < k) (hi : k < 581) :
    0 ∈ Nat.digits 10 (3^k) := by
  let t : Fin 64 := ⟨(k-69)%64,by omega⟩
  have hx : k = 69+((k-69)/64)*64+t.val := by dsimp [t]; omega
  generalize he : (k-69)/64 = b at hx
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
def H1 : Prop := ∀ k : ℕ, 581 ≤ k → k % 500 ∈ ([133, 134, 136, 137, 143, 144, 145, 146, 147, 148, 150, 151, 152, 153, 154, 156, 158, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 176, 177, 178, 179, 183, 184, 186, 187, 188, 189, 190, 191, 193, 194, 196, 197, 198, 199, 205, 206, 209, 211, 212, 213, 214, 217, 218, 219, 223, 225, 226, 227, 228, 229, 231, 232, 233, 234, 236, 237, 239, 243, 244, 246, 247, 248, 250, 251, 252, 253, 254, 256, 257] : List ℕ) →
  k % 500 < 195 →
  (∀ i : ℕ, 4 ≤ i → i < 8 →
    (3^(8+(k-8)%500)*(1+(k-8)/500*77610000)) % 100000000 / 10^i % 10 ≠ 0) →
  0 ∈ Nat.digits 10 (3^k)

/-- The remaining exponents in the upper part of the parent residue interval. -/
def H2 : Prop := ∀ k : ℕ, 581 ≤ k → k % 500 ∈ ([133, 134, 136, 137, 143, 144, 145, 146, 147, 148, 150, 151, 152, 153, 154, 156, 158, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 176, 177, 178, 179, 183, 184, 186, 187, 188, 189, 190, 191, 193, 194, 196, 197, 198, 199, 205, 206, 209, 211, 212, 213, 214, 217, 218, 219, 223, 225, 226, 227, 228, 229, 231, 232, 233, 234, 236, 237, 239, 243, 244, 246, 247, 248, 250, 251, 252, 253, 254, 256, 257] : List ℕ) →
  195 ≤ k % 500 →
  (∀ i : ℕ, 4 ≤ i → i < 8 →
    (3^(8+(k-8)%500)*(1+(k-8)/500*77610000)) % 100000000 / 10^i % 10 ≠ 0) →
  0 ∈ Nat.digits 10 (3^k)

theorem main : H1 → H2 → OMA.R_oeis_a238939_R1.H2 := by
  intro h1 h2 k hk hclass
  by_cases small : k < 581
  · exact early k hk small
  by_cases hit : ∃ i : ℕ, 4 ≤ i ∧ i < 8 ∧
      (3^(8+(k-8)%500)*(1+(k-8)/500*77610000)) % 100000000 / 10^i % 10 = 0
  · obtain ⟨i,_,hi,hd⟩ := hit
    apply OMA.R_oeis_a238939_R1.digit_mem i _
    · calc
        10^(i+1) ≤ 10^(8:ℕ) := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ 3^(40:ℕ) := by decide
        _ ≤ 3^k := Nat.pow_le_pow_right (by decide) (by omega)
    · rwa [digitMod _ _ hi,affine _ (by omega)]
  · have miss := fun i l u h => hit ⟨i,l,u,h⟩
    by_cases lower : k % 500 < 195
    · exact h1 k (by omega) hclass lower miss
    · exact h2 k (by omega) hclass (by omega) miss

end OMA.R_oeis_a238939_R1_H2_R1
