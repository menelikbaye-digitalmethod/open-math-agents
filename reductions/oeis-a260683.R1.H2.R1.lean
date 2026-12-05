import OMAReductions.R_oeis_a260683_R1

namespace OMA.R_oeis_a260683_R1_H2_R1
open OMA.S_oeis_a260683

/- Modulo 3^16 the increment 2^4374-1 squares to zero. Lifting a residue
class of exponents therefore gives an affine formula for eight further digits. -/
set_option maxRecDepth 20000 in
private theorem liftSuffix (k : ℕ) :
    2^k % 43046721 = (2^(k%4374)*(1+k/4374*18705411)) % 43046721 := by
  let A : ZMod 43046721 := 2^4374
  have inc : A = 1+18705411 := by decide +kernel
  have nil : (18705411 : ZMod 43046721)^2 = 0 := by decide +kernel
  have lin (t : ℕ) : A^t=1+(t : ZMod 43046721)*18705411 := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ,ih,inc,Nat.cast_succ]
      linear_combination (t : ZMod 43046721) * nil
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  push_cast
  conv_lhs => rw [← Nat.mod_add_div k 4374, pow_add, pow_mul]
  change (2 : ZMod 43046721)^(k%4374)*A^(k/4374)=_
  rw [lin]

private theorem digitMod (x i : ℕ) (hi : i < 16) :
    x / 3^i % 3 = x % 43046721 / 3^i % 3 := by
  have hd : 3^i*3 ∣ 3^16 := by rw [← pow_succ]; exact Nat.pow_dvd_pow 3 (by omega)
  change x / 3^i % 3 = x % 3^16 / 3^i % 3
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x % 3^16),
    Nat.mod_mod_of_dvd x hd]

private theorem early0 : ∀ t : Fin 16, 0 < a260683 (13+t.val) := by decide +kernel
private theorem early1 : ∀ t : Fin 16, 0 < a260683 (29+t.val) := by decide +kernel
private theorem early2 : ∀ t : Fin 16, 0 < a260683 (45+t.val) := by decide +kernel
private theorem early3 : ∀ t : Fin 16, 0 < a260683 (61+t.val) := by decide +kernel
private theorem early4 : ∀ t : Fin 16, 0 < a260683 (77+t.val) := by decide +kernel
private theorem early5 : ∀ t : Fin 16, 0 < a260683 (93+t.val) := by decide +kernel
private theorem early6 : ∀ t : Fin 16, 0 < a260683 (109+t.val) := by decide +kernel
private theorem early7 : ∀ t : Fin 16, 0 < a260683 (125+t.val) := by decide +kernel
private theorem early8 : ∀ t : Fin 16, 0 < a260683 (141+t.val) := by decide +kernel
private theorem early9 : ∀ t : Fin 16, 0 < a260683 (157+t.val) := by decide +kernel
private theorem early10 : ∀ t : Fin 16, 0 < a260683 (173+t.val) := by decide +kernel
private theorem early11 : ∀ t : Fin 16, 0 < a260683 (189+t.val) := by decide +kernel
private theorem early12 : ∀ t : Fin 16, 0 < a260683 (205+t.val) := by decide +kernel
private theorem early13 : ∀ t : Fin 16, 0 < a260683 (221+t.val) := by decide +kernel
private theorem early14 : ∀ t : Fin 16, 0 < a260683 (237+t.val) := by decide +kernel
private theorem early15 : ∀ t : Fin 16, 0 < a260683 (253+t.val) := by decide +kernel
private theorem early (k : ℕ) (lo : 12 < k) (hi : k < 269) : 0 < a260683 k := by
  let t : Fin 16 := ⟨(k-13)%16,by omega⟩
  have hx : k=13+16*((k-13)/16)+t.val := by dsimp [t]; omega
  generalize he : (k-13)/16=b at hx
  have hb : b < 16 := by omega
  interval_cases b <;> rw [hx]
  · exact early0 t
  · exact early1 t
  · exact early2 t
  · exact early3 t
  · exact early4 t
  · exact early5 t
  · exact early6 t
  · exact early7 t
  · exact early8 t
  · exact early9 t
  · exact early10 t
  · exact early11 t
  · exact early12 t
  · exact early13 t
  · exact early14 t
  · exact early15 t

/-- The ninth ternary digit is 0, and none of the next seven digits is two. -/
def H1 : Prop := ∀ k : ℕ, 269 ≤ k → k%4374 ∈ ({1044, 1046, 1134, 1160, 1188, 1190, 1230, 1260, 1374, 1392, 1458, 1460, 1466, 1478, 1482, 1514, 1584, 1644, 1646, 1674, 1676, 1698, 1700, 1844, 1854, 1856, 1878, 1932, 1944, 1946, 1952, 2006} : Finset ℕ) →
  (2^(k%4374)*(1+k/4374*18705411)) % 43046721 / 3^8 % 3 = 0 →
  (∀ i : ℕ, 9 ≤ i → i < 16 → (2^(k%4374)*(1+k/4374*18705411)) % 43046721 / 3^i % 3 ≠ 2) →
  0 < a260683 k

/-- The ninth ternary digit is 1, and none of the next seven digits is two. -/
def H2 : Prop := ∀ k : ℕ, 269 ≤ k → k%4374 ∈ ({1044, 1046, 1134, 1160, 1188, 1190, 1230, 1260, 1374, 1392, 1458, 1460, 1466, 1478, 1482, 1514, 1584, 1644, 1646, 1674, 1676, 1698, 1700, 1844, 1854, 1856, 1878, 1932, 1944, 1946, 1952, 2006} : Finset ℕ) →
  (2^(k%4374)*(1+k/4374*18705411)) % 43046721 / 3^8 % 3 = 1 →
  (∀ i : ℕ, 9 ≤ i → i < 16 → (2^(k%4374)*(1+k/4374*18705411)) % 43046721 / 3^i % 3 ≠ 2) →
  0 < a260683 k

theorem main : H1 → H2 → OMA.R_oeis_a260683_R1.H2 := by
  intro h1 h2 k lo r
  by_cases small : k < 269
  · exact early k lo small
  by_cases hit : ∃ i : ℕ, 8 ≤ i ∧ i < 16 ∧ (2^(k%4374)*(1+k/4374*18705411)) % 43046721 / 3^i % 3 = 2
  · obtain ⟨i,_,hi,hd⟩ := hit
    apply List.count_pos_iff.mpr
    have big : 3^(i+1) ≤ 2^k := calc
      3^(i+1) ≤ 3^(16:ℕ) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ 2^(32:ℕ) := by decide
      _ ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    have mem := OMA.R_oeis_a260683_R1.digit_mem i _ big
    rwa [digitMod _ _ hi,liftSuffix,hd] at mem
  · have miss := fun i (l : 9 ≤ i) (u : i < 16) h => hit ⟨i,by omega,u,h⟩
    have noTwo : (2^(k%4374)*(1+k/4374*18705411)) % 43046721 / 3^8 % 3 ≠ 2 := fun h => hit ⟨8,by decide,by decide,h⟩
    by_cases zero : (2^(k%4374)*(1+k/4374*18705411)) % 43046721 / 3^8 % 3 = 0
    · exact h1 k (by omega) r zero miss
    · exact h2 k (by omega) r (by omega) miss

end OMA.R_oeis_a260683_R1_H2_R1
