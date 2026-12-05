import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R1

namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H3_R1

open Finset

def H1 : Prop := ∀ (a s : ℕ) (carry : ℤ), 3 ≤ a → Odd a →
  let r := s + 2
  let b := (a : ℤ) ^ 2
  a ≤ r → b ^ 2 ∣ 16 * (r : ℤ) + 8 - b →
  2 * (r : ℤ) + 1 + b * (r : ℤ)^3 = b^2 * carry →
  ¬ b ^ s ∣ carry +
    (((∑ i ∈ range (s+1), ((r+1).choose (i+3) * a^i)^2 : ℕ) : ℤ) -
      ((∑ i ∈ range s, (r.choose (i+3) * a^i)^2 : ℕ) : ℤ))

def H2 : Prop := ∀ (a l s : ℕ) (carry : ℤ), 3 ≤ a → Odd a → 3 ≤ l →
  let r := s + 2
  let b := (a : ℤ)^l
  a ≤ r → (∀ p : ℕ, p.Prime → p ∣ a → ¬ l.Coprime (p-1)) →
  ((r : ℤ)+1)^l - (r : ℤ)^l + b * (((r+1).choose 2 : ℤ)^l - (r.choose 2 : ℤ)^l) = b^2 * carry →
  ¬ b ^ s ∣ carry +
    (((∑ i ∈ range (s+1), ((r+1).choose (i+3) * a^i)^l : ℕ) : ℤ) -
      ((∑ i ∈ range s, (r.choose (i+3) * a^i)^l : ℕ) : ℤ))

section Digits

private theorem row_three (a n l s : ℕ) :
    (∑ i ∈ range (s+3), (n.choose i * a^i)^l) = 1 + a^l*n^l + (a^l)^2*(n.choose 2)^l +
      (a^l)^3 * ∑ i ∈ range s, (n.choose (i+3)*a^i)^l := by
  rw [sum_range_succ', sum_range_succ', sum_range_succ', Finset.mul_sum]
  simp only [Nat.choose_zero_right, pow_zero, mul_one, one_pow, zero_add, Nat.choose_one_right, pow_one]
  have shift : (∑ i ∈ range s, (n.choose (i+1+1+1)*a^(i+1+1+1))^l) =
      ∑ i ∈ range s, (a^l)^3*(n.choose (i+3)*a^i)^l := by
    apply sum_congr rfl
    intro i _
    rw [pow_succ, pow_succ, pow_succ]
    ring
  rw [shift]
  ring

private theorem first_digit {a l r : ℕ} (ha : 0 < a) (hr : 1 ≤ r)
    (full : (a : ℤ) ^ (l*(r+1)) ∣
      ((∑ i ∈ range (r+2), ((r+1).choose i*a^i)^l : ℕ) : ℤ) -
      ((∑ i ∈ range (r+1), (r.choose i*a^i)^l : ℕ) : ℤ)) :
    (a : ℤ)^l ∣ ((r : ℤ)+1)^l - (r : ℤ)^l := by
  cases r with
  | zero => omega
  | succ s =>
    obtain ⟨hi, top⟩ := OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1.row_two a (s+2) l (s+1)
    obtain ⟨lo, bottom⟩ := OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1.row_two a (s+1) l s
    obtain ⟨k, hk⟩ := full
    rw [top, bottom] at hk
    push_cast at hk ⊢
    rw [pow_mul, pow_succ, pow_succ] at hk
    refine ⟨((a : ℤ)^l)^s*k - ((hi : ℤ)-lo), ?_⟩
    apply mul_left_cancel₀ (show (a : ℤ)^l ≠ 0 by positivity)
    linear_combination hk

private theorem base_le_row {a l r : ℕ} (hl : 0 < l) (hr : 0 < r)
    (low : (a : ℤ)^l ∣ ((r : ℤ)+1)^l - (r : ℤ)^l) : a ≤ r := by
  by_contra! bigger
  have pos : 0 < ((r : ℤ)+1)^l - (r : ℤ)^l := by
    apply sub_pos.mpr
    exact pow_lt_pow_left₀ (by omega) (by positivity) (by omega)
  have upper : ((r : ℤ)+1)^l ≤ (a : ℤ)^l :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast bigger : (r : ℤ)+1 ≤ a) l
  have lower := Int.le_of_dvd pos low
  have nonzero : 0 < (r : ℤ)^l := by positivity
  linarith

private theorem prime_obstruction {a l r p : ℕ} (hl : 0 < l) (hp : p.Prime) (pa : p ∣ a)
    (low : (a : ℤ)^l ∣ ((r : ℤ)+1)^l - (r : ℤ)^l) : ¬ l.Coprime (p-1) := by
  letI : Fact p.Prime := ⟨hp⟩
  intro cop
  obtain ⟨z, hz⟩ := low
  have ha : (a : ZMod p) = 0 := by
    obtain ⟨n, rfl⟩ := pa
    simp
  have reduced := congrArg (fun n : ℤ => (n : ZMod p)) hz
  push_cast at reduced
  rw [ha, zero_pow hl.ne', zero_mul] at reduced
  let x : ZMod p := r
  have power : (x+1)^l = x^l := sub_eq_zero.mp reduced
  have hx : x ≠ 0 := by intro h; simp [h, hl.ne'] at power
  have hy : x+1 ≠ 0 := by intro h; rw [h, zero_pow hl.ne'] at power; exact pow_ne_zero l hx power.symm
  have hratio : (x+1)/x ≠ 0 := div_ne_zero hy hx
  have unit : ((x+1)/x)^l = 1 := by rw [div_pow, power, div_self (pow_ne_zero l hx)]
  have common := Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr unit) (ZMod.orderOf_dvd_card_sub_one hratio)
  rw [cop.gcd_eq_one] at common
  have same := (div_eq_one_iff_eq hx).mp (orderOf_eq_one_iff.mp (Nat.dvd_one.mp common))
  exact one_ne_zero (add_left_cancel (by simpa only [add_zero] using same : x+1=x+0))

private theorem double_choose (r : ℕ) : 2*(r.choose 2 : ℤ) = (r : ℤ)*((r : ℤ)-1) := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    have step : (r+1).choose 2 = r.choose 2 + r := by rw [Nat.choose_succ_succ]; simp [add_comm]
    rw [step]
    push_cast
    linear_combination ih

private theorem square_digit (r : ℕ) : ((r+1).choose 2 : ℤ)^2 - (r.choose 2 : ℤ)^2 = (r : ℤ)^3 := by
  have step : (r+1).choose 2 = r.choose 2 + r := by rw [Nat.choose_succ_succ]; simp [add_comm]
  rw [step]
  push_cast
  linear_combination (r : ℤ)*double_choose r

private theorem second_digit {a l s : ℕ} (ha : 0 < a)
    (full : (a : ℤ)^(l*(s+2+1)) ∣
      ((∑ i ∈ range (s+2+2), ((s+2+1).choose i*a^i)^l : ℕ) : ℤ) -
      ((∑ i ∈ range (s+2+1), ((s+2).choose i*a^i)^l : ℕ) : ℤ)) :
    let r := s+2
    let b := (a : ℤ)^l
    ∃ c : ℤ,
      ((r : ℤ)+1)^l - (r : ℤ)^l + b*(((r+1).choose 2 : ℤ)^l - (r.choose 2 : ℤ)^l) = b^2*c ∧
      b^s ∣ c + (((∑ i ∈ range (s+1), ((r+1).choose (i+3)*a^i)^l : ℕ) : ℤ) -
               ((∑ i ∈ range s, (r.choose (i+3)*a^i)^l : ℕ) : ℤ)) := by
  dsimp only
  obtain ⟨k, hk⟩ := full
  rw [row_three a (s+2+1) l (s+1), row_three a (s+2) l s] at hk
  let b := (a : ℤ)^l
  let top := ((∑ i ∈ range (s+1), ((s+2+1).choose (i+3)*a^i)^l : ℕ) : ℤ)
  let bottom := ((∑ i ∈ range s, ((s+2).choose (i+3)*a^i)^l : ℕ) : ℤ)
  refine ⟨b^s*k - (top-bottom), ?_, ⟨k, ?_⟩⟩
  · have expanded : (a : ℤ)^(l*(s+2+1)) = b^s*b^3 := by dsimp [b]; rw [pow_mul, pow_succ, pow_succ, pow_succ]; ring
    rw [expanded] at hk
    push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one] at hk ⊢
    apply mul_left_cancel₀ (show (a : ℤ)^l ≠ 0 by positivity)
    dsimp [b, top, bottom] at *
    linear_combination hk
  · dsimp [b, top, bottom]
    ring

end Digits

theorem main : H1 → H2 → OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1.H3 := by
  intro squares powers a l r ha odd hl hr full
  have low := first_digit (by omega : 0 < a) hr full
  have rangeBound := base_le_row hl (by omega) low
  have primeFilter := fun p (pp : p.Prime) (pa : p ∣ a) => prime_obstruction hl pp pa low
  have notOne : l ≠ 1 := by
    rintro rfl
    exact primeFilter a.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd _) (by simp)
  obtain ⟨s, eq⟩ : ∃ s, r = s+2 := ⟨r-2, by omega⟩
  subst r
  obtain ⟨c, next, tail⟩ := second_digit (by omega : 0 < a) full
  by_cases two : l = 2
  · subst l
    let r := s+2
    let b := (a : ℤ)^2
    have square : 2*(r : ℤ)+1 + b*(r : ℤ)^3 = b^2*c := by
      change ((r : ℤ)+1)^2 - (r : ℤ)^2 + b*(((r+1).choose 2 : ℤ)^2 - (r.choose 2 : ℤ)^2) = b^2*c at next
      rw [square_digit] at next
      linear_combination next
    have residue : b^2 ∣ 16*(r : ℤ)+8-b := by
      refine ⟨8*c - (b*c-(r : ℤ)^3)*((2*(r : ℤ))^2 - 2*(r : ℤ) + 1), ?_⟩
      linear_combination (8-b*((2*(r : ℤ))^2 - 2*(r : ℤ) + 1))*square
    exact squares a s c ha odd rangeBound residue square tail
  · exact powers a l s c ha odd (by omega) rangeBound primeFilter next tail

end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1_H3_R1
