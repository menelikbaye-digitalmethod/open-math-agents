import OMAReductions.R_oeis_a191355_R1

/-!
For a palindrome, its first four digits determine its last four, including
any padding zeros. Cubing the suffix determines the leading four digits
of a palindromic cube. Cubing the interval given by the root's prefix
gives an independent bound on those same digits.
-/

namespace OMA.R_oeis_a191355_R1_H2_R2

open OMA.S_oeis_a191355

private theorem window {n e : ℕ} (h : IsPal n) (hl : (Nat.digits 10 n).length = e + 4) :
    n / 10 ^ e = (fun v : ℕ => v % 10 * 1000 + v / 10 % 10 * 100 + v / 100 % 10 * 10 + v / 1000 % 10) (n % 10000) := by
  have hr : (Nat.digits 10 n).drop e = ((Nat.digits 10 n).take 4).reverse := by
    calc
      _ = (Nat.digits 10 n).reverse.drop e := congrArg (List.drop e) h.symm
      _ = _ := by simp [List.drop_reverse, hl]
  have ha := Nat.self_div_pow_eq_ofDigits_drop e n (by decide : 2 ≤ 10)
  have hb := Nat.self_mod_pow_eq_ofDigits_take 4 n (by decide : 2 ≤ 10)
  change n % 10000 = _ at hb
  rw [ha, hr, hb]
  generalize he : (Nat.digits 10 n).take 4 = ds
  have hd : ∀ x ∈ ds, x < 10 := by
    intro x hx
    rw [← he] at hx
    exact Nat.digits_lt_base (by decide) (List.mem_of_mem_take hx)
  have hs : ds.length = 4 := by simp [← he, hl]
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, ds = [a,b,c,d] := by
    match ds with
    | [a,b,c,d] => exact ⟨_,_,_,_,rfl⟩
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at hs
  have h₁ := hd a (by simp)
  have h₂ := hd b (by simp)
  have h₃ := hd c (by simp)
  have h₄ := hd d (by simp)
  have q₁ : (a+10*(b+10*(c+10*d)))/10 = b+10*(c+10*d) := by omega
  have q₂ : (a+10*(b+10*(c+10*d)))/100 = c+10*d := by omega
  have q₃ : (a+10*(b+10*(c+10*d)))/1000 = d := by omega
  simp [List.reverse_cons, Nat.ofDigits, q₁, q₂, q₃, Nat.mod_eq_of_lt h₁,
    Nat.mod_eq_of_lt h₂, Nat.mod_eq_of_lt h₃, Nat.mod_eq_of_lt h₄]
  omega

private theorem sieve : ∀ (i : Fin 10) (j : Fin 100),
    let flip (v : ℕ) := v % 10 * 1000 + v / 10 % 10 * 100 + v / 100 % 10 * 10 + v / 1000 % 10
    let s := 1000 * i.val + 10 * j.val + 7
    let a := flip s
    let b := flip (s ^ 3 % 10000)
    a ^ 3 < (b + 1) * 10 ^ 8 → b * 10 ^ 8 < (a + 1) ^ 3 →
      s ∈ [7,2007,9207] ∨ s ∈ [5527,6727,8727,9927] := by decide +kernel

private theorem small : ∀ i : Fin 100, 0 < i.val →
    IsPal (10 * i.val + 7) → ¬ IsPal ((10 * i.val + 7) ^ 3) := by
  unfold IsPal
  decide +kernel

/-- The surviving four-digit prefixes beginning with 70 are 7000, 7002, 7029. -/
def H1 : Prop := ∀ n : ℕ, 1000 ≤ n → n % 10000 ∈ [7, 2007, 9207] →
  IsPal n → ¬ IsPal (n ^ 3)

/-- The surviving prefixes beginning with 72 are 7255, 7276, 7278, 7299. -/
def H2 : Prop := ∀ n : ℕ, 1000 ≤ n → n % 10000 ∈ [5527, 6727, 8727, 9927] →
  IsPal n → ¬ IsPal (n ^ 3)

theorem main : H1 → H2 → OMA.R_oeis_a191355_R1.H2 := by
  intro left right n hn hu hp hc
  by_cases hn' : n < 1000
  · have he : n = 10 * (n / 10) + 7 := by omega
    exact small ⟨n / 10, by omega⟩ (by dsimp; omega) (he ▸ hp) (he ▸ hc)
  let e := (Nat.digits 10 n).length - 4
  have len : (Nat.digits 10 n).length = e + 4 := by
    have := (Nat.lt_digits_length_iff (b := 10) (k := 3) (by decide) n).2 (by omega)
    dsimp [e]
    omega
  let t := 10 ^ e
  let flip (v : ℕ) := v % 10 * 1000 + v / 10 % 10 * 100 + v / 100 % 10 * 10 + v / 1000 % 10
  let a := flip (n % 10000)
  have ht : 0 < t := by dsimp [t]; positivity
  have hq : n / t = a := window hp len
  have lo : a * t ≤ n := hq ▸ Nat.div_mul_le_self n t
  have hi : n < (a + 1) * t := (Nat.div_lt_iff_lt_mul ht).mp (by omega)
  have hlo : 7000 ≤ a := by
    have hh : n % 10000 % 10 = 7 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 10 ∣ 10000)]
    dsimp [a, flip]
    omega
  have hhi : a < 10000 := by dsimp [a, flip]; omega
  have lowCube : 10 ^ (3*e+11) ≤ n ^ 3 := by
    calc
      _ ≤ (7000 * t) ^ 3 := by dsimp [t]; rw [pow_add, pow_mul']; ring_nf; omega
      _ ≤ n ^ 3 := Nat.pow_le_pow_left (le_trans (Nat.mul_le_mul_right t hlo) lo) 3
  have highCube : n ^ 3 < 10 ^ (3*e+12) := by
    calc
      _ < (10000 * t) ^ 3 := Nat.pow_lt_pow_left (hi.trans_le (Nat.mul_le_mul_right t hhi)) (by decide)
      _ = _ := by dsimp [t]; rw [pow_add, pow_mul']; ring
  have lc : (Nat.digits 10 (n ^ 3)).length = (3*e+8) + 4 := by
    have l := (Nat.lt_digits_length_iff (by decide : 1 < 10) _).2 lowCube
    have u := (Nat.digits_length_le_iff (by decide : 1 < 10) _).2 highCube
    omega
  let b := flip ((n % 10000) ^ 3 % 10000)
  have hb : n ^ 3 / (t ^ 3 * 10 ^ 8) = b := by
    have hw := window hc lc
    rw [pow_add, pow_mul', Nat.pow_mod n 3 10000] at hw
    exact hw
  have pos : 0 < t ^ 3 * 10 ^ 8 := by positivity
  have ub := (Nat.div_lt_iff_lt_mul pos).mp (show n ^ 3 / (t ^ 3 * 10 ^ 8) < b+1 by omega)
  have lb : b * (t ^ 3 * 10 ^ 8) ≤ n ^ 3 := hb ▸ Nat.div_mul_le_self _ _
  have hL : a ^ 3 < (b+1) * 10 ^ 8 := by
    have h := (Nat.pow_le_pow_left lo 3).trans_lt ub
    rw [mul_pow] at h
    exact Nat.lt_of_mul_lt_mul_right (by simpa only [mul_assoc, mul_comm, mul_left_comm] using h :
      a ^ 3 * t ^ 3 < ((b+1)*10^8) * t ^ 3)
  have hU : b * 10 ^ 8 < (a+1) ^ 3 := by
    have h := lb.trans_lt (Nat.pow_lt_pow_left hi (by decide : 3 ≠ 0))
    rw [mul_pow] at h
    exact Nat.lt_of_mul_lt_mul_right (by simpa only [mul_assoc, mul_comm, mul_left_comm] using h :
      (b*10^8) * t^3 < (a+1)^3 * t^3)
  have hs : 1000 * ((n % 10000) / 1000) + 10 * ((n % 10000) / 10 % 100) + 7 =
      n % 10000 := by omega
  have result := sieve ⟨(n % 10000) / 1000, by omega⟩
    ⟨(n % 10000) / 10 % 100, Nat.mod_lt _ (by decide)⟩
  dsimp only at result
  rw [hs] at result
  rcases result hL hU with h | h
  · exact left n (by omega) h hp hc
  · exact right n (by omega) h hp hc

end OMA.R_oeis_a191355_R1_H2_R2
