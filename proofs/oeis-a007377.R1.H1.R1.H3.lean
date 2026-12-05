import OMAReductions.R_oeis_a007377_R1_H1_R1

/-!
# A decimal zero in every power of two with exponent from 62588 through one billion

One mask bit tracks each exponent in a block of 1048576. For each decimal
position, four binary bits certify that the fraction below that position is
less than 1/16, enough to force a decimal zero. Dividing once by ten tests the
next position for the whole block. The final zero mask certifies every exponent.

A power of two has at least 512 decimal digits throughout the target interval.
Lean verifies each block by reducing a Boolean expression in its kernel.
-/

namespace ZeroDigit

private def width : Nat := 1048576
private def places : Nat := 512
private def modulus : Nat := 10 ^ places

/-- The residue of the power of two at one block boundary. -/
private def stride : Nat := 2^width % modulus

/-- One bit for every four-bit window which contains a one. -/
private def windows (w : Nat) : Nat :=
  let pair := w ||| (w >>> 1)
  pair ||| (pair >>> 2)

/-- Repeated divisions by ten move the test to successively more significant decimal places. -/
private def scan : Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ mask => mask == 0)
    (fun _ next w mask => if mask == 0 then true else
      let q := w / 10
      next q (mask &&& windows q))

private def block (r : Nat) : Bool := scan places (r * 2^(width+3)) (2^width-1)

/-- Binary modular exponentiation with a fixed number of exponent bits. -/
private def power : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 1)
    (fun _ next j =>
      let v := next (j/2)
      (v*v % modulus) * (if j%2=0 then 1 else stride) % modulus)

private lemma fourBits {w t : ℕ} (h : (windows w).testBit t = false) :
    w / 2^t % 16 = 0 := by
  simp only [windows, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_false_iff] at h
  rw [show 1+(2+t) = 3+t by omega] at h
  change w / 2^t % 2^4 = 0
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases hi : i < 4
  · simp only [hi, decide_true, Bool.true_and, Nat.testBit_div_two_pow, Nat.zero_testBit]
    interval_cases i <;> simp_all
  · simp [hi]

private lemma scan_hit (f w mask t : ℕ) (h : scan f w mask = true)
    (bit : mask.testBit t = true) :
    ∃ e < f, (windows (w / 10^(e+1))).testBit t = false := by
  induction f generalizing w mask with
  | zero =>
    have hz : mask = 0 := by simpa [scan] using h
    simp [hz] at bit
  | succ f ih =>
    have hn : mask ≠ 0 := by intro hz; simp [hz] at bit
    have next : scan f (w/10) (mask &&& windows (w/10)) = true := by simpa [scan,hn] using h
    cases hit : (windows (w/10)).testBit t with
    | false => exact ⟨0, Nat.zero_lt_succ _, by simpa using hit⟩
    | true =>
      obtain ⟨e, he, h'⟩ := ih _ _ next (by simp [Nat.testBit_and,bit,hit])
      refine ⟨e+1, by omega, ?_⟩
      simpa only [Nat.div_div_eq_div_mul, ← pow_succ' (10 : ℕ) (e+1)] using h'

private lemma digit_of_div (e n : ℕ) (large : 10^e ≤ n) (digit : n / 10^e % 10 = 0) :
    0 ∈ Nat.digits 10 n := by
  have hn : n ≠ 0 := (lt_of_lt_of_le (by positivity : 0 < (10:ℕ)^e) large).ne'
  rw [Nat.digits_eq_cons_digits_div (by decide) hn]
  induction e generalizing n with
  | zero => exact List.mem_cons.mpr (Or.inl (by simpa using digit.symm))
  | succ e ih =>
    apply List.mem_cons_of_mem
    have hl : 10^e ≤ n/10 := (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa [pow_succ] using large)
    have hd : n/10/10^e%10=0 := by simpa only [Nat.div_div_eq_div_mul, ← pow_succ' (10 : ℕ) e] using digit
    have hn' : n/10 ≠ 0 := (lt_of_lt_of_le (by positivity : 0 < (10:ℕ)^e) hl).ne'
    rw [Nat.digits_eq_cons_digits_div (by decide) hn']
    exact ih _ hl hd hn'

/-- If the first four binary places after division by D are zero, the fractional
part is less than 1/16, hence its first decimal place is zero. -/
private lemma small_remainder (y D : ℕ) (pos : 0 < D) (h : 16*y/D%16 = 0) :
    10*(y%D) < D := by
  let r := y % D
  have hr : r < D := Nat.mod_lt _ pos
  have decomp : 16*y = 16*r + D*(16*(y/D)) := by
    calc 16*y = 16*(y%D + D*(y/D)) := by rw [Nat.mod_add_div]
         _ = _ := by dsimp [r]; ring
  rw [decomp, Nat.add_mul_div_left _ _ pos, Nat.add_mul_mod_self_left] at h
  have qlt : 16*r/D < 16 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  rw [Nat.mod_eq_of_lt qlt] at h
  have lt : 16*r < D := (Nat.div_eq_zero_iff_lt pos).mp h
  change 10*r < D
  omega

private lemma quotient_window (r u t D : ℕ) :
    (r * 2^((u+4)+t) / D) / 2^t = 16*(r*2^u)/D := by
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm D, ← Nat.div_div_eq_div_mul,
    pow_add 2 (u+4) t, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos t)]
  apply congrArg (fun n : ℕ => n / D)
  rw [pow_add]
  ring

private lemma block_sound {s r u : ℕ} (seed : r ≡ 2^s [MOD modulus]) (hu : u < width)
    (large : 62588 ≤ s+u) (pass : block r = true) : 0 ∈ Nat.digits 10 (2^(s+u)) := by
  let t := width-1-u
  have ht : t < width := by dsimp [t,width] at *; omega
  obtain ⟨e, he, wh⟩ := scan_hit _ _ _ t pass (by simp [Nat.testBit_two_pow_sub_one,ht])
  let D := 10^(e+1)
  have len : width+3 = (u+4)+t := by dsimp [t]; omega
  have quotient : (r*2^(width+3)/D)/2^t = 16*(r*2^u)/D := by
    rw [len]
    exact quotient_window r u t D
  have four := fourBits wh
  change (r*2^(width+3)/D)/2^t%16=0 at four
  rw [quotient] at four
  have hsmall := small_remainder _ D (by dsimp [D]; positivity) four
  have modD : D ∣ modulus := pow_dvd_pow 10 (show e+1 ≤ places by omega)
  have same : (r*2^u)%D = 2^(s+u)%D := by
    rw [pow_add]
    exact (seed.of_dvd modD).mul_right _
  rw [same] at hsmall
  change 10*(2^(s+u)%D) < 10^(e+1) at hsmall
  rw [pow_succ] at hsmall
  have digit : 2^(s+u)%D/10^e = 0 := Nat.div_eq_of_lt (by omega)
  apply digit_of_div e
  · calc 10^e ≤ (2^4 : ℕ)^e := Nat.pow_le_pow_left (by decide) _
         _ = 2^(4*e) := (pow_mul (2:ℕ) 4 e).symm
         _ ≤ 2^(s+u) := Nat.pow_le_pow_right (by decide) (by dsimp [places] at he; omega)
  · simpa only [D, pow_succ, Nat.mod_mul_right_div_self] using digit

private lemma power_correct (b j : ℕ) (hj : j < 2^b) :
    power b j ≡ stride^j [MOD modulus] := by
  induction b generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    subst j
    simp only [power, pow_zero]
    exact @Nat.ModEq.refl modulus 1
  | succ b ih =>
    rw [pow_succ] at hj
    have half := ih (j/2) (by omega)
    change ((power b (j/2) * power b (j/2) % modulus) *
      (if j%2=0 then 1 else stride)) % modulus ≡ stride^j [MOD modulus]
    apply (Nat.mod_modEq _ _).trans
    apply (((Nat.mod_modEq _ _).trans (half.mul half)).mul_right _).trans
    by_cases he : j%2=0
    · rw [if_pos he, mul_one, ←pow_add, show j/2+j/2=j by omega]
    · rw [if_neg he, ←pow_add, ←pow_succ, show j/2+j/2+1=j by omega]

private lemma seed_correct (j : ℕ) (hj : j < 1024) :
    power 10 j ≡ 2^(j*width) [MOD modulus] := by
  have step : stride ≡ 2^width [MOD modulus] := Nat.mod_modEq _ _
  calc
    power 10 j ≡ stride^j [MOD modulus] := power_correct 10 j hj
    _ ≡ (2^width)^j [MOD modulus] := step.pow j
    _ = 2^(j*width) := by rw [←pow_mul, Nat.mul_comm width j]

/-- Every block starting at index `a` and ending before `a + count` passes. -/
private def Coverage (a count : ℕ) : Prop :=
  ∀ i, a ≤ i → i < a+count → block (power 10 i) = true

private lemma single (a : ℕ) (h : block (power 10 a) = true) : Coverage a 1 := by
  intro i lo hi
  obtain rfl : i=a := by omega
  exact h

private lemma combine (a l r : ℕ) (left : Coverage a l) (right : Coverage (a+l) r) :
    Coverage a (l+r) := by
  intro i lo hi
  by_cases h : i < a+l
  · exact left i lo h
  · exact right i (by omega) (by omega)

private lemma bounded (cert : Coverage 0 1024) (k : ℕ) (lo : 62588 ≤ k) (hi : k ≤ 1000000000) :
    0 ∈ Nat.digits 10 (2^k) := by
  let i := k / width
  let u := k % width
  have index : i < 1024 := by dsimp [i,width]; omega
  have offset : u < width := Nat.mod_lt _ (by decide)
  have e : i*width+u=k := by dsimp [i,u,width]; omega
  have result := block_sound (seed_correct i index) offset (by simpa only [e] using lo)
    (cert i (Nat.zero_le _) index)
  simpa only [e] using result

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private lemma all_checks : Coverage 0 1024 := by
  apply combine 0 512 512
  all_goals apply combine _ 256 256
  all_goals apply combine _ 128 128
  all_goals apply combine _ 64 64
  all_goals apply combine _ 32 32
  all_goals apply combine _ 16 16
  all_goals apply combine _ 8 8
  all_goals apply combine _ 4 4
  all_goals apply combine _ 2 2
  all_goals apply combine _ 1 1
  all_goals apply single
  all_goals decide +kernel

end ZeroDigit

theorem OMA.solution : OMA.R_oeis_a007377_R1_H1_R1.H3 := by
  intro k lower upper _ _
  exact ZeroDigit.bounded ZeroDigit.all_checks k lower upper
