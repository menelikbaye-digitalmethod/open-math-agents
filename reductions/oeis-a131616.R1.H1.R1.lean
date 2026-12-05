import OMAReductions.R_oeis_a131616_R1

/-!
# Two modular certificates for powers of three containing a six

Write an exponent in the second half as r + 500000000. Its final ten
decimal digits agree with those of 3^r. Thus both passes can use the same
list of candidate residues, discarding every suffix already containing a six.
RobVanProd's full-range computation (team note 456927) found a witness among
the final 202 digits in every case. The two hypotheses ask for digit witnesses
in modular products of bounded size.

Credit: @IvanWest33
-/

namespace OMA.R_oeis_a131616_R1_H1_R1

/-- For surviving exponents of the first block, inspect positions 10 to 201. -/
def H1 : Prop :=
  ∀ r : ℕ, 40000 ≤ r → r ≤ 500000000 →
    (∀ i < 10, 3^r % 10^10 / 10^i % 10 ≠ 6) →
    ∃ i : ℕ, 10 ≤ i ∧ i < 202 ∧ 3^r % 10^202 / 10^i % 10 = 6

/-- For the shifted block, use the same sieve on r and a fixed multiplier. -/
def H2 : Prop :=
  ∀ r : ℕ, 1 ≤ r → r ≤ 500000000 →
    (∀ i < 10, 3^r % 10^10 / 10^i % 10 ≠ 6) →
    let v := (3^r % 10^202 * (3^500000000 % 10^202)) % 10^202
    ∃ i : ℕ, 10 ≤ i ∧ i < 202 ∧ v / 10^i % 10 = 6

private theorem rem_of_cast {a b m : ℕ} (hb : b < m)
    (h : (a : ZMod m) = (b : ZMod m)) : a % m = b :=
  ((ZMod.natCast_eq_natCast_iff' _ _ _).mp h).trans (Nat.mod_eq_of_lt hb)

/-- This constant can be cached for every residue in H2. -/
theorem shift_value : (3:ℕ)^500000000 % 10^202 =
    8588970667369910090835825928130808416604422961753251904856352483175208491241592297707217721288576505159851435029380742840001275343440178156438425733551834029848697302972296358094196472139327610000000001 := by
  apply rem_of_cast (by decide +kernel)
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  reduce_mod_char


private theorem digit_congr {x y i d : ℕ} (e : x ≡ y [MOD 10^d]) (hi : i < d) :
    x/10^i % 10 = y/10^i % 10 := by
  have h : 10^i*10 ∣ 10^d := by rw [← pow_succ]; exact pow_dvd_pow _ hi
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self y]
  exact congrArg (fun v => v/10^i) (e.of_dvd h)

-- The decimal digit recursion is also used in the parent reduction.
private theorem missing {x : ℕ} (h : 6 ∉ Nat.digits 10 x) (i : ℕ) :
    x/10^i % 10 ≠ 6 := by
  induction i generalizing x with
  | zero =>
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · decide
    · rw [Nat.digits_def' (by decide) hx, List.mem_cons, not_or] at h
      simpa using fun e : x%10 = 6 => h.1 e.symm
  | succ i ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    · rw [Nat.digits_def' (by decide) hx, List.mem_cons, not_or] at h
      simpa [Nat.div_div_eq_div_mul, ← pow_succ'] using ih h.2

theorem main : H1 → H2 → OMA.R_oeis_a131616_R1.H1 := by
  intro first second k lo hi
  by_contra absent
  by_cases lower : k ≤ 500000000
  · obtain ⟨i, _, hlt, hit⟩ := first k lo lower
      (fun i hi => (digit_congr (Nat.mod_modEq _ _) hi).symm ▸ missing absent i)
    rw [digit_congr (Nat.mod_modEq _ _) hlt] at hit
    exact missing absent i hit
  · let r := k - 500000000
    have hk : k = r+500000000 := by dsimp [r]; omega
    have step : (3:ℕ)^500000000 ≡ 1 [MOD 10^10] := by
      change (3:ℕ)^500000000 % 10^10 = 1 % 10^10
      have hd : 10^10 ∣ (10:ℕ)^202 := pow_dvd_pow _ (by decide)
      rw [← Nat.mod_mod_of_dvd _ hd, shift_value]
      decide +kernel
    have low : 3^k ≡ 3^r [MOD 10^10] := by
      rw [hk,pow_add]
      simpa only [Nat.mul_one] using step.mul_left (3^r)
    obtain ⟨i, _, hlt, hit⟩ := second r (by dsimp [r]; omega) (by dsimp [r]; omega)
      (fun i hi => (digit_congr (low.trans (Nat.mod_modEq _ _).symm) hi) ▸ missing absent i)
    have hv : 3^k % 10^202 = (3^r % 10^202 * (3^500000000 % 10^202)) % 10^202 := by
      rw [hk, pow_add, Nat.mul_mod]
    rw [← hv, digit_congr (Nat.mod_modEq _ _) hlt] at hit
    exact missing absent i hit

end OMA.R_oeis_a131616_R1_H1_R1
