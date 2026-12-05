import OMAReductions.R_oeis_a369375_R1

namespace OMA.R_oeis_a369375_R1_H1_R2

open OMA.S_oeis_a369375

private theorem row_difference (height multiplier : ℕ) (positive : 0 < multiplier) :
    (D height (2 ^ height * multiplier - 1) : ℤ) =
      2 ^ (2 ^ height * multiplier - 1) - 2 ^ (2 ^ height - 1) + 1 := by
  have product := Nat.mul_le_mul_left (2 ^ height) positive
  have exponents : 2 ^ height - 1 ≤ 2 ^ height * multiplier - 1 := by simpa using Nat.sub_le_sub_right product 1
  have powers := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) exponents
  unfold D
  rw [Int.natCast_natAbs, abs_of_nonpos (by linarith)]
  ring

private theorem split_power (exponent : ℕ) (positive : 0 < exponent) :
    (2 : ℤ) ^ exponent = 2 * 2 ^ (exponent - 1) := by
  calc
    _ = (2 : ℤ) ^ (exponent - 1 + 1) := by congr 1; omega
    _ = _ := pow_succ' _ _

private theorem double_row (height multiplier : ℕ) (positive : 0 < multiplier) :
    2 * D height (2 ^ height * multiplier - 1) + 2 ^ (2 ^ height) = (2 ^ (2 ^ height)) ^ multiplier + 2 := by
  have power := Nat.two_pow_pos height
  have product := Nat.mul_pos power positive
  zify
  rw [row_difference height multiplier positive, ← pow_mul,
    split_power (2 ^ height * multiplier) product, split_power (2 ^ height) power]
  ring

private theorem size_bound (height multiplier : ℕ) (two : 2 ≤ multiplier) :
    2 ^ (2 ^ height * multiplier - 2) ≤ D height (2 ^ height * multiplier - 1) := by
  have power := Nat.two_pow_pos height
  have product := Nat.mul_le_mul_left (2 ^ height) two
  have exponents : 2 ^ height - 1 ≤ 2 ^ height * multiplier - 2 := by omega
  have powers := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) exponents
  zify
  rw [row_difference height multiplier (by omega),
    show 2 ^ height * multiplier - 1 = 2 ^ height * multiplier - 2 + 1 by omega, pow_succ']
  linarith

set_option maxRecDepth 4096 in
private theorem boundary_six : ∀ multiplier : Fin 316, 2 ≤ multiplier.val →
    ¬ D 6 (64 * multiplier.val - 1) ∣ 2 ^ 20160 - 1 := by decide +kernel

private theorem boundary_eight : ∀ multiplier : Fin 79, 2 ≤ multiplier.val →
    ¬ D 8 (256 * multiplier.val - 1) ∣ 2 ^ 20160 - 1 := by decide +kernel

private theorem boundary_ten : ∀ multiplier : Fin 20, 2 ≤ multiplier.val →
    ¬ D 10 (1024 * multiplier.val - 1) ∣ 2 ^ 20160 - 1 := by decide +kernel

private theorem boundary_twelve : ∀ multiplier : Fin 5, 2 ≤ multiplier.val →
    ¬ D 12 (4096 * multiplier.val - 1) ∣ 2 ^ 20160 - 1 := by decide +kernel

theorem nondivisor (height multiplier : ℕ) (start : 6 ≤ height) (even : Even height)
    (two : 2 ≤ multiplier) : ¬ D height (2 ^ height * multiplier - 1) ∣ 2 ^ 20160 - 1 := by
  intro divisor
  have upper := Nat.le_of_dvd (by decide +kernel : 0 < 2 ^ 20160 - 1) divisor
  have lower := size_bound height multiplier two
  have stop : 2 ^ height * multiplier - 2 < 20160 := by
    by_contra! outside
    have large := Nat.pow_le_pow_right (by decide : 0 < 2) outside
    have edge : 2 ^ 20160 - 1 < (2 : ℕ) ^ 20160 := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
    exact (not_le_of_gt ((lower.trans upper).trans_lt edge)) large
  have top : height < 14 := by
    by_contra! high
    have first : 16384 ≤ 2 ^ height := Nat.pow_le_pow_right (by decide : 0 < 2) high
    have second := Nat.mul_le_mul_left (2 ^ height) two
    omega
  have cases : height = 6 ∨ height = 8 ∨ height = 10 ∨ height = 12 := by
    obtain ⟨half, eq⟩ := even
    omega
  rcases cases with rfl | rfl | rfl | rfl
  · change 64 * multiplier - 2 < 20160 at stop
    exact boundary_six ⟨multiplier, by omega⟩ two divisor
  · change 256 * multiplier - 2 < 20160 at stop
    exact boundary_eight ⟨multiplier, by omega⟩ two divisor
  · change 1024 * multiplier - 2 < 20160 at stop
    exact boundary_ten ⟨multiplier, by omega⟩ two divisor
  · change 4096 * multiplier - 2 < 20160 at stop
    exact boundary_twelve ⟨multiplier, by omega⟩ two divisor

private theorem modulus_form : (2 : ℕ) ^ 20160 = (2 ^ 126) ^ 160 := pow_mul 2 126 160

private theorem power_residue {base period modulus : ℕ} (cycle : base ^ period ≡ 1 [MOD modulus])
    (exponent : ℕ) : base ^ exponent ≡ base ^ (exponent % period) [MOD modulus] := by
  conv_lhs => rw [← Nat.mod_add_div exponent period, pow_add, pow_mul]
  simpa using (Nat.ModEq.rfl : base ^ (exponent % period) ≡ base ^ (exponent % period) [MOD modulus]).mul
    (cycle.pow (exponent / period))

theorem periodic_gcd (height multiplier : ℕ) (start : 6 ≤ height) (positive : 0 < multiplier) :
    let modulus := 2 ^ 20160 - 1
    let base := 2 ^ 64
    let row := 2 ^ ((height - 6) % 12)
    Nat.gcd (2 * D height (2 ^ height * multiplier - 1)) modulus =
      Nat.gcd (base ^ (row * multiplier % 315) + 2 + (modulus - base ^ (row % 315))) modulus := by
  intro modulus base row
  let residue := base ^ (row % 315)
  let terminal := base ^ (row * multiplier % 315)
  have cycle : base ^ 315 ≡ 1 [MOD modulus] := by decide +kernel
  have powerLift : 2 ^ height = 64 * 2 ^ (height - 6) := by
    calc
      _ = (2 : ℕ) ^ (6 + (height - 6)) := congrArg (fun index : ℕ => 2 ^ index) (Nat.add_sub_of_le start).symm
      _ = _ := by rw [pow_add]; rfl
  have raw : 2 ^ (height - 6) ≡ row [MOD 315] := power_residue (by decide : 2 ^ 12 ≡ 1 [MOD 315]) _
  have lift : 2 ^ (2 ^ height) = base ^ (2 ^ (height - 6)) := by rw [powerLift, pow_mul]
  have right : 2 ^ (2 ^ height) ≡ residue [MOD modulus] := by
    rw [lift]
    change base ^ (2 ^ (height - 6)) ≡ base ^ (row % 315) [MOD modulus]
    rw [← (show 2 ^ (height - 6) % 315 = row % 315 from raw)]
    exact power_residue cycle _
  have left : (2 ^ (2 ^ height)) ^ multiplier ≡ terminal [MOD modulus] := by
    rw [lift, ← pow_mul]
    change base ^ (2 ^ (height - 6) * multiplier) ≡ base ^ (row * multiplier % 315) [MOD modulus]
    rw [← (show 2 ^ (height - 6) * multiplier % 315 = row * multiplier % 315 from raw.mul_right multiplier)]
    exact power_residue cycle _
  have bound : residue ≤ modulus := by
    dsimp only [residue, modulus]
    rw [modulus_form]
    have lt := Nat.pow_lt_pow_right (by decide : 1 < base) (Nat.mod_lt row (by decide : 0 < 315))
    have eq : base ^ 315 = (2 ^ 126) ^ 160 := (pow_mul (2 : ℕ) 64 315).symm.trans modulus_form
    exact Nat.le_sub_one_of_lt (lt.trans_eq eq)
  have bump := (Nat.ModEq.rfl : terminal + 2 ≡ terminal + 2 [MOD modulus]).add
    (Nat.modEq_zero_iff_dvd.mpr (dvd_refl modulus)).symm
  have aligned : 2 * D height (2 ^ height * multiplier - 1) + 2 ^ (2 ^ height) ≡
      terminal + 2 + (modulus - residue) + residue [MOD modulus] := by
    rw [double_row height multiplier positive, Nat.add_assoc (terminal + 2), Nat.sub_add_cancel bound]
    exact (left.add_right 2).trans (by simpa only [Nat.add_zero] using bump)
  have congr : 2 * D height (2 ^ height * multiplier - 1) ≡ terminal + 2 + (modulus - residue) [MOD modulus] :=
    right.add_right_cancel aligned
  exact congr.gcd_eq

theorem prime_survives (height multiplier : ℕ) (start : 6 ≤ height) (even : Even height)
    (two : 2 ≤ multiplier) (prime : (D height (2 ^ height * multiplier - 1)).Prime) :
    let modulus := 2 ^ 20160 - 1
    let base := 2 ^ 64
    let row := 2 ^ ((height - 6) % 12)
    (base ^ (row * multiplier % 315) + 2 + (modulus - base ^ (row % 315))).Coprime modulus := by
  have cop := prime.coprime_iff_not_dvd.mpr (nondivisor height multiplier start even two)
  have both := (by decide +kernel : Nat.Coprime 2 (2 ^ 20160 - 1)).mul_left cop
  have relation := periodic_gcd height multiplier start (Nat.lt_of_lt_of_le (by decide) two)
  dsimp only at relation ⊢
  rw [Nat.coprime_iff_gcd_eq_one, ← relation]
  rw [modulus_form] at both ⊢
  exact both.gcd_eq_one

theorem coverage_table :
    let modulus := 2 ^ 20160 - 1
    let base := 2 ^ 64
    ([0, 2, 4, 6, 8, 10] : List ℕ).map (fun offset =>
      let row := 2 ^ offset
      ((List.range 315).filter fun multiplier => decide (multiplier % 3 ≠ 0 ∧
        ¬ (base ^ (row * multiplier % 315) + 2 + (modulus - base ^ (row % 315))).Coprime modulus)).length) =
      [70, 42, 110, 70, 52, 115] := by decide +kernel

private theorem covered_column : ∀ offset : Fin 12, offset.val % 2 = 0 →
    let modulus := 2 ^ 20160 - 1
    let base := 2 ^ 64
    let row := 2 ^ offset.val
    ¬ (base ^ (row * 94 % 315) + 2 + (modulus - base ^ (row % 315))).Coprime modulus := by decide +kernel

theorem column_94 (height multiplier : ℕ) (start : 6 ≤ height) (even : Even height)
    (residue : multiplier % 315 = 94) : ¬ (D height (2 ^ height * multiplier - 1)).Prime := by
  intro prime
  have two : 2 ≤ multiplier := by omega
  have offset : ((height - 6) % 12) % 2 = 0 := by obtain ⟨half, eq⟩ := even; omega
  have kill := covered_column ⟨(height - 6) % 12, Nat.mod_lt _ (by decide)⟩ offset
  have survives := prime_survives height multiplier start even two prime
  have same : 2 ^ ((height - 6) % 12) * multiplier % 315 = 2 ^ ((height - 6) % 12) * 94 % 315 :=
    (show multiplier ≡ 94 [MOD 315] from residue).mul_left _
  dsimp only at kill survives
  rw [same] at survives
  exact kill survives

def H1 : Prop :=
  ∀ multiplier : ℕ, 2 ≤ multiplier → multiplier % 3 ≠ 0 →
    let modulus := 2 ^ 20160 - 1
    let base := 2 ^ 64
    (base ^ (multiplier % 315) + 2 + (modulus - base)).Coprime modulus →
    ¬ (D 6 (64 * multiplier - 1)).Prime

def H2 : Prop :=
  ∀ height multiplier : ℕ, 8 ≤ height → Even height → 2 ≤ multiplier → multiplier % 3 ≠ 0 →
    let modulus := 2 ^ 20160 - 1
    let base := 2 ^ 64
    let row := 2 ^ ((height - 6) % 12)
    (base ^ (row * multiplier % 315) + 2 + (modulus - base ^ (row % 315))).Coprime modulus →
    ¬ (D height (2 ^ height * multiplier - 1)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a369375_R1.H1 := by
  intro fixed family height multiplier start even two eligible prime
  have survives := prime_survives height multiplier start even two prime
  by_cases bottom : height = 6
  · subst height
    exact fixed multiplier two eligible (by simpa only [Nat.sub_self, Nat.zero_mod, pow_zero, one_mul, Nat.one_mod, pow_one] using survives) prime
  · have tail : 8 ≤ height := by obtain ⟨half, eq⟩ := even; omega
    exact family height multiplier tail even two eligible survives prime

end OMA.R_oeis_a369375_R1_H1_R2
