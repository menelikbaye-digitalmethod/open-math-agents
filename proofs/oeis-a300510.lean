import OMAStatements.S_oeis_a300510

/- Zhi-Wei Sun's conjecture, statement #32699. Joey Lu supplied the witness.
The original Lean disproof #50789 descends Euler’s two-square criterion
to a divisor coprime to its complementary divisor. -/
namespace SunTwoFive

private def witness : ℕ := 80397893435

/- A single gcd selects a divisor of each of the 72 remainders. The mask
was obtained by selecting prime factors so that each remainder contains
an odd number of selected factors congruent to 3 modulo 4, with multiplicity.
The certificate itself needs only gcd, division and reduction modulo 4. -/
private def mask : ℕ :=
  603279079807454139691169685454347660130640261107815069185776353342154702906949905500145807906675178759371594906041648402639291792592554167129401264563813387401460018378911991968397863363813220132864270503133733259925820549

private theorem certificate : ∀ (second : Bool) (k : Fin 36),
    let r := witness ^ 2 - 4 ^ k.val * (if second then 5 else 2)
    let d := r.gcd mask
    let e := r / d
    d * e = r ∧ d.Coprime e ∧ d % 4 = 3 ∧ e ≠ 0 := by decide +kernel

private theorem obstruction {d e x y : ℕ} (hc : d.Coprime e) (hm : d % 4 = 3)
    (he : e ≠ 0) (h : d * e = x ^ 2 + y ^ 2) : False := by
  have hd : d ≠ 0 := by omega
  obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, d = a ^ 2 + b ^ 2 := by
    apply Nat.eq_sq_add_sq_iff.mpr
    intro p hp hfour
    have prime := Nat.prime_of_mem_primeFactors hp
    have dvd := Nat.dvd_of_mem_primeFactors hp
    let : Fact p.Prime := ⟨prime⟩
    have hval := Nat.eq_sq_add_sq_iff.mp ⟨x, y, h⟩ p
      (Nat.mem_primeFactors.mpr ⟨prime, dvd_mul_of_dvd_left dvd _, mul_ne_zero hd he⟩) hfour
    rwa [padicValNat.mul hd he, padicValNat.eq_zero_of_not_dvd
      (prime.coprime_iff_not_dvd.mp (hc.coprime_dvd_left dvd)), add_zero] at hval
  have residues : ∀ i j : Fin 4, (i.val ^ 2 + j.val ^ 2) % 4 ≠ 3 := by decide
  exact residues ⟨a % 4, by omega⟩ ⟨b % 4, by omega⟩
    (Eq.trans (((Nat.mod_modEq a 4).pow 2).add ((Nat.mod_modEq b 4).pow 2)) (hab ▸ hm))

private theorem impossible (second : Bool) (k x y : ℕ)
    (h : 4 ^ k * (if second then 5 else 2) + x ^ 2 + y ^ 2 = witness ^ 2) : False := by
  have lower : 2 ≤ (if second then 5 else 2 : ℕ) := by cases second <;> decide
  have hk : k < 36 := by
    by_contra! hl
    have := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 4) hl) lower
    have : witness ^ 2 < 4 ^ 36 * 2 := by decide
    omega
  have row := certificate second ⟨k, hk⟩
  dsimp only at row
  rw [show witness ^ 2 - 4 ^ k * (if second then 5 else 2) = x ^ 2 + y ^ 2 by omega] at row
  exact obstruction row.2.1 row.2.2.1 row.2.2.2 row.1

end SunTwoFive

open OMA.S_oeis_a300510 SunTwoFive in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a300510.main) := by
  intro claim
  have hpos := (claim witness (by decide)).1 (by decide : 1 < witness)
  obtain ⟨⟨m, k, x, y⟩, hm, _, h⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
  rcases hm with rfl | rfl
  · exact impossible false k x y h
  · exact impossible true k x y h
