import OMAStatements.S_oeis_a256480

namespace OMA.S_oeis_a256480

/-- The stem is one less than the counterexample constructed in the first disproof (PR #9829). -/
def stem : ℕ :=
  100259397339064294179584070876334750061911275910953649364205338689746815564846640916475011507400

def family (t : ℕ) := stem * 10 ^ (240 * t) + 1

theorem digits_family (t : ℕ) : (Nat.digits 10 (family t)).length = 96 + 240*t := by
  let e := 240*t
  have hp : 0 < (10:ℕ)^e := by positivity
  have lo := Nat.mul_le_mul_right (10^e) (show 10^95 ≤ stem by decide +kernel)
  have hi := Nat.mul_lt_mul_of_pos_right (show stem+1 < 10^96 by decide +kernel) hp
  rw [Nat.add_mul, one_mul] at hi
  change (Nat.digits 10 (stem * 10^e + 1)).length = 96 + e
  apply Nat.le_antisymm
  · rw [Nat.digits_length_le_iff (by decide), pow_add]
    omega
  · have : 95+e < (Nat.digits 10 (stem*10^e+1)).length := by
      rw [Nat.lt_digits_length_iff (by decide), pow_add]
      omega
    omega

def block (d k : ℕ) := Nat.ofDigits 10 (List.replicate k d)

/-- A single repunit modulus captures all the incumbent covering factors. -/
def modulus : ℕ := (10^240-1)/9

set_option maxRecDepth 100000 in
theorem block_period (d : ℕ) (hd : d < 10) :
    Function.Periodic (fun k => block d k % modulus) 240 := by
  have cert : ∀ j < 10, block j 240 ≡ 0 [MOD modulus] := by decide +kernel
  intro k
  change block d (k+240) ≡ block d k [MOD modulus]
  simp only [block, List.replicate_add, Nat.ofDigits_append, List.length_replicate]
  simpa [block] using ((cert d hd).mul_left (10^k)).add_left (block d k)

def seedPrefix (d k : ℕ) := stem+1 + 10^96 * block d k

set_option maxRecDepth 100000 in
theorem certificate : ∀ k < 240, ∀ d < 10, 0 < d →
    1 < (seedPrefix d k).gcd modulus ∧ (seedPrefix d k).gcd modulus < stem := by
  decide +kernel

theorem family_zero (t : ℕ) : ZeroTerm (family t) := by
  intro d hd hd' k _ prime
  let x := seedPrefix d (k%240)
  have shift : 10^(240*t) ≡ 1 [MOD modulus] := by
    rw [pow_mul]
    simpa using (show 10^240 ≡ 1 [MOD modulus] by decide +kernel).pow t
  have hs : family t ≡ stem+1 [MOD modulus] := by
    simpa [family] using (shift.mul_left stem).add_right 1
  have hb : block d k ≡ block d (k%240) [MOD modulus] :=
    ((block_period d (by omega)).map_mod_nat k).symm
  have form : prep (family t) d k = family t + (10^96 * 10^(240*t)) * block d k := by
    rw [prep, Nat.ofDigits_append, Nat.ofDigits_digits, digits_family, pow_add, block]
  have congr : prep (family t) d k ≡ x [MOD modulus] := by
    rw [form]
    simpa only [x, seedPrefix, Nat.mul_one] using hs.add ((shift.mul_left (10^96)).mul hb)
  obtain ⟨gt, lt⟩ := certificate (k%240) (Nat.mod_lt _ (by decide)) d (by omega) hd
  have dvd := (congr.dvd_iff (Nat.gcd_dvd_right x modulus)).mpr (Nat.gcd_dvd_left x modulus)
  have bound : stem < prep (family t) d k := by
    rw [form, family]
    have := Nat.le_mul_of_pos_right stem (by positivity : 0 < 10^(240*t))
    omega
  rcases prime.eq_one_or_self_of_dvd _ dvd with h | h <;>
    dsimp only [x] at h <;> omega

theorem family_eligible (t : ℕ) : family t % 2 = 1 ∧ family t % 5 ≠ 0 := by
  simp [family, Nat.add_mod, Nat.mul_mod, show stem % 2 = 0 by decide +kernel,
    show stem % 5 = 0 by decide +kernel]

end OMA.S_oeis_a256480

open OMA.S_oeis_a256480

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a256480.main) := by
  intro h
  exact h _ (family_eligible 0).1 (family_eligible 0).2 (family_zero 0)
