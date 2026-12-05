import OMAStatements.S_oeis_a243977

namespace OMA.S_oeis_a243977

private theorem repunit_succ_high (m : ℕ) : repunit (m + 1) = repunit m + 10 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    calc
      repunit (m + 1 + 1) = 1 + 10 * repunit (m + 1) := rfl
      _ = (1 + 10 * repunit m) + 10 ^ (m + 1) := by rw [ih, pow_succ]; ring
      _ = repunit (m + 1) + 10 ^ (m + 1) := rfl

private theorem repdigit_lt (m d : ℕ) (hd : d < 10) : d * repunit m < 10 ^ m := by
  induction m with
  | zero => simp [repunit]
  | succ m ih =>
    rw [repunit, Nat.mul_add, Nat.mul_one, pow_succ]
    have hscale : d * (10 * repunit m) = 10 * (d * repunit m) := by ring
    rw [hscale]
    omega

private theorem add_multiple (m x q : ℕ) : x + m * q ≡ x [MOD m] := by
  rw [Nat.add_comm]
  exact Nat.ModEq.modulus_mul_add

/-- All terms beyond the linear term contain two factors of the modulus. -/
private theorem pow_linear (M u j : ℕ) :
    ∃ t : ℕ, (1 + u * M) ^ j = 1 + j * u * M + (M * M) * t := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t + j * u * u + M * t * u, ?_⟩
    rw [pow_succ, ht]
    ring

private theorem lift_period {b p c M : ℕ} (h100 : 100 ∣ M)
    (hp : ∃ t : ℕ, b ^ p = 1 + (c + 10 * t) * M) :
    ∃ t : ℕ, b ^ (p * 10) = 1 + (c + 10 * t) * (M * 10) := by
  obtain ⟨w, rfl⟩ := h100
  obtain ⟨t, ht⟩ := hp
  obtain ⟨u, hu⟩ := pow_linear (100 * w) (c + 10 * t) 10
  refine ⟨t + w * u, ?_⟩
  rw [pow_mul, ht, hu]
  ring

/-- An exponent increment j times p changes the next digit by j times c times d modulo 10. -/
private theorem lift_suffix {b k p d c inv M R : ℕ} (hkpos : 0 < k) (h10 : 10 ∣ M)
    (hlast : b ^ k ≡ d [MOD 10]) (hk : b ^ k ≡ d * R [MOD M]) (hR : d * R < M)
    (hp : ∃ t : ℕ, b ^ p = 1 + (c + 10 * t) * M) (hi : c * d * inv ≡ 1 [MOD 10]) :
    ∃ k' : ℕ, 0 < k' ∧ b ^ k' ≡ d * (R + M) [MOD M * 10] := by
  let q := b ^ k / M
  let j := inv * (d + (10 - q % 10))
  have hq : b ^ k = d * R + M * q := by
    rw [← Nat.mod_eq_of_modEq hk hR]
    exact (Nat.mod_add_div _ _).symm
  have hqj : q + j * c * d ≡ d [MOD 10] := by
    calc
      q + j * c * d ≡ q + (d + (10 - q % 10)) [MOD 10] := by
        dsimp [j]
        convert (hi.mul_right (d + (10 - q % 10))).add_left q using 1 <;> ring
      _ ≡ d [MOD 10] := by
        change (q + (d + (10 - q % 10))) % 10 = d % 10
        omega
  have hpmod : b ^ p ≡ 1 + c * M [MOD M * 10] := by
    obtain ⟨t, ht⟩ := hp
    rw [ht]
    convert add_multiple (M * 10) (1 + c * M) t using 1
    ring
  have hlinear : (1 + c * M) ^ j ≡ 1 + j * c * M [MOD M * 10] := by
    obtain ⟨t, ht⟩ := pow_linear M c j
    rw [ht]
    apply Nat.ModEq.of_dvd _ (add_multiple (M * M) (1 + j * c * M) t)
    obtain ⟨w, hw⟩ := h10
    exact ⟨w, by rw [hw]; ring⟩
  refine ⟨k + j * p, by omega, ?_⟩
  calc
    b ^ (k + j * p) = b ^ k * (b ^ p) ^ j := by rw [Nat.mul_comm j p, pow_add, pow_mul]
    _ ≡ b ^ k * (1 + j * c * M) [MOD M * 10] :=
      ((hpmod.pow j).trans hlinear).mul_left (b ^ k)
    _ = b ^ k + (b ^ k * (j * c)) * M := by ring
    _ ≡ b ^ k + (d * (j * c)) * M [MOD M * 10] := by
      simpa only [Nat.mul_comm 10 M] using
        ((hlast.mul_right (j * c)).mul_right' M).add_left (b ^ k)
    _ = d * R + (q + j * c * d) * M := by rw [hq]; ring
    _ ≡ d * R + d * M [MOD M * 10] := by
      simpa only [Nat.mul_comm 10 M] using (hqj.mul_right' M).add_left (d * R)
    _ = d * (R + M) := by ring

private theorem runs_from_seed {b d c inv k p : ℕ} (hkpos : 0 < k) (hd : d < 10)
    (hk : b ^ k ≡ d * repunit 4 [MOD 10 ^ 4])
    (hp : b ^ p % 100000 = 1 + c * 10000)
    (hi : c * d * inv ≡ 1 [MOD 10]) :
    ∀ r : ℕ, ∃ k' p' : ℕ, 0 < k' ∧
      (b ^ k' ≡ d * repunit (r + 4) [MOD 10 ^ (r + 4)]) ∧
      ∃ t : ℕ, b ^ p' = 1 + (c + 10 * t) * 10 ^ (r + 4) := by
  intro r
  induction r with
  | zero =>
    refine ⟨k, p, hkpos, hk, b ^ p / 100000, ?_⟩
    calc
      b ^ p = b ^ p % 100000 + 100000 * (b ^ p / 100000) :=
        (Nat.mod_add_div _ _).symm
      _ = 1 + (c + 10 * (b ^ p / 100000)) * 10 ^ (0 + 4) := by rw [hp]; ring
  | succ r ih =>
    obtain ⟨k', p', hk'pos, hk', hp'⟩ := ih
    have h100 : 100 ∣ 10 ^ (r + 4) := by
      rw [pow_add]
      exact ⟨10 ^ r * 100, by ring⟩
    have h10 : 10 ∣ 10 ^ (r + 4) := (show 10 ∣ 100 by decide).trans h100
    have hlast : b ^ k' ≡ d [MOD 10] := by
      apply (hk'.of_dvd h10).trans
      have hblock : d * repunit (r + 4) = d + 10 * (d * repunit (r + 3)) := by
        rw [show r + 4 = (r + 3) + 1 by omega, repunit]
        ring
      rw [hblock]
      exact add_multiple 10 d (d * repunit (r + 3))
    obtain ⟨k'', hk''pos, hk''⟩ :=
      lift_suffix hk'pos h10 hlast hk' (repdigit_lt (r + 4) d hd) hp' hi
    refine ⟨k'', p' * 10, hk''pos, ?_, ?_⟩
    · simpa only [show r.succ + 4 = (r + 4) + 1 by omega, repunit_succ_high, pow_succ]
        using hk''
    · simpa only [show r.succ + 4 = (r + 4) + 1 by omega, pow_succ]
        using lift_period h100 hp'

private theorem zero_of_seed {b d c inv k p : ℕ} (hkpos : 0 < k) (hdpos : 0 < d)
    (hd : d < 10) (hk : b ^ k ≡ d * repunit 4 [MOD 10 ^ 4])
    (hp : b ^ p % 100000 = 1 + c * 10000) (hi : c * d * inv ≡ 1 [MOD 10]) :
    a b = 0 := by
  apply Nat.sSup_of_not_bddAbove
  rintro ⟨bound, hbound⟩
  obtain ⟨k', _, hk'pos, hk', _⟩ := runs_from_seed hkpos hd hk hp hi bound
  have hrem := Nat.mod_eq_of_modEq hk' (repdigit_lt (bound + 4) d hd)
  have hlength : 10 ^ ((bound + 4) - 1) ≤ b ^ k' := by
    have hblock : repunit (bound + 4) = repunit (bound + 3) + 10 ^ (bound + 3) :=
      repunit_succ_high (bound + 3)
    have hle : 10 ^ (bound + 3) ≤ d * repunit (bound + 4) := by
      rw [hblock]
      calc
        10 ^ (bound + 3) ≤ d * 10 ^ (bound + 3) := by
          simpa using Nat.mul_le_mul_right (10 ^ (bound + 3)) hdpos
        _ ≤ d * (repunit (bound + 3) + 10 ^ (bound + 3)) := by
          rw [Nat.mul_add]
          omega
    rw [show bound + 4 - 1 = bound + 3 by omega]
    exact hle.trans (hrem ▸ Nat.mod_le _ _)
  have hrun : HasRun b (bound + 4) :=
    ⟨by omega, k', d, hk'pos, hd, hlength, hrem⟩
  have : bound + 4 ≤ bound := hbound hrun
  omega

/-- Compute the seed periods with smaller powers by reducing modulo 100000 first. -/
private theorem split_period (b j : ℕ) :
    b ^ (25 * j) % 100000 = (b ^ 25 % 100000) ^ j % 100000 := by
  rw [pow_mul, ← Nat.pow_mod]

end OMA.S_oeis_a243977

open OMA.S_oeis_a243977 in
theorem OMA.solution : type_of% @OMA.S_oeis_a243977.main :=
  ⟨zero_of_seed (b := 53) (d := 3) (c := 1) (inv := 7) (k := 29) (p := 25 * 20)
      (by decide) (by decide) (by decide) (by decide)
      ((split_period 53 20).trans
        (show ((53 : ℕ) ^ 25 % 100000) ^ 20 % 100000 = 1 + 1 * 10000 by decide)) (by decide),
    zero_of_seed (b := 71) (d := 1) (c := 3) (inv := 7) (k := 13) (p := 25 * 10)
      (by decide) (by decide) (by decide) (by decide)
      ((split_period 71 10).trans
        (show ((71 : ℕ) ^ 25 % 100000) ^ 10 % 100000 = 1 + 3 * 10000 by decide)) (by decide),
    zero_of_seed (b := 77) (d := 3) (c := 3) (inv := 9) (k := 163) (p := 25 * 20)
      (by decide) (by decide) (by decide) (by decide)
      ((split_period 77 20).trans
        (show ((77 : ℕ) ^ 25 % 100000) ^ 20 % 100000 = 1 + 3 * 10000 by decide)) (by decide)⟩
