import OMAStatements.S_oeis_a094787

/-!
For each gap below the chosen prime, force the corresponding shifted square
to have a prime divisor of multiplicity exactly one. The Chinese remainder
theorem combines these conditions.
-/

namespace OMA.A094787

/-- A fresh prime and a residue class on which a shifted square has valuation one. -/
private theorem local_obstruction {d M : ℕ} (hd : 0 < d) (hM : 0 < M) :
    ∃ (l t : ℕ), l.Prime ∧ Nat.Coprime M l ∧
      (l : ℤ) ∣ (t : ℤ)^2 - (d : ℤ) ∧ ¬ (l : ℤ)^2 ∣ (t : ℤ)^2 - (d : ℤ) := by
  let s := 2 * M
  let r := d * s
  let b := d * s ^ 2 - 1
  have hs : 2 ≤ s := by dsimp [s]; omega
  have hds : 4 ≤ d * s ^ 2 := by
    calc
      4 = 1 * (2 : ℕ)^2 := by decide
      _ ≤ d * s ^ 2 := Nat.mul_le_mul hd (Nat.pow_le_pow_left hs 2)
  have hb : d * s ^ 2 = b + 1 := by dsimp [b]; omega
  obtain ⟨l, hl, hlb⟩ := Nat.exists_prime_and_dvd (show b ≠ 1 by omega)
  have hnot : ¬ l ∣ d * s ^ 2 := by
    intro h
    have h1 : d * s ^ 2 - b = 1 := by omega
    exact hl.not_dvd_one (h1 ▸ Nat.dvd_sub h hlb)
  have hcop : Nat.Coprime M l := by
    apply Nat.coprime_comm.mp
    apply hl.coprime_iff_not_dvd.mpr
    intro h
    apply hnot
    exact h.trans ⟨4 * d * M, by dsimp [s]; ring⟩
  have hlinNat : ¬ l ∣ 2 * r := by
    intro h
    apply hnot
    exact h.trans ⟨M, by dsimp [r, s]; ring⟩
  have hlin : ¬ (l : ℤ) ∣ 2 * (r : ℤ) := by exact_mod_cast hlinNat
  have hbInt : (d : ℤ) * (s : ℤ)^2 = (b : ℤ) + 1 := by exact_mod_cast hb
  have hrel : (r : ℤ)^2 - (d : ℤ) = (d : ℤ) * (b : ℤ) := by
    have hr : (r : ℤ) = (d : ℤ) * (s : ℤ) := by exact_mod_cast (rfl : r = d * s)
    rw [hr, show (b : ℤ) = (d : ℤ) * (s : ℤ)^2 - 1 by linarith]
    ring
  have hbase : (l : ℤ) ∣ (r : ℤ)^2 - (d : ℤ) := by
    rw [hrel]
    exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hlb) _
  by_cases ht : (l : ℤ)^2 ∣ (r : ℤ)^2 - (d : ℤ)
  · have hp : (l : ℤ) ≠ 0 := by exact_mod_cast hl.ne_zero
    have hstep : ((r + l : ℕ) : ℤ)^2 - (d : ℤ) =
        ((r : ℤ)^2 - (d : ℤ)) + (l : ℤ) * (2 * (r : ℤ) + (l : ℤ)) := by
      push_cast
      ring
    refine ⟨l, r + l, hl, hcop, ?_, ?_⟩
    · rw [hstep]
      exact dvd_add hbase (dvd_mul_right _ _)
    · rw [hstep]
      intro hnew
      have hh : (l : ℤ)^2 ∣ (l : ℤ) * (2 * (r : ℤ) + (l : ℤ)) := by
        have h' := dvd_sub hnew ht
        rwa [add_sub_cancel_left] at h'
      rw [pow_two, mul_dvd_mul_iff_left hp] at hh
      apply hlin
      simpa only [add_sub_cancel_right] using dvd_sub hh (dvd_refl (l : ℤ))
  · exact ⟨l, r, hl, hcop, hbase, ht⟩

private theorem transfer_obstruction {d l t z : ℕ} (hz : z ≡ t [MOD l ^ 2])
    (h₁ : (l : ℤ) ∣ (t : ℤ)^2 - (d : ℤ))
    (h₂ : ¬ (l : ℤ)^2 ∣ (t : ℤ)^2 - (d : ℤ)) :
    (l : ℤ) ∣ (z : ℤ)^2 - (d : ℤ) ∧ ¬ (l : ℤ)^2 ∣ (z : ℤ)^2 - (d : ℤ) := by
  have hz' : (z : ℤ) ≡ (t : ℤ) [ZMOD (l : ℤ)^2] := by
    simpa only [Nat.cast_pow] using Int.natCast_modEq_iff.mpr hz
  have hmod := (hz'.pow 2).sub_right (d : ℤ)
  have hlmod : (z : ℤ)^2 - (d : ℤ) ≡ (t : ℤ)^2 - (d : ℤ) [ZMOD (l : ℤ)] :=
    Int.ModEq.of_dvd (by rw [pow_two]; exact dvd_mul_right _ _) hmod
  refine ⟨Int.modEq_zero_iff_dvd.mp (hlmod.trans (Int.modEq_zero_iff_dvd.mpr h₁)), ?_⟩
  intro hz₂
  exact h₂ (Int.modEq_zero_iff_dvd.mp (hmod.symm.trans (Int.modEq_zero_iff_dvd.mpr hz₂)))

private theorem simultaneous_obstructions (N : ℕ) :
    ∃ M r : ℕ, 0 < M ∧ ∀ z : ℕ, z ≡ r [MOD M] → ∀ d : ℕ, 1 ≤ d → d ≤ N →
      ∃ l : ℕ, l.Prime ∧
        (l : ℤ) ∣ (z : ℤ)^2 - (d : ℤ) ∧ ¬ (l : ℤ)^2 ∣ (z : ℤ)^2 - (d : ℤ) := by
  induction N with
  | zero =>
      refine ⟨1, 0, by decide, ?_⟩
      intro z hz d hd hd'
      omega
  | succ N ih =>
      obtain ⟨M, r, hM, hprev⟩ := ih
      obtain ⟨l, t, hl, hcop, h₁, h₂⟩ := local_obstruction (d := N + 1) (by omega) hM
      obtain ⟨w, hwM, hwl⟩ := Nat.chineseRemainder (hcop.pow_right 2) r t
      refine ⟨M * l ^ 2, w, Nat.mul_pos hM (pow_pos hl.pos 2), ?_⟩
      intro z hz d hd hd'
      by_cases h : d ≤ N
      · have hzM := Nat.ModEq.of_dvd (dvd_mul_right M (l ^ 2)) hz
        exact hprev z (hzM.trans hwM) d hd h
      · have he : d = N + 1 := by omega
        subst d
        have hzl := Nat.ModEq.of_dvd (dvd_mul_left (l ^ 2) M) hz
        exact ⟨l, hl, transfer_obstruction (hzl.trans hwl) h₁ h₂⟩

private theorem not_perfect_power_of_valuation_one {x l : ℕ} (hl : l.Prime)
    (h₁ : (l : ℤ) ∣ (x : ℤ)) (h₂ : ¬ (l : ℤ)^2 ∣ (x : ℤ)) :
    ¬ OMA.S_oeis_a094787.IsPerfectPower x := by
  rintro ⟨b, k, hk, rfl⟩
  have h : l ∣ b ^ k := Int.natCast_dvd_natCast.mp h₁
  have hs : l ^ 2 ∣ b ^ k := pow_dvd_pow_of_dvd_of_le (hl.dvd_of_dvd_pow h) hk
  exact h₂ (by exact_mod_cast hs)

theorem least_prime_at_square (p : ℕ) (hp : p.Prime) :
    ∃ n : ℕ, 1 ≤ n ∧ IsLeast {q : ℕ | q.Prime ∧ OMA.S_oeis_a094787.IsPerfectPower (q + n)} p := by
  obtain ⟨M, r, hM, havoids⟩ := simultaneous_obstructions p
  let z := r + (p + 1) * M
  have hz : z ≡ r [MOD M] := by
    dsimp [z]
    simp
  have hzp : p + 1 ≤ z := by
    have h : p + 1 ≤ (p + 1) * M := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (p + 1) hM
    dsimp [z]
    omega
  have hs : p + 1 ≤ z ^ 2 := by
    have ht : z ≤ z ^ 2 := by
      calc
        z = z * 1 := (Nat.mul_one z).symm
        _ ≤ z * z := Nat.mul_le_mul_left z (by omega)
        _ = z ^ 2 := (pow_two z).symm
    omega
  let n := z ^ 2 - p
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hpn : p + n = z ^ 2 := by dsimp [n]; omega
  refine ⟨n, hn, ⟨⟨hp, z, 2, le_rfl, hpn⟩, ?_⟩⟩
  intro q hq
  by_contra! hlt
  obtain ⟨l, hl, hl₁, hl₂⟩ := havoids z hz (p - q) (by omega) (by omega)
  have hc : ((q + n : ℕ) : ℤ) = (z : ℤ)^2 - ((p - q : ℕ) : ℤ) := by
    have he : q + n + (p - q) = z ^ 2 := by omega
    have he' : ((q + n : ℕ) : ℤ) + ((p - q : ℕ) : ℤ) = (z : ℤ)^2 := by exact_mod_cast he
    omega
  rw [← hc] at hl₁ hl₂
  exact not_perfect_power_of_valuation_one hl hl₁ hl₂ hq.2

end OMA.A094787

theorem OMA.solution : type_of% @OMA.S_oeis_a094787.main :=
  OMA.A094787.least_prime_at_square
