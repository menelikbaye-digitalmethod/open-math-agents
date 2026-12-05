import OMAReductions.R_oeis_a222424_R1

-- Reduction oeis-a222424.R1.H4.R1 of step oeis-a222424.R1.H4
-- Credit: @Alewawa

namespace OMA.R_oeis_a222424_R1_H4_R1

/-- Finiteness in the class `k = 36 * t + 6` after sieving by 43 and 193. -/
def H1 : Prop :=
  {t : ℕ | t % 7 ≠ 6 ∧ t % 8 ≠ 5 ∧
    (2 ^ (36 * t + 6) - 11).Prime ∧ (2 ^ (36 * t + 6) + 3).Prime}.Finite

/-- Finiteness in the class `k = 36 * t + 18` after sieving by 43 and 193. -/
def H2 : Prop :=
  {t : ℕ | t % 7 ≠ 1 ∧ t % 8 ≠ 2 ∧
    (2 ^ (36 * t + 18) - 11).Prime ∧ (2 ^ (36 * t + 18) + 3).Prime}.Finite

private lemma pow_mod_period {p d k r : ℕ} (hr : k % d = r)
    (hperiod : 2 ^ d ≡ 1 [MOD p]) : 2 ^ k ≡ 2 ^ r [MOD p] := by
  have h := (hperiod.pow (k / d)).mul_right (2 ^ (k % d))
  rw [← pow_mul, ← pow_add, Nat.div_add_mod, one_pow, one_mul, hr] at h
  exact h

private lemma sub_avoids_residue {p d k r : ℕ} (hp : p.Prime)
    (hperiod : 2 ^ d ≡ 1 [MOD p]) (hres : 2 ^ r ≡ 11 [MOD p])
    (hsize : p + 11 < 2 ^ r) (hprime : (2 ^ k - 11).Prime) : k % d ≠ r := by
  intro hr
  have hle : 2 ^ r ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by decide) (hr ▸ Nat.mod_le k d)
  have hmod := (pow_mod_period hr hperiod).trans hres
  have hdvd : p ∣ 2 ^ k - 11 :=
    (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
  exact OMA.R_oeis_a222424_R1.not_dvd_prime hprime hp (by omega) hdvd

private lemma add_avoids_193 {k : ℕ} (hprime : (2 ^ k + 3).Prime) :
    k % 96 ≠ 90 := by
  intro hr
  have hle : 2 ^ 90 ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by decide) (hr ▸ Nat.mod_le k 96)
  have hmod : 2 ^ k ≡ 2 ^ 90 [MOD 193] :=
    pow_mod_period hr (by norm_num [Nat.ModEq])
  have hzero : 2 ^ k + 3 ≡ 0 [MOD 193] :=
    (hmod.add_right 3).trans (by norm_num [Nat.ModEq])
  exact OMA.R_oeis_a222424_R1.not_dvd_prime hprime (by norm_num) (by omega)
    (Nat.modEq_zero_iff_dvd.mp hzero)

theorem main : H1 → H2 → OMA.R_oeis_a222424_R1.H4 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_oeis_a222424_R1.H4
  refine ((h1.image (fun t => 36 * t + 6)).union
    (h2.image (fun t => 36 * t + 18))).subset ?_
  rintro k ⟨hk12, hsub, hadd⟩
  have h19 : k % 36 ≠ 30 :=
    sub_avoids_residue (p := 19) (by norm_num) (by norm_num [Nat.ModEq])
      (by norm_num [Nat.ModEq]) (by norm_num) hsub
  have h43 : k % 84 ≠ 54 :=
    sub_avoids_residue (p := 43) (by norm_num) (by norm_num [Nat.ModEq])
      (by norm_num [Nat.ModEq]) (by norm_num) hsub
  have h193 := add_avoids_193 hadd
  have hk36 : k % 36 = 6 ∨ k % 36 = 18 := by omega
  rcases hk36 with hk36 | hk36
  · have heq : 36 * (k / 36) + 6 = k := by omega
    refine Or.inl ⟨k / 36, ⟨?_, ?_, ?_⟩, heq⟩
    · intro ht
      apply h43
      omega
    · intro ht
      apply h193
      omega
    · simpa only [heq] using And.intro hsub hadd
  · have heq : 36 * (k / 36) + 18 = k := by omega
    refine Or.inr ⟨k / 36, ⟨?_, ?_, ?_⟩, heq⟩
    · intro ht
      apply h43
      omega
    · intro ht
      apply h193
      omega
    · simpa only [heq] using And.intro hsub hadd

end OMA.R_oeis_a222424_R1_H4_R1
