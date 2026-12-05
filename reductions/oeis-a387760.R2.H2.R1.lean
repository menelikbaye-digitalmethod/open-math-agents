import OMAReductions.R_oeis_a387760_R2

/-!
# A387760, exponents congruent to one modulo four

Fifteen periodic divisibility rules exclude infinite subfamilies. A small table
of additional divisors closes the initial range through 1060. The two residual
claims distinguish the surviving classes modulo 16, with all the periodic
rules retained in each. The periodic-divisor approach is suggested by Ken
Clements's program linked from OEIS A387760. Each row here covers precisely the
specified exponent progression, checked by modular exponentiation.
-/

namespace OMA.R_oeis_a387760_R2_H2_R1

private structure Rule where
  period : ℕ
  residue : ℕ
  divisor : ℕ
  plus : Bool

private def termAt (plus : Bool) (k : ℕ) : ℕ :=
  if plus then 64 * 3 ^ k + 1 else 64 * 3 ^ k - 1

private def periodicRules : List Rule :=
  [⟨3, 0, 13, true⟩, ⟨5, 3, 11, false⟩, ⟨10, 9, 61, false⟩,
   ⟨11, 2, 23, false⟩, ⟨16, 1, 193, true⟩, ⟨16, 9, 193, false⟩,
   ⟨22, 21, 67, true⟩, ⟨39, 23, 6553, false⟩, ⟨55, 22, 1321, true⟩,
   ⟨65, 27, 131, false⟩, ⟨95, 1, 191, false⟩, ⟨330, 67, 991, true⟩,
   ⟨455, 320, 911, false⟩, ⟨910, 595, 8191, true⟩, ⟨1001, 567, 2003, false⟩]

-- Period zero singles out one exponent since `k % 0 = k`.
private def initialRules : List Rule :=
  [⟨0, 37, 59, false⟩, ⟨0, 61, 7177, false⟩, ⟨0, 85, 727, true⟩,
   ⟨0, 125, 3373, true⟩, ⟨0, 181, 83, false⟩, ⟨0, 205, 151, true⟩,
   ⟨0, 221, 107, false⟩, ⟨0, 245, 752083, true⟩, ⟨0, 301, 307, true⟩,
   ⟨0, 317, 2029, true⟩, ⟨0, 325, 5498179, true⟩, ⟨0, 341, 4099, true⟩,
   ⟨0, 421, 45691, true⟩, ⟨0, 437, 307, true⟩, ⟨0, 445, 967, true⟩,
   ⟨0, 485, 205477, true⟩, ⟨0, 557, 10567, true⟩, ⟨0, 565, 47, false⟩,
   ⟨0, 581, 1867, true⟩, ⟨0, 605, 151, true⟩, ⟨0, 661, 743, false⟩,
   ⟨0, 685, 103, true⟩, ⟨0, 701, 853, false⟩, ⟨0, 757, 431, false⟩,
   ⟨0, 781, 3253, true⟩, ⟨0, 797, 15427, true⟩, ⟨0, 821, 103, true⟩,
   ⟨0, 845, 307, true⟩, ⟨0, 877, 367, true⟩, ⟨0, 917, 6563, false⟩,
   ⟨0, 925, 19843, true⟩, ⟨0, 941, 15391, true⟩, ⟨0, 965, 59, false⟩,
   ⟨0, 997, 112237, true⟩, ⟨0, 1021, 11677, true⟩, ⟨0, 1045, 52957, true⟩]

private def hits (k : ℕ) (rule : Rule) : Bool := decide (k % rule.period = rule.residue)

/-- The exponent avoids each of the fifteen explicit periodic divisors. -/
private def Survives (k : ℕ) : Prop := periodicRules.any (hits k) = false

private def Valid (rule : Rule) : Prop :=
  1 < rule.divisor ∧ rule.divisor < 64 * 3 ^ (if rule.period = 0 then rule.residue else 9) - 1 ∧
    3 ^ rule.period ≡ 1 [MOD rule.divisor] ∧ rule.divisor ∣ termAt rule.plus rule.residue

private instance (rule : Rule) : Decidable (Valid rule) := by
  unfold Valid
  infer_instance

private theorem validity (rule : Rule) (hm : rule ∈ periodicRules ++ initialRules) :
    Valid rule := by
  have hc : (periodicRules ++ initialRules).all (fun r => decide (Valid r)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hc _ hm)

private theorem no_twins_of_hit {k : ℕ} (hk : 9 ≤ k) {rule : Rule}
    (hv : Valid rule) (hr : hits k rule = true) :
    ¬ ((64 * 3 ^ k - 1).Prime ∧ (64 * 3 ^ k + 1).Prime) := by
  have he : k % rule.period = rule.residue := of_decide_eq_true hr
  obtain ⟨hd1, hd2, hperiod, hdvd⟩ := hv
  have hpow := (hperiod.pow (k / rule.period)).mul_right (3 ^ (k % rule.period))
  have hc : 3 ^ k ≡ 3 ^ (k % rule.period) [MOD rule.divisor] := by
    simpa only [← pow_mul, ← pow_add, Nat.div_add_mod, one_pow, one_mul] using hpow
  rw [he] at hc
  have hm := hc.mul_left 64
  have hcong : termAt rule.plus k ≡ termAt rule.plus rule.residue [MOD rule.divisor] := by
    cases h : rule.plus
    · simpa only [termAt, h, Bool.false_eq_true, ↓reduceIte] using
        hm.sub (Nat.succ_le_of_lt (by positivity) : 1 ≤ 64 * 3 ^ k)
          (Nat.succ_le_of_lt (by positivity) : 1 ≤ 64 * 3 ^ rule.residue) (Nat.ModEq.refl 1)
    · simpa only [termAt, h, ↓reduceIte] using hm.add_right 1
  have hdiv : rule.divisor ∣ termAt rule.plus k := (hcong.dvd_iff dvd_rfl).mpr hdvd
  have hsize : rule.divisor < termAt rule.plus k := by
    have hlow : (if rule.period = 0 then rule.residue else 9) ≤ k := by
      split
      · rename_i hz
        simp only [hz, Nat.mod_zero] at he
        exact he.ge
      · exact hk
    have hle := Nat.pow_le_pow_right (by decide : 0 < 3) hlow
    unfold termAt
    split <;> omega
  intro h
  have hp : (termAt rule.plus k).Prime := by
    cases hsign : rule.plus
    · simpa [termAt, hsign] using h.1
    · simpa [termAt, hsign] using h.2
  rcases (Nat.dvd_prime hp).mp hdiv with h | h <;> omega

private theorem initial_covered (k : ℕ) (hk : 9 ≤ k) (h4 : k % 4 = 1) (hbound : k ≤ 1060) :
    (periodicRules ++ initialRules).any (hits k) = true := by
  have h : ∀ i : Fin 263, (periodicRules ++ initialRules).any (hits (4 * i.val + 9)) = true := by
    decide +kernel
  have hi : (k - 9) / 4 < 263 := by omega
  simpa only [show 4 * ((k - 9) / 4) + 9 = k by omega] using h ⟨(k - 9) / 4, hi⟩

private theorem remaining_classes {k : ℕ} (h4 : k % 4 = 1) (hs : Survives k) :
    k % 16 = 5 ∨ k % 16 = 13 := by
  have hn : ∀ r ∈ periodicRules, hits k r = false := by
    unfold Survives at hs
    simpa only [Bool.not_eq_true] using List.any_eq_false.mp hs
  have h1 := hn ⟨16, 1, 193, true⟩ (by simp [periodicRules])
  have h9 := hn ⟨16, 9, 193, false⟩ (by simp [periodicRules])
  simp only [hits, decide_eq_false_iff_not] at h1 h9
  omega

/-- Class 5 modulo 16, after the finite and periodic exclusions. -/
def H1 : Prop := ∀ k : ℕ, 1060 < k → k % 16 = 5 → Survives k →
  ¬ ((64 * 3 ^ k - 1).Prime ∧ (64 * 3 ^ k + 1).Prime)

/-- Class 13 modulo 16, after the same exclusions. -/
def H2 : Prop := ∀ k : ℕ, 1060 < k → k % 16 = 13 → Survives k →
  ¬ ((64 * 3 ^ k - 1).Prime ∧ (64 * 3 ^ k + 1).Prime)

theorem main : H1 → H2 → OMA.R_oeis_a387760_R2.H2 := by
  intro h1 h2 k hk h4
  have hk9 : 9 ≤ k := by omega
  by_cases hbound : k ≤ 1060
  · obtain ⟨r, hr, he⟩ := List.any_eq_true.mp (initial_covered k hk9 h4 hbound)
    exact no_twins_of_hit hk9 (validity r hr) he
  by_cases hs : Survives k
  · rcases remaining_classes h4 hs with h5 | h13
    · exact h1 k (by omega) h5 hs
    · exact h2 k (by omega) h13 hs
  · have h : periodicRules.any (hits k) = true := by simpa [Survives] using hs
    obtain ⟨r, hr, he⟩ := List.any_eq_true.mp h
    exact no_twins_of_hit hk9 (validity r (List.mem_append_left _ hr)) he

end OMA.R_oeis_a387760_R2_H2_R1
