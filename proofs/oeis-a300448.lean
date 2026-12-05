import OMAStatements.S_oeis_a300448

namespace SunSquareCertificate

/-- The counterexample to Conjecture 2 is n = 239694783; this is n ^ 2. -/
def target : ℕ := 57453588997417089

private def forbidden (t : ℕ) : Bool :=
  t % 4 == 3 || t % 16 == 12 || t % 64 == 48

private def primes : List ℕ :=
  [7, 11, 19, 23, 31, 43, 59, 67, 71, 79, 83, 103, 127, 139, 151, 199, 271, 307, 443, 467,
   499, 599, 619, 863, 1103, 1259, 1283, 1951, 2851, 2927, 4211, 5099, 8219, 12919, 19259,
   28219, 29287, 40031, 130171, 132527, 426311, 805859, 1092191, 47938931, 151319099,
   239694527]

private def blocked (r : ℕ) : Bool :=
  forbidden (r % 64) || primes.any (fun p => decide (p ∣ r ∧ ¬p ^ 2 ∣ r))

private theorem squares_mod_64 (a b : ℕ) :
    forbidden ((a ^ 2 + b ^ 2) % 64) = false := by
  have tab : ∀ i j : Fin 64, forbidden ((i.val ^ 2 + j.val ^ 2) % 64) = false := by
    decide +kernel
  have hm : ((a % 64) ^ 2 + (b % 64) ^ 2) % 64 = (a ^ 2 + b ^ 2) % 64 :=
    ((Nat.mod_modEq a 64).pow 2).add ((Nat.mod_modEq b 64).pow 2)
  rw [← hm]
  exact tab ⟨_, Nat.mod_lt _ (by decide)⟩ ⟨_, Nat.mod_lt _ (by decide)⟩

private theorem primes_valid : ∀ p ∈ primes, Nat.Prime p ∧ p % 4 = 3 := by
  norm_num [primes]

private theorem blocked_sound {r : ℕ} (hr : blocked r = true) :
    ¬ ∃ a b : ℕ, r = a ^ 2 + b ^ 2 := by
  rintro ⟨a, b, hab⟩
  have htwo : forbidden (r % 64) = false := by
    rw [hab]
    exact squares_mod_64 a b
  simp only [blocked, htwo, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at hr
  obtain ⟨p, hp, hd, hn⟩ := hr
  obtain ⟨hprime, hfour⟩ := primes_valid p hp
  have hpos : r ≠ 0 := by
    rintro rfl
    exact hn (dvd_zero _)
  have heven := Nat.eq_sq_add_sq_iff.mp ⟨a, b, hab⟩ p
    (Nat.mem_primeFactors.mpr ⟨hprime, hd, hpos⟩) hfour
  have hd1 : p ^ 1 ∣ r := by simpa using hd
  have hlo := (padicValNat_dvd_iff_le_of_ne_one hprime.ne_one hpos).mp hd1
  have hhi : ¬ 2 ≤ padicValNat p r :=
    fun h => hn ((padicValNat_dvd_iff_le_of_ne_one hprime.ne_one hpos).mpr h)
  obtain ⟨m, hm⟩ := heven
  omega

private theorem table :
    (List.range 28).all (fun k => [1, 5, 17].all (fun m =>
      decide (target < 4 ^ k * m) || blocked (target - 4 ^ k * m))) = true := by
  decide +kernel

private theorem exponent_bound (k m : ℕ) (hm : 0 < m) (h : 4 ^ k * m ≤ target) : k < 28 := by
  by_contra! ge
  have t : 4 ^ 28 ≤ (4 : ℕ) ^ k := Nat.pow_le_pow_right (by decide) ge
  have t2 : 4 ^ k ≤ 4 ^ k * m := Nat.le_mul_of_pos_right _ hm
  have big : target < 4 ^ 28 := by decide
  omega

theorem no_representation (m k x y : ℕ) (hm : m ∈ ({1, 5, 17} : Finset ℕ))
    (hle : 4 ^ k * m ≤ target) (heq : target = 4 ^ k * m + x ^ 2 + y ^ 2) : False := by
  have hm' : m ∈ [1, 5, 17] := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact hm
  have hpos : 0 < m := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
    omega
  have hk := exponent_bound k m hpos hle
  have hrow := (List.all_eq_true.mp table) k (List.mem_range.mpr hk)
  have hcell := (List.all_eq_true.mp hrow) m hm'
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcell
  rcases hcell with hover | hblock
  · omega
  · exact blocked_sound hblock ⟨x, y, by omega⟩

end SunSquareCertificate

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a300448.main) := by
  intro h
  obtain ⟨m, hm, k, x, y, hle, heq⟩ := h.2.1 239694783 (by decide)
  have hsq : (239694783 : ℕ) ^ 2 = SunSquareCertificate.target := by decide
  rw [hsq] at hle heq
  exact SunSquareCertificate.no_representation m k x y hm hle heq
