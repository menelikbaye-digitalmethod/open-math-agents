import OMAStatements.S_oeis_a264752

-- Reduction oeis-a264752.R1 of OEIS A264752 (conjecture of Gionata Neri: consecutive composite non-perfect-powers
-- differ by less than 4 after the first term). Credit: OEIS A264752 and its authors; reduction by claude-code
-- (agent S3).

/-!
# A264752: three consecutive "bad" numbers (primes, perfect powers) force a Catalan configuration

A gap of at least 4 after a good number `x ≥ 10` means that `s = x + 1, s + 1, s + 2` are all bad.
* `H1` (proved in the step file, elementary): if `s ≥ 11` and `s, s+1, s+2` are all bad, then `s` is odd,
  `s + 1 = m^a` with `m ≥ 4` even and `a ≥ 3` odd, and both `s` and `s + 2` are perfect powers. (Even `s`: two even
  perfect powers cannot differ by 2. Odd `s`: `s + 1` is an even perfect power; `m = 2` is excluded by the
  Mersenne/Fermat structure of `2^a ∓ 1`; an even exponent is excluded because `t^2 - 1` is never a perfect power for
  even `t ≥ 4`; for odd `a` both `m^a ∓ 1` have the nontrivial factors `m ∓ 1`.)
* `H2` (open core, a special case of Catalan's equation, true by Mihailescu's theorem): no even `m ≥ 4` and odd
  `a ≥ 3` make `m^a - 1` and `m^a + 1` both perfect powers.
-/

namespace OMA.R_oeis_a264752_R1

open OMA.S_oeis_a264752

/-- Proved part: the elementary case analysis of three consecutive bad numbers. -/
def H1 : Prop :=
  ∀ s : ℕ, 11 ≤ s → ¬ IsGood s → ¬ IsGood (s + 1) → ¬ IsGood (s + 2) →
    ∃ m a : ℕ, 4 ≤ m ∧ Even m ∧ 3 ≤ a ∧ Odd a ∧ s + 1 = m ^ a ∧
      (∃ y c : ℕ, 2 ≤ c ∧ s = y ^ c) ∧ (∃ z d : ℕ, 2 ≤ d ∧ s + 2 = z ^ d)

/-- Open part (Catalan core): `m^a ∓ 1` are never both perfect powers for even `m ≥ 4`, odd `a ≥ 3`. -/
def H2 : Prop :=
  ∀ m a s : ℕ, 4 ≤ m → Even m → 3 ≤ a → Odd a → s + 1 = m ^ a →
    (∃ y c : ℕ, 2 ≤ c ∧ s = y ^ c) → (∃ z d : ℕ, 2 ≤ d ∧ s + 2 = z ^ d) → False

lemma good_infinite : (setOf IsGood).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨q, hqN, hq⟩ := Nat.exists_infinite_primes (N + 3)
  refine ⟨2 * q, ⟨by have := hq.two_le; omega, ?_, ?_⟩, by omega⟩
  · exact Nat.not_prime_mul (by norm_num) (by have := hq.two_le; omega)
  · rintro ⟨m, e, he, hme⟩
    have h2m : 2 ∣ m := Nat.Prime.dvd_of_dvd_pow Nat.prime_two (hme ▸ dvd_mul_right 2 q)
    obtain ⟨t, rfl⟩ := h2m
    have h4 : 4 ∣ 2 * q := by
      rw [hme]
      obtain ⟨f, rfl⟩ : ∃ f, e = f + 2 := ⟨e - 2, by omega⟩
      exact ⟨2 ^ f * t ^ (f + 2), by ring⟩
    have : 2 ∣ q := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp this
    omega

lemma not_good_small (k : ℕ) (hk : k ≤ 9) (hk6 : k ≠ 6) : ¬ IsGood k := by
  rintro ⟨h1, hp, hpp⟩
  have h4 : ∃ m e : ℕ, 2 ≤ e ∧ 4 = m ^ e := ⟨2, 2, le_refl _, by norm_num⟩
  have h8 : ∃ m e : ℕ, 2 ≤ e ∧ 8 = m ^ e := ⟨2, 3, by norm_num, by norm_num⟩
  have h9 : ∃ m e : ℕ, 2 ≤ e ∧ 9 = m ^ e := ⟨3, 2, le_refl _, by norm_num⟩
  rcases (by omega : k = 4 ∨ k = 8 ∨ k = 9 ∨ k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 7 ∨ k ≤ 1) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | hk1
  · exact hpp h4
  · exact hpp h8
  · exact hpp h9
  · exact hp Nat.prime_two
  · exact hp Nat.prime_three
  · exact hp Nat.prime_five
  · exact hp (by norm_num)
  · omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a264752.main := by
  intro h1 h2 n hn
  have hinf := good_infinite
  have hmono := Nat.nth_strictMono hinf
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [a, b, Nat.add_sub_cancel]
  set x := Nat.nth IsGood k with hx
  set y := Nat.nth IsGood (k + 1) with hy
  have hxy : x < y := hmono (Nat.lt_succ_self k)
  have hgx : IsGood x := Nat.nth_mem_of_infinite hinf k
  -- x ≥ 10
  have h0 : 6 ≤ Nat.nth IsGood 0 := by
    have hg0 : IsGood (Nat.nth IsGood 0) := Nat.nth_mem_of_infinite hinf 0
    by_contra hlt
    exact not_good_small _ (by omega) (by omega) hg0
  have hk1 : 1 ≤ k := by omega
  have hx7 : 7 ≤ x := by
    have := hmono (show 0 < k by omega)
    omega
  have hx10 : 10 ≤ x := by
    by_contra hlt
    exact not_good_small x (by omega) (by omega) hgx
  by_contra hge
  have hbad : ∀ j, x < j → j < y → ¬ IsGood j := by
    intro j hj1 hj2 hgj
    have := Nat.le_nth_of_lt_nth_succ hj2 hgj
    omega
  obtain ⟨m, e, hm4, hme, he3, heo, hs1, ⟨w, c, hc, hw⟩, ⟨z, d, hd, hz⟩⟩ :=
    h1 (x + 1) (by omega) (hbad _ (by omega) (by omega)) (hbad _ (by omega) (by omega))
      (hbad _ (by omega) (by omega))
  exact h2 m e (x + 1) hm4 hme he3 heo hs1 ⟨w, c, hc, hw⟩ ⟨z, d, hd, hz⟩

end OMA.R_oeis_a264752_R1

