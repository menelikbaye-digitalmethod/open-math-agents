import OMAReductions.R_SumOfThreeCubes_isSumOfThreeCubes_iff_mod_9_R1

/-!
# Cube-free cores in the three-cubes problem

Removing a cube usually preserves admissibility modulo nine. The exception
is a factor divisible by three: for example, 108 is admissible but its
cube-free core 4 is forbidden. In this case keeping exactly one factor of 27
suffices. Scaling and negation then recover all admissible integers.
-/

namespace OMA.R_SumOfThreeCubes_isSumOfThreeCubes_iff_mod_9_R1_H2_R2

open SumOfThreeCubes

def H1 : Prop := ∀ c : ℕ, 0 < c → (∀ d : ℕ, 2 ≤ d → ¬ d ^ 3 ∣ c) →
  c % 9 ≠ 4 → c % 9 ≠ 5 → IsSumOfThreeCubes (c : ℤ)

def H2 : Prop := ∀ c : ℕ, 0 < c → (∀ d : ℕ, 2 ≤ d → ¬ d ^ 3 ∣ c) →
  (c % 9 = 4 ∨ c % 9 = 5) → IsSumOfThreeCubes (27 * (c : ℤ))

lemma extract_core (n : ℕ) (hn : 0 < n) :
    ∃ a c : ℕ, 0 < c ∧ (∀ d : ℕ, 2 ≤ d → ¬ d ^ 3 ∣ c) ∧ n = a ^ 3 * c := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hf : ∀ d : ℕ, 2 ≤ d → ¬ d ^ 3 ∣ n
    · exact ⟨1, n, hn, hf, by simp⟩
    · push Not at hf
      obtain ⟨d, hd, k, rfl⟩ := hf
      have hk : 0 < k := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hn
      have hd3 : 1 < d ^ 3 := one_lt_pow₀ (by omega) (by decide)
      have hlt : k < d ^ 3 * k := by simpa using Nat.mul_lt_mul_of_pos_right hd3 hk
      obtain ⟨a, c, hc, hfree, rfl⟩ := ih k hlt hk
      exact ⟨d*a, c, hc, hfree, by ring⟩

lemma forbidden_core {a c : ℕ} (hc : c % 9 = 4 ∨ c % 9 = 5)
    (h4 : (a ^ 3 * c) % 9 ≠ 4) (h5 : (a ^ 3 * c) % 9 ≠ 5) : 3 ∣ a := by
  have table : ∀ r s : Fin 9, (s.val = 4 ∨ s.val = 5) →
      (r.val ^ 3 * s.val) % 9 ≠ 4 → (r.val ^ 3 * s.val) % 9 ≠ 5 → r.val % 3 = 0 := by decide
  have eq : (a ^ 3 * c) % 9 = ((a % 9) ^ 3 * (c % 9)) % 9 := by
    exact (((Nat.mod_modEq a 9).pow 3).mul (Nat.mod_modEq c 9)).symm
  have hh := table ⟨a % 9, Nat.mod_lt _ (by decide)⟩ ⟨c % 9, Nat.mod_lt _ (by decide)⟩ hc
    (eq ▸ h4) (eq ▸ h5)
  change (a % 9) % 3 = 0 at hh
  omega

lemma scale (u : ℤ) {v : ℤ} (hv : IsSumOfThreeCubes v) : IsSumOfThreeCubes (u^3 * v) := by
  obtain ⟨x, y, z, rfl⟩ := hv
  exact ⟨u*x, u*y, u*z, by ring⟩

lemma positive_case (h₁ : H1) (h₂ : H2) (n : ℕ) (h4 : n % 9 ≠ 4) (h5 : n % 9 ≠ 5) :
    IsSumOfThreeCubes (n : ℤ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, 0, 0, by norm_num⟩
  obtain ⟨a, c, hc, hfree, rfl⟩ := extract_core n hn
  push_cast
  by_cases bad : c % 9 = 4 ∨ c % 9 = 5
  · obtain ⟨k, rfl⟩ := forbidden_core bad h4 h5
    convert scale (k : ℤ) (h₂ c hc hfree bad) using 1
    push_cast
    ring
  · exact scale _ (h₁ c hc hfree (fun h => bad (.inl h)) (fun h => bad (.inr h)))

theorem main : H1 → H2 → OMA.R_SumOfThreeCubes_isSumOfThreeCubes_iff_mod_9_R1.H2 := by
  intro h₁ h₂ n hn
  change ¬ (n % 9 = 4 % 9 ∨ n % 9 = 5 % 9) at hn
  cases n with
  | ofNat n =>
    change ¬ ((n : ℤ) % 9 = 4 ∨ (n : ℤ) % 9 = 5) at hn
    exact positive_case h₁ h₂ n (by omega) (by omega)
  | negSucc n =>
    obtain ⟨x, y, z, h⟩ := positive_case h₁ h₂ (n+1) (by omega) (by omega)
    refine ⟨-x, -y, -z, ?_⟩
    change -((n : ℤ) + 1) = _
    push_cast at h
    linear_combination -h

end OMA.R_SumOfThreeCubes_isSumOfThreeCubes_iff_mod_9_R1_H2_R2
