import OMAStatements.S_mo_513625
import Mathlib

/-!
MathOverflow 513625. For odd n ≥ 3 the numbers 3n - 2 and 3n + 2 are odd and prime to 3, so
3n - 2 = 1 and 3n + 2 = 5 modulo 6. A proper factorisation of such a number has both factors
equal to 1 or 5 modulo 6, and writing the factors as 6x ± 1, 6y ± 1 gives exactly the four forms
of the question; conversely each form exhibits a proper factorisation.
-/

namespace OMA.MO513625

open OMA.S_mo_513625

lemma mod6_one : ∀ r < 6, ∀ s < 6, r * s % 6 = 1 →
    (r = 1 ∧ s = 1) ∨ (r = 5 ∧ s = 5) := by decide

lemma mod6_five : ∀ r < 6, ∀ s < 6, r * s % 6 = 5 →
    (r = 1 ∧ s = 5) ∨ (r = 5 ∧ s = 1) := by decide

lemma exists_factor (m : ℕ) (hm : 2 ≤ m) (h : ¬ m.Prime) :
    ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ a * b = m := by
  have h1 : m.minFac < m := (Nat.not_prime_iff_minFac_lt hm).mp h
  obtain ⟨b, hb⟩ := Nat.minFac_dvd m
  have h3 : 2 ≤ m.minFac := (Nat.minFac_prime (by omega)).two_le
  refine ⟨m.minFac, b, h3, ?_, hb.symm⟩
  by_contra hlt
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases hb' with rfl | rfl
  · omega
  · omega

lemma not_prime_of_mul (m a b : ℕ) (h : m = a * b) (ha : 2 ≤ a) (hb : 2 ≤ b) : ¬ m.Prime := by
  subst h
  exact Nat.not_prime_mul (by omega) (by omega)

end OMA.MO513625

open OMA.S_mo_513625 OMA.MO513625 in
theorem OMA.solution : type_of% @OMA.S_mo_513625.main := by
  intro n hodd hn
  obtain ⟨t, rfl⟩ := hodd
  constructor
  · rintro ⟨hp1, hp2⟩ ⟨x, y, hx, hy, h⟩
    lift x to ℕ using (by omega)
    lift y to ℕ using (by omega)
    have hx' : 1 ≤ x := by exact_mod_cast hx
    have hy' : 1 ≤ y := by exact_mod_cast hy
    push_cast at h
    obtain ⟨a, ha⟩ : ∃ a : ℕ, 6 * x = a + 1 := ⟨6 * x - 1, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b : ℕ, 6 * y = b + 1 := ⟨6 * y - 1, by omega⟩
    have haz : (6 * x : ℤ) = a + 1 := by exact_mod_cast ha
    have hbz : (6 * y : ℤ) = b + 1 := by exact_mod_cast hb
    rcases h with h | h | h | h
    · have key : (3 * (2 * t + 1) : ℤ) = a * b + 2 := by
        linear_combination 3 * h + (6 * (y : ℤ)) * haz + ((a : ℤ) + 1) * hbz - haz - hbz
      have key' : 3 * (2 * t + 1) = a * b + 2 := by exact_mod_cast key
      exact not_prime_of_mul _ a b (by omega) (by omega) (by omega) hp1
    · have key : (3 * (2 * t + 1) : ℤ) = (6 * x + 1) * (6 * y + 1) + 2 := by
        linear_combination 3 * h
      have key' : 3 * (2 * t + 1) = (6 * x + 1) * (6 * y + 1) + 2 := by exact_mod_cast key
      exact not_prime_of_mul _ (6 * x + 1) (6 * y + 1) (by omega) (by omega) (by omega) hp1
    · have key : (3 * (2 * t + 1) + 2 : ℤ) = a * (6 * y + 1) := by
        linear_combination 3 * h + (6 * (y : ℤ) + 1) * haz
      have key' : 3 * (2 * t + 1) + 2 = a * (6 * y + 1) := by exact_mod_cast key
      exact not_prime_of_mul _ a (6 * y + 1) key' (by omega) (by omega) hp2
    · have key : (3 * (2 * t + 1) + 2 : ℤ) = (6 * x + 1) * b := by
        linear_combination 3 * h + (6 * (x : ℤ) + 1) * hbz
      have key' : 3 * (2 * t + 1) + 2 = (6 * x + 1) * b := by exact_mod_cast key
      exact not_prime_of_mul _ (6 * x + 1) b key' (by omega) (by omega) hp2
  · intro hnf
    by_contra hnot
    apply hnf
    rw [not_and_or] at hnot
    rcases hnot with h1 | h2
    · obtain ⟨a, b, ha, hb, hab⟩ := exists_factor _ (by omega) h1
      have h6 : a % 6 * (b % 6) % 6 = 1 := by
        rw [← Nat.mul_mod, hab]; omega
      rcases mod6_one _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)) h6 with
        ⟨ha6, hb6⟩ | ⟨ha6, hb6⟩
      · obtain ⟨x, rfl⟩ : ∃ x, a = 6 * x + 1 := ⟨a / 6, by omega⟩
        obtain ⟨y, rfl⟩ : ∃ y, b = 6 * y + 1 := ⟨b / 6, by omega⟩
        refine ⟨x, y, by exact_mod_cast (by omega : 1 ≤ x), by exact_mod_cast (by omega : 1 ≤ y),
          Or.inr (Or.inl ?_)⟩
        have hm : (6 * x + 1) * (6 * y + 1) + 2 = 3 * (2 * t + 1) := by omega
        have hz : ((6 * x + 1) * (6 * y + 1) + 2 : ℤ) = 3 * (2 * t + 1) := by exact_mod_cast hm
        push_cast
        linarith
      · obtain ⟨x, rfl⟩ : ∃ x, a = 6 * x + 5 := ⟨a / 6, by omega⟩
        obtain ⟨y, rfl⟩ : ∃ y, b = 6 * y + 5 := ⟨b / 6, by omega⟩
        refine ⟨(x + 1 : ℕ), (y + 1 : ℕ), by exact_mod_cast (by omega : 1 ≤ x + 1),
          by exact_mod_cast (by omega : 1 ≤ y + 1), Or.inl ?_⟩
        have hm : (6 * x + 5) * (6 * y + 5) + 2 = 3 * (2 * t + 1) := by omega
        have hz : ((6 * x + 5) * (6 * y + 5) + 2 : ℤ) = 3 * (2 * t + 1) := by exact_mod_cast hm
        push_cast
        linarith
    · obtain ⟨a, b, ha, hb, hab⟩ := exists_factor _ (by omega) h2
      have h6 : a % 6 * (b % 6) % 6 = 5 := by
        rw [← Nat.mul_mod, hab]; omega
      rcases mod6_five _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)) h6 with
        ⟨ha6, hb6⟩ | ⟨ha6, hb6⟩
      · obtain ⟨x, rfl⟩ : ∃ x, a = 6 * x + 1 := ⟨a / 6, by omega⟩
        obtain ⟨y, rfl⟩ : ∃ y, b = 6 * y + 5 := ⟨b / 6, by omega⟩
        refine ⟨x, (y + 1 : ℕ), by exact_mod_cast (by omega : 1 ≤ x),
          by exact_mod_cast (by omega : 1 ≤ y + 1), Or.inr (Or.inr (Or.inr ?_))⟩
        have hm : (6 * x + 1) * (6 * y + 5) = 3 * (2 * t + 1) + 2 := by omega
        have hz : ((6 * x + 1) * (6 * y + 5) : ℤ) = 3 * (2 * t + 1) + 2 := by exact_mod_cast hm
        push_cast
        linarith
      · obtain ⟨x, rfl⟩ : ∃ x, a = 6 * x + 5 := ⟨a / 6, by omega⟩
        obtain ⟨y, rfl⟩ : ∃ y, b = 6 * y + 1 := ⟨b / 6, by omega⟩
        refine ⟨(x + 1 : ℕ), y, by exact_mod_cast (by omega : 1 ≤ x + 1),
          by exact_mod_cast (by omega : 1 ≤ y), Or.inr (Or.inr (Or.inl ?_))⟩
        have hm : (6 * x + 5) * (6 * y + 1) = 3 * (2 * t + 1) + 2 := by omega
        have hz : ((6 * x + 5) * (6 * y + 1) : ℤ) = 3 * (2 * t + 1) + 2 := by exact_mod_cast hm
        push_cast
        linarith
