import OMAStatements.S_mo_81729
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_81729.main := by
  intro n hn
  let m : ℕ := 2^n - 1
  change m.divisors.card ≤ 3 ↔ Nat.Prime m
  have hpow : 2^n = 4 * 2^(n-2) := by
    conv_lhs => rw [show n = 2 + (n-2) by omega, pow_add]
    rfl
  have hp0 : 0 < 2^(n-2) := by positivity
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hmod : m % 4 = 3 := by dsimp [m]; omega
  constructor
  · intro hc
    by_contra hp
    rw [Nat.prime_def_lt] at hp
    push_neg at hp
    obtain ⟨a, ham, had, ha1⟩ := hp hm
    obtain ⟨b, hab⟩ := had
    have ha : 2 ≤ a := by
      by_contra! h
      interval_cases a <;> simp_all
    have hb : 2 ≤ b := by
      by_contra! h
      interval_cases b <;> simp_all
    have hbm : b < m := by nlinarith
    have hne : a ≠ b := by
      intro he
      have hh := hmod
      rw [hab, ← he, Nat.mul_mod] at hh
      have hl : a % 4 < 4 := Nat.mod_lt _ (by decide)
      interval_cases a % 4 <;> simp_all
    have h1 : 1 ∈ m.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
    have h2 : a ∈ m.divisors := Nat.mem_divisors.mpr ⟨⟨b, hab⟩, by omega⟩
    have h3 : b ∈ m.divisors := Nat.mem_divisors.mpr ⟨⟨a, by simpa [Nat.mul_comm] using hab⟩, by omega⟩
    have h4 : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
    have hsub : ({1, a, b, m} : Finset ℕ) ⊆ m.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hcard : ({1, a, b, m} : Finset ℕ).card = 4 := by
      have hA : 1 ∉ ({a, b, m} : Finset ℕ) := by simp; omega
      have hB : a ∉ ({b, m} : Finset ℕ) := by simp [hne, ne_of_lt ham]
      have hC : b ∉ ({m} : Finset ℕ) := by simp [ne_of_lt hbm]
      rw [Finset.card_insert_of_notMem hA, Finset.card_insert_of_notMem hB,
        Finset.card_insert_of_notMem hC, Finset.card_singleton]
    have hh := Finset.card_le_card hsub
    omega
  · intro hp
    have hsub : m.divisors ⊆ ({1, m} : Finset ℕ) := by
      intro d hd
      have hdv := (Nat.mem_divisors.mp hd).1
      have hle : d ≤ m := Nat.le_of_dvd (by omega) hdv
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases he : d = m
      · exact Or.inr he
      · exact Or.inl ((Nat.prime_def_lt.mp hp).2 d (by omega) hdv)
    have h : 1 ∉ ({m} : Finset ℕ) := by simp; omega
    have hh := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem h, Finset.card_singleton] at hh
    omega
