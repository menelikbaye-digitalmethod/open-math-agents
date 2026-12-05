import OMAStatements.S_arxiv_2204_04976

theorem OMA.solution : type_of% @OMA.S_arxiv_2204_04976.main := by
  intro c m₁ m₂ a₁ a₂ hc h₁ h₂ g₁ g₂ hm hδ
  have odd2 : ∀ m a : ℕ, Nat.Coprime m a → m = a + 2 → Odd m := by
    intro m a g h
    by_contra hne
    have h1 : 2 ∣ m := by rcases Nat.even_or_odd m with he | ho; exact even_iff_two_dvd.1 he; exact absurd ho hne
    have h2 : 2 ∣ a := by omega
    have := Nat.dvd_gcd h1 h2
    rw [g] at this
    omega
  rcases h₁ with ⟨rfl, rfl⟩ | ⟨hm1, ha1, ha1'⟩ <;> rcases h₂ with ⟨rfl, rfl⟩ | ⟨hm2, ha2, ha2'⟩
  · have : c = 4 := by simp at hδ; omega
    exact ⟨⟨1, by omega⟩, fun _ _ => this, fun _ h => by omega, fun h => by omega⟩
  · have hc2 : c = 2 := by
      by_contra hne
      simp at hδ
      have hc1 : c ≠ 1 := by rintro rfl; simp at hδ; omega
      have : (3 : ℤ) ≤ c := by omega
      have h3 : (3 : ℤ) * m₂ ≤ c * m₂ := mul_le_mul_of_nonneg_right this (by positivity)
      have : (2 : ℤ) ≤ m₂ := by omega
      have : (a₂ : ℤ) + 1 ≤ m₂ := by omega
      linarith
    subst hc2
    have hm2a : m₂ = a₂ + 2 := by simp at hδ; omega
    obtain ⟨k, hk⟩ := odd2 _ _ g₂ hm2a
    refine ⟨⟨k + 1, by omega⟩, fun _ h => by omega, fun _ _ => ⟨rfl, k, by omega, by omega, by omega⟩, fun h => by omega⟩
  · omega
  · have hc1 : c = 1 := by
      by_contra hne
      have : (2 : ℤ) ≤ c := by omega
      have e1 : (2 : ℤ) ≤ m₁ := by omega
      have e2 : (m₁ : ℤ) ≤ m₂ := by exact_mod_cast hm
      have e3 : (a₁ : ℤ) + 1 ≤ m₁ := by omega
      have e4 : (a₂ : ℤ) + 1 ≤ m₂ := by omega
      have k0 : (2 : ℤ) * (m₁ * m₂) ≤ c * m₁ * m₂ := by
        have := mul_le_mul_of_nonneg_right this (by positivity : (0:ℤ) ≤ m₁ * m₂)
        linarith
      have k1 : (m₁ : ℤ) * (a₂ + 1) ≤ m₁ * m₂ := mul_le_mul_of_nonneg_left e4 (by positivity)
      have k2 : (m₂ : ℤ) * (a₁ + 1) ≤ m₂ * m₁ := mul_le_mul_of_nonneg_left e3 (by positivity)
      nlinarith
    subst hc1
    have hpar : Even (m₁ + m₂) := by
      rcases Nat.even_or_odd m₁ with he1 | ho1 <;> rcases Nat.even_or_odd m₂ with he2 | ho2
      · exact he1.add he2
      · exfalso
        have d1 : 2 ∣ m₁ := even_iff_two_dvd.1 he1
        have d2 : ¬ 2 ∣ m₂ := fun h => (Nat.not_even_iff_odd.2 ho2) (even_iff_two_dvd.2 h)
        have : (2 : ℤ) ∣ (m₂ : ℤ) * a₁ := by
          have : (2:ℤ) ∣ (m₁:ℤ) * m₂ - m₁ * a₂ - 2 := ⟨(m₁ / 2 : ℕ) * (m₂ - a₂) - 1, by
            obtain ⟨t, ht⟩ := d1; subst ht; push_cast; simp at *; ring⟩
          have e : (m₂:ℤ) * a₁ = (m₁:ℤ) * m₂ - m₁ * a₂ - 2 := by push_cast at hδ; linarith
          rw [e]; exact this
        have : 2 ∣ a₁ := by
          have h' : 2 ∣ m₂ * a₁ := by exact_mod_cast this
          rcases (Nat.Prime.dvd_mul Nat.prime_two).1 h' with h | h
          · exact absurd h d2
          · exact h
        have := Nat.dvd_gcd d1 this
        rw [g₁] at this; omega
      · exfalso
        have d2 : 2 ∣ m₂ := even_iff_two_dvd.1 he2
        have d1 : ¬ 2 ∣ m₁ := fun h => (Nat.not_even_iff_odd.2 ho1) (even_iff_two_dvd.2 h)
        have : (2 : ℤ) ∣ (m₁ : ℤ) * a₂ := by
          have : (2:ℤ) ∣ (m₁:ℤ) * m₂ - m₂ * a₁ - 2 := ⟨(m₂ / 2 : ℕ) * (m₁ - a₁) - 1, by
            obtain ⟨t, ht⟩ := d2; subst ht; push_cast; simp at *; ring⟩
          have e : (m₁:ℤ) * a₂ = (m₁:ℤ) * m₂ - m₂ * a₁ - 2 := by push_cast at hδ; linarith
          rw [e]; exact this
        have : 2 ∣ a₂ := by
          have h' : 2 ∣ m₁ * a₂ := by exact_mod_cast this
          rcases (Nat.Prime.dvd_mul Nat.prime_two).1 h' with h | h
          · exact absurd h d1
          · exact h
        have := Nat.dvd_gcd d2 this
        rw [g₂] at this; omega
      · exact ho1.add_odd ho2
    exact ⟨hpar, fun h => by omega, fun h => by omega, fun _ => rfl⟩
