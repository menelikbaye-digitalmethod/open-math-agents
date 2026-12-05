import OMAReductions.R_OeisA234246_conjecture_1_R1

/-! The odd half-totient square witnesses and the remaining indices. -/

-- Credit: @joce

namespace OMA.R_OeisA234246_conjecture_1_R1_H2_R1

open OeisA234246

/-- If the totient is four times g, odd c gives square roots
2*c*g+1 and 2*c*g-1 beyond the already covered full-totient family. -/
def H1 : Prop :=
  ∀ m g c : ℕ, 0 < m → Odd c → m.totient = 4*g →
    0 < a (m + (c^2*g+c)) ∧
      (c < c^2*g → 0 < a (m + (c^2*g-c)))

/-- The remaining indices have neither the full-totient family nor the
extra half-totient family as a witness. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ¬ n ∣ 6 →
    (∀ j c : ℕ, 0 < j → 0 < c →
      n ≠ j + (c^2*j.totient+2*c) ∧
        (2*c < c^2*j.totient → n ≠ j + (c^2*j.totient-2*c))) →
    (∀ m g c : ℕ, 0 < m → Odd c → m.totient = 4*g →
      n ≠ m + (c^2*g+c) ∧ (c < c^2*g → n ≠ m + (c^2*g-c))) →
    0 < a n

theorem main : H1 → H2 → OMA.R_OeisA234246_conjecture_1_R1.H2 := by
  intro h1 h2 n hn hd hf
  by_cases h : ∃ m g c : ℕ, 0 < m ∧ Odd c ∧ m.totient = 4*g ∧
      (n = m + (c^2*g+c) ∨ (c < c^2*g ∧ n = m + (c^2*g-c)))
  · obtain ⟨m,g,c,hm,hc,hg,he | ⟨hlt,he⟩⟩ := h
    · exact he ▸ (h1 m g c hm hc hg).1
    · exact he ▸ (h1 m g c hm hc hg).2 hlt
  · apply h2 n hn hd hf
    intro m g c hm hc hg
    exact ⟨fun he => h ⟨m,g,c,hm,hc,hg,Or.inl he⟩,
      fun hlt he => h ⟨m,g,c,hm,hc,hg,Or.inr ⟨hlt,he⟩⟩⟩

end OMA.R_OeisA234246_conjecture_1_R1_H2_R1
