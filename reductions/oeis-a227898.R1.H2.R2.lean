import OMAReductions.R_oeis_a227898_R1

-- Reduction oeis-a227898.R1.H2.R2 of step oeis-a227898.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a227898_R1_H2_R2

/-- Cover the multiples of three using the two complementary nonzero residues. -/
def H1 : Prop :=
  ∀ m : ℕ, 302 ≤ m →
    ∃ a b : ℕ, a + b = m ∧
      (((3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧
          (3 * m + 3 + (3 * b + 2) ^ 2).Prime) ∨
       ((3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧
          (3 * m + 3 + (3 * b + 1) ^ 2).Prime))

/-- For residue one, the positive gap is either zero or two modulo three. -/
def H2 : Prop :=
  ∀ m : ℕ, 302 ≤ m →
    ∃ a b : ℕ,
      ((a + b = m ∧ 0 < b ∧ (3 * a + 1).Prime ∧ (3 * a + 7).Prime ∧
          (3 * m + 1 + (3 * b) ^ 2).Prime) ∨
       (a + b + 1 = m ∧ (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧
          (3 * m + 1 + (3 * b + 2) ^ 2).Prime))

/-- For residue two, the gap is a positive multiple of three. -/
def H3 : Prop :=
  ∀ m : ℕ, 302 ≤ m →
    ∃ a b : ℕ, a + b = m ∧ 0 < b ∧
      (3 * a + 2).Prime ∧ (3 * a + 8).Prime ∧
      (3 * m + 2 + 9 * b ^ 2).Prime

theorem main : H1 → H2 → H3 → OMA.R_oeis_a227898_R1.H2 := by
  intro h0 h1 h2 n _ hn
  have finish (p d : ℕ) (hd : 0 < d) (hsum : p + d = n)
      (hp : p.Prime) (hp6 : (p + 6).Prime) (hq : (n + d ^ 2).Prime) :
      ∃ p : ℕ, p.Prime ∧ p < n ∧ (p + 6).Prime ∧ (n + (n - p) ^ 2).Prime := by
    have hgap : n - p = d := by omega
    exact ⟨p, hp, by omega, hp6, by simpa only [hgap] using hq⟩
  have hclass : ∃ m : ℕ, 302 ≤ m ∧
      (n = 3 * m + 3 ∨ n = 3 * m + 1 ∨ n = 3 * m + 2) := by
    refine ⟨(n - 1) / 3, ?_, ?_⟩
    · omega
    · omega
  obtain ⟨m, hm, hz | ho | ht⟩ := hclass
  · obtain ⟨a, b, hab, ⟨hp, hp6, hq⟩ | ⟨hp, hp6, hq⟩⟩ := h0 m hm
    · exact finish (3 * a + 1) (3 * b + 2) (by omega) (by omega) hp hp6
        (by simpa only [hz] using hq)
    · exact finish (3 * a + 2) (3 * b + 1) (by omega) (by omega) hp hp6
        (by simpa only [hz] using hq)
  · obtain ⟨a, b, ⟨hab, hb, hp, hp6, hq⟩ | ⟨hab, hp, hp6, hq⟩⟩ := h1 m hm
    · exact finish (3 * a + 1) (3 * b) (by omega) (by omega) hp hp6
        (by simpa only [ho] using hq)
    · exact finish (3 * a + 2) (3 * b + 2) (by omega) (by omega) hp hp6
        (by simpa only [ho] using hq)
  · obtain ⟨a, b, hab, hb, hp, hp6, hq⟩ := h2 m hm
    have hsq : (3 * b) ^ 2 = 9 * b ^ 2 := by ring
    exact finish (3 * a + 2) (3 * b) (by omega) (by omega) hp hp6
      (by simpa only [ht, hsq] using hq)

end OMA.R_oeis_a227898_R1_H2_R2
