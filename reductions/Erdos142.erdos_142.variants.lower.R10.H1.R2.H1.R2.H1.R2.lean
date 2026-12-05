import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R2_H1_R2

/-- Quantitative multicolour van der Waerden bound on a dyadic interval. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k % 2 = 0 → ∃ c : ℝ, 0 < c ∧
    ∀ m r : ℕ, (r : ℝ) < c * ((m : ℝ) + 1) ^ 5 →
    ∀ col : ℕ → ℕ, (∀ x < 2 ^ m, col x < r) →
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d < 2 ^ m ∧ col (a + i * d) = col a

/-- Cover the interval by translates of a nonempty shell set. Each colour
class has a translation into the set, recorded by its map on points. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (S : Finset ℕ), S.Nonempty →
    (∀ x ∈ S, Nat.log2 x = m) →
    ∃ (r : ℕ) (col f : ℕ → ℕ),
      (r : ℝ) * S.card ≤ C * ((m : ℝ) + 1) * 2 ^ m ∧
      (∀ x < 2 ^ m, col x < r ∧ f x ∈ S) ∧
      ∀ x < 2 ^ m, ∀ y < 2 ^ m, col x = col y → f x + y = f y + x

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R2.H1 := by
  intro hRamsey hCover k hk he
  obtain ⟨c, hc, hmono⟩ := hRamsey k hk he
  obtain ⟨C, hC, hcover⟩ := hCover
  refine ⟨C / c, by positivity, ?_⟩
  intro m S hs hfree
  rcases S.eq_empty_or_nonempty with h | hn
  · subst S
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨r, col, f, hr, hf, htranslate⟩ := hcover m S hn hs
  have hl : c * ((m : ℝ) + 1) ^ 5 ≤ r := by
    by_contra! h
    obtain ⟨a, d, hd, ha⟩ := hmono m r h col (fun x hx => (hf x hx).1)
    have ha0 : a < 2 ^ m := by simpa using (ha 0 (by omega)).1
    apply hfree
    refine ⟨f a, d, hd, ?_⟩
    intro i hi
    obtain ⟨hb, hcol⟩ := ha i hi
    have ht := htranslate (a + i * d) hb a ha0 hcol
    have hfi := (hf (a + i * d) hb).2
    rwa [show f a + i * d = f (a + i * d) by omega]
  have hprod := (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg S.card)).trans hr
  have hm : 0 < (m : ℝ) + 1 := by positivity
  apply (le_div_iff₀ (pow_pos hm 4)).2
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  apply (mul_le_mul_iff_left₀ hm).mp
  linarith only [hprod]

end OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R2_H1_R2
