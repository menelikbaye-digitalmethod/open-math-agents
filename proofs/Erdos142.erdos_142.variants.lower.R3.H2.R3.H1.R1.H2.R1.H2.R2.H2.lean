import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R1_H2_R1_H2_R2

-- Step Erdos142.erdos_142.variants.lower.R3.H2.R3.H1.R1.H2.R1.H2.R2.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R3.H2.R3.H1.R1.H2.R1.H2.R2
-- Credit: @gitprivclaude
-- Construction: split the residues mod 12 into the three classes {0,1,3,4}, {5,6,8,9}, {2,7,10,11}.
-- None of them contains a modular three-term progression with nonzero step. Colour a number by the
-- classes of its k lowest base-12 digits; a monochromatic progression then has step divisible by 12,
-- and dividing by 12 repeats the argument on the next digit.

namespace OMA.Coloring142

def chi (r : ℕ) : ℕ :=
  if r = 0 ∨ r = 1 ∨ r = 3 ∨ r = 4 then 0
  else if r = 5 ∨ r = 6 ∨ r = 8 ∨ r = 9 then 1
  else 2

def col : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, a => chi (a % 12) + 3 * col k (a / 12)

lemma chi_lt (r : ℕ) : chi r < 3 := by
  unfold chi
  split_ifs <;> omega

lemma col_lt : ∀ k a : ℕ, col k a < 3 ^ k
  | 0, a => by simp [col]
  | k + 1, a => by
    have h1 := chi_lt (a % 12)
    have h2 := col_lt k (a / 12)
    simp only [col, pow_succ]
    omega

set_option maxRecDepth 8000 in
lemma key : ∀ r < 12, ∀ s < 12, chi r = chi ((r + s) % 12) →
    chi ((r + s) % 12) = chi ((r + 2 * s) % 12) → s = 0 := by
  decide

lemma col_ap : ∀ k a t : ℕ, col k a = col k (a + t) → col k (a + t) = col k (a + 2 * t) → 12 ^ k ∣ t
  | 0, a, t, _, _ => by simp
  | k + 1, a, t, h1, h2 => by
    simp only [col] at h1 h2
    have c0 := chi_lt (a % 12)
    have c1 := chi_lt ((a + t) % 12)
    have c2 := chi_lt ((a + 2 * t) % 12)
    have e1 : chi (a % 12) = chi ((a + t) % 12) := by omega
    have e2 : chi ((a + t) % 12) = chi ((a + 2 * t) % 12) := by omega
    have f1 : col k (a / 12) = col k ((a + t) / 12) := by omega
    have f2 : col k ((a + t) / 12) = col k ((a + 2 * t) / 12) := by omega
    have hs : t % 12 = 0 := by
      have hk := key (a % 12) (Nat.mod_lt _ (by norm_num)) (t % 12) (Nat.mod_lt _ (by norm_num))
      have r1 : (a % 12 + t % 12) % 12 = (a + t) % 12 := by omega
      have r2 : (a % 12 + 2 * (t % 12)) % 12 = (a + 2 * t) % 12 := by omega
      rw [r1, r2] at hk
      exact hk e1 e2
    obtain ⟨u, rfl⟩ : 12 ∣ t := Nat.dvd_of_mod_eq_zero hs
    have g1 : (a + 12 * u) / 12 = a / 12 + u := by omega
    have g2 : (a + 2 * (12 * u)) / 12 = a / 12 + 2 * u := by omega
    rw [g1] at f1 f2
    rw [g2] at f2
    have ih := col_ap k (a / 12) u f1 f2
    rw [pow_succ']
    exact mul_dvd_mul_left 12 ih

end OMA.Coloring142

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R1_H2_R1_H2_R2.H2 := by
  intro k
  refine ⟨fun a => ⟨OMA.Coloring142.col k a, OMA.Coloring142.col_lt k a⟩, ?_⟩
  intro a t h1 h2
  exact OMA.Coloring142.col_ap k a t (congrArg Fin.val h1) (congrArg Fin.val h2)
