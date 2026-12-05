import FormalConjectures.Wikipedia.ABC

-- Credit: @perturbedmuffin

/-!
The quartic power map sends a+b=c to A+B=C with A=a⁴ and C=c⁴.
The identity B=b(c+a)(c²+a²) gives a radical bound with loss at most 4c³.
Moreover, 16 divides the new product: a fourth power is 0 or 1 modulo 16.
This specializes the congruence method of Jordan Ellenberg, Congruence ABC
implies ABC (arXiv:math/9909098).

The height estimate is needed only on this family with two fourth powers.
For an exceptional input at exponent 1+ε take δ=ε/(8(1+ε)).
At large c the factor 4 is absorbed by c^δ. The new radical to the power
1+δ is then strictly smaller than c⁴. A uniform height bound on these
exceptional images bounds all three coordinates of the original triple.
-/

namespace OMA.R_ABC_abc_R2

def H1 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    ∃ A B C : ℕ, 0 < A ∧ 0 < B ∧ 0 < C ∧
      ({A, B, C} : Set ℕ).Pairwise Nat.Coprime ∧ A + B = C ∧
      A = a ^ 4 ∧ C = c ^ 4 ∧ 16 ∣ A * B * C ∧
      ABC.radical (A * B * C) ≤ 4 * c ^ 3 * ABC.radical (a * b * c)

def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ A B C : ℕ, 0 < A → 0 < B → 0 < C →
    ({A, B, C} : Set ℕ).Pairwise Nat.Coprime → A + B = C →
    (∃ u : ℕ, A = u ^ 4) → (∃ v : ℕ, C = v ^ 4) → 16 ∣ A * B * C →
    (ABC.radical (A * B * C) : ℝ) ^ (1 + δ) < C → C ≤ M

lemma radical_transfer : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ c r R : ℕ, N ≤ c → 0 < c → (r : ℝ) ^ (1 + ε) < c →
      R ≤ 4 * c ^ 3 * r → (R : ℝ) ^ (1 + δ) < (c : ℝ) ^ 4 := by
  intro ε hε
  let δ := ε / (8 * (1 + ε))
  have hd : 0 < δ := by dsimp [δ]; positivity
  have he : 0 < 1 + ε := by linarith
  have hexp : (1 + ε)⁻¹ = 1 - 8 * δ := by
    dsimp [δ]
    field_simp [he.ne']
    ring
  obtain ⟨N, hN⟩ := exists_nat_gt ((4 : ℝ) ^ δ⁻¹ + 1)
  refine ⟨δ, hd, N, ?_⟩
  intro c r R hNc hc hr hR
  have hcpos : 0 < (c : ℝ) := by exact_mod_cast hc
  have hthresh : (4 : ℝ) ^ δ⁻¹ + 1 < c := hN.trans_le (by exact_mod_cast hNc)
  have hc1 : 1 < (c : ℝ) := by linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) δ⁻¹]
  have hfour : (4 : ℝ) ≤ (c : ℝ) ^ δ := by
    calc
      4 = ((4 : ℝ) ^ δ⁻¹) ^ δ := (Real.rpow_inv_rpow (by norm_num) hd.ne').symm
      _ ≤ (c : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) (by linarith) hd.le
  have hrad : (r : ℝ) ≤ (c : ℝ) ^ (1 + ε)⁻¹ := by
    have h := Real.rpow_lt_rpow (by positivity) hr (inv_pos.mpr he)
    rw [Real.rpow_rpow_inv (by positivity) he.ne'] at h
    exact h.le
  have hbound : (R : ℝ) ≤ (c : ℝ) ^ (δ + 3 + (1 + ε)⁻¹) := by
    calc
      (R : ℝ) ≤ 4 * (c : ℝ) ^ 3 * r := by exact_mod_cast hR
      _ ≤ (c : ℝ) ^ δ * (c : ℝ) ^ 3 * (c : ℝ) ^ (1 + ε)⁻¹ :=
        mul_le_mul (mul_le_mul_of_nonneg_right hfour (by positivity))
          hrad (by positivity) (by positivity)
      _ = (c : ℝ) ^ (δ + 3 + (1 + ε)⁻¹) := by
        rw [Real.rpow_add hcpos, Real.rpow_add hcpos]
        norm_num
  have hgap : (δ + 3 + (1 + ε)⁻¹) * (1 + δ) < 4 := by
    rw [hexp]
    nlinarith [sq_nonneg δ]
  calc
    (R : ℝ) ^ (1 + δ) ≤ ((c : ℝ) ^ (δ + 3 + (1 + ε)⁻¹)) ^ (1 + δ) :=
      Real.rpow_le_rpow (by positivity) hbound (by linarith)
    _ = (c : ℝ) ^ ((δ + 3 + (1 + ε)⁻¹) * (1 + δ)) :=
      (Real.rpow_mul hcpos.le _ _).symm
    _ < (c : ℝ) ^ (4 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hc1 hgap
    _ = (c : ℝ) ^ 4 := by norm_num

theorem main : H1 → H2 → type_of% @ABC.abc := by
  intro lift restricted ε hε
  obtain ⟨δ, hδ, N, hN⟩ := radical_transfer ε hε
  obtain ⟨M, hM⟩ := restricted δ hδ
  let T := max N M
  apply (Set.finite_Iic (T, T, T)).subset
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hcop, hab, hbad⟩
  have hct : c ≤ T := by
    by_cases hlarge : N ≤ c
    · obtain ⟨A, B, C, hA, hB, hC, hpair, hsum, hA4, hC4, h16, hrad⟩ :=
        lift a b c ha hb hc hcop hab
      have hbad' := hN c (ABC.radical (a * b * c)) (ABC.radical (A * B * C))
        hlarge hc hbad hrad
      have hbound := hM A B C hA hB hC hpair hsum ⟨a, hA4⟩ ⟨c, hC4⟩ h16
        (by simpa only [hC4, Nat.cast_pow] using hbad')
      rw [hC4] at hbound
      exact ((le_self_pow₀ (by omega : 1 ≤ c) (by decide : 4 ≠ 0)).trans hbound).trans
        (le_max_right N M)
    · exact (by omega : c ≤ N).trans (le_max_left N M)
  change a ≤ T ∧ b ≤ T ∧ c ≤ T
  exact ⟨by omega, by omega, hct⟩

end OMA.R_ABC_abc_R2
