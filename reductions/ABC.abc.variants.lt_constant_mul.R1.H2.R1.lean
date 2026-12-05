import OMAReductions.R_ABC_abc_variants_lt_constant_mul_R1

-- Reduction ABC.abc.variants.lt_constant_mul.R1.H2.R1 of step ABC.abc.variants.lt_constant_mul.R1.H2
-- Credit: @tox5tox5

/-!
# The split-cubic height estimate from Ellenberg's quartic family

The step asks: for every `ε > 0` and every split cubic `T³ - 3XT - Y` with discriminant
`(27z)²`, `X` coprime to `z` and `rad z` large, `2X ≤ (rad z ^ (1+ε))²`.

* `H1` (elementary): such `(X, z)` come from a coprime triple `a + b = c`:
  `X = a² + ab + b²` and `z = abc`. The three root differences are `3a, 3b, -3c`.
* `H2` (elementary, the same statement as `ABC.abc.R2.H1`): the quartic map
  `a + b = c ↦ a⁴ + b(c+a)(c²+a²) = c⁴` keeps coprimality, puts `16` in the product and
  multiplies the radical by at most `4c³`.
* `H3` (the hard part, the same statement as `ABC.abc.R2.H2`): a uniform height bound on
  quartic triples whose radical is small (Ellenberg, *Congruence ABC implies ABC*,
  arXiv:math/9909098).

Proof of `main`: take `η = ε/2`. If `c ≤ (rad abc)^(1+η)` then
`2X ≤ 2c² ≤ 2 (rad z)^(2+ε) ≤ (rad z)^(2+2ε)` once `(rad z)^ε ≥ 2`. Otherwise the quartic
image is exceptional at some `δ > 0` (the transfer lemma below, from `ABC.abc.R2` by
@perturbedmuffin), so `H3` bounds `c⁴`, which is impossible once `rad z` is large.
So this step closes as soon as `ABC.abc.R2.H2` is proved.
-/

namespace OMA.R_ABC_abc_variants_lt_constant_mul_R1_H2_R1

/-- Split cubics with square discriminant come from coprime triples `a + b = c`. -/
def H1 : Prop :=
  ∀ (X z : ℕ) (Y : ℤ),
    0 < z → X.Coprime z →
    Y ^ 2 + 27 * (z : ℤ) ^ 2 = 4 * (X : ℤ) ^ 3 →
    (∃ r s t : ℤ, r + s + t = 0 ∧ r * s + s * t + t * r = -3 * (X : ℤ) ∧ r * s * t = Y) →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ X = a ^ 2 + a * b + b ^ 2 ∧ z = a * b * (a + b)

/-- Ellenberg's quartic map (the statement of `ABC.abc.R2.H1`). -/
def H2 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    ∃ A B C : ℕ, 0 < A ∧ 0 < B ∧ 0 < C ∧
      ({A, B, C} : Set ℕ).Pairwise Nat.Coprime ∧ A + B = C ∧
      A = a ^ 4 ∧ C = c ^ 4 ∧ 16 ∣ A * B * C ∧
      ABC.radical (A * B * C) ≤ 4 * c ^ 3 * ABC.radical (a * b * c)

/-- Height bound on exceptional quartic triples (the statement of `ABC.abc.R2.H2`). -/
def H3 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ A B C : ℕ, 0 < A → 0 < B → 0 < C →
    ({A, B, C} : Set ℕ).Pairwise Nat.Coprime → A + B = C →
    (∃ u : ℕ, A = u ^ 4) → (∃ v : ℕ, C = v ^ 4) → 16 ∣ A * B * C →
    (ABC.radical (A * B * C) : ℝ) ^ (1 + δ) < C → C ≤ M

/-- From `ABC.abc.R2` (credit @perturbedmuffin): an exceptional triple at exponent `1+ε`
has an exceptional quartic image at exponent `1+δ`. -/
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

lemma pairwise_coprime_triple (a b : ℕ) (hab : a.Coprime b) :
    ({a, b, a + b} : Set ℕ).Pairwise Nat.Coprime := by
  have h1 : a.Coprime (a + b) := Nat.coprime_self_add_right.mpr hab
  have h2 : b.Coprime (a + b) := Nat.coprime_add_self_right.mpr hab.symm
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | assumption
    | exact Nat.Coprime.symm (by assumption)

theorem main : H1 → H2 → H3 → OMA.R_ABC_abc_variants_lt_constant_mul_R1.H2 := by
  intro hpar hmap hht ε hε
  have hη : 0 < ε / 2 := by positivity
  obtain ⟨δ, hδ, N, hN⟩ := radical_transfer (ε / 2) hη
  obtain ⟨M, hM⟩ := hht δ hδ
  obtain ⟨K, hK⟩ := exists_nat_gt ((2 : ℝ) ^ ε⁻¹)
  refine ⟨max (max N M) K, ?_⟩
  intro X z Y hz hXz hB heq hroots
  obtain ⟨a, b, ha, hb, hab, hX, hzab⟩ := hpar X z Y hz hXz heq hroots
  have hBN : N < ABC.radical z := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hB
  have hBM : M < ABC.radical z := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hB
  have hBK : K < ABC.radical z := lt_of_le_of_lt (le_max_right _ _) hB
  set R := ABC.radical z with hRdef
  have hRK : (2 : ℝ) ^ ε⁻¹ < (R : ℝ) := hK.trans (by exact_mod_cast hBK)
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ ε⁻¹ := Real.one_le_rpow (by norm_num) (by positivity)
    linarith
  have hR0 : (0 : ℝ) < (R : ℝ) := by linarith
  have hzR : R = ABC.radical (a * b * (a + b)) := by rw [hRdef, hzab]
  by_cases hexc : (R : ℝ) ^ (1 + ε / 2) < ((a + b : ℕ) : ℝ)
  · exfalso
    obtain ⟨A, B', C, hA, hB', hC, hcop, hsum, hAeq, hCeq, h16, hrad⟩ :=
      hmap a b (a + b) ha hb (by omega) (pairwise_coprime_triple a b hab) rfl
    have hcR : (R : ℝ) < ((a + b : ℕ) : ℝ) := by
      have : (R : ℝ) ≤ (R : ℝ) ^ (1 + ε / 2) := by
        calc (R : ℝ) = (R : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (R : ℝ) ^ (1 + ε / 2) := Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
      linarith
    have hcR' : R < a + b := by exact_mod_cast hcR
    have hT := hN (a + b) (ABC.radical (a * b * (a + b))) (ABC.radical (A * B' * C))
      (by omega) (by omega) (by rw [← hzR]; exact hexc) hrad
    have hCM := hM A B' C hA hB' hC hcop hsum ⟨a, hAeq⟩ ⟨a + b, hCeq⟩ h16
      (hT.trans_eq (by rw [hCeq]; push_cast; ring))
    have hc4 : a + b ≤ (a + b) ^ 4 := Nat.le_self_pow (by norm_num) _
    have hC4 : (a + b) ^ 4 ≤ M := by rw [← hCeq]; exact hCM
    exact lt_irrefl M ((hBM.trans hcR').trans_le (hc4.trans hC4))
  · replace hexc := not_lt.mp hexc
    have hXc : X ≤ (a + b) ^ 2 := by rw [hX]; nlinarith
    have hXr : (X : ℝ) ≤ ((a + b : ℕ) : ℝ) ^ 2 := by exact_mod_cast hXc
    have hcnn : (0 : ℝ) ≤ ((a + b : ℕ) : ℝ) := by positivity
    have hP : (0 : ℝ) ≤ (R : ℝ) ^ (1 + ε / 2) := by positivity
    have hsq : ((a + b : ℕ) : ℝ) ^ 2 ≤ ((R : ℝ) ^ (1 + ε / 2)) ^ 2 :=
      pow_le_pow_left₀ hcnn hexc 2
    have htwo : (2 : ℝ) ≤ ((R : ℝ) ^ (ε / 2)) ^ 2 := by
      have h1 : (2 : ℝ) < (R : ℝ) ^ ε := by
        have := Real.rpow_lt_rpow (by positivity) hRK hε
        rwa [Real.rpow_inv_rpow (by norm_num) hε.ne'] at this
      have h2 : ((R : ℝ) ^ (ε / 2)) ^ 2 = (R : ℝ) ^ ε := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
        norm_num
      linarith
    have hsplit : (R : ℝ) ^ (1 + ε) = (R : ℝ) ^ (1 + ε / 2) * (R : ℝ) ^ (ε / 2) := by
      rw [← Real.rpow_add hR0]
      ring_nf
    rw [hsplit, mul_pow]
    calc 2 * (X : ℝ) ≤ 2 * ((R : ℝ) ^ (1 + ε / 2)) ^ 2 := by linarith
      _ ≤ ((R : ℝ) ^ (ε / 2)) ^ 2 * ((R : ℝ) ^ (1 + ε / 2)) ^ 2 :=
          mul_le_mul_of_nonneg_right htwo (by positivity)
      _ = ((R : ℝ) ^ (1 + ε / 2)) ^ 2 * ((R : ℝ) ^ (ε / 2)) ^ 2 := by ring

end OMA.R_ABC_abc_variants_lt_constant_mul_R1_H2_R1
