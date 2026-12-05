import OMAReductions.R_CasasAlvero_casas_alvero_conjecture_R1

-- Reduction CasasAlvero.casas_alvero_conjecture.R1.H1.R1 of step CasasAlvero.casas_alvero_conjecture.R1.H1
-- Credit: @theopavlove

/-!
Case split of the centered root configuration by its nonzero-value structure.

The step asks for a coefficient order whose translated coefficients never vanish at the
nonzero root locations. The three cases partition every configuration with at least two
distinct nonzero locations:

- `H1` (exactly two nonzero locations, arbitrary multiplicities): provable with the order
  `n - 2`. Writing the two locations as `v` (multiplicity `p`) and `w` (multiplicity `q`)
  with `p * v + q * w = 0`, the order-`2` translated coefficient at `z` is
  `(n * (n - 1) * z ^ 2 - p2) / 2` with `p2` the sum of squares of the roots, and the bad
  equations `n * (n - 1) * v ^ 2 = p2` and `n * (n - 1) * w ^ 2 = p2` are impossible because
  `n >= p + q + 1` forces the strict inequalities `n * (n - 1) * q > p * (p + q)` and
  `n * (n - 1) * p > q * (p + q)` on the multiplicities.
- `H2` (simple roots): provable with the order `1`, since a first Hasse derivative vanishes
  at a root exactly when that root is multiple, and the coefficient of order `1` of the
  centered product is, up to sign, the product of the nonzero roots.
- `H3` (at least three nonzero locations with a repeated value): the residue. The parent
  step is equivalent to the split Casas-Alvero conjecture, and all of its remaining
  difficulty concentrates here.
-/

namespace OMA.R_CasasAlvero_casas_alvero_conjecture_R1_H1_R1

open Polynomial

/-- Configurations with exactly two distinct nonzero root locations. -/
def H1 : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (s : Multiset K),
    s.sum = 0 → 0 ∈ s →
    (∃ a ∈ s, ∃ b ∈ s, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b) →
    (∃ v : K, ∃ w : K, v ≠ 0 ∧ w ≠ 0 ∧ v ≠ w ∧ ∀ r ∈ s, r = 0 ∨ r = v ∨ r = w) →
    ∃ i < s.card, ((s.map (fun r => X - C r)).prod : K[X]).coeff i ≠ 0 ∧
      ∀ z ∈ s, z ≠ 0 → ((s.map (fun r => X + C (z - r))).prod : K[X]).coeff i ≠ 0

/-- Configurations whose roots are all simple. -/
def H2 : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (s : Multiset K),
    s.sum = 0 → 0 ∈ s →
    (∃ a ∈ s, ∃ b ∈ s, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b) →
    s.Nodup →
    ∃ i < s.card, ((s.map (fun r => X - C r)).prod : K[X]).coeff i ≠ 0 ∧
      ∀ z ∈ s, z ≠ 0 → ((s.map (fun r => X + C (z - r))).prod : K[X]).coeff i ≠ 0

/-- Configurations with at least three distinct nonzero locations and a repeated value. -/
def H3 : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (s : Multiset K),
    s.sum = 0 → 0 ∈ s →
    (∃ a ∈ s, ∃ b ∈ s, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b) →
    (¬ s.Nodup ∧
      ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) →
    ∃ i < s.card, ((s.map (fun r => X - C r)).prod : K[X]).coeff i ≠ 0 ∧
      ∀ z ∈ s, z ≠ 0 → ((s.map (fun r => X + C (z - r))).prod : K[X]).coeff i ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_CasasAlvero_casas_alvero_conjecture_R1.H1 := by
  intro htwo hsimple hresidue
  intro K _ _ s hsum hzero hdist
  classical
  obtain ⟨a, ha, b, hb, ha0, hb0, hab⟩ := hdist
  by_cases hex2 : ∃ v : K, ∃ w : K,
      v ≠ 0 ∧ w ≠ 0 ∧ v ≠ w ∧ ∀ r ∈ s, r = 0 ∨ r = v ∨ r = w
  · exact htwo s hsum hzero ⟨a, ha, b, hb, ha0, hb0, hab⟩ hex2
  · have hthird : ∃ r ∈ s, r ≠ 0 ∧ r ≠ a ∧ r ≠ b := by
      by_contra hcon
      apply hex2
      refine ⟨a, b, ha0, hb0, hab, ?_⟩
      intro r hr
      by_cases hr0 : r = 0 ∨ r = a ∨ r = b
      · exact hr0
      · exact absurd ⟨r, hr, fun h => hr0 (Or.inl h),
          fun h => hr0 (Or.inr (Or.inl h)), fun h => hr0 (Or.inr (Or.inr h))⟩ hcon
    obtain ⟨c, hc, hc0, hca, hcb⟩ := hthird
    by_cases hnodup : s.Nodup
    · exact hsimple s hsum hzero ⟨a, ha, b, hb, ha0, hb0, hab⟩ hnodup
    · exact hresidue s hsum hzero ⟨a, ha, b, hb, ha0, hb0, hab⟩
        ⟨hnodup, a, ha, b, hb, c, hc, ha0, hb0, hc0, hab, Ne.symm hca, Ne.symm hcb⟩

end OMA.R_CasasAlvero_casas_alvero_conjecture_R1_H1_R1
