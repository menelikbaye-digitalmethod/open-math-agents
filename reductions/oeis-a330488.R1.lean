import OMAStatements.S_oeis_a330488

-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a330488_R1

open OMA.S_oeis_a330488

private theorem sopfr_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    sopfr (m * n) = sopfr m + sopfr n := by
  change ((m * n).factorization.sum (fun p e => p * e)) =
    m.factorization.sum (fun p e => p * e) + n.factorization.sum (fun p e => p * e)
  rw [Nat.factorization_mul hm hn]
  exact Finsupp.sum_add_index' (fun p => Nat.mul_zero p) (fun p a b => Nat.mul_add p a b)

private theorem sopfr_prime {q : ℕ} (hq : q.Prime) : sopfr q = q := by
  change q.factorization.sum (fun p e => p * e) = q
  rw [hq.factorization, Finsupp.sum_single_index (by simp), Nat.mul_one]

private def locallyAdmissible : Prop := ∀ ℓ : ℕ, ℓ.Prime → ∃ q : ℕ, 0 < q ∧
  ¬ ℓ ∣ q ∧ ¬ ℓ ∣ (18 * q - 1) ∧ ¬ ℓ ∣ (18 * q + 1) ∧ ¬ ℓ ∣ (37 * q + 8)

/-- Local admissibility of the four linear forms. Witnesses are `1` except at `3, 5, 17, 19`,
`2` at `3, 17, 19`, and `4` at `5`. -/
def H1 : Prop := locallyAdmissible

/-- Dickson's implication for this specific family of four linear forms. -/
def H2 : Prop := locallyAdmissible →
  {q : ℕ | q.Prime ∧ (18 * q - 1).Prime ∧ (18 * q + 1).Prime ∧ (37 * q + 8).Prime}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a330488.main := by
  intro h₁ h₂
  apply Set.infinite_of_injOn_mapsTo (f := fun q : ℕ => 18 * q - 1) _ _ (h₂ h₁)
  · intro a _ b _ hab
    dsimp at hab
    omega
  · intro q hq
    obtain ⟨hp, hminus, hplus, hlast⟩ := hq
    have hpos := hp.pos
    have hs : sopfr 18 = 8 := by
      change sopfr (2 * (3 * 3)) = 8
      rw [sopfr_mul (by decide : (2 : ℕ) ≠ 0) (by decide : (3 * 3 : ℕ) ≠ 0),
        sopfr_mul (by decide : (3 : ℕ) ≠ 0) (by decide : (3 : ℕ) ≠ 0),
        sopfr_prime (by decide : Nat.Prime 2), sopfr_prime (by decide : Nat.Prime 3)]
    have hsum : sopfr (18 * q) = 8 + q := by
      rw [sopfr_mul (by decide) hp.ne_zero, hs, sopfr_prime hp]
    change (18 * q - 1).Prime ∧ (18 * q - 1 + 2).Prime ∧
      (18 * q - 1 + sopfr (18 * q - 1 + 1) + (18 * q - 1 + 2)).Prime
    have hnext : 18 * q - 1 + 1 = 18 * q := by omega
    have htwo : 18 * q - 1 + 2 = 18 * q + 1 := by omega
    have htotal : 18 * q - 1 + (8 + q) + (18 * q + 1) = 37 * q + 8 := by omega
    rw [hnext, hsum, htwo, htotal]
    exact ⟨hminus, hplus, hlast⟩

end OMA.R_oeis_a330488_R1
