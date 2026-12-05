import Mathlib

/-!
# Maximal subgroups of GL₂ modulo prime powers

Source: https://mathoverflow.net/questions/90225
Credit: Marusia Rebolledo (MathOverflow question); uses Serre's lifting
lemma for p ≥ 5.

Every maximal subgroup comes from a bounded congruence level: at most
level 2 for odd primes and at most level 3 for p = 2. Above those
levels, taking p-th powers maps each successive congruence layer onto
the next. For p ≥ 5, Serre's lemma gives the more precise alternatives
of pullback from GL₂ modulo p and pullback from the group of determinant
values.
-/

namespace OMA.S_mo_90225

abbrev GL2 (n : ℕ) := Matrix.GeneralLinearGroup (Fin 2) (ZMod n)

def reduce (p k r : ℕ) (h : r ≤ k) : GL2 (p ^ k) →* GL2 (p ^ r) :=
  Matrix.GeneralLinearGroup.map (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ r)))

def det (n : ℕ) : GL2 n →* (ZMod n)ˣ := Matrix.GeneralLinearGroup.det

theorem main :
    (∀ p k : ℕ, Nat.Prime p → 0 < k →
      let r := min k (if p = 2 then 3 else 2)
      ∀ H : Subgroup (GL2 (p ^ k)), IsCoatom H ↔
        ∃ M : Subgroup (GL2 (p ^ r)), IsCoatom M ∧
          H = M.comap (reduce p k r (Nat.min_le_left _ _))) ∧
    (∀ p k : ℕ, Nat.Prime p → 5 ≤ p → ∀ hk : 0 < k,
      ∀ H : Subgroup (GL2 (p ^ k)), IsCoatom H ↔
        (∃ M : Subgroup (GL2 (p ^ 1)), IsCoatom M ∧
          H = M.comap (reduce p k 1 hk)) ∨
        (∃ U : Subgroup (ZMod (p ^ k))ˣ, IsCoatom U ∧
          H = U.comap (det (p ^ k)))) := by
  sorry

end OMA.S_mo_90225
