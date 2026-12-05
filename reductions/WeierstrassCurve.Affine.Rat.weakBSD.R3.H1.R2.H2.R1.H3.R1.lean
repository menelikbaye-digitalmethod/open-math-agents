import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1
import Mathlib

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H3_R1

-- Modularity supplies the normalized newform and its good-prime trace.
-- The weight-two Hecke product formula also includes primes dividing the level.
def H1 : Prop := ∀ A B : ℤ, A ≠ 0 → B ≠ 0 → (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).Δ ≠ 0 →
    (∀ (V : WeierstrassCurve ℤ) (D : WeierstrassCurve.VariableChange ℚ),
      D • (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).map (Int.castRingHom ℚ) = V.map (Int.castRingHom ℚ) →
      ¬ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ V.Δ → ¬ (p : ℤ) ∣ V.c₄) →
    ∃ W' : WeierstrassCurve ℤ,
      (∃ C : WeierstrassCurve.VariableChange ℚ,
        C • (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℤ).map (Int.castRingHom ℚ) = W'.map (Int.castRingHom ℚ)) ∧
      ∃ N : ℕ, 0 < N ∧ ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
        let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
        (a 1 = 1 ∧ ∀ m n : ℕ, a m * a n = ∑ d ∈ (m.gcd n).divisors,
        if d.Coprime N then (d : ℂ) * a (m * n / d ^ 2) else 0) ∧
        ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ W'.Δ → ¬ p ∣ N →
          a p = (((Nat.card (ZMod p) : ℤ) + 1 -
            (Nat.card (W'.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) : ℤ) : ℂ)

-- Specialize the Hecke product at coprime indices and at successive prime powers.
def H2 : Prop := ∀ (a : ℕ → ℂ) (N : ℕ), a 1 = 1 →
    (∀ m n : ℕ, a m * a n = ∑ d ∈ (m.gcd n).divisors,
      if d.Coprime N then (d : ℂ) * a (m * n / d ^ 2) else 0) →
    (∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n) ∧
    (∀ p r : ℕ, p.Prime → ¬ p ∣ N →
      a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - p * a (p ^ r)) ∧
    (∀ p r : ℕ, p.Prime → p ∣ N → a (p ^ (r + 2)) = a p * a (p ^ (r + 1)))

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1.H3 := by
  intro form coeff A B hA hB hd hs
  obtain ⟨W', hW, N, hN, f, ⟨ha, hm⟩, hp⟩ := form A B hA hB hd hs
  exact ⟨W', hW, N, hN, f, ⟨ha, coeff _ N ha hm⟩, hp⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H3_R1
