import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2
-- Credit: @PetrouilFan

/-!
# Finite 2-torsion plus no divisible 2-torsion excludes a division tower

The step asks that the registered Tate-Shafarevich group of an elliptic curve
over the rationals carries no compatible 2-division tower starting at a
nonzero 2-torsion class. `H1` asks that the 2-torsion subgroup is finite.
`H2` asks that no nonzero 2-torsion class is divisible by every power of two.
The glue takes a hypothetical tower, applies the imported pigeonhole lemma to
the finite set of nonzero 2-torsion classes and obtains a class divisible by
every power of two, which `H2` rules out.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2

/-- Open core: the 2-torsion subgroup is a finite type. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Finite {x : E.tateShafarevich // 2 • x = 0}

/-- Open core: no nonzero 2-torsion class is infinitely 2-divisible. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ¬ ∃ x : E.tateShafarevich,
      x ≠ 0 ∧ 2 • x = 0 ∧ ∀ n : ℕ, ∃ y : E.tateShafarevich, 2 ^ n • y = x

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1.H2 := by
  intro h1 h2
  intro E hE
  intro ht
  rcases ht with ⟨t, ht0, ht2, hstep⟩
  have hpow : ∀ n : ℕ, 2 ^ n • t n = t 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ, mul_smul, hstep n, ih]
  have hK : {a : E.tateShafarevich | 2 • a = 0}.Finite :=
    Set.finite_coe_iff.mp (h1 E)
  have hF : ({a : E.tateShafarevich | 2 • a = 0} \ {0}).Finite :=
    hK.subset (by intro a ha; exact ha.1)
  have hdiv : ∀ N : ℕ, ∃ u ∈ ({a : E.tateShafarevich | 2 • a = 0} \ {0}),
      ∃ y : E.tateShafarevich, 2 ^ N • y = u := by
    intro N
    refine ⟨t 0, ⟨ht2, ?_⟩, t N, hpow N⟩
    intro hz
    exact ht0 (by simpa using hz)
  obtain ⟨u, ⟨hu2, hu0⟩, hudiv⟩ :=
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1.exists_mem_divisible hF hdiv
  exact h2 E ⟨u, by simpa using hu0, hu2, hudiv⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2
