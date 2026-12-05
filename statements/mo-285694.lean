import Mathlib

/-!
# Number of unrestricted colorings of an unlabeled complete graph

Source: https://mathoverflow.net/questions/285694

Given a complete graph on `n` unlabeled vertices and `C` colors, each edge is
assigned one of the `C` colors without restriction. Up to vertex permutations
`Equiv.Perm (Fin n)`, the number of unlabeled edge colorings satisfies Burnside's
formula `|Orbits| * n! = ∑ σ : Equiv.Perm (Fin n), C ^ edgeOrbits(σ)`, where
`edgeOrbits(σ)` is expressed explicitly in terms of the cycle counts `c σ k` of `σ`.
-/

namespace OMA.S_mo_285694

def Edge (n : ℕ) : Type :=
  {e : Sym2 (Fin n) // ¬e.IsDiag}

instance (n : ℕ) : Fintype (Edge n) :=
  Subtype.fintype _

instance (n : ℕ) : DecidableEq (Edge n) :=
  Subtype.instDecidableEq

def edgeAct {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) : Edge n :=
  ⟨Sym2.map σ e.1, (Sym2.isDiag_map σ.injective).not.mpr e.2⟩

instance coloringAction (n C : ℕ) : MulAction (Equiv.Perm (Fin n)) (Edge n → Fin C) where
  smul σ f e := f (edgeAct σ⁻¹ e)
  one_smul f := funext fun e => congrArg f (Subtype.ext (by simp [edgeAct]))
  mul_smul σ τ f := funext fun e =>
    congrArg f (Subtype.ext (by simp [edgeAct, mul_inv_rev, Equiv.Perm.coe_mul, Sym2.map_map]))

theorem main :
    ∀ (n C : ℕ),
      let c : Equiv.Perm (Fin n) → ℕ → ℕ := fun σ k =>
        if k = 1 then Fintype.card {x : Fin n // σ x = x} else σ.cycleType.count k
      let edgeOrbits : Equiv.Perm (Fin n) → ℕ := fun σ =>
        ∑ k ∈ Finset.Icc 1 n, c σ k * (k / 2) +
        ∑ k ∈ Finset.Icc 1 n, (c σ k).choose 2 * k +
        ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Ioo a (n + 1), c σ a * c σ b * Nat.gcd a b
      @Fintype.card (Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) (Edge n → Fin C)))
          (Fintype.ofFinite _) * Nat.factorial n =
        ∑ σ : Equiv.Perm (Fin n), C ^ edgeOrbits σ := by
  sorry

end OMA.S_mo_285694
