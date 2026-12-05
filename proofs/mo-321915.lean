import OMAStatements.S_mo_321915

/-!
# Counterexample to MO #321915

We refute the statement using `G = Multiplicative (ZMod 4)`, `N = {0, 2} ≤ G`, `k = A = ZMod 2`
with trivial `G`-action, and the nontrivial homomorphism `φ : Additive N →+ ZMod 2` sending `2 ↦ 1`.
The Hochschild–Serre transgression `d₂^{0,1}([φ])` is nonzero in `H²(G ⧸ N, ZMod 2)`, and `φ`
does not extend to `G`.
-/

namespace MO321915

abbrev G : Type := Multiplicative (ZMod 4)

def N : Subgroup G where
  carrier := {g : G | g = Multiplicative.ofAdd 0 ∨ g = Multiplicative.ofAdd 2}
  mul_mem' := by
    rintro ⟨a⟩ ⟨b⟩ ha hb
    rcases ha with h | h <;> rcases hb with h' | h' <;> simp [h, h'] <;> decide
  one_mem' := Or.inl rfl
  inv_mem' := by
    rintro ⟨a⟩ ha
    rcases ha with h | h <;> simp [h] <;> decide

instance : N.Normal := Subgroup.normal_of_isMulCommutative _

def φ : Additive N →+ ZMod 2 where
  toFun x := if x.toMul.1 = Multiplicative.ofAdd 2 then 1 else 0
  map_zero' := by decide
  map_add' x y := by
    change (if x.toMul.1 * y.toMul.1 = Multiplicative.ofAdd 2 then (1 : ZMod 2) else 0) =
      (if x.toMul.1 = Multiplicative.ofAdd 2 then (1 : ZMod 2) else 0) +
        (if y.toMul.1 = Multiplicative.ofAdd 2 then (1 : ZMod 2) else 0)
    rcases x.toMul.2 with hx | hx <;> rcases y.toMul.2 with hy | hy <;> rw [hx, hy] <;> decide

lemma hφ : OMA.S_mo_321915.IsGInvariant G N φ := by
  intro g n
  congr 2
  ext
  exact mul_inv_cancel_comm g n.1

open Classical in
noncomputable def s (q : G ⧸ N) : G :=
  if q = QuotientGroup.mk (Multiplicative.ofAdd (1 : ZMod 4)) then
    Multiplicative.ofAdd 1
  else
    Multiplicative.ofAdd 0

lemma hs (q : G ⧸ N) : QuotientGroup.mk (s q) = q := by
  induction q using QuotientGroup.induction_on with | H g =>
  have h10 : (QuotientGroup.mk (Multiplicative.ofAdd 0) : G ⧸ N) ≠
      QuotientGroup.mk (Multiplicative.ofAdd 1) := by
    intro heq
    rw [QuotientGroup.eq] at heq
    rcases heq with h | h <;> exact absurd h (by decide)
  have h12 : (QuotientGroup.mk (Multiplicative.ofAdd 2) : G ⧸ N) ≠
      QuotientGroup.mk (Multiplicative.ofAdd 1) := by
    intro heq
    rw [QuotientGroup.eq] at heq
    rcases heq with h | h <;> exact absurd h (by decide)
  have h02 : (QuotientGroup.mk (Multiplicative.ofAdd 0) : G ⧸ N) =
      QuotientGroup.mk (Multiplicative.ofAdd 2) := by
    rw [QuotientGroup.eq]
    right
    decide
  have h13 : (QuotientGroup.mk (Multiplicative.ofAdd 3) : G ⧸ N) =
      QuotientGroup.mk (Multiplicative.ofAdd 1) := by
    rw [QuotientGroup.eq]
    right
    decide
  have hcases : g = Multiplicative.ofAdd 0 ∨ g = Multiplicative.ofAdd 1 ∨
      g = Multiplicative.ofAdd 2 ∨ g = Multiplicative.ofAdd 3 := by
    revert g
    decide
  rcases hcases with rfl | rfl | rfl | rfl
  · rw [s, if_neg h10]
  · rw [s, if_pos rfl]
  · rw [s, if_neg h12, h02]
  · rw [s, if_pos h13, h13]

end MO321915

theorem OMA.solution : type_of% @OMA.S_mo_321915.main := by
  refine ⟨ZMod 2, inferInstance, MO321915.G, inferInstance, inferInstance, MO321915.N,
    inferInstance, ZMod 2, inferInstance, inferInstance, MO321915.s, MO321915.hs,
    MO321915.φ, MO321915.hφ, ?_, ?_⟩
  · intro hzero
    rw [groupCohomology.H2π_eq_zero_iff] at hzero
    rcases hzero with ⟨f, hf⟩
    let q₁ : MO321915.G ⧸ MO321915.N := QuotientGroup.mk (Multiplicative.ofAdd (1 : ZMod 4))
    have hq₁_sq : q₁ * q₁ = 1 := by
      change QuotientGroup.mk (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1) = 1
      rw [QuotientGroup.eq_one_iff]
      right
      decide
    have hq₁_ne : q₁ ≠ 1 := by
      intro heq
      change (QuotientGroup.mk (Multiplicative.ofAdd 1) : MO321915.G ⧸ MO321915.N) = 1 at heq
      rw [QuotientGroup.eq_one_iff] at heq
      rcases heq with h | h <;> exact absurd h (by decide)
    have hs1 : MO321915.s 1 = Multiplicative.ofAdd 0 := by
      rw [MO321915.s, if_neg hq₁_ne.symm]
    have hsq : MO321915.s q₁ = Multiplicative.ofAdd 1 := by
      rw [MO321915.s, if_pos rfl]
    have hc_val : (OMA.S_mo_321915.transgressionCocycle (ZMod 2) MO321915.G MO321915.N
        (ZMod 2) MO321915.s MO321915.hs MO321915.φ MO321915.hφ) (q₁, q₁) = 1 := by
      change (if MO321915.s q₁ * MO321915.s q₁ * (MO321915.s (q₁ * q₁))⁻¹ =
          Multiplicative.ofAdd 2 then (1 : ZMod 2) else 0) = 1
      rw [hq₁_sq, hsq, hs1]
      decide
    have hfd := congrArg (fun fn : (MO321915.G ⧸ MO321915.N) × (MO321915.G ⧸ MO321915.N) → ZMod 2 =>
      fn (q₁, q₁)) hf
    simp only [groupCohomology.d₁₂_hom_apply, Representation.isTrivial_apply, hq₁_sq, hc_val] at hfd
    have hfd1 := congrArg (fun fn : (MO321915.G ⧸ MO321915.N) × (MO321915.G ⧸ MO321915.N) → ZMod 2 =>
      fn (1, 1)) hf
    have hc1 : (OMA.S_mo_321915.transgressionCocycle (ZMod 2) MO321915.G MO321915.N
        (ZMod 2) MO321915.s MO321915.hs MO321915.φ MO321915.hφ) (1, 1) = 0 := by
      change (if MO321915.s 1 * MO321915.s 1 * (MO321915.s (1 * 1))⁻¹ =
          Multiplicative.ofAdd 2 then (1 : ZMod 2) else 0) = 0
      rw [mul_one, hs1]
      decide
    simp only [groupCohomology.d₁₂_hom_apply, Representation.isTrivial_apply, mul_one, hc1,
      sub_self, zero_add] at hfd1
    rw [hfd1, sub_zero] at hfd
    have hz2 : ∀ x : ZMod 2, x + x = 0 := by decide
    change (f q₁ : ZMod 2) + (f q₁ : ZMod 2) = 1 at hfd
    rw [hz2] at hfd
    exact absurd hfd (by decide)
  · rintro ⟨ψ, hψ⟩
    have h2mem : Multiplicative.ofAdd (2 : ZMod 4) ∈ MO321915.N := Or.inr rfl
    have h1 := hψ ⟨Multiplicative.ofAdd 2, h2mem⟩
    have hφ2 : MO321915.φ (Additive.ofMul ⟨Multiplicative.ofAdd 2, h2mem⟩) = 1 := by
      change (if Multiplicative.ofAdd (2 : ZMod 4) = Multiplicative.ofAdd 2 then (1 : ZMod 2) else 0) = 1
      decide
    rw [hφ2] at h1
    have hadd : Additive.ofMul (Multiplicative.ofAdd (2 : ZMod 4)) =
        Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 4)) +
          Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 4)) := by
      decide
    rw [hadd, map_add] at h1
    have hz2 : ∀ x : ZMod 2, x + x = 0 := by decide
    rw [hz2] at h1
    exact absurd h1 (by decide)
