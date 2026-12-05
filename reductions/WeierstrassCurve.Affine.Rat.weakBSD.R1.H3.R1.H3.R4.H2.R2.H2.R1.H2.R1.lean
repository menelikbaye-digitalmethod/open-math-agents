import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R2_H2_R1
import Mathlib

-- Credit: @theopavlove

/-! The dyadic growth factor can be computed without knowing the sizes of the
higher Selmer layers. The point quotient contributes a power of two given by
the free rank. The Sha contribution is the size of the intersection of the
images of all powers of two on two-torsion. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R2_H2_R1_H2_R1

open WeierstrassCurve
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1
  (card_quotient_range_nsmul_pow_succ index_range_nsmul_eq relIndex_torsion_bound)

private theorem sha_layer_growth {S : Type*} [AddCommGroup S]
    (hfin : Finite {x : S // (2 : ℕ) • x = 0}) :
    let V := {x : S // (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : S, (2 ^ j : ℕ) • y = x}
    let s (n : ℕ) := Nat.card {x : S // (2 ^ n : ℕ) • x = 0}
    ∃ M, (∀ n, s n ≠ 0) ∧ ∀ n ≥ M, s (n + 1) = Nat.card V * s n := by
  intro V s
  let K (n : ℕ) := (nsmulAddMonoidHom (α := S) (2 ^ n)).ker
  let J := (nsmulAddMonoidHom (α := S) 2).ker
  let I (n : ℕ) := J ⊓ (nsmulAddMonoidHom (α := S) (2 ^ n)).range
  have hf (n : ℕ) : Finite (I n) := Finite.of_injective
    (fun x : I n ↦ (⟨x.1, x.2.1⟩ : {x : S // (2 : ℕ) • x = 0}))
    (fun _ _ he ↦ Subtype.ext (congrArg (fun z : {x : S // (2 : ℕ) • x = 0} ↦ (z : S)) he))
  have hi : Antitone I := by
    intro m n hmn x hx
    obtain ⟨y, hy⟩ := hx.2
    refine ⟨hx.1, ⟨(2 ^ (n - m) : ℕ) • y, ?_⟩⟩
    change (2 ^ m : ℕ) • ((2 ^ (n - m) : ℕ) • y) = x
    rw [← mul_smul, ← pow_add, Nat.add_sub_of_le hmn]
    exact hy
  let c (n : ℕ) := Nat.card (I n)
  obtain ⟨M, hM⟩ := Nat.sInf_mem (Set.range_nonempty c)
  have hstable (n : ℕ) (hn : M ≤ n) : I n = I M := by
    have hmin : c M ≤ c n := hM ▸ Nat.sInf_le (Set.mem_range_self n)
    apply SetLike.coe_injective
    exact (Set.toFinite (I M : Set S)).eq_of_subset_of_card_le (hi hn) hmin
  have hV : (I M : Set S) = {x : S | (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : S, (2 ^ j : ℕ) • y = x} := by
    ext x
    constructor
    · intro hx
      refine ⟨hx.1, fun j ↦ ?_⟩
      have hx' : x ∈ I (max M j) := hstable _ (le_max_left _ _) ▸ hx
      exact (hi (le_max_right _ _) hx').2
    · rintro ⟨hx, hj⟩
      exact ⟨hx, hj M⟩
  have hc (n : ℕ) : s (n + 1) = c n * s n := by
    let f := (nsmulAddMonoidHom (α := S) (2 ^ n)).comp (K (n + 1)).subtype
    have hr : f.range = I n := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        refine ⟨?_, ⟨y.1, rfl⟩⟩
        change (2 : ℕ) • ((2 ^ n : ℕ) • y.val) = 0
        rw [← mul_smul, ← pow_succ']
        exact y.2
      · rintro ⟨hx, y, rfl⟩
        refine ⟨⟨y, ?_⟩, rfl⟩
        change (2 ^ (n + 1) : ℕ) • y = 0
        rw [pow_succ', mul_smul]
        exact hx
    have hk : f.ker ≃ K n :=
      ⟨fun x ↦ ⟨x.1.1, x.2⟩,
        fun x ↦ ⟨⟨x.1, by
          change (2 ^ (n + 1) : ℕ) • (x : S) = 0
          rw [pow_succ', mul_smul, show (2 ^ n : ℕ) • (x : S) = 0 from x.2, smul_zero]⟩, x.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    change Nat.card (K (n+1)) = Nat.card (I n) * Nat.card (K n)
    rw [← hr, ← Nat.card_congr hk, ← AddSubgroup.index_ker]
    exact f.ker.index_mul_card.symm
  have hs (n : ℕ) : s n ≠ 0 := by
    induction n with
    | zero =>
      have hsub : Subsingleton (K 0) := ⟨fun x y ↦ Subtype.ext (by
        have hx : (2 ^ 0 : ℕ) • (x : S) = 0 := x.2
        have hy : (2 ^ 0 : ℕ) • (y : S) = 0 := y.2
        simpa using hx.trans hy.symm)⟩
      change Nat.card (K 0) ≠ 0
      simp
    | succ n ih =>
      have hpos : 0 < c n := Nat.card_pos (α := I n)
      exact (hc n ▸ Nat.mul_ne_zero hpos.ne' ih)
  have hcard : c M = Nat.card V := by
    change Nat.card (I M : Set S) = Nat.card V
    rw [hV]
    rfl
  refine ⟨M, hs, fun n hn ↦ ?_⟩
  rw [hc, show c n = c M from congrArg (fun U : AddSubgroup S ↦ Nat.card U) (hstable n hn), hcard]

private theorem product_growth_iff {G S : Type*} [AddCommGroup G] [AddCommGroup S]
    [Module.Finite ℤ G] (d : ℕ) :
    let V := {x : S // (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : S, (2 ^ j : ℕ) • y = x}
    let X (n : ℕ) :=
      Nat.card (G ⧸ (nsmulAddMonoidHom (2^n) : G →+ G).range) *
        Nat.card {x : S // (2 ^ n : ℕ) • x = 0}
    (∃ M, ∀ n ≥ M, X n ≠ 0 ∧ X (n+1) = 2^d * X n) ↔
      Finite {x : S // (2 : ℕ) • x = 0} ∧ 2 ^ Module.finrank ℤ G * Nat.card V = 2 ^ d := by
  intro V X
  have hg (n : ℕ) : Nat.card (G ⧸ (nsmulAddMonoidHom (2^n) : G →+ G).range) ≠ 0 := by
    change (nsmulAddMonoidHom (α := G) (2 ^ n)).range.index ≠ 0
    rw [index_range_nsmul_eq]
    exact Nat.mul_ne_zero (relIndex_torsion_bound _).1 (by positivity)
  have htail (hfin : Finite {x : S // (2 : ℕ) • x = 0}) :
      ∃ M, ∀ n ≥ M, X n ≠ 0 ∧ X (n+1) = (2 ^ Module.finrank ℤ G * Nat.card V) * X n := by
    obtain ⟨P, hp⟩ := card_quotient_range_nsmul_pow_succ (A := G)
    obtain ⟨Q, hq0, hq⟩ := sha_layer_growth hfin
    refine ⟨max P Q, fun n hn ↦ ⟨Nat.mul_ne_zero (hg n) (hq0 n), ?_⟩⟩
    dsimp only [X]
    have hr := hq n ((le_max_right _ _).trans hn)
    dsimp only at hr
    rw [hp n ((le_max_left _ _).trans hn), hr]
    change _ = (2 ^ Module.finrank ℤ G * Nat.card
      {x : S // (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : S, (2 ^ j : ℕ) • y = x}) * _
    ac_rfl
  constructor
  · rintro ⟨M, hM⟩
    let m := max M 1
    have hn := (hM m (le_max_left _ _)).1
    have hfinm : Finite {x : S // (2 ^ m : ℕ) • x = 0} := Nat.finite_of_card_ne_zero (fun h ↦ hn (by
      dsimp only [X]
      rw [h, mul_zero]))
    let embed (x : {x : S // (2 : ℕ) • x = 0}) : {x : S // (2 ^ m : ℕ) • x = 0} :=
      ⟨x.1, by
        rw [show m = (m - 1) + 1 from (Nat.sub_add_cancel (le_max_right _ _)).symm,
          pow_succ, mul_smul, x.2, smul_zero]⟩
    have hf := Finite.of_injective embed
      (fun _ _ he ↦ Subtype.ext (congrArg (fun z : {x : S // (2 ^ m : ℕ) • x = 0} ↦ (z : S)) he))
    obtain ⟨P, hp⟩ := htail hf
    have hp' := hp (max M P) (le_max_right _ _)
    have hm' := hM (max M P) (le_max_left _ _)
    exact ⟨hf, Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hp'.1) (hp'.2.symm.trans hm'.2)⟩
  · rintro ⟨hf, he⟩
    simpa only [he] using htail hf

/-- Mordell–Weil finite generation for the primitive nonsplit models. -/
def H1 : Prop := ∀ A B : ℤ, B ≠ 0 → A^2 ≠ 4*B → ¬ IsSquare (A^2 - 4*B) →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m:ℤ)^2 ∣ A ∧ (m:ℤ)^4 ∣ B)) →
    let W : Affine ℚ := ⟨0,A,0,B,0⟩
    Module.Finite ℤ W.Point

/-- Finiteness of the first Sha layer, independent of analytic order. -/
def H2 : Prop := ∀ A B : ℤ, B ≠ 0 → A^2 ≠ 4*B → ¬ IsSquare (A^2 - 4*B) →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m:ℤ)^2 ∣ A ∧ (m:ℤ)^4 ∣ B)) →
    let W : Affine ℚ := ⟨0,A,0,B,0⟩
    Finite {x : W.tateShafarevich // (2 : ℕ) • x = 0}

/-- Compare the analytic order with one static rank/corank expression. -/
def H3 : Prop := ∀ A B : ℤ, B ≠ 0 → A^2 ≠ 4*B → ¬ IsSquare (A^2 - 4*B) →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m:ℤ)^2 ∣ A ∧ (m:ℤ)^4 ∣ B)) →
    let W : Affine ℚ := ⟨0,A,0,B,0⟩
    ∀ (N : ℕ) [NeZero N]
      (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
      (d : ℕ),
      (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ)) →
      (∀ j < d, iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv d (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      let V := {x : W.tateShafarevich // (2 : ℕ) • x = 0 ∧
        ∀ j : ℕ, ∃ y : W.tateShafarevich, (2 ^ j : ℕ) • y = x}
      2 ^ Module.finrank ℤ W.Point * Nat.card V = 2 ^ d

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R2_H2_R1.H2 := by
  intro h1 h2 h3 A B hb hd hs hp
  dsimp only
  intro N hn f d hm hz hne
  let W : Affine ℚ := ⟨0,A,0,B,0⟩
  let : Module.Finite ℤ W.Point := h1 A B hb hd hs hp
  exact (product_growth_iff (G := W.Point) (S := W.tateShafarevich) d).mpr
    ⟨h2 A B hb hd hs hp, h3 A B hb hd hs hp N f d hm hz hne⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R2_H2_R1_H2_R1
