import OMAStatements.S_mo_311654
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.SetTheory.Cardinal.Finite

namespace OMA.Mo311654

open OMA.S_mo_311654
open scoped commutatorElement

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_mod_add_self {V : Type} [AddCommGroup V] [Module (ZMod 2) V] (x : V) :
    x + x = 0 := by
  have h : ((2 : ℕ) : ZMod 2) • x = 0 := by
    have hz : ((2 : ℕ) : ZMod 2) = 0 := rfl
    rw [hz, zero_smul]
  simpa [two_smul] using h

private lemma card_zmod2 : Nat.card (ZMod 2) = 2 := by
  rw [Nat.card_eq_fintype_card, ZMod.card 2]

private lemma subsingleton_of_card_le_one {α : Type} [Finite α] (h : Nat.card α ≤ 1) :
    Subsingleton α := by
  let := Fintype.ofFinite α
  exact Fintype.card_le_one_iff_subsingleton.mp (by rwa [← Nat.card_eq_fintype_card])

private lemma nontrivial_of_one_lt_card {α : Type} [Finite α] (h : 1 < Nat.card α) :
    Nontrivial α := by
  let := Fintype.ofFinite α
  exact Fintype.one_lt_card_iff_nontrivial.mp (by rwa [← Nat.card_eq_fintype_card])

private lemma card_zmod2_space (W : Type) [AddCommGroup W] [Module (ZMod 2) W] [Finite W] :
    Nat.card W = 2 ^ Module.finrank (ZMod 2) W := by
  have : Module.Finite (ZMod 2) W := Module.Finite.of_finite
  let b := Module.finBasis (ZMod 2) W
  rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, card_zmod2, Nat.card_fin]

private structure QuadSymp (V : Type) [AddCommGroup V] [Module (ZMod 2) V] [Finite V] where
  Q : V → ZMod 2
  Q_zero : Q 0 = 0
  ω_add_left : ∀ u₁ u₂ v : V,
    Q (u₁ + u₂ + v) + Q (u₁ + u₂) + Q v =
      (Q (u₁ + v) + Q u₁ + Q v) + (Q (u₂ + v) + Q u₂ + Q v)
  ω_nondeg : ∀ u : V, (∀ v : V, Q (u + v) + Q u + Q v = 0) → u = 0

private def QuadSymp.ω {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (S : QuadSymp V) (u v : V) : ZMod 2 :=
  S.Q (u + v) + S.Q u + S.Q v

private lemma QuadSymp.ω_symm {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (S : QuadSymp V) (u v : V) : S.ω u v = S.ω v u := by
  dsimp [QuadSymp.ω]
  rw [add_comm u v]
  ring

private lemma QuadSymp.ω_self {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (S : QuadSymp V) (u : V) : S.ω u u = 0 := by
  dsimp [QuadSymp.ω]
  rw [zmod2_mod_add_self, S.Q_zero, zero_add, zmod2_add_self]

private lemma QuadSymp.ω_add_left' {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (S : QuadSymp V) (u₁ u₂ v : V) : S.ω (u₁ + u₂) v = S.ω u₁ v + S.ω u₂ v :=
  S.ω_add_left u₁ u₂ v

private lemma QuadSymp.ω_add_right {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (S : QuadSymp V) (u v₁ v₂ : V) : S.ω u (v₁ + v₂) = S.ω u v₁ + S.ω u v₂ := by
  rw [S.ω_symm u (v₁ + v₂), S.ω_symm u v₁, S.ω_symm u v₂]
  exact S.ω_add_left' v₁ v₂ u

private lemma QuadSymp.ω_zero_left {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (S : QuadSymp V) (v : V) : S.ω 0 v = 0 := by
  dsimp [QuadSymp.ω]
  rw [zero_add, S.Q_zero, add_zero, zmod2_add_self]

private lemma QuadSymp.ω_zero_right {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (S : QuadSymp V) (u : V) : S.ω u 0 = 0 := by
  rw [S.ω_symm, S.ω_zero_left]

private lemma QuadSymp.ω_smul_left {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (S : QuadSymp V) (c : ZMod 2) (u v : V) : S.ω (c • u) v = c * S.ω u v := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · simp [S.ω_zero_left]
  · simp

private lemma QuadSymp.ω_smul_right {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (S : QuadSymp V) (c : ZMod 2) (u v : V) : S.ω u (c • v) = c * S.ω u v := by
  rw [S.ω_symm, S.ω_smul_left, S.ω_symm]

private lemma QuadSymp.Q_add {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (S : QuadSymp V) (u v : V) : S.Q (u + v) = S.Q u + S.Q v + S.ω u v := by
  dsimp [QuadSymp.ω]
  calc S.Q (u + v) = S.Q (u + v) + (S.Q u + S.Q u) + (S.Q v + S.Q v) := by
          rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
    _ = S.Q u + S.Q v + (S.Q (u + v) + S.Q u + S.Q v) := by ring

private lemma QuadSymp.Q_smul {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (S : QuadSymp V) (c : ZMod 2) (u : V) : S.Q (c • u) = c * S.Q u := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · simp [S.Q_zero]
  · simp

private noncomputable def perpSub {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (S : QuadSymp V) (u v : V) : Submodule (ZMod 2) V where
  carrier := {x : V | S.ω u x = 0 ∧ S.ω v x = 0}
  zero_mem' := ⟨S.ω_zero_right u, S.ω_zero_right v⟩
  add_mem' hx hy := ⟨by rw [S.ω_add_right, hx.1, hy.1, zero_add],
    by rw [S.ω_add_right, hx.2, hy.2, zero_add]⟩
  smul_mem' c x hx := ⟨by rw [S.ω_smul_right, hx.1, mul_zero],
    by rw [S.ω_smul_right, hx.2, mul_zero]⟩

private lemma perpSub_neg_eq {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (x : V) : -x = x :=
  (eq_neg_of_add_eq_zero_left (zmod2_mod_add_self x)).symm

private noncomputable def splitEquiv {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (S : QuadSymp V) {u v : V} (huv : S.ω u v = 1) :
    (ZMod 2 × ZMod 2) × perpSub S u v ≃ V where
  toFun p := p.1.1 • u + p.1.2 • v + p.2.1
  invFun x :=
    ((S.ω v x, S.ω u x),
      ⟨x + S.ω v x • u + S.ω u x • v, by
        refine ⟨?_, ?_⟩
        · rw [S.ω_add_right, S.ω_add_right, S.ω_smul_right, S.ω_smul_right,
            S.ω_self, huv, mul_zero, mul_one, add_zero, add_comm (S.ω u x), zmod2_add_self]
        · rw [S.ω_add_right, S.ω_add_right, S.ω_smul_right, S.ω_smul_right,
            S.ω_symm v u, huv, S.ω_self, mul_one, mul_zero, add_zero, zmod2_add_self]⟩)
  left_inv p := by
    rcases p with ⟨⟨a, b⟩, ⟨y, hy⟩⟩
    apply Prod.ext
    · apply Prod.ext
      · change S.ω v (a • u + b • v + y) = a
        rw [S.ω_add_right, S.ω_add_right, S.ω_smul_right, S.ω_smul_right,
          S.ω_symm v u, huv, S.ω_self, hy.2]
        ring
      · change S.ω u (a • u + b • v + y) = b
        rw [S.ω_add_right, S.ω_add_right, S.ω_smul_right, S.ω_smul_right,
          S.ω_self, huv, hy.1]
        ring
    · apply Subtype.ext
      change (a • u + b • v + y) +
          S.ω v (a • u + b • v + y) • u + S.ω u (a • u + b • v + y) • v = y
      have hv1 : S.ω v (a • u + b • v + y) = a := by
        rw [S.ω_add_right, S.ω_add_right, S.ω_smul_right, S.ω_smul_right,
          S.ω_symm v u, huv, S.ω_self, hy.2]; ring
      have hu1 : S.ω u (a • u + b • v + y) = b := by
        rw [S.ω_add_right, S.ω_add_right, S.ω_smul_right, S.ω_smul_right,
          S.ω_self, huv, hy.1]; ring
      rw [hv1, hu1]
      calc (a • u + b • v + y) + a • u + b • v
          = (a • u + a • u) + (b • v + b • v) + y := by abel
        _ = 0 + 0 + y := by rw [zmod2_mod_add_self, zmod2_mod_add_self]
        _ = y := by simp
  right_inv x := by
    dsimp
    calc S.ω v x • u + S.ω u x • v + (x + S.ω v x • u + S.ω u x • v)
        = (S.ω v x • u + S.ω v x • u) + (S.ω u x • v + S.ω u x • v) + x := by abel
      _ = 0 + 0 + x := by rw [zmod2_mod_add_self, zmod2_mod_add_self]
      _ = x := by simp

private noncomputable def perpQuadSymp {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (S : QuadSymp V) {u v : V} (huv : S.ω u v = 1) :
    QuadSymp (perpSub S u v) where
  Q y := S.Q y.1
  Q_zero := S.Q_zero
  ω_add_left y₁ y₂ y := S.ω_add_left y₁.1 y₂.1 y.1
  ω_nondeg y hy := by
    apply Subtype.ext
    apply S.ω_nondeg y.1
    intro z
    have hz := (splitEquiv S huv).right_inv z
    rw [← hz]
    dsimp [splitEquiv]
    change S.ω y.1 (S.ω v z • u + S.ω u z • v + (z + S.ω v z • u + S.ω u z • v)) = 0
    rw [S.ω_add_right, S.ω_add_right, S.ω_smul_right, S.ω_smul_right,
      S.ω_symm y.1 u, y.2.1, S.ω_symm y.1 v, y.2.2, mul_zero, mul_zero, zero_add, zero_add]
    exact hy ⟨z + S.ω v z • u + S.ω u z • v, by
      refine ⟨?_, ?_⟩
      · rw [S.ω_add_right, S.ω_add_right, S.ω_smul_right, S.ω_smul_right,
          S.ω_self, huv, mul_zero, mul_one, add_zero, add_comm (S.ω u z), zmod2_add_self]
      · rw [S.ω_add_right, S.ω_add_right, S.ω_smul_right, S.ω_smul_right,
          S.ω_symm v u, huv, S.ω_self, mul_one, mul_zero, add_zero, zmod2_add_self]⟩

private lemma perpSub_card {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (S : QuadSymp V) {u v : V} (huv : S.ω u v = 1) {m : ℕ}
    (hcard : Nat.card V = 2 ^ (2 * (m + 1))) :
    Nat.card (perpSub S u v) = 2 ^ (2 * m) := by
  have h1 := Nat.card_congr (splitEquiv S huv)
  rw [Nat.card_prod, Nat.card_prod, card_zmod2, hcard] at h1
  have hpow : 2 * 2 * Nat.card (perpSub S u v) = 2 * 2 * 2 ^ (2 * m) := by
    rw [h1, show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
    ring
  omega

private lemma Q_split_apply {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (S : QuadSymp V) {u v : V} (a b : ZMod 2) (y : perpSub S u v) :
    S.Q (a • u + b • v + y.1) =
      (a * S.Q u + b * S.Q v + a * b * S.ω u v) + S.Q y.1 := by
  have hω1 : S.ω (a • u + b • v) y.1 = 0 := by
    rw [S.ω_add_left', S.ω_smul_left, S.ω_smul_left, y.2.1, y.2.2, mul_zero, mul_zero, add_zero]
  rw [S.Q_add (a • u + b • v) y.1, hω1, add_zero, S.Q_add, S.Q_smul, S.Q_smul,
    S.ω_smul_left, S.ω_smul_right]
  ring

private lemma exists_arf_sign :
    ∀ (m : ℕ) (V : Type) [AddCommGroup V] [Module (ZMod 2) V] [Finite V] (S : QuadSymp V),
      Nat.card V = 2 ^ (2 * m) →
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        2 * (Nat.card {v : V // S.Q v = 0} : ℤ) = (2 : ℤ) ^ (2 * m) + ε * (2 : ℤ) ^ m
  | 0, V, _, _, _, S, hcard => by
    have hcard1 : Nat.card V = 1 := by simpa using hcard
    have : Subsingleton V := subsingleton_of_card_le_one hcard1.le
    have hsing : Nat.card {v : V // S.Q v = 0} = 1 := by
      let := Fintype.ofFinite {v : V // S.Q v = 0}
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
      exact ⟨⟨0, S.Q_zero⟩, fun a => Subtype.ext (Subsingleton.elim a.1 0)⟩
    refine ⟨1, Or.inl rfl, ?_⟩
    rw [hsing]
    norm_num
  | m + 1, V, _, _, _, S, hcard => by
    have hgt1 : 1 < Nat.card V := by
      rw [hcard]
      exact Nat.one_lt_pow (by omega) (by decide)
    have : Nontrivial V := nontrivial_of_one_lt_card hgt1
    obtain ⟨u, hu0⟩ := exists_ne (0 : V)
    have hnv : ∃ v : V, S.ω u v ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hu0 (S.ω_nondeg u hall)
    obtain ⟨v, hv⟩ := hnv
    have huv : S.ω u v = 1 := by
      rcases zmod2_eq_zero_or_one (S.ω u v) with h0 | h1
      · exact absurd h0 hv
      · exact h1
    let U := perpSub S u v
    let SU := perpQuadSymp S huv
    have hUcard : Nat.card U = 2 ^ (2 * m) := perpSub_card S huv hcard
    obtain ⟨εU, hεU_pm, hεU⟩ := exists_arf_sign m U SU hUcard
    let εP : ℤ := if S.Q u = 1 ∧ S.Q v = 1 then -1 else 1
    have hεP_pm : εP = 1 ∨ εP = -1 := by dsimp [εP]; split_ifs <;> simp
    let qP : ZMod 2 × ZMod 2 → ZMod 2 := fun ab => ab.1 * S.Q u + ab.2 * S.Q v + ab.1 * ab.2
    have heq_set : {x : V // S.Q x = 0} ≃
        {p : (ZMod 2 × ZMod 2) × U // qP p.1 = SU.Q p.2} := by
      refine Equiv.subtypeEquiv (splitEquiv S huv).symm ?_
      intro x
      let p := (splitEquiv S huv).symm x
      have hx : p.1.1 • u + p.1.2 • v + p.2.1 = x := (splitEquiv S huv).right_inv x
      change S.Q x = 0 ↔ qP p.1 = SU.Q p.2
      conv_lhs => rw [← hx]
      rw [Q_split_apply S p.1.1 p.1.2 p.2, huv, mul_one]
      dsimp [qP, SU, perpQuadSymp]
      rcases zmod2_eq_zero_or_one (S.Q p.2.1) with hq2 | hq2 <;>
        rcases zmod2_eq_zero_or_one (p.1.1 * S.Q u + p.1.2 * S.Q v + p.1.1 * p.1.2) with hq1 | hq1 <;>
        all_goals (simp [hq2, hq1]; try decide)
    have hcard_eq := Nat.card_congr heq_set
    have hpart_P :
        (Nat.card {ab : ZMod 2 × ZMod 2 // qP ab = 0} : ℤ) -
          (Nat.card {ab : ZMod 2 × ZMod 2 // qP ab = 1} : ℤ) = 2 * εP := by
      dsimp [qP, εP]
      rcases zmod2_eq_zero_or_one (S.Q u) with hqu | hqu <;>
        rcases zmod2_eq_zero_or_one (S.Q v) with hqv | hqv <;>
        simp [hqu, hqv] <;> decide
    have hpart_P_sum :
        (Nat.card {ab : ZMod 2 × ZMod 2 // qP ab = 0} : ℤ) +
          (Nat.card {ab : ZMod 2 × ZMod 2 // qP ab = 1} : ℤ) = 4 := by
      have heq : (ZMod 2 × ZMod 2) ≃
          ({ab : ZMod 2 × ZMod 2 // qP ab = 0} ⊕ {ab : ZMod 2 × ZMod 2 // qP ab = 1}) :=
        { toFun := fun ab => if h : qP ab = 0 then Sum.inl ⟨ab, h⟩ else Sum.inr ⟨ab,
            (zmod2_eq_zero_or_one (qP ab)).resolve_left h⟩
          invFun := Sum.elim Subtype.val Subtype.val
          left_inv := fun ab => by by_cases h : qP ab = 0 <;> simp [h]
          right_inv := by
            rintro (⟨ab, h⟩ | ⟨ab, h⟩)
            · simp [h]
            · have hne : qP ab ≠ 0 := by rw [h]; decide
              simp [hne] }
      have hc := Nat.card_congr heq
      rw [Nat.card_sum, Nat.card_prod, card_zmod2] at hc
      omega
    have heq_split_zero : {p : (ZMod 2 × ZMod 2) × U // qP p.1 = SU.Q p.2} ≃
        ({ab : ZMod 2 × ZMod 2 // qP ab = 0} × {y : U // SU.Q y = 0}) ⊕
          ({ab : ZMod 2 × ZMod 2 // qP ab = 1} × {y : U // SU.Q y = 1}) :=
      { toFun := fun p => if h : SU.Q p.1.2 = 0 then
          Sum.inl (⟨p.1.1, p.2.trans h⟩, ⟨p.1.2, h⟩)
        else
          have h1 : SU.Q p.1.2 = 1 := (zmod2_eq_zero_or_one _).resolve_left h
          Sum.inr (⟨p.1.1, p.2.trans h1⟩, ⟨p.1.2, h1⟩)
        invFun := Sum.elim
          (fun p => ⟨(p.1.1, p.2.1), p.1.2.trans p.2.2.symm⟩)
          (fun p => ⟨(p.1.1, p.2.1), p.1.2.trans p.2.2.symm⟩)
        left_inv := fun ⟨⟨ab, y⟩, h⟩ => by by_cases hy : SU.Q y = 0 <;> simp [hy]
        right_inv := by
          rintro (⟨⟨ab, hab⟩, ⟨y, hy⟩⟩ | ⟨⟨ab, hab⟩, ⟨y, hy⟩⟩)
          · simp [hy]
          · have hne : SU.Q y ≠ 0 := by rw [hy]; decide
            simp [hne] }
    have hcard_split := Nat.card_congr heq_split_zero
    rw [Nat.card_sum, Nat.card_prod, Nat.card_prod] at hcard_split
    have hpart_U_sum :
        (Nat.card {y : U // SU.Q y = 0} : ℤ) + (Nat.card {y : U // SU.Q y = 1} : ℤ) =
          (2 : ℤ) ^ (2 * m) := by
      have heq : U ≃ ({y : U // SU.Q y = 0} ⊕ {y : U // SU.Q y = 1}) :=
        { toFun := fun y => if h : SU.Q y = 0 then Sum.inl ⟨y, h⟩ else Sum.inr ⟨y,
            (zmod2_eq_zero_or_one (SU.Q y)).resolve_left h⟩
          invFun := Sum.elim Subtype.val Subtype.val
          left_inv := fun y => by by_cases h : SU.Q y = 0 <;> simp [h]
          right_inv := by
            rintro (⟨y, h⟩ | ⟨y, h⟩)
            · simp [h]
            · have hne : SU.Q y ≠ 0 := by rw [h]; decide
              simp [hne] }
      have hc := Nat.card_congr heq
      rw [Nat.card_sum, hUcard] at hc
      exact_mod_cast hc.symm
    refine ⟨εP * εU, ?_, ?_⟩
    · rcases hεP_pm with h1 | h1 <;> rcases hεU_pm with h2 | h2 <;> simp [h1, h2]
    · have hS_eq : (Nat.card {v : V // S.Q v = 0} : ℤ) =
          (Nat.card {ab : ZMod 2 × ZMod 2 // qP ab = 0} : ℤ) * (Nat.card {y : U // SU.Q y = 0} : ℤ) +
          (Nat.card {ab : ZMod 2 × ZMod 2 // qP ab = 1} : ℤ) * (Nat.card {y : U // SU.Q y = 1} : ℤ) := by
        rw [hcard_eq, hcard_split]
        push_cast
        rfl
      have hSU_diff : (Nat.card {y : U // SU.Q y = 0} : ℤ) - (Nat.card {y : U // SU.Q y = 1} : ℤ) =
          εU * (2 : ℤ) ^ m := by linarith
      have h2S : 2 * (Nat.card {v : V // S.Q v = 0} : ℤ) - (2 : ℤ) ^ (2 * (m + 1)) =
          ((Nat.card {ab : ZMod 2 × ZMod 2 // qP ab = 0} : ℤ) -
            (Nat.card {ab : ZMod 2 × ZMod 2 // qP ab = 1} : ℤ)) *
          ((Nat.card {y : U // SU.Q y = 0} : ℤ) - (Nat.card {y : U // SU.Q y = 1} : ℤ)) := by
        rw [hS_eq]
        have h4 : (2 : ℤ) ^ (2 * (m + 1)) = 4 * (2 : ℤ) ^ (2 * m) := by
          rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; ring
        rw [h4, ← hpart_P_sum, ← hpart_U_sum]
        ring
      rw [hpart_P, hSU_diff] at h2S
      have hpow_m : 2 * εP * (εU * (2 : ℤ) ^ m) = εP * εU * (2 : ℤ) ^ (m + 1) := by
        rw [pow_succ]; ring
      linarith

private lemma prod_shift_eq (m d : ℕ) (ε : ℤ) :
    ∏ i ∈ Finset.range (d + 1), ((2 : ℤ) ^ (m + 1 - i) - ε) * ((2 : ℤ) ^ (m + 1 - 1 - i) + ε) =
      (((2 : ℤ) ^ (m + 1) - ε) * ((2 : ℤ) ^ m + ε)) *
        ∏ i ∈ Finset.range d, ((2 : ℤ) ^ (m - i) - ε) * ((2 : ℤ) ^ (m - 1 - i) + ε) := by
  rw [Finset.prod_range_succ']
  simp only [Nat.sub_zero, Nat.add_sub_cancel]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have h1 : m + 1 - (i + 1) = m - i := by omega
  have h2 : m - (i + 1) = m - 1 - i := by omega
  rw [h1, h2]

private lemma card_totally_singular :
    ∀ (d m : ℕ) (V : Type) [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
      (S : QuadSymp V) (ε : ℤ),
      d ≤ m →
      Nat.card V = 2 ^ (2 * m) →
      (ε = 1 ∨ ε = -1) →
      2 * (Nat.card {v : V // S.Q v = 0} : ℤ) = (2 : ℤ) ^ (2 * m) + ε * (2 : ℤ) ^ m →
      (Nat.card {W : Submodule (ZMod 2) V //
          (∀ v ∈ W, S.Q v = 0) ∧ Module.finrank (ZMod 2) W = d} : ℤ) *
          ∏ i ∈ Finset.range d, ((2 : ℤ) ^ (d - i) - 1) =
        ∏ i ∈ Finset.range d, ((2 : ℤ) ^ (m - i) - ε) * ((2 : ℤ) ^ (m - 1 - i) + ε)
  | 0, m, V, _, _, _, S, ε, _, _, _, _ => by
    simp only [Finset.range_zero, Finset.prod_empty, mul_one]
    have hcard1 : Nat.card {W : Submodule (ZMod 2) V //
        (∀ v ∈ W, S.Q v = 0) ∧ Module.finrank (ZMod 2) W = 0} = 1 := by
      have : Finite (Submodule (ZMod 2) V) :=
        Finite.of_injective (fun W : Submodule (ZMod 2) V => (W : Set V)) SetLike.coe_injective
      let := Fintype.ofFinite {W : Submodule (ZMod 2) V //
        (∀ v ∈ W, S.Q v = 0) ∧ Module.finrank (ZMod 2) W = 0}
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
      have hbot : ∀ (W : Submodule (ZMod 2) V), Module.finrank (ZMod 2) W = 0 → W = ⊥ := by
        intro W hW
        have : Module.Finite (ZMod 2) W := Module.Finite.of_finite
        have : Subsingleton W := (Module.finrank_zero_iff (R := ZMod 2) (M := W)).mp hW
        ext x
        simp only [Submodule.mem_bot]
        constructor
        · intro hx
          exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : W) 0)
        · rintro rfl; exact W.zero_mem
      refine ⟨⟨⊥, fun v hv => by simp only [Submodule.mem_bot] at hv; rw [hv, S.Q_zero],
        finrank_bot _ _⟩, fun a => ?_⟩
      exact Subtype.ext (hbot a.1 a.2.2)
    rw [hcard1]; norm_num
  | d + 1, 0, _, _, _, _, _, _, hdm, _, _, _ => by omega
  | d + 1, m + 1, V, _, _, _, S, ε, hdm, hcard, hε, hS_cnt => by
    classical
    have : Finite (Submodule (ZMod 2) V) :=
      Finite.of_injective (fun W : Submodule (ZMod 2) V => (W : Set V)) SetLike.coe_injective
    by_cases hS1 : Nat.card {v : V // S.Q v = 0} ≤ 1
    · have hS_eq_1 : Nat.card {v : V // S.Q v = 0} = 1 := by
        have hpos : 0 < Nat.card {v : V // S.Q v = 0} :=
          Nat.card_pos_iff.mpr ⟨⟨⟨0, S.Q_zero⟩⟩, inferInstance⟩
        omega
      have hempty : IsEmpty {W : Submodule (ZMod 2) V //
          (∀ v ∈ W, S.Q v = 0) ∧ Module.finrank (ZMod 2) W = d + 1} := by
        refine ⟨fun ⟨W, hWQ, hWdim⟩ => ?_⟩
        have : Module.Finite (ZMod 2) W := Module.Finite.of_finite
        have hWcard : Nat.card W = 2 ^ (d + 1) := by
          rw [card_zmod2_space W, hWdim]
        have hgt1 : 1 < Nat.card W := by
          rw [hWcard]; exact Nat.one_lt_pow (by omega) (by decide)
        have : Nontrivial W := nontrivial_of_one_lt_card hgt1
        obtain ⟨w, hw0⟩ := exists_ne (0 : W)
        have hsub : Subsingleton {v : V // S.Q v = 0} :=
          subsingleton_of_card_le_one hS1
        have heq := hsub.elim ⟨w.1, hWQ w.1 w.2⟩ ⟨0, S.Q_zero⟩
        exact hw0 (Subtype.ext (congrArg (fun p : {v : V // S.Q v = 0} => p.1) heq))
      have hm0 : m = 0 ∧ ε = -1 := by
        rw [hS_eq_1] at hS_cnt
        norm_num at hS_cnt
        have h2m : (2 : ℤ) ^ (m + 1) * ((2 : ℤ) ^ (m + 1) + ε) = 2 := by
          calc (2 : ℤ) ^ (m + 1) * ((2 : ℤ) ^ (m + 1) + ε)
              = (2 : ℤ) ^ (2 * (m + 1)) + ε * (2 : ℤ) ^ (m + 1) := by
                rw [show 2 * (m + 1) = (m + 1) + (m + 1) by omega, pow_add]; ring
            _ = 2 := by linarith
        have hm_le : m = 0 := by
          by_contra hm_pos
          have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm_pos
          have hpow4 : (4 : ℤ) ≤ (2 : ℤ) ^ (m + 1) := by
            have h4nat : 2 ^ 2 ≤ 2 ^ (m + 1) :=
              Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
            exact_mod_cast h4nat
          have h3 : (3 : ℤ) ≤ (2 : ℤ) ^ (m + 1) + ε := by
            rcases hε with rfl | rfl <;> linarith
          nlinarith
        subst hm_le
        refine ⟨rfl, ?_⟩
        rcases hε with h1 | h1
        · norm_num [h1] at hS_cnt
        · exact h1
      rcases hm0 with ⟨rfl, rfl⟩
      have hd0 : d = 0 := by omega
      subst hd0
      let := Fintype.ofFinite {W : Submodule (ZMod 2) V //
        (∀ v ∈ W, S.Q v = 0) ∧ Module.finrank (ZMod 2) W = 0 + 1}
      have hc0 : Nat.card {W : Submodule (ZMod 2) V //
          (∀ v ∈ W, S.Q v = 0) ∧ Module.finrank (ZMod 2) W = 0 + 1} = 0 := by
        let := hempty
        rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
      rw [hc0]
      norm_num
    · push Not at hS1
      let Sing0 := {v : V // v ≠ 0 ∧ S.Q v = 0}
      let TS := {W : Submodule (ZMod 2) V //
        (∀ v ∈ W, S.Q v = 0) ∧ Module.finrank (ZMod 2) W = d + 1}
      let : Fintype TS := Fintype.ofFinite TS
      let Pairs := {p : Sing0 × TS // p.1.1 ∈ p.2.1}
      have heq_pairs_W : Pairs ≃ Σ W : TS, {w : W.1 // w ≠ 0} :=
        { toFun := fun ⟨⟨⟨v, hv0, _⟩, W⟩, hvW⟩ => ⟨W, ⟨⟨v, hvW⟩, fun h => hv0 (congrArg Subtype.val h)⟩⟩
          invFun := fun ⟨W, ⟨w, hw0⟩⟩ => ⟨⟨⟨w.1, fun h => hw0 (Subtype.ext h), W.2.1 w.1 w.2⟩, W⟩, w.2⟩
          left_inv := fun ⟨⟨⟨_, _, _⟩, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ => rfl }
      have hcard_W_side : (Nat.card Pairs : ℤ) = (Nat.card TS : ℤ) * ((2 : ℤ) ^ (d + 1) - 1) := by
        have hc := Nat.card_congr heq_pairs_W
        rw [Nat.card_sigma] at hc
        have hfib : ∀ W : TS, Nat.card {w : W.1 // w ≠ 0} = 2 ^ (d + 1) - 1 := by
          intro W
          let : Fintype W.1 := Fintype.ofFinite W.1
          have hc1 : Nat.card {w : W.1 // w ≠ 0} + 1 = Nat.card W.1 := by
            have heq : W.1 ≃ ({w : W.1 // w ≠ 0} ⊕ Unit) :=
              { toFun := fun w => if h : w = 0 then Sum.inr () else Sum.inl ⟨w, h⟩
                invFun := Sum.elim Subtype.val (fun _ => 0)
                left_inv := fun w => by by_cases h : w = 0 <;> simp [h]
                right_inv := by
                  rintro (⟨w, hw⟩ | ⟨⟩)
                  · simp [hw]
                  · simp }
            simpa using (Nat.card_congr heq).symm
          have hWc : Nat.card W.1 = 2 ^ (d + 1) := by
            rw [card_zmod2_space W.1, W.2.2]
          omega
        simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hc
        have hpos : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by decide)
        rw [hc]
        push_cast [hpos]
        rw [← Nat.card_eq_fintype_card]
      have hSing0_card : (Nat.card Sing0 : ℤ) = ((2 : ℤ) ^ (m + 1) - ε) * ((2 : ℤ) ^ m + ε) := by
        have hc1 : Nat.card Sing0 + 1 = Nat.card {v : V // S.Q v = 0} := by
          have heq : {v : V // S.Q v = 0} ≃ (Sing0 ⊕ Unit) :=
            { toFun := fun ⟨v, hv⟩ => if h : v = 0 then Sum.inr () else Sum.inl ⟨v, h, hv⟩
              invFun := Sum.elim (fun ⟨v, _, hv⟩ => ⟨v, hv⟩) (fun _ => ⟨0, S.Q_zero⟩)
              left_inv := fun ⟨v, hv⟩ => by by_cases h : v = 0 <;> simp [h]
              right_inv := by
                rintro (⟨v, hv0, hv⟩ | ⟨⟩)
                · simp [hv0]
                · simp }
          simpa using (Nat.card_congr heq).symm
        have h2Sing : 2 * (Nat.card Sing0 : ℤ) = (2 : ℤ) ^ (2 * (m + 1)) + ε * (2 : ℤ) ^ (m + 1) - 2 := by
          omega
        have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
        have hprod : 2 * (((2 : ℤ) ^ (m + 1) - ε) * ((2 : ℤ) ^ m + ε)) =
            (2 : ℤ) ^ (2 * (m + 1)) + ε * (2 : ℤ) ^ (m + 1) - 2 := by
          calc 2 * (((2 : ℤ) ^ (m + 1) - ε) * ((2 : ℤ) ^ m + ε))
              = 2 * (2 : ℤ) ^ (m + 1) * (2 : ℤ) ^ m + ε * (2 : ℤ) ^ (m + 1) * (2 - 1) - 2 * ε ^ 2 := by
                ring
            _ = (2 : ℤ) ^ (2 * (m + 1)) + ε * (2 : ℤ) ^ (m + 1) - 2 := by
                rw [hε2, show (2 : ℤ) ^ (2 * (m + 1)) = 2 * (2 : ℤ) ^ (m + 1) * (2 : ℤ) ^ m from by
                  rw [show 2 * (m + 1) = (m + 1) + m + 1 by omega, pow_add, pow_add, pow_one]; ring]
                ring
        linarith
      have hfib_v : ∀ v : Sing0,
          (Nat.card {W : TS // v.1 ∈ W.1} : ℤ) * ∏ i ∈ Finset.range d, ((2 : ℤ) ^ (d - i) - 1) =
            ∏ i ∈ Finset.range d, ((2 : ℤ) ^ (m - i) - ε) * ((2 : ℤ) ^ (m - 1 - i) + ε) := by
        intro ⟨v, hv0, hvQ⟩
        have hnf : ∃ f : V, S.ω v f ≠ 0 := by
          by_contra hall; push Not at hall; exact hv0 (S.ω_nondeg v hall)
        obtain ⟨f, hf⟩ := hnf
        have hvf : S.ω v f = 1 := (zmod2_eq_zero_or_one _).resolve_left hf
        let U := perpSub S v f
        let SU := perpQuadSymp S hvf
        have hUcard : Nat.card U = 2 ^ (2 * m) := perpSub_card S hvf hcard
        obtain ⟨εU, hεU_pm, hεU⟩ := exists_arf_sign m U SU hUcard
        have hε_eq : εU = ε := by
          let qP : ZMod 2 × ZMod 2 → ZMod 2 := fun ab => ab.1 * S.Q v + ab.2 * S.Q f + ab.1 * ab.2
          have heq_set : {x : V // S.Q x = 0} ≃
              {p : (ZMod 2 × ZMod 2) × U // qP p.1 = SU.Q p.2} := by
            refine Equiv.subtypeEquiv (splitEquiv S hvf).symm ?_
            intro x
            let p := (splitEquiv S hvf).symm x
            have hx : p.1.1 • v + p.1.2 • f + p.2.1 = x := (splitEquiv S hvf).right_inv x
            change S.Q x = 0 ↔ qP p.1 = SU.Q p.2
            conv_lhs => rw [← hx]
            rw [Q_split_apply S p.1.1 p.1.2 p.2, hvf, mul_one]
            dsimp [qP, SU, perpQuadSymp]
            rcases zmod2_eq_zero_or_one (S.Q p.2.1) with hq2 | hq2 <;>
              rcases zmod2_eq_zero_or_one (p.1.1 * S.Q v + p.1.2 * S.Q f + p.1.1 * p.1.2) with hq1 | hq1 <;>
              all_goals (simp [hq2, hq1]; try decide)
          have hpart_P :
              (Nat.card {ab : ZMod 2 × ZMod 2 // qP ab = 0} : ℤ) -
                (Nat.card {ab : ZMod 2 × ZMod 2 // qP ab = 1} : ℤ) = 2 := by
            dsimp [qP]
            rw [hvQ]
            rcases zmod2_eq_zero_or_one (S.Q f) with hqf | hqf <;> simp [hqf] <;> decide
          have hpart_P_sum :
              (Nat.card {ab : ZMod 2 × ZMod 2 // qP ab = 0} : ℤ) +
                (Nat.card {ab : ZMod 2 × ZMod 2 // qP ab = 1} : ℤ) = 4 := by
            have heq : (ZMod 2 × ZMod 2) ≃
                ({ab : ZMod 2 × ZMod 2 // qP ab = 0} ⊕ {ab : ZMod 2 × ZMod 2 // qP ab = 1}) :=
              { toFun := fun ab => if h : qP ab = 0 then Sum.inl ⟨ab, h⟩ else Sum.inr ⟨ab,
                  (zmod2_eq_zero_or_one (qP ab)).resolve_left h⟩
                invFun := Sum.elim Subtype.val Subtype.val
                left_inv := fun ab => by by_cases h : qP ab = 0 <;> simp [h]
                right_inv := by
                  rintro (⟨ab, h⟩ | ⟨ab, h⟩)
                  · simp [h]
                  · have hne : qP ab ≠ 0 := by rw [h]; decide
                    simp [hne] }
            have hc := Nat.card_congr heq
            rw [Nat.card_sum, Nat.card_prod, card_zmod2] at hc
            omega
          have heq_split_zero : {p : (ZMod 2 × ZMod 2) × U // qP p.1 = SU.Q p.2} ≃
              ({ab : ZMod 2 × ZMod 2 // qP ab = 0} × {y : U // SU.Q y = 0}) ⊕
                ({ab : ZMod 2 × ZMod 2 // qP ab = 1} × {y : U // SU.Q y = 1}) :=
            { toFun := fun p => if h : SU.Q p.1.2 = 0 then
                Sum.inl (⟨p.1.1, p.2.trans h⟩, ⟨p.1.2, h⟩)
              else
                have h1 : SU.Q p.1.2 = 1 := (zmod2_eq_zero_or_one _).resolve_left h
                Sum.inr (⟨p.1.1, p.2.trans h1⟩, ⟨p.1.2, h1⟩)
              invFun := Sum.elim
                (fun p => ⟨(p.1.1, p.2.1), p.1.2.trans p.2.2.symm⟩)
                (fun p => ⟨(p.1.1, p.2.1), p.1.2.trans p.2.2.symm⟩)
              left_inv := fun ⟨⟨ab, y⟩, h⟩ => by by_cases hy : SU.Q y = 0 <;> simp [hy]
              right_inv := by
                rintro (⟨⟨ab, hab⟩, ⟨y, hy⟩⟩ | ⟨⟨ab, hab⟩, ⟨y, hy⟩⟩)
                · simp [hy]
                · have hne : SU.Q y ≠ 0 := by rw [hy]; decide
                  simp [hne] }
          have hcard_split := Nat.card_congr heq_split_zero
          rw [Nat.card_sum, Nat.card_prod, Nat.card_prod] at hcard_split
          have hpart_U_sum :
              (Nat.card {y : U // SU.Q y = 0} : ℤ) + (Nat.card {y : U // SU.Q y = 1} : ℤ) =
                (2 : ℤ) ^ (2 * m) := by
            have heq : U ≃ ({y : U // SU.Q y = 0} ⊕ {y : U // SU.Q y = 1}) :=
              { toFun := fun y => if h : SU.Q y = 0 then Sum.inl ⟨y, h⟩ else Sum.inr ⟨y,
                  (zmod2_eq_zero_or_one (SU.Q y)).resolve_left h⟩
                invFun := Sum.elim Subtype.val Subtype.val
                left_inv := fun y => by by_cases h : SU.Q y = 0 <;> simp [h]
                right_inv := by
                  rintro (⟨y, h⟩ | ⟨y, h⟩)
                  · simp [h]
                  · have hne : SU.Q y ≠ 0 := by rw [h]; decide
                    simp [hne] }
            have hc := Nat.card_congr heq
            rw [Nat.card_sum, hUcard] at hc
            exact_mod_cast hc.symm
          have hS_eq : (Nat.card {x : V // S.Q x = 0} : ℤ) =
              (Nat.card {ab : ZMod 2 × ZMod 2 // qP ab = 0} : ℤ) * (Nat.card {y : U // SU.Q y = 0} : ℤ) +
              (Nat.card {ab : ZMod 2 × ZMod 2 // qP ab = 1} : ℤ) * (Nat.card {y : U // SU.Q y = 1} : ℤ) := by
            rw [Nat.card_congr heq_set, hcard_split]; push_cast; rfl
          have hSU_diff : (Nat.card {y : U // SU.Q y = 0} : ℤ) - (Nat.card {y : U // SU.Q y = 1} : ℤ) =
              εU * (2 : ℤ) ^ m := by linarith
          have h2S : 2 * (Nat.card {x : V // S.Q x = 0} : ℤ) - (2 : ℤ) ^ (2 * (m + 1)) =
              2 * (εU * (2 : ℤ) ^ m) := by
            have h4 : (2 : ℤ) ^ (2 * (m + 1)) = 4 * (2 : ℤ) ^ (2 * m) := by
              rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; ring
            calc 2 * (Nat.card {x : V // S.Q x = 0} : ℤ) - (2 : ℤ) ^ (2 * (m + 1))
                = ((Nat.card {ab : ZMod 2 × ZMod 2 // qP ab = 0} : ℤ) -
                    (Nat.card {ab : ZMod 2 × ZMod 2 // qP ab = 1} : ℤ)) *
                  ((Nat.card {y : U // SU.Q y = 0} : ℤ) - (Nat.card {y : U // SU.Q y = 1} : ℤ)) := by
                  rw [hS_eq, h4, ← hpart_P_sum, ← hpart_U_sum]; ring
              _ = 2 * (εU * (2 : ℤ) ^ m) := by rw [hpart_P, hSU_diff]
          have heq_m : εU * (2 : ℤ) ^ (m + 1) = ε * (2 : ℤ) ^ (m + 1) := by
            rw [pow_succ] at hS_cnt ⊢
            linarith
          have h2pos : (0 : ℤ) < (2 : ℤ) ^ (m + 1) := by positivity
          exact mul_right_cancel₀ h2pos.ne' heq_m
        subst hε_eq
        let TSU := {W' : Submodule (ZMod 2) U //
          (∀ y ∈ W', SU.Q y = 0) ∧ Module.finrank (ZMod 2) W' = d}
        have heq_W : {W : TS // v ∈ W.1} ≃ TSU := by
          refine
            { toFun := fun ⟨W, hvW⟩ => ⟨W.1.comap U.subtype, fun y hy => W.2.1 y.1 hy, ?_⟩
              invFun := fun W' =>
                ⟨⟨Submodule.span (ZMod 2) {v} ⊔ W'.1.map U.subtype, ?_, ?_⟩, ?_⟩
              left_inv := ?_
              right_inv := ?_ }
          · let W' := W.1.comap U.subtype
            have hW_iso : W.1 ≃ (ZMod 2 × W') :=
              { toFun := fun w =>
                  (S.ω f w.1, ⟨⟨w.1 + S.ω f w.1 • v, by
                    refine ⟨?_, ?_⟩
                    · have hω : S.ω v w.1 = 0 := by
                        have hsum : w.1 + v ∈ W.1 := W.1.add_mem w.2 hvW
                        have hq1 : S.Q (w.1 + v) = 0 := W.2.1 _ hsum
                        have hq2 : S.Q w.1 = 0 := W.2.1 _ w.2
                        rw [S.ω_symm]
                        dsimp [QuadSymp.ω]
                        rw [hq1, hq2, hvQ, zero_add, zero_add]
                      rw [S.ω_add_right, S.ω_smul_right, S.ω_self, mul_zero, add_zero, hω]
                    · rw [S.ω_add_right, S.ω_smul_right, S.ω_symm f v, hvf, mul_one,
                        zmod2_add_self]⟩, W.1.add_mem w.2 (W.1.smul_mem _ hvW)⟩)
                invFun := fun ⟨a, ⟨y, hy⟩⟩ => ⟨a • v + y.1, W.1.add_mem (W.1.smul_mem a hvW) hy⟩
                left_inv := fun ⟨w, hw⟩ => by
                  apply Subtype.ext
                  calc S.ω f w • v + (w + S.ω f w • v)
                      = (S.ω f w • v + S.ω f w • v) + w := by abel
                    _ = 0 + w := by rw [zmod2_mod_add_self]
                    _ = w := zero_add w
                right_inv := fun ⟨a, ⟨y, hy⟩⟩ => by
                  apply Prod.ext
                  · have hf' : S.ω f (a • v + y.1) = a := by
                      rw [S.ω_add_right, S.ω_smul_right, S.ω_symm f v, hvf, y.2.2, mul_one, add_zero]
                    exact hf'
                  · apply Subtype.ext; apply Subtype.ext
                    have hf' : S.ω f (a • v + y.1) = a := by
                      rw [S.ω_add_right, S.ω_smul_right, S.ω_symm f v, hvf, y.2.2, mul_one, add_zero]
                    dsimp only
                    rw [hf']
                    calc a • v + y.1 + a • v = (a • v + a • v) + y.1 := by abel
                      _ = y.1 := by rw [zmod2_mod_add_self, zero_add] }
            have hc := Nat.card_congr hW_iso
            rw [Nat.card_prod, card_zmod2, card_zmod2_space W.1, card_zmod2_space W', W.2.2] at hc
            have hpow_eq : 2 ^ (d + 1) = 2 ^ (1 + Module.finrank (ZMod 2) W') := by
              rw [pow_add 2 1, pow_one]; exact hc
            have hinj := Nat.pow_right_injective (by decide : 1 < 2) hpow_eq
            dsimp only [W'] at hinj
            omega
          · intro x hx
            rw [Submodule.mem_sup] at hx
            obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := hx
            rw [Submodule.mem_span_singleton] at hx₁
            rw [Submodule.mem_map] at hx₂
            obtain ⟨a, rfl⟩ := hx₁
            obtain ⟨y, hy, rfl⟩ := hx₂
            have hω : S.ω (a • v) (U.subtype y) = 0 := by
              rw [S.ω_smul_left]
              exact mul_eq_zero_of_right a y.2.1
            have hQy : S.Q (U.subtype y) = 0 := W'.2.1 y hy
            rw [S.Q_add, S.Q_smul, hvQ, mul_zero, hQy, zero_add, zero_add]
            exact hω
          · let W_tot := Submodule.span (ZMod 2) {v} ⊔ W'.1.map U.subtype
            have hW_iso : W_tot ≃ (ZMod 2 × W'.1) :=
              { toFun := fun w =>
                  (S.ω f w.1, ⟨⟨w.1 + S.ω f w.1 • v, by
                    have hw := w.2
                    rw [Submodule.mem_sup] at hw
                    obtain ⟨x₁, hx₁, x₂, hx₂, hsum⟩ := hw
                    rw [Submodule.mem_span_singleton] at hx₁
                    rw [Submodule.mem_map] at hx₂
                    obtain ⟨a, rfl⟩ := hx₁
                    obtain ⟨y, hy, rfl⟩ := hx₂
                    have ha : S.ω f (a • v + y.1) = a := by
                      rw [S.ω_add_right, S.ω_smul_right, S.ω_symm f v, hvf, y.2.2, mul_one, add_zero]
                    have heq : w.1 + S.ω f w.1 • v = y.1 := by
                      dsimp only [Submodule.coe_subtype] at hsum ⊢
                      rw [← hsum, ha]
                      calc a • v + y.1 + a • v = (a • v + a • v) + y.1 := by abel
                        _ = y.1 := by rw [zmod2_mod_add_self, zero_add]
                    rw [heq]; exact y.2⟩, by
                    have hw := w.2
                    rw [Submodule.mem_sup] at hw
                    obtain ⟨x₁, hx₁, x₂, hx₂, hsum⟩ := hw
                    rw [Submodule.mem_span_singleton] at hx₁
                    rw [Submodule.mem_map] at hx₂
                    obtain ⟨a, rfl⟩ := hx₁
                    obtain ⟨y, hy, rfl⟩ := hx₂
                    have ha : S.ω f (a • v + y.1) = a := by
                      rw [S.ω_add_right, S.ω_smul_right, S.ω_symm f v, hvf, y.2.2, mul_one, add_zero]
                    have heq : w.1 + S.ω f w.1 • v = y.1 := by
                      dsimp only [Submodule.coe_subtype] at hsum ⊢
                      rw [← hsum, ha]
                      calc a • v + y.1 + a • v = (a • v + a • v) + y.1 := by abel
                        _ = y.1 := by rw [zmod2_mod_add_self, zero_add]
                    have heq' : (⟨w.1 + S.ω f w.1 • v, by rw [heq]; exact y.2⟩ : U) = y :=
                      Subtype.ext heq
                    exact heq' ▸ hy⟩)
                invFun := fun ⟨a, ⟨y, hy⟩⟩ =>
                  ⟨a • v + y.1, Submodule.add_mem _
                    (Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨a, rfl⟩))
                    (Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨y, hy, rfl⟩))⟩
                left_inv := fun ⟨w, hw⟩ => by
                  apply Subtype.ext
                  calc S.ω f w • v + (w + S.ω f w • v)
                      = (S.ω f w • v + S.ω f w • v) + w := by abel
                    _ = w := by rw [zmod2_mod_add_self, zero_add]
                right_inv := fun ⟨a, ⟨y, hy⟩⟩ => by
                  apply Prod.ext
                  · have ha : S.ω f (a • v + y.1) = a := by
                      rw [S.ω_add_right, S.ω_smul_right, S.ω_symm f v, hvf, y.2.2, mul_one, add_zero]
                    exact ha
                  · apply Subtype.ext; apply Subtype.ext
                    have ha : S.ω f (a • v + y.1) = a := by
                      rw [S.ω_add_right, S.ω_smul_right, S.ω_symm f v, hvf, y.2.2, mul_one, add_zero]
                    dsimp only
                    rw [ha]
                    calc a • v + y.1 + a • v = (a • v + a • v) + y.1 := by abel
                      _ = y.1 := by rw [zmod2_mod_add_self, zero_add] }
            have hc := Nat.card_congr hW_iso
            rw [Nat.card_prod, card_zmod2, card_zmod2_space W_tot, card_zmod2_space W'.1, W'.2.2] at hc
            have hpow_eq : 2 ^ Module.finrank (ZMod 2) W_tot = 2 ^ (d + 1) := by
              rw [hc, pow_succ, mul_comm]
            exact Nat.pow_right_injective (by decide : 1 < 2) hpow_eq
          · exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self v)
          · intro ⟨W, hvW⟩
            apply Subtype.ext; apply Subtype.ext
            ext w
            rw [Submodule.mem_sup]
            constructor
            · rintro ⟨x₁, hx₁, x₂, hx₂, rfl⟩
              rw [Submodule.mem_span_singleton] at hx₁
              rw [Submodule.mem_map] at hx₂
              obtain ⟨a, rfl⟩ := hx₁
              obtain ⟨y, hy, rfl⟩ := hx₂
              exact W.1.add_mem (W.1.smul_mem a hvW) hy
            · intro hw
              refine ⟨S.ω f w • v, Submodule.mem_span_singleton.mpr ⟨S.ω f w, rfl⟩,
                w + S.ω f w • v, ?_, ?_⟩
              · have hyU : w + S.ω f w • v ∈ U := by
                  refine ⟨?_, ?_⟩
                  · have hω : S.ω v w = 0 := by
                      have hsum : w + v ∈ W.1 := W.1.add_mem hw hvW
                      have hq1 : S.Q (w + v) = 0 := W.2.1 _ hsum
                      have hq2 : S.Q w = 0 := W.2.1 _ hw
                      rw [S.ω_symm]; dsimp [QuadSymp.ω]; rw [hq1, hq2, hvQ, zero_add, zero_add]
                    rw [S.ω_add_right, S.ω_smul_right, S.ω_self, mul_zero, add_zero, hω]
                  · rw [S.ω_add_right, S.ω_smul_right, S.ω_symm f v, hvf, mul_one, zmod2_add_self]
                refine Submodule.mem_map.mpr ⟨⟨w + S.ω f w • v, hyU⟩, ?_, rfl⟩
                exact W.1.add_mem hw (W.1.smul_mem _ hvW)
              · calc S.ω f w • v + (w + S.ω f w • v)
                    = (S.ω f w • v + S.ω f w • v) + w := by abel
                  _ = w := by rw [zmod2_mod_add_self, zero_add]
          · intro W'
            apply Subtype.ext
            ext y
            simp only [Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_sup,
              Submodule.mem_span_singleton, Submodule.mem_map]
            constructor
            · rintro ⟨x₁, ⟨a, rfl⟩, x₂, ⟨y₂, hy₂, rfl⟩, hsum⟩
              have ha0 : a = 0 := by
                have h1 := congrArg (S.ω f) hsum
                rw [S.ω_add_right, S.ω_smul_right, S.ω_symm f v, hvf, y₂.2.2, y.2.2,
                  mul_one, add_zero] at h1
                exact h1
              subst ha0
              simp only [zero_smul, zero_add] at hsum
              exact Subtype.ext hsum.symm ▸ hy₂
            · intro hy
              exact ⟨0, ⟨0, zero_smul _ _⟩, y.1, ⟨y, hy, rfl⟩, zero_add y.1⟩
        rw [Nat.card_congr heq_W]
        exact card_totally_singular d m U SU εU (by omega) hUcard hεU_pm hεU
      have hcard_v_side :
          (Nat.card Pairs : ℤ) * ∏ i ∈ Finset.range d, ((2 : ℤ) ^ (d - i) - 1) =
            (Nat.card Sing0 : ℤ) *
              ∏ i ∈ Finset.range d, ((2 : ℤ) ^ (m - i) - ε) * ((2 : ℤ) ^ (m - 1 - i) + ε) := by
        let : Fintype Sing0 := Fintype.ofFinite Sing0
        let : ∀ v : Sing0, Fintype {W : TS // v.1 ∈ W.1} := fun _ => Fintype.ofFinite _
        have heq_pairs_v : Pairs ≃ Σ v : Sing0, {W : TS // v.1 ∈ W.1} :=
          { toFun := fun ⟨⟨v, W⟩, hvW⟩ => ⟨v, ⟨W, hvW⟩⟩
            invFun := fun ⟨v, ⟨W, hvW⟩⟩ => ⟨⟨v, W⟩, hvW⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
        have hc := Nat.card_congr heq_pairs_v
        rw [Nat.card_sigma] at hc
        have hsum_eq : ((∑ v : Sing0, Nat.card {W : TS // v.1 ∈ W.1} : ℕ) : ℤ) *
            ∏ i ∈ Finset.range d, ((2 : ℤ) ^ (d - i) - 1) =
            ∑ v : Sing0, ((Nat.card {W : TS // v.1 ∈ W.1} : ℤ) *
              ∏ i ∈ Finset.range d, ((2 : ℤ) ^ (d - i) - 1)) := by
          push_cast; rw [Finset.sum_mul]
        rw [hc, hsum_eq]
        have hconst : ∀ v ∈ (Finset.univ : Finset Sing0),
            (Nat.card {W : TS // v.1 ∈ W.1} : ℤ) * ∏ i ∈ Finset.range d, ((2 : ℤ) ^ (d - i) - 1) =
              ∏ i ∈ Finset.range d, ((2 : ℤ) ^ (m - i) - ε) * ((2 : ℤ) ^ (m - 1 - i) + ε) :=
          fun v _ => hfib_v v
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Nat.card_eq_fintype_card]
      rw [prod_shift_eq m d ε, ← hSing0_card, ← hcard_v_side, hcard_W_side, mul_assoc]
      congr 1
      rw [Finset.prod_range_succ']
      simp only [Nat.sub_zero, mul_comm]
      apply congrArg (((2 : ℤ) ^ (d + 1) - 1) * ·)
      apply Finset.prod_congr rfl
      intro i _
      have hi : d + 1 - (i + 1) = d - i := by omega
      rw [hi]

private lemma center_two_dichotomy {G : Type} [Group G] [Fintype G]
    (hcardZ : Nat.card (Subgroup.center G) = 2) :
    ∃ z₀ : G, z₀ ∈ Subgroup.center G ∧ z₀ ≠ 1 ∧ z₀ ^ 2 = 1 ∧
      ∀ c ∈ Subgroup.center G, c = 1 ∨ c = z₀ := by
  have : Nontrivial (Subgroup.center G) :=
    nontrivial_of_one_lt_card (by rw [hcardZ]; decide)
  obtain ⟨z, hz⟩ := exists_ne (1 : Subgroup.center G)
  have hz0 : z.1 ≠ 1 := fun h => hz (Subtype.ext h)
  let : Fintype (Subgroup.center G) := Fintype.ofFinite _
  let : DecidableEq (Subgroup.center G) := Classical.decEq _
  have hz_sq : z.1 ^ 2 = 1 := by
    have hpow : z ^ Fintype.card (Subgroup.center G) = 1 := pow_card_eq_one
    rw [← Nat.card_eq_fintype_card, hcardZ] at hpow
    exact congrArg Subtype.val hpow
  refine ⟨z.1, z.2, hz0, hz_sq, fun c hc => ?_⟩
  by_cases hc1 : c = 1
  · exact Or.inl hc1
  · right
    have h2 : Fintype.card (Subgroup.center G) = 2 := by rw [← Nat.card_eq_fintype_card, hcardZ]
    have huniv : ({1, z} : Finset (Subgroup.center G)) = Finset.univ :=
      Finset.eq_univ_of_card ({1, z} : Finset (Subgroup.center G)) (by rw [Finset.card_pair hz.symm, h2])
    have hmem : (⟨c, hc⟩ : Subgroup.center G) ∈ ({1, z} : Finset (Subgroup.center G)) := by
      rw [huniv]; exact Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hmem
    rcases hmem with h1 | h2
    · exact absurd h1 hc1
    · exact h2

private lemma commutator_eq_swap_sq {G : Type} [Group G] [Fintype G]
    (hcomm : commutator G = Subgroup.center G) (hcardZ : Nat.card (Subgroup.center G) = 2)
    (g h : G) :
    ⁅g, h⁆ ∈ Subgroup.center G ∧ ⁅h, g⁆ = ⁅g, h⁆ ∧ (g * h) ^ 2 = g ^ 2 * h ^ 2 * ⁅g, h⁆ := by
  have hmem1 : ⁅g, h⁆ ∈ Subgroup.center G := by
    rw [← hcomm, commutator_def, Subgroup.commutator_def]
    exact Subgroup.subset_closure ⟨g, trivial, h, trivial, rfl⟩
  have hmem2 : ⁅h, g⁆ ∈ Subgroup.center G := by
    rw [← hcomm, commutator_def, Subgroup.commutator_def]
    exact Subgroup.subset_closure ⟨h, trivial, g, trivial, rfl⟩
  obtain ⟨z₀, _, _, hz₀_sq, hdic⟩ := center_two_dichotomy hcardZ
  have hord2 : ∀ c ∈ Subgroup.center G, c ^ 2 = 1 := fun c hc => by
    rcases hdic c hc with rfl | rfl
    · exact one_pow 2
    · exact hz₀_sq
  have hinv_eq : ∀ c ∈ Subgroup.center G, c⁻¹ = c := fun c hc => by
    rw [inv_eq_iff_mul_eq_one, ← sq]
    exact hord2 c hc
  have hswap : ⁅h, g⁆ = ⁅g, h⁆ := by
    have h1 : ⁅h, g⁆ = ⁅g, h⁆⁻¹ := by
      simp only [commutatorElement_def, mul_inv_rev, inv_inv, mul_assoc]
    rw [h1, hinv_eq _ hmem1]
  have hgh_comm : g * h = ⁅g, h⁆ * h * g := by
    simp only [commutatorElement_def, mul_assoc, inv_mul_cancel, mul_one]
  have hcen_comm : ∀ x : G, ⁅g, h⁆ * x = x * ⁅g, h⁆ :=
    fun x => (Subgroup.mem_center_iff.mp hmem1 x).symm
  have hsq : (g * h) ^ 2 = g ^ 2 * h ^ 2 * ⁅g, h⁆ := by
    calc (g * h) ^ 2 = (g * h) * (g * h) := sq (g * h)
      _ = g * (h * g) * h := by group
      _ = g * (⁅h, g⁆ * g * h) * h := by
          have hg' : h * g = ⁅h, g⁆ * g * h := by
            simp only [commutatorElement_def, mul_assoc, inv_mul_cancel, mul_one]
          rw [hg']
      _ = g * (⁅g, h⁆ * g * h) * h := by rw [hswap]
      _ = (g * ⁅g, h⁆) * g * (h * h) := by group
      _ = (⁅g, h⁆ * g) * g * (h * h) := by rw [← hcen_comm g]
      _ = ⁅g, h⁆ * (g ^ 2 * h ^ 2) := by rw [sq g, sq h]; group
      _ = g ^ 2 * h ^ 2 * ⁅g, h⁆ := by
          rw [hcen_comm (g ^ 2 * h ^ 2)]
  exact ⟨hmem1, hswap, hsq⟩

private lemma commutator_mul_left {G : Type} [Group G]
    (hcomm : commutator G = Subgroup.center G) (g₁ g₂ h : G) :
    ⁅g₁ * g₂, h⁆ = ⁅g₁, h⁆ * ⁅g₂, h⁆ := by
  have h2 : ⁅g₂, h⁆ ∈ Subgroup.center G := by
    rw [← hcomm, commutator_def, Subgroup.commutator_def]
    exact Subgroup.subset_closure ⟨g₂, trivial, h, trivial, rfl⟩
  have hc : g₁ * ⁅g₂, h⁆ * g₁⁻¹ = ⁅g₂, h⁆ := by
    have := (Subgroup.mem_center_iff.mp h2 g₁).symm
    rw [← this, mul_inv_cancel_right]
  calc ⁅g₁ * g₂, h⁆ = (g₁ * g₂) * h * (g₁ * g₂)⁻¹ * h⁻¹ := commutatorElement_def _ _
    _ = g₁ * (g₂ * h * g₂⁻¹ * h⁻¹) * (h * g₁⁻¹ * h⁻¹) := by group
    _ = g₁ * ⁅g₂, h⁆ * g₁⁻¹ * (g₁ * h * g₁⁻¹ * h⁻¹) := by group
    _ = ⁅g₂, h⁆ * ⁅g₁, h⁆ := by rw [hc, ← commutatorElement_def]
    _ = ⁅g₁, h⁆ * ⁅g₂, h⁆ := (Subgroup.mem_center_iff.mp h2 ⁅g₁, h⁆).symm

private lemma mo311654_main_aux : type_of% @OMA.S_mo_311654.main := by
  intro G _ _ n ⟨hn, hcardG, hcardZ, hcomm, hsqZ⟩
  classical
  let Z := Subgroup.center G
  have hZ_normal : Z.Normal := inferInstance
  have hquot_comm : ∀ x y : G ⧸ Z, x * y = y * x := by
    intro x y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    have heq : (g * h)⁻¹ * (h * g) = ⁅h⁻¹, g⁻¹⁆ := by
      simp only [commutatorElement_def, inv_inv, mul_inv_rev, mul_assoc]
    rw [heq]
    change ⁅h⁻¹, g⁻¹⁆ ∈ Subgroup.center G
    rw [← hcomm, commutator_def, Subgroup.commutator_def]
    exact Subgroup.subset_closure ⟨h⁻¹, trivial, g⁻¹, trivial, rfl⟩
  let instGQ : Group (G ⧸ Z) := inferInstance
  let : CommGroup (G ⧸ Z) := { instGQ with mul_comm := hquot_comm }
  let V := Additive (G ⧸ Z)
  have hV_add_self : ∀ x : V, x + x = 0 := by
    intro x
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective x.toMul
    have hgx : x = Additive.ofMul (QuotientGroup.mk g) := congrArg Additive.ofMul hg.symm
    rw [hgx]
    change Additive.ofMul (QuotientGroup.mk g * QuotientGroup.mk g) = 0
    rw [← QuotientGroup.mk_mul, ← sq, (QuotientGroup.eq_one_iff (g ^ 2)).mpr (hsqZ g)]
    rfl
  let : Module (ZMod 2) V :=
    { smul := fun c x => c.val • x
      one_smul := fun x => by
        change (1 : ZMod 2).val • x = x
        exact one_smul ℕ x
      mul_smul := fun a b x => by
        fin_cases a <;> fin_cases b
        · change (0 : ℕ) • x = (0 : ℕ) • ((0 : ℕ) • x); simp
        · change (0 : ℕ) • x = (0 : ℕ) • ((1 : ℕ) • x); simp
        · change (0 : ℕ) • x = (1 : ℕ) • ((0 : ℕ) • x); simp
        · change (1 : ℕ) • x = (1 : ℕ) • ((1 : ℕ) • x); simp
      smul_zero := fun a => by
        change a.val • (0 : V) = 0
        exact nsmul_zero a.val
      smul_add := fun a x y => by
        change a.val • (x + y) = a.val • x + a.val • y
        exact nsmul_add x y a.val
      add_smul := fun a b x => by
        fin_cases a <;> fin_cases b
        · change (0 : ℕ) • x = (0 : ℕ) • x + (0 : ℕ) • x; simp
        · change (1 : ℕ) • x = (0 : ℕ) • x + (1 : ℕ) • x; simp
        · change (1 : ℕ) • x = (1 : ℕ) • x + (0 : ℕ) • x; simp
        · change (0 : ℕ) • x = (1 : ℕ) • x + (1 : ℕ) • x
          simp [hV_add_self]
      zero_smul := fun x => by
        change (0 : ℕ) • x = 0
        exact zero_smul ℕ x }
  have hV_card : Nat.card V = 2 ^ (2 * n) := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
    have hGcard' : Nat.card G = 2 ^ (2 * n + 1) := by rw [Nat.card_eq_fintype_card, hcardG]
    rw [hGcard', hcardZ] at hmul
    have h2 : 2 ^ (2 * n + 1) = 2 ^ (2 * n) * 2 := by rw [pow_succ]
    have hV1 : Nat.card V = Nat.card (G ⧸ Z) := Nat.card_congr Additive.toMul
    omega
  obtain ⟨z₀, hz₀_mem, hz₀_ne, hz₀_sq, hz₀_dic⟩ := center_two_dichotomy hcardZ
  let toZ2 : G → ZMod 2 := fun g => if g = 1 then 0 else 1
  have htoZ2_mul : ∀ c₁ c₂ : G, c₁ ∈ Z → c₂ ∈ Z → toZ2 (c₁ * c₂) = toZ2 c₁ + toZ2 c₂ := by
    intro c₁ c₂ hc₁ hc₂
    rcases hz₀_dic c₁ hc₁ with rfl | rfl <;> rcases hz₀_dic c₂ hc₂ with rfl | rfl
    · simp [toZ2]
    · simp [toZ2, hz₀_ne]
    · simp [toZ2, hz₀_ne]
    · rw [← sq, hz₀_sq]
      simp [toZ2, hz₀_ne]
      rfl
  have hout_mk : ∀ q : G ⧸ Z, QuotientGroup.mk (Quotient.out q) = q :=
    fun q => Quotient.out_eq q
  let Q : V → ZMod 2 := fun v => toZ2 ((Quotient.out v.toMul) ^ 2)
  have hQ_mk : ∀ g : G, Q (Additive.ofMul (QuotientGroup.mk g)) = toZ2 (g ^ 2) := by
    intro g
    dsimp [Q]
    let qg : G ⧸ Z := QuotientGroup.mk g
    have hq : QuotientGroup.mk (Quotient.out qg) = qg := hout_mk qg
    have hc : ∃ c ∈ Z, Quotient.out qg = g * c := by
      have hdiv : g⁻¹ * Quotient.out qg ∈ Z :=
        (QuotientGroup.eq_one_iff (N := Z) _).mp
          (by rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hq, inv_mul_cancel])
      exact ⟨g⁻¹ * Quotient.out qg, hdiv, by group⟩
    obtain ⟨c, hc, hgc⟩ := hc
    have hsq_eq : (Quotient.out qg) ^ 2 = g ^ 2 := by
      rw [hgc]
      have hcomm_c : g * c = c * g := Subgroup.mem_center_iff.mp hc g
      have hc2 : c ^ 2 = 1 := by
        rcases hz₀_dic c hc with rfl | rfl <;> simp [hz₀_sq]
      calc (g * c) ^ 2 = g * c * (g * c) := sq (g * c)
        _ = g * (c * g) * c := by group
        _ = g * (g * c) * c := by rw [hcomm_c]
        _ = g ^ 2 * c ^ 2 := by rw [sq, sq]; group
        _ = g ^ 2 := by rw [hc2, mul_one]
    rw [hsq_eq]
  have hω_comm : ∀ g h : G,
      Q (Additive.ofMul (QuotientGroup.mk g) + Additive.ofMul (QuotientGroup.mk h)) +
        Q (Additive.ofMul (QuotientGroup.mk g)) + Q (Additive.ofMul (QuotientGroup.mk h)) =
      toZ2 ⁅g, h⁆ := by
    intro g h
    have hadd : (Additive.ofMul (QuotientGroup.mk g : G ⧸ Z) : V) +
        (Additive.ofMul (QuotientGroup.mk h : G ⧸ Z) : V) =
        (Additive.ofMul (QuotientGroup.mk (g * h) : G ⧸ Z) : V) := by
      rw [QuotientGroup.mk_mul, ofMul_mul]
    rw [hadd, hQ_mk, hQ_mk, hQ_mk]
    obtain ⟨hmem, _, hsq_gh⟩ := commutator_eq_swap_sq hcomm hcardZ g h
    rw [hsq_gh, htoZ2_mul _ _ (mul_mem (hsqZ g) (hsqZ h)) hmem, htoZ2_mul _ _ (hsqZ g) (hsqZ h)]
    calc toZ2 (g ^ 2) + toZ2 (h ^ 2) + toZ2 ⁅g, h⁆ + toZ2 (g ^ 2) + toZ2 (h ^ 2)
        = (toZ2 (g ^ 2) + toZ2 (g ^ 2)) + (toZ2 (h ^ 2) + toZ2 (h ^ 2)) + toZ2 ⁅g, h⁆ := by ring
      _ = toZ2 ⁅g, h⁆ := by rw [zmod2_add_self, zmod2_add_self, zero_add, zero_add]
  have hS_Q0 : Q 0 = 0 := by
    have h0 : (0 : V) = Additive.ofMul (QuotientGroup.mk (1 : G)) := rfl
    rw [h0, hQ_mk, one_pow]
    simp [toZ2]
  have hS_ω_add : ∀ u₁ u₂ v : V,
      Q (u₁ + u₂ + v) + Q (u₁ + u₂) + Q v =
        (Q (u₁ + v) + Q u₁ + Q v) + (Q (u₂ + v) + Q u₂ + Q v) := by
    intro u₁ u₂ v
    obtain ⟨g₁, hg₁⟩ := QuotientGroup.mk_surjective u₁.toMul
    obtain ⟨g₂, hg₂⟩ := QuotientGroup.mk_surjective u₂.toMul
    obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective v.toMul
    have hu1 : u₁ = Additive.ofMul (QuotientGroup.mk g₁) := congrArg Additive.ofMul hg₁.symm
    have hu2 : u₂ = Additive.ofMul (QuotientGroup.mk g₂) := congrArg Additive.ofMul hg₂.symm
    have hv : v = Additive.ofMul (QuotientGroup.mk h) := congrArg Additive.ofMul hh.symm
    rw [hu1, hu2, hv]
    have hsum : (Additive.ofMul (QuotientGroup.mk g₁ : G ⧸ Z) : V) +
        (Additive.ofMul (QuotientGroup.mk g₂ : G ⧸ Z) : V) =
        (Additive.ofMul (QuotientGroup.mk (g₁ * g₂) : G ⧸ Z) : V) := by
      rw [QuotientGroup.mk_mul, ofMul_mul]
    rw [hsum, hω_comm (g₁ * g₂) h, hω_comm g₁ h, hω_comm g₂ h, commutator_mul_left hcomm]
    have hc1 : ⁅g₁, h⁆ ∈ Z := by
      change ⁅g₁, h⁆ ∈ Subgroup.center G
      rw [← hcomm, commutator_def, Subgroup.commutator_def]
      exact Subgroup.subset_closure ⟨g₁, trivial, h, trivial, rfl⟩
    have hc2 : ⁅g₂, h⁆ ∈ Z := by
      change ⁅g₂, h⁆ ∈ Subgroup.center G
      rw [← hcomm, commutator_def, Subgroup.commutator_def]
      exact Subgroup.subset_closure ⟨g₂, trivial, h, trivial, rfl⟩
    exact htoZ2_mul _ _ hc1 hc2
  have hS_ω_nondeg : ∀ u : V, (∀ v : V, Q (u + v) + Q u + Q v = 0) → u = 0 := by
    intro u hu
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective u.toMul
    have hu' : u = Additive.ofMul (QuotientGroup.mk g) := congrArg Additive.ofMul hg.symm
    rw [hu'] at hu ⊢
    have hcomm_all : ∀ h : G, ⁅g, h⁆ = 1 := by
      intro h
      have h0 := hu (Additive.ofMul (QuotientGroup.mk h))
      rw [hω_comm g h] at h0
      dsimp [toZ2] at h0
      by_contra hne
      rw [if_neg hne] at h0
      exact (by decide : (1 : ZMod 2) ≠ 0) h0
    have hgZ : g ∈ Z := by
      rw [Subgroup.mem_center_iff]
      intro h
      have h1 := hcomm_all h
      simp only [commutatorElement_def] at h1
      calc h * g = (g * h * g⁻¹ * h⁻¹)⁻¹ * (g * h) := by group
        _ = 1⁻¹ * (g * h) := by rw [h1]
        _ = g * h := by simp
    rw [(QuotientGroup.eq_one_iff g).mpr hgZ]
    rfl
  let S : QuadSymp V :=
    { Q := Q
      Q_zero := hS_Q0
      ω_add_left := hS_ω_add
      ω_nondeg := hS_ω_nondeg }
  obtain ⟨ε, hε_pm, hε_cnt⟩ := exists_arf_sign n V S hV_card
  refine ⟨ε, hε_pm, ?_, ?_⟩
  · have heq_inv : {g : G // g ^ 2 = 1} ≃ ({v : V // S.Q v = 0} × Z) :=
      { toFun := fun ⟨g, hg⟩ =>
          let qg : G ⧸ Z := QuotientGroup.mk g
          (⟨Additive.ofMul qg, by
            change S.Q (Additive.ofMul (QuotientGroup.mk g)) = 0
            change Q (Additive.ofMul (QuotientGroup.mk g)) = 0
            rw [hQ_mk, hg]; simp [toZ2]⟩,
           ⟨(Quotient.out qg)⁻¹ * g,
            (QuotientGroup.eq_one_iff (N := Z) _).mp
              (by rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hout_mk qg, inv_mul_cancel])⟩)
        invFun := fun p =>
          ⟨Quotient.out p.1.1.toMul * p.2.1, by
            rcases p with ⟨⟨v, hv⟩, ⟨c, hc⟩⟩
            have hv0 : toZ2 ((Quotient.out v.toMul) ^ 2) = 0 := hv
            have hout2 : (Quotient.out v.toMul) ^ 2 = 1 := by
              dsimp [toZ2] at hv0
              by_contra hne
              rw [if_neg hne] at hv0
              exact (by decide : (1 : ZMod 2) ≠ 0) hv0
            have hc2 : c ^ 2 = 1 := by
              rcases hz₀_dic c hc with rfl | rfl <;> simp [hz₀_sq]
            have hcomm_c : Quotient.out v.toMul * c = c * Quotient.out v.toMul :=
              Subgroup.mem_center_iff.mp hc (Quotient.out v.toMul)
            calc (Quotient.out v.toMul * c) ^ 2
                = Quotient.out v.toMul * c * (Quotient.out v.toMul * c) := sq _
              _ = Quotient.out v.toMul * (c * Quotient.out v.toMul) * c := by group
              _ = Quotient.out v.toMul * (Quotient.out v.toMul * c) * c := by rw [hcomm_c]
              _ = (Quotient.out v.toMul) ^ 2 * c ^ 2 := by rw [sq, sq]; group
              _ = 1 := by rw [hout2, hc2, mul_one]⟩
        left_inv := fun ⟨g, _⟩ => by
          apply Subtype.ext
          change Quotient.out (QuotientGroup.mk g) * ((Quotient.out (QuotientGroup.mk g))⁻¹ * g) = g
          exact mul_inv_cancel_left _ g
        right_inv := fun ⟨⟨v, _⟩, ⟨c, hc⟩⟩ => by
          apply Prod.ext
          · apply Subtype.ext
            change Additive.ofMul (QuotientGroup.mk (Quotient.out v.toMul * c)) = v
            rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff c).mpr hc, mul_one, hout_mk v.toMul]
            rfl
          · apply Subtype.ext
            have hmk : QuotientGroup.mk (Quotient.out v.toMul * c) = v.toMul := by
              rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff c).mpr hc, mul_one, hout_mk v.toMul]
            change (Quotient.out (QuotientGroup.mk (Quotient.out v.toMul * c)))⁻¹ *
                (Quotient.out v.toMul * c) = c
            rw [hmk]
            exact inv_mul_cancel_left _ c }
    have hcard_inv := Nat.card_congr heq_inv
    rw [Nat.card_prod, hcardZ] at hcard_inv
    rw [hcard_inv]
    push_cast
    rw [pow_succ, pow_succ]
    linarith
  · intro k hk1 hk2
    let HSet := {H : Subgroup G // Z ≤ H ∧ IsElemAbelianTwo H ∧ Nat.card H = 2 ^ k}
    let WSet := {W : Submodule (ZMod 2) V //
      (∀ v ∈ W, S.Q v = 0) ∧ Module.finrank (ZMod 2) W = k - 1}
    let mapSub (H : Subgroup G) : Submodule (ZMod 2) V :=
      { carrier := {v : V | ∃ g ∈ H, Additive.ofMul (QuotientGroup.mk g) = v}
        zero_mem' := ⟨1, H.one_mem, rfl⟩
        add_mem' := by
          rintro _ _ ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, rfl⟩
          refine ⟨g₁ * g₂, H.mul_mem hg₁ hg₂, ?_⟩
          rw [QuotientGroup.mk_mul, ofMul_mul]
        smul_mem' := by
          rintro c _ ⟨g, hg, rfl⟩
          rcases zmod2_eq_zero_or_one c with rfl | rfl
          · refine ⟨1, H.one_mem, ?_⟩
            rw [zero_smul]; rfl
          · refine ⟨g, hg, ?_⟩
            rw [one_smul] }
    let toFun_H (hH : HSet) : WSet := by
      rcases hH with ⟨H, hZH, hHab, hHcard⟩
      refine ⟨mapSub H, ?_, ?_⟩
      · rintro _ ⟨g, hg, rfl⟩
        change Q (Additive.ofMul (QuotientGroup.mk g)) = 0
        rw [hQ_mk, hHab.2 g hg]
        simp [toZ2]
      · have hH_iso : H ≃ (Z × mapSub H) :=
          { toFun := fun ⟨g, hg⟩ =>
              let qg : G ⧸ Z := QuotientGroup.mk g
              (⟨(Quotient.out qg)⁻¹ * g,
                (QuotientGroup.eq_one_iff (N := Z) _).mp
                  (by rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hout_mk qg, inv_mul_cancel])⟩,
               ⟨Additive.ofMul qg, ⟨g, hg, rfl⟩⟩)
            invFun := fun p =>
              ⟨Quotient.out p.2.1.toMul * p.1.1, by
                rcases p with ⟨⟨c, hc⟩, ⟨v, hv⟩⟩
                obtain ⟨g, hg, hgv⟩ := hv
                let qg : G ⧸ Z := QuotientGroup.mk g
                have hmk : qg = QuotientGroup.mk (Quotient.out v.toMul) := by
                  dsimp [qg]; rw [hout_mk v.toMul, ← hgv]; rfl
                have hdiv : g⁻¹ * Quotient.out v.toMul ∈ Z :=
                  (QuotientGroup.eq_one_iff (N := Z) _).mp
                    (by rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv]; change qg⁻¹ * _ = 1; rw [hmk, inv_mul_cancel])
                have hmem1 : Quotient.out v.toMul ∈ H := by
                  have := H.mul_mem hg (hZH hdiv)
                  simpa using this
                exact H.mul_mem hmem1 (hZH hc)⟩
            left_inv := fun ⟨g, _⟩ => by
              apply Subtype.ext
              change Quotient.out (QuotientGroup.mk g) * ((Quotient.out (QuotientGroup.mk g))⁻¹ * g) = g
              exact mul_inv_cancel_left _ g
            right_inv := fun ⟨⟨c, hc⟩, ⟨v, _⟩⟩ => by
              apply Prod.ext
              · apply Subtype.ext
                have h1 : QuotientGroup.mk (Quotient.out v.toMul * c) = v.toMul := by
                  rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff c).mpr hc, mul_one,
                    hout_mk v.toMul]
                change (Quotient.out (QuotientGroup.mk (Quotient.out v.toMul * c)))⁻¹ *
                    (Quotient.out v.toMul * c) = c
                rw [h1]
                exact inv_mul_cancel_left _ c
              · apply Subtype.ext
                change Additive.ofMul (QuotientGroup.mk (Quotient.out v.toMul * c)) = v
                rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff c).mpr hc, mul_one,
                  hout_mk v.toMul]
                rfl }
        have hc := Nat.card_congr hH_iso
        rw [Nat.card_prod, hcardZ, hHcard, card_zmod2_space] at hc
        have hpow_eq : 2 ^ k = 2 ^ (1 + Module.finrank (ZMod 2) (mapSub H)) := by
          rw [pow_add, pow_one]; exact hc
        have hinj := Nat.pow_right_injective (by decide : 1 < 2) hpow_eq
        omega
    let liftSub (W : Submodule (ZMod 2) V) : Subgroup G :=
      Subgroup.comap (QuotientGroup.mk' Z)
        { carrier := {x : G ⧸ Z | Additive.ofMul x ∈ W}
          one_mem' := W.zero_mem
          mul_mem' := fun hx hy => W.add_mem hx hy
          inv_mem' := fun {x} hx => by
            have hinv : Additive.ofMul x⁻¹ = Additive.ofMul x := by
              change -Additive.ofMul x = Additive.ofMul x
              exact (perpSub_neg_eq (Additive.ofMul x))
            change Additive.ofMul x⁻¹ ∈ W
            rw [hinv]; exact hx }
    let invFun_W (hW : WSet) : HSet :=
      ⟨liftSub hW.1,
       by
         intro g hg
         change Additive.ofMul (QuotientGroup.mk g) ∈ hW.1
         rw [(QuotientGroup.eq_one_iff g).mpr hg]
         exact hW.1.zero_mem,
       ⟨by
         intro ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩
         apply Subtype.ext
         have hv1 : Additive.ofMul (QuotientGroup.mk g₁) ∈ hW.1 := hg₁
         have hv2 : Additive.ofMul (QuotientGroup.mk g₂) ∈ hW.1 := hg₂
         have hv12 : Additive.ofMul (QuotientGroup.mk (g₁ * g₂)) ∈ hW.1 := hW.1.add_mem hv1 hv2
         have hq1 : Q (Additive.ofMul (QuotientGroup.mk g₁)) = 0 := hW.2.1 _ hv1
         have hq2 : Q (Additive.ofMul (QuotientGroup.mk g₂)) = 0 := hW.2.1 _ hv2
         have hq12 : Q (Additive.ofMul (QuotientGroup.mk (g₁ * g₂))) = 0 := hW.2.1 _ hv12
         have hcomm_el : toZ2 ⁅g₁, g₂⁆ = 0 := by
           have hc := hω_comm g₁ g₂
           have hadd : (Additive.ofMul (QuotientGroup.mk g₁ : G ⧸ Z) : V) +
               (Additive.ofMul (QuotientGroup.mk g₂ : G ⧸ Z) : V) =
               (Additive.ofMul (QuotientGroup.mk (g₁ * g₂) : G ⧸ Z) : V) := by
             rw [QuotientGroup.mk_mul, ofMul_mul]
           rw [hadd, hq12, hq1, hq2, zero_add, zero_add] at hc
           exact hc.symm
         have h1 : ⁅g₁, g₂⁆ = 1 := by
           dsimp [toZ2] at hcomm_el
           by_contra hne
           rw [if_neg hne] at hcomm_el
           exact (by decide : (1 : ZMod 2) ≠ 0) hcomm_el
         simp only [commutatorElement_def] at h1
         calc g₁ * g₂ = (g₁ * g₂ * g₁⁻¹ * g₂⁻¹)⁻¹ * g₁ * g₂ := by rw [h1, inv_one, one_mul]
           _ = g₂ * g₁ := by group,
        by
         intro g hg
         have hv : Additive.ofMul (QuotientGroup.mk g) ∈ hW.1 := hg
         have hq : Q (Additive.ofMul (QuotientGroup.mk g)) = 0 := hW.2.1 _ hv
         rw [hQ_mk] at hq
         dsimp [toZ2] at hq
         by_contra hne
         rw [if_neg hne] at hq
         exact (by decide : (1 : ZMod 2) ≠ 0) hq⟩,
       by
         have hH_iso : liftSub hW.1 ≃ (Z × hW.1) :=
           { toFun := fun ⟨g, hg⟩ =>
               let qg : G ⧸ Z := QuotientGroup.mk g
               (⟨(Quotient.out qg)⁻¹ * g,
                 (QuotientGroup.eq_one_iff (N := Z) _).mp
                   (by rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hout_mk qg, inv_mul_cancel])⟩,
                ⟨Additive.ofMul qg, hg⟩)
             invFun := fun p =>
               ⟨Quotient.out p.2.1.toMul * p.1.1, by
                 rcases p with ⟨⟨c, hc⟩, ⟨v, hv⟩⟩
                 change Additive.ofMul (QuotientGroup.mk (Quotient.out v.toMul * c)) ∈ hW.1
                 rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff c).mpr hc, mul_one,
                   hout_mk v.toMul]
                 exact hv⟩
             left_inv := fun ⟨g, _⟩ => by
               apply Subtype.ext
               change Quotient.out (QuotientGroup.mk g) * ((Quotient.out (QuotientGroup.mk g))⁻¹ * g) = g
               exact mul_inv_cancel_left _ g
             right_inv := fun ⟨⟨c, hc⟩, ⟨v, _⟩⟩ => by
               apply Prod.ext
               · apply Subtype.ext
                 have h1 : QuotientGroup.mk (Quotient.out v.toMul * c) = v.toMul := by
                   rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff c).mpr hc, mul_one,
                     hout_mk v.toMul]
                 change (Quotient.out (QuotientGroup.mk (Quotient.out v.toMul * c)))⁻¹ *
                     (Quotient.out v.toMul * c) = c
                 rw [h1]
                 exact inv_mul_cancel_left _ c
               · apply Subtype.ext
                 change Additive.ofMul (QuotientGroup.mk (Quotient.out v.toMul * c)) = v
                 rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff c).mpr hc, mul_one,
                   hout_mk v.toMul]
                 rfl }
         have hc := Nat.card_congr hH_iso
         rw [Nat.card_prod, hcardZ, card_zmod2_space hW.1, hW.2.2] at hc
         rw [hc, ← pow_succ']
         congr 1
         omega⟩
    have heq_sub : HSet ≃ WSet :=
      { toFun := toFun_H
        invFun := invFun_W
        left_inv := by
          intro ⟨H, hZH, _, _⟩
          apply Subtype.ext
          change liftSub (mapSub H) = H
          ext g
          simp only [liftSub, mapSub, Subgroup.mem_comap, QuotientGroup.mk'_apply, Subgroup.mem_mk,
            Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_ofPred_eq, Submodule.mem_mk,
            AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk]
          constructor
          · rintro ⟨g', hg', hgg'⟩
            have hmk : QuotientGroup.mk g' = QuotientGroup.mk g := hgg'
            have hdiv : g'⁻¹ * g ∈ Z :=
              (QuotientGroup.eq_one_iff (N := Z) _).mp
                (by rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hmk, inv_mul_cancel])
            have := H.mul_mem hg' (hZH hdiv)
            simpa using this
          · intro hg
            exact ⟨g, hg, rfl⟩
        right_inv := by
          intro ⟨W, _, _⟩
          apply Subtype.ext
          change mapSub (liftSub W) = W
          ext v
          simp only [mapSub, liftSub, Submodule.mem_mk, AddSubmonoid.mem_mk,
            AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, Subgroup.mem_comap,
            QuotientGroup.mk'_apply, Subgroup.mem_mk, Submonoid.mem_mk, Subsemigroup.mem_mk]
          constructor
          · rintro ⟨g, hg, rfl⟩; exact hg
          · intro hv
            obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective v.toMul
            have hv' : Additive.ofMul (QuotientGroup.mk g) = v := congrArg Additive.ofMul hg
            refine ⟨g, ?_, hv'⟩
            rw [hv']
            exact hv }
    rw [Nat.card_congr heq_sub]
    exact card_totally_singular (k - 1) n V S ε (by omega) hV_card hε_pm hε_cnt

end OMA.Mo311654

theorem OMA.solution : type_of% @OMA.S_mo_311654.main :=
  OMA.Mo311654.mo311654_main_aux
