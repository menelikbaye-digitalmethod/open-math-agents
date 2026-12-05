import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4

/-!
# A descent reduction for the one-unit rank window

Separates Mordell--Weil finite generation, growth of the dyadic Sha layers,
and the comparison of the central order with the growth of the descent counts.
-/

-- Credit: @theopavlove

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R2

/-- Mordell--Weil finite generation over a number field. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], Module.Finite ℤ E.Point

/-- The dyadic layers of Sha eventually grow by at most a factor of two. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ N, ∀ n, N ≤ n → s (n + 1) ≤ 2 * s n

/-- Compare analytic order with the growth of the full descent count, with one
unit of slack on its upper exponent. This does not involve the Mordell--Weil rank. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    let D : ℕ → ℕ := fun n ↦
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
    let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) ∧ -1 ≤ m ∧
      ∃ N, ∀ n, N ≤ n →
        0 < D n * s n ∧
          2 ^ m.toNat * (D n * s n) ≤ D (n + 1) * s (n + 1) ∧
          D (n + 1) * s (n + 1) ≤ 2 ^ (m + 1).toNat * (D n * s n)

-- The generic point-quotient calculation is from the rational BSD R1 reduction by @carterleffen.
lemma range_nsmul_pow_succ_le {A : Type*} [AddCommGroup A] (m n : ℕ) :
    (nsmulAddMonoidHom (α := A) (m ^ (n + 1))).range ≤
      (nsmulAddMonoidHom (α := A) (m ^ n)).range := by
  rintro x ⟨y, rfl⟩
  refine ⟨m • y, ?_⟩
  show m ^ n • m • y = m ^ (n + 1) • y
  rw [pow_succ, mul_smul]

lemma index_range_nsmul_eq {A : Type*} [AddCommGroup A] [Module.Finite ℤ A] (m : ℕ) :
    (nsmulAddMonoidHom (α := A) m).range.index =
      (nsmulAddMonoidHom (α := A) m).range.relIndex (Submodule.torsion ℤ A).toAddSubgroup *
        m ^ Module.finrank ℤ A := by
  set T := Submodule.torsion ℤ A with hT
  have hr : Module.finrank ℤ (A ⧸ T) = Module.finrank ℤ A :=
    finrank_quotient_eq_of_le_torsion (le_refl T)
  have hsurj : Function.Surjective T.mkQ := T.mkQ_surjective
  set H := (nsmulAddMonoidHom (α := A) m).range with hH
  set f : A →+ A ⧸ T := T.mkQ.toAddMonoidHom with hf
  have hmap : H.map f = (nsmulAddMonoidHom (α := A ⧸ T) m).range := by
    ext x
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨f z, (map_nsmul f m z).symm⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := hsurj y
      exact ⟨m • z, ⟨z, rfl⟩, map_nsmul f m z⟩
  have hfree : (H.map f).index = m ^ Module.finrank ℤ A := by
    rw [hmap, AddSubgroup.index_range_nsmul (A ⧸ T) m, hr]
  have hker : f.ker = T.toAddSubgroup := by
    ext x
    simp [hf, AddMonoidHom.mem_ker]
  have hrange : f.range = ⊤ := AddMonoidHom.range_eq_top.mpr hsurj
  have h1 : (H.map f).index = (H ⊔ f.ker).index := by
    rw [AddSubgroup.index_map, hrange, AddSubgroup.index_top, mul_one]
  have h2 : H.relIndex (H ⊔ f.ker) * (H ⊔ f.ker).index = H.index :=
    AddSubgroup.relIndex_mul_index le_sup_left
  have h3 : H.relIndex (H ⊔ f.ker) = H.relIndex f.ker := by
    rw [sup_comm]
    exact AddSubgroup.relIndex_sup_right (K := H) (H := f.ker)
  rw [← h2, h3, ← h1, hfree, hker]

lemma relIndex_torsion_bound {A : Type*} [AddCommGroup A] [Module.Finite ℤ A]
    (H : AddSubgroup A) :
    H.relIndex (Submodule.torsion ℤ A).toAddSubgroup ≠ 0 ∧
      H.relIndex (Submodule.torsion ℤ A).toAddSubgroup ≤
        Nat.card (Submodule.torsion ℤ A).toAddSubgroup := by
  have hfin0 : Finite (Submodule.torsion ℤ A) :=
    Module.finite_of_fg_torsion _ (Submodule.torsion_isTorsion)
  have hfin : Finite (Submodule.torsion ℤ A).toAddSubgroup := hfin0
  have hdvd : H.relIndex (Submodule.torsion ℤ A).toAddSubgroup ∣
      Nat.card (Submodule.torsion ℤ A).toAddSubgroup := AddSubgroup.relIndex_dvd_card _ _
  have hpos : 0 < Nat.card (Submodule.torsion ℤ A).toAddSubgroup := Nat.card_pos
  refine ⟨?_, Nat.le_of_dvd hpos hdvd⟩
  intro h0
  rw [h0, zero_dvd_iff] at hdvd
  exact hpos.ne' hdvd

lemma eventually_const_of_monotone_of_le (τ : ℕ → ℕ) (hmono : Monotone τ) (B : ℕ)
    (hB : ∀ n, τ n ≤ B) : ∃ N, ∀ n, N ≤ n → τ n = τ N := by
  have hbdd : BddAbove (Set.range τ) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hB n
  obtain ⟨N, hN⟩ := Nat.sSup_mem (Set.range_nonempty τ) hbdd
  refine ⟨N, fun n hn ↦ le_antisymm ?_ (hmono hn)⟩
  have hle : τ n ≤ sSup (Set.range τ) := le_csSup hbdd ⟨n, rfl⟩
  exact hle.trans (le_of_eq hN.symm)

lemma card_quotient_range_nsmul_pow_succ {A : Type*} [AddCommGroup A] [Module.Finite ℤ A] :
    ∃ N, ∀ n, N ≤ n →
      Nat.card (A ⧸ (nsmulAddMonoidHom (2 ^ (n + 1)) : A →+ A).range) =
        2 ^ Module.finrank ℤ A * Nat.card (A ⧸ (nsmulAddMonoidHom (2 ^ n) : A →+ A).range) := by
  obtain ⟨N, hN⟩ := eventually_const_of_monotone_of_le
    (fun n ↦ (nsmulAddMonoidHom (α := A) (2 ^ n)).range.relIndex
      (Submodule.torsion ℤ A).toAddSubgroup)
    (monotone_nat_of_le_succ fun n ↦ Nat.le_of_dvd
      (Nat.pos_of_ne_zero (relIndex_torsion_bound _).1)
      (AddSubgroup.relIndex_dvd_of_le_left _ (range_nsmul_pow_succ_le 2 n)))
    (Nat.card (Submodule.torsion ℤ A).toAddSubgroup) (fun n ↦ (relIndex_torsion_bound _).2)
  refine ⟨N, fun n hn ↦ ?_⟩
  have e1 := index_range_nsmul_eq (A := A) (2 ^ (n + 1))
  have e2 := index_range_nsmul_eq (A := A) (2 ^ n)
  rw [hN (n + 1) (by omega)] at e1
  rw [hN n hn] at e2
  show (nsmulAddMonoidHom (α := A) (2 ^ (n + 1))).range.index =
    2 ^ Module.finrank ℤ A * (nsmulAddMonoidHom (α := A) (2 ^ n)).range.index
  rw [e1, e2]
  ring

lemma card_two_torsion_le {A : Type*} [AddCommGroup A] (n : ℕ)
    (hn : Nat.card {x : A // (2 ^ (n + 1) : ℕ) • x = 0} ≠ 0) :
    Nat.card {x : A // (2 ^ n : ℕ) • x = 0} ≤ Nat.card {x : A // (2 ^ (n + 1) : ℕ) • x = 0} := by
  letI := Nat.finite_of_card_ne_zero hn
  let f : {x : A // (2 ^ n : ℕ) • x = 0} → {x : A // (2 ^ (n + 1) : ℕ) • x = 0} :=
    fun x ↦ ⟨x, by rw [pow_succ', mul_smul, x.property, smul_zero]⟩
  refine Nat.card_le_card_of_injective f (fun x y h ↦ Subtype.ext ?_)
  exact congrArg (fun z : {a : A // (2 ^ (n + 1) : ℕ) • a = 0} ↦ z.val) h

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4.H3 := by
  intro h1 h2 h3 K hField hNum hDec E hEll L hL
  letI : Module.Finite ℤ E.Point := h1 K E
  obtain ⟨N₁, hN₁⟩ := card_quotient_range_nsmul_pow_succ (A := E.Point)
  obtain ⟨N₂, hN₂⟩ := h2 K E
  obtain ⟨m, hm, hm₀, N₃, hN₃⟩ := h3 K E L hL
  let n := max N₁ (max N₂ N₃)
  let r := Module.finrank ℤ E.Point
  let D : ℕ → ℕ := fun j ↦
    Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ j) : E.Point →+ E.Point).range)
  let s : ℕ → ℕ := fun j ↦ Nat.card {x : E.tateShafarevich // (2 ^ j : ℕ) • x = 0}
  have hD : D (n + 1) = 2 ^ r * D n := hN₁ n (le_max_left _ _)
  have hs : s (n + 1) ≤ 2 * s n := hN₂ n (le_trans (le_max_left _ _) (le_max_right _ _))
  have hdata : 0 < D n * s n ∧ 2 ^ m.toNat * (D n * s n) ≤ D (n + 1) * s (n + 1) ∧
      D (n + 1) * s (n + 1) ≤ 2 ^ (m + 1).toNat * (D n * s n) :=
    hN₃ n (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨hpos, hlow, hhigh⟩ := hdata
  have hs_next : s (n + 1) ≠ 0 := by
    intro heq
    have hp : 0 < D (n + 1) * s (n + 1) :=
      lt_of_lt_of_le (Nat.mul_pos (pow_pos (by decide : 0 < (2 : ℕ)) _) hpos) hlow
    simp [heq] at hp
  have hs_mono : s n ≤ s (n + 1) := card_two_torsion_le n hs_next
  have hlow_pow : 2 ^ r * (D n * s n) ≤ 2 ^ (m + 1).toNat * (D n * s n) := calc
    2 ^ r * (D n * s n) = D (n + 1) * s n := by rw [hD, Nat.mul_assoc]
    _ ≤ D (n + 1) * s (n + 1) := Nat.mul_le_mul_left _ hs_mono
    _ ≤ 2 ^ (m + 1).toNat * (D n * s n) := hhigh
  have hhigh_pow : 2 ^ m.toNat * (D n * s n) ≤ 2 ^ (r + 1) * (D n * s n) := calc
    2 ^ m.toNat * (D n * s n) ≤ D (n + 1) * s (n + 1) := hlow
    _ ≤ D (n + 1) * (2 * s n) := Nat.mul_le_mul_left _ hs
    _ = 2 ^ (r + 1) * (D n * s n) := by rw [hD, pow_succ]; ac_rfl
  have hrl : r ≤ (m + 1).toNat :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (Nat.le_of_mul_le_mul_right hlow_pow hpos)
  have hmu : m.toNat ≤ r + 1 :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (Nat.le_of_mul_le_mul_right hhigh_pow hpos)
  change ∃ j : ℤ, meromorphicOrderAt L 1 = (j : WithTop ℤ) ∧ (r : ℤ) - 1 ≤ j ∧ j ≤ (r : ℤ) + 1
  exact ⟨m, hm, by omega, by omega⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R2
