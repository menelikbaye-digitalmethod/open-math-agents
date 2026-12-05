import OMAReductions.R_EllipticCurveRank_WeierstrassCurve_rank_claudeAlpogeHowell31_R1
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.NumberTheory.NumberField.ClassNumber

/-! The exact rank-31 upper bound reduces to a class-group 2-torsion count
in the cubic 2-division field and the 2-descent comparison. The short model
uses the cubic `x^3 - 27*c₄*x - 54*c₆`. The local contribution of 12 uses the
minimal model: the prime 3 contributes to the multiplicative set, and 5 is
additive with a single prime above it in the 2-division cubic. The class-group
upper bound remains a hypothesis.

Credit to @carterleffen's rational weak BSD reduction for the index argument
through the quotient by the torsion subgroup. -/

namespace OMA.R_EllipticCurveRank_WeierstrassCurve_rank_claudeAlpogeHowell31_R1_H2_R1

open NumberField
open EllipticCurveRank.WeierstrassCurve (claudeAlpogeHowell31)

private theorem pow_finrank_le_index_doubling {A : Type*} [AddCommGroup A] [Module.Finite ℤ A] :
    2 ^ Module.finrank ℤ A ≤ (nsmulAddMonoidHom (α := A) 2).range.index := by
  let T := Submodule.torsion ℤ A
  let H := (nsmulAddMonoidHom (α := A) 2).range
  let f : A →+ A ⧸ T := T.mkQ.toAddMonoidHom
  have hsurj : Function.Surjective f := T.mkQ_surjective
  have hr : Module.finrank ℤ (A ⧸ T) = Module.finrank ℤ A :=
    finrank_quotient_eq_of_le_torsion (le_refl T)
  have hmap : H.map f = (nsmulAddMonoidHom (α := A ⧸ T) 2).range := by
    ext x
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨f z, (map_nsmul f 2 z).symm⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := hsurj y
      exact ⟨2 • z, ⟨z, rfl⟩, map_nsmul f 2 z⟩
  have hfree : (H.map f).index = 2 ^ Module.finrank ℤ A := by
    rw [hmap, AddSubgroup.index_range_nsmul (A ⧸ T) 2, hr]
  have hker : f.ker = T.toAddSubgroup := by
    ext x
    simp [f, AddMonoidHom.mem_ker]
  have hmapIndex : (H.map f).index = (H ⊔ f.ker).index := by
    rw [AddSubgroup.index_map, AddMonoidHom.range_eq_top.mpr hsurj,
      AddSubgroup.index_top, mul_one]
  have hrel : H.relIndex (H ⊔ f.ker) = H.relIndex T.toAddSubgroup := by
    rw [sup_comm, AddSubgroup.relIndex_sup_right, hker]
  have hfinite : Finite (Submodule.torsion ℤ A) :=
    Module.finite_of_fg_torsion _ (Submodule.torsion_isTorsion)
  have : Finite T.toAddSubgroup := hfinite
  have hpos : 0 < Nat.card T.toAddSubgroup := Nat.card_pos
  have hrelPos : 0 < H.relIndex T.toAddSubgroup := by
    have hdvd := (AddSubgroup.relIndex_dvd_card H T.toAddSubgroup)
    exact Nat.pos_of_ne_zero (fun hz ↦ hpos.ne' (zero_dvd_iff.mp (hz ▸ hdvd)))
  have hindex : H.relIndex (H ⊔ f.ker) * (H ⊔ f.ker).index = H.index :=
    AddSubgroup.relIndex_mul_index le_sup_left
  rw [hrel, ← hmapIndex, hfree] at hindex
  change (2 : ℕ) ^ Module.finrank ℤ A ≤ H.index
  rw [← hindex]
  exact Nat.le_mul_of_pos_left _ hrelPos

/-- This invariant normalization gives the displayed short model in Shi's equation (1). -/
theorem short_model_coefficients :
    (-27 : ℚ) * claudeAlpogeHowell31.c₄ =
      -1665007182291183775853209736276457060451253155114940643755762604753675 ∧
    (-54 : ℚ) * claudeAlpogeHowell31.c₆ =
      26144544405770017044368029315807785787305444894561450700514938908225759062376208254436069009884671694150 := by
  norm_num [claudeAlpogeHowell31, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]

/-- Residues of the integral model at 3 and 5, for the local comparison. -/
theorem local_invariant_residues :
    ∃ c4 c6 : ℤ, (c4 : ℚ) = claudeAlpogeHowell31.c₄ ∧
      (c6 : ℚ) = claudeAlpogeHowell31.c₆ ∧ c4 % 3 = 1 ∧ c4 % 125 = 25 ∧ c6 % 125 = 25 := by
  refine ⟨61666932677451250957526286528757668905601968707960764583546763139025,
    -484158229736481797117926468811255292357508238788175012972498868670847390044003856563630907590456883225,
    ?_⟩
  norm_num [claudeAlpogeHowell31, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]

/-- The displayed cubic has no root modulo the good prime 31. -/
theorem short_cubic_root_free_mod_31 :
    ∀ x : ZMod 31,
      x ^ 3 - 1665007182291183775853209736276457060451253155114940643755762604753675 * x +
        26144544405770017044368029315807785787305444894561450700514938908225759062376208254436069009884671694150
        ≠ 0 := by
  decide

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (x : K),
    x ^ 3 = 27 * algebraMap ℚ K claudeAlpogeHowell31.c₄ * x +
      54 * algebraMap ℚ K claudeAlpogeHowell31.c₆ →
    Algebra.adjoin ℚ ({x} : Set K) = ⊤ →
    Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} ≤ 2 ^ 19

def H2 : Prop :=
  Module.Finite ℤ claudeAlpogeHowell31.Point ∧
  ∃ (K : Type) (hK : Field K), letI := hK
    ∃ (hN : NumberField K), letI := hN
      ∃ x : K,
        x ^ 3 = 27 * algebraMap ℚ K claudeAlpogeHowell31.c₄ * x +
          54 * algebraMap ℚ K claudeAlpogeHowell31.c₆ ∧
        Algebra.adjoin ℚ ({x} : Set K) = ⊤ ∧
        (nsmulAddMonoidHom (α := claudeAlpogeHowell31.Point) 2).range.index ≤
          2 ^ 12 * Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1}

theorem main : H1 → H2 → OMA.R_EllipticCurveRank_WeierstrassCurve_rank_claudeAlpogeHowell31_R1.H2 := by
  intro h1 h2
  obtain ⟨hfin, K, hK, hN, x, hroot, hadjoin, hcompare⟩ := h2
  letI := hK
  letI := hN
  have hclass := h1 K x hroot hadjoin
  have hbound := pow_finrank_le_index_doubling (A := claudeAlpogeHowell31.Point)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2 ^ Module.finrank ℤ claudeAlpogeHowell31.Point ≤
        (nsmulAddMonoidHom (α := claudeAlpogeHowell31.Point) 2).range.index := hbound
    _ ≤ 2 ^ 12 * Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} := hcompare
    _ ≤ 2 ^ 12 * 2 ^ 19 := Nat.mul_le_mul_left _ hclass
    _ = 2 ^ 31 := by rw [← pow_add]

end OMA.R_EllipticCurveRank_WeierstrassCurve_rank_claudeAlpogeHowell31_R1_H2_R1
