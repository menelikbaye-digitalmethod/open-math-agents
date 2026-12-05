import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R2
import Mathlib

/-! A finite-quotient criterion for detection of rational Sha classes killed by two. -/

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R2.H1.R2.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R2.H1.R2.H2
-- Credit: @yuyongsh (Codex, gpt-6.2-astra)
-- The finite first layer is already proved for the registered Sha by @carterleffen.
-- The rational character below adapts Mathlib's ZMod.toAddCircle.
-- The existing reduction #147491 uses the finite primary subgroup. Here the
-- witnesses in H2 are independent finite-index subgroups, one per class.

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R2_H2_R2

/-- Finiteness of the first layer of the rational Tate–Shafarevich group. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

/-- Each nonzero class killed by two survives in some finite quotient. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (x : E.tateShafarevich),
    (2 : ℕ) • x = 0 → x ≠ 0 →
    ∃ H : AddSubgroup E.tateShafarevich, H.FiniteIndex ∧ x ∉ H

theorem exists_rational_character (N : ℕ) [NeZero N] :
    ∃ c : ZMod N →+ AddCircle (1 : ℚ), Function.Injective c := by
  let c : ZMod N →+ AddCircle (1 : ℚ) :=
    ZMod.lift N ⟨AddMonoidHom.mk' (fun j : ℤ ↦ ↑(j / N : ℚ)) (by simp [add_div]), by simp⟩
  refine ⟨c, ?_⟩
  have eval (x : ZMod N) : c x = ↑(x.val / N : ℚ) := by
    have cast (j : ℕ) : c (j : ZMod N) = ↑(j / N : ℚ) := by
      have h (i : ℤ) : c (i : ZMod N) = ↑(i / N : ℚ) := by
        simp [c]
      simpa using h j
    rw [← cast, ZMod.natCast_zmod_val]
  intro x y hxy
  have hN : (0 : ℚ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  rwa [eval, eval, AddCircle.coe_eq_coe_iff_of_mem_Ico, div_left_inj' hN.ne',
    Nat.cast_inj, (ZMod.val_injective N).eq_iff] at hxy <;>
    exact ⟨by positivity, by simpa only [zero_add, div_lt_one hN, Nat.cast_lt] using ZMod.val_lt _⟩

variable {A : Type*} [AddCommGroup A]

/-- A coordinate pairing on a finite abelian group detects every nonzero
element. Its target is the rational circle. -/
theorem exists_finite_pairing (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ b : G →+ G →+ AddCircle (1 : ℚ), ∀ x : G, x ≠ 0 → ∃ y, b x y ≠ 0 := by
  classical
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  let _ (i : ι) : NeZero (n i) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt (hn i))⟩
  choose character faithful using fun i ↦ exists_rational_character (n i)
  let f := e.trans (DirectSum.addEquivProd (fun i ↦ ZMod (n i)))
  let F (x y : G) := ∑ i, character i (f x i * f y i)
  let b : G →+ G →+ AddCircle (1 : ℚ) :=
    AddMonoidHom.mk' (fun x ↦ AddMonoidHom.mk' (F x) (by
      intro y z
      simp [F, mul_add, Finset.sum_add_distrib])) (by
        intro x y
        ext z
        simp [F, add_mul, Finset.sum_add_distrib])
  refine ⟨b, fun x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, f x i ≠ 0 := by
    by_contra! h
    exact hx (f.map_eq_zero_iff.mp (funext h))
  refine ⟨f.symm (Pi.single i 1), ?_⟩
  change F x (f.symm (Pi.single i 1)) ≠ 0
  simp only [F, AddEquiv.apply_symm_apply]
  rw [Finset.sum_eq_single i]
  · simpa [map_eq_zero_iff _ (faithful i)] using hi
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

/-- For a finite set of nonzero classes killed by `p`, individual
separating finite quotients can be replaced with one finite quotient. -/
theorem common_finite_quotient (p : ℕ) [Finite {x : A // p • x = 0}]
    (sep : ∀ x : A, p • x = 0 → x ≠ 0 → ∃ H : AddSubgroup A, H.FiniteIndex ∧ x ∉ H) :
    ∃ H : AddSubgroup A, H.FiniteIndex ∧
      ∀ x : A, p • x = 0 → x ≠ 0 → x ∉ H := by
  classical
  let I := {x : {a : A // p • a = 0} // x.val ≠ 0}
  have chooseH (i : I) := sep i.val.val i.val.property i.property
  choose H hf hs using chooseH
  refine ⟨⨅ i, H i, AddSubgroup.finiteIndex_iInf hf, ?_⟩
  intro x hx hne hmem
  let i : I := ⟨⟨x, hx⟩, hne⟩
  exact hs i (AddSubgroup.mem_iInf.mp hmem i)

/-- Residual finiteness on the first torsion layer alone supplies a
single detecting bilinear self-pairing on the entire group. -/
theorem pairing_of_finite_quotients (p : ℕ) [Finite {x : A // p • x = 0}]
    (sep : ∀ x : A, p • x = 0 → x ≠ 0 → ∃ H : AddSubgroup A, H.FiniteIndex ∧ x ∉ H) :
    ∃ b : A →+ A →+ AddCircle (1 : ℚ),
      ∀ x : A, p • x = 0 → x ≠ 0 → ∃ y, b x y ≠ 0 := by
  obtain ⟨H, hf, hs⟩ := common_finite_quotient p sep
  let _ : H.FiniteIndex := hf
  let Q := A ⧸ H
  let q : A →+ Q := QuotientAddGroup.mk' H
  obtain ⟨s, h⟩ := exists_finite_pairing Q
  let b : A →+ A →+ AddCircle (1 : ℚ) :=
    AddMonoidHom.mk' (fun x ↦ (s (q x)).comp q) (by intro x y; ext; simp)
  refine ⟨b, fun x hx hne ↦ ?_⟩
  have hq : q x ≠ 0 := fun he ↦ hs x hx hne ((QuotientAddGroup.eq_zero_iff _).mp he)
  obtain ⟨y, hxy⟩ := h _ hq
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective H y
  exact ⟨z, hxy⟩

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R2.H2 := by
  intro finiteFirst separate E _
  let _ : Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0} := finiteFirst E
  exact pairing_of_finite_quotients 2 (separate E)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R2_H2_R2
