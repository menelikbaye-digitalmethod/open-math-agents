import OMAStatements.S_mo_269299
import Mathlib

namespace OMA.P_mo_269299

open OMA.S_mo_269299
open scoped Polynomial IntermediateField
open Polynomial (X)

/-! ## Part 1: Structure of `OctahedralSubgroup` -/

private def octPi (σ : OctahedralSubgroup) : Equiv.Perm (Fin 3) where
  toFun i := (σ.1 (i, 0)).1
  invFun j := (σ⁻¹.1 (j, 0)).1
  left_inv i := by
    have h1 := σ⁻¹.2 (σ.1 (i, 0)).1 (σ.1 (i, 0)).2
    have h2 : σ⁻¹.1 ((σ.1 (i, 0)).1, (σ.1 (i, 0)).2) = (i, 0) := by simp
    have h3 : (σ⁻¹.1 ((σ.1 (i, 0)).1, 0)).1 = (σ⁻¹.1 ((σ.1 (i, 0)).1, (σ.1 (i, 0)).2)).1 := h1.symm
    rw [h2] at h3
    exact h3
  right_inv j := by
    have h1 := σ.2 (σ⁻¹.1 (j, 0)).1 (σ⁻¹.1 (j, 0)).2
    have h2 : σ.1 ((σ⁻¹.1 (j, 0)).1, (σ⁻¹.1 (j, 0)).2) = (j, 0) := by simp
    have h3 : (σ.1 ((σ⁻¹.1 (j, 0)).1, 0)).1 = (σ.1 ((σ⁻¹.1 (j, 0)).1, (σ⁻¹.1 (j, 0)).2)).1 := h1.symm
    rw [h2] at h3
    exact h3

private def octEps (σ : OctahedralSubgroup) (i : Fin 3) : Fin 2 := (σ.1 (i, 0)).2

private lemma oct_apply (σ : OctahedralSubgroup) (i : Fin 3) (b : Fin 2) :
    σ.1 (i, b) = (octPi σ i, b + octEps σ i) := by
  refine Prod.ext (σ.2 i b) ?_
  fin_cases b
  · simp [octEps]
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hne : σ.1 (i, 1) ≠ σ.1 (i, 0) := σ.1.injective.ne (fun h => h10 (congrArg Prod.snd h))
    have h1 : (σ.1 (i, 1)).1 = (σ.1 (i, 0)).1 := σ.2 i 1
    have h2 : (σ.1 (i, 1)).2 ≠ (σ.1 (i, 0)).2 := by
      intro heq
      exact hne (Prod.ext h1 heq)
    simp only [octEps]
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    rcases hfin2 (σ.1 (i, 0)).2 with h0 | h0 <;> rcases hfin2 (σ.1 (i, 1)).2 with h1' | h1' <;> simp_all

private def octPiHom : OctahedralSubgroup →* Equiv.Perm (Fin 3) where
  toFun := octPi
  map_one' := by apply Equiv.Perm.ext; intro i; rfl
  map_mul' σ τ := by
    apply Equiv.Perm.ext
    intro i
    change ((σ * τ).1 (i, (0 : Fin 2))).1 = (σ.1 ((τ.1 (i, (0 : Fin 2))).1, (0 : Fin 2))).1
    simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply]
    rw [oct_apply τ i 0, oct_apply σ (octPi τ i) (0 + octEps τ i)]
    rfl

private lemma oct_isSolvable : Group.IsSolvable OctahedralSubgroup := by
  have hker : Group.IsSolvable octPiHom.ker := by
    refine Group.isSolvable_of_comm fun a b => ?_
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.Perm.ext
    rintro ⟨i, c⟩
    have ha : octPi a.1 = 1 := a.2
    have hb : octPi b.1 = 1 := b.2
    have hpi_a : octPi a.1 i = i := by simp [ha]
    have hpi_b : octPi b.1 i = i := by simp [hb]
    simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply]
    rw [oct_apply b.1 i c, hpi_b, oct_apply a.1 i (c + octEps b.1 i), hpi_a]
    rw [oct_apply a.1 i c, hpi_a, oct_apply b.1 i (c + octEps a.1 i), hpi_b]
    exact Prod.ext rfl (by abel)
  have himg : Group.IsSolvable (Equiv.Perm (Fin 3)) := by
    let sgn : Equiv.Perm (Fin 3) →* ℤˣ := Equiv.Perm.sign
    have hk : Group.IsSolvable sgn.ker := by
      refine Group.isSolvable_of_comm fun a b => ?_
      have : ∀ x y : Equiv.Perm (Fin 3), sgn x = 1 → sgn y = 1 → x * y = y * x := by decide
      exact Subtype.ext (this a.1 b.1 a.2 b.2)
    exact Group.isSolvable_of_ker_le_range sgn.ker.subtype sgn (by rw [Subgroup.range_subtype])
  exact Group.isSolvable_of_ker_le_range octPiHom.ker.subtype octPiHom
    (by rw [Subgroup.range_subtype])

private def octCardEquiv : OctahedralSubgroup ≃ Equiv.Perm (Fin 3) × (Fin 3 → Fin 2) where
  toFun σ := (octPi σ, octEps σ)
  invFun pe :=
    ⟨{ toFun := fun ⟨i, b⟩ => (pe.1 i, b + pe.2 i)
       invFun := fun ⟨j, c⟩ => (pe.1⁻¹ j, c + pe.2 (pe.1⁻¹ j))
       left_inv := fun ⟨i, b⟩ => Prod.ext (pe.1.symm_apply_apply i) (by
         dsimp only
         have hfin2 : ∀ x y : Fin 2, x + y + y = x := by decide
         rw [show pe.1⁻¹ (pe.1 i) = i from pe.1.symm_apply_apply i]
         exact hfin2 b (pe.2 i))
       right_inv := fun ⟨j, c⟩ => Prod.ext (pe.1.apply_symm_apply j) (by
         dsimp only
         have hfin2 : ∀ x y : Fin 2, x + y + y = x := by decide
         exact hfin2 c (pe.2 (pe.1⁻¹ j))) },
     fun i b => rfl⟩
  left_inv σ := by
    apply Subtype.ext
    apply Equiv.Perm.ext
    rintro ⟨i, b⟩
    exact (oct_apply σ i b).symm
  right_inv pe := by
    ext i <;> simp [octPi, octEps]

private noncomputable instance : Fintype OctahedralSubgroup := Fintype.ofFinite _

private lemma oct_card : Fintype.card OctahedralSubgroup = 48 := by
  rw [Fintype.card_congr octCardEquiv]
  decide

private lemma oct_nat_card : Nat.card OctahedralSubgroup = 48 := by
  rw [Nat.card_eq_fintype_card]
  exact oct_card

private def octAct (σ : OctahedralSubgroup) (f : Fin 3 → Fin 2) : Fin 3 → Fin 2 :=
  fun j => f ((octPi σ)⁻¹ j) + octEps σ ((octPi σ)⁻¹ j)

private lemma octAct_one (f : Fin 3 → Fin 2) : octAct 1 f = f := by
  ext j
  have hpi : octPi 1 = 1 := map_one octPiHom
  have heps : octEps 1 j = 0 := rfl
  simp [octAct, hpi, heps]

private lemma octAct_mul (σ τ : OctahedralSubgroup) (f : Fin 3 → Fin 2) :
    octAct (σ * τ) f = octAct σ (octAct τ f) := by
  funext j
  have hpi : octPi (σ * τ) = octPi σ * octPi τ := octPiHom.map_mul σ τ
  have heps : ∀ i, octEps (σ * τ) i = octEps τ i + octEps σ (octPi τ i) := by
    intro i
    change ((σ * τ).1 (i, (0 : Fin 2))).2 = octEps τ i + octEps σ (octPi τ i)
    simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply]
    rw [oct_apply τ i 0, zero_add, oct_apply σ (octPi τ i) (octEps τ i)]
  simp only [octAct, hpi, mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_apply]
  have hinv : octPi τ ((octPi τ)⁻¹ ((octPi σ)⁻¹ j)) = (octPi σ)⁻¹ j := (octPi τ).apply_symm_apply _
  rw [heps ((octPi τ)⁻¹ ((octPi σ)⁻¹ j)), hinv]
  abel

private def octRep : Fin 4 → Fin 3 → Fin 2
  | 0 => ![0, 0, 0]
  | 1 => ![0, 0, 1]
  | 2 => ![0, 1, 0]
  | 3 => ![0, 1, 1]

private def octProj (f : Fin 3 → Fin 2) : Fin 4 :=
  let g : Fin 3 → Fin 2 := fun j => f j + f 0
  if g 1 = 0 then (if g 2 = 0 then 0 else 1) else (if g 2 = 0 then 2 else 3)

private lemma octProj_add_one (f : Fin 3 → Fin 2) :
    octProj (fun j => f j + 1) = octProj f := by
  simp only [octProj]
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  have h1 : f 1 + 1 + (f 0 + 1) = f 1 + f 0 := by
    rcases hfin2 (f 0) with h0 | h0 <;> rcases hfin2 (f 1) with h1 | h1 <;> simp [h0, h1]
  have h2 : f 2 + 1 + (f 0 + 1) = f 2 + f 0 := by
    rcases hfin2 (f 0) with h0 | h0 <;> rcases hfin2 (f 2) with h2 | h2 <;> simp [h0, h2]
  simp [h1, h2]

private lemma octProj_rep (k : Fin 4) : octProj (octRep k) = k := by
  fin_cases k <;> decide

private lemma octRep_proj (f : Fin 3 → Fin 2) :
    octRep (octProj f) = (fun j => f j + f 0) := by
  ext j
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  fin_cases j <;> rcases hfin2 (f 0) with h0 | h0 <;> rcases hfin2 (f 1) with h1 | h1 <;>
    rcases hfin2 (f 2) with h2 | h2 <;> simp [octProj, octRep, h0, h1, h2]

private lemma octAct_add_one (σ : OctahedralSubgroup) (f : Fin 3 → Fin 2) :
    octAct σ (fun j => f j + 1) = fun j => octAct σ f j + 1 := by
  funext j
  simp only [octAct]
  abel

private lemma octProj_octAct (σ : OctahedralSubgroup) (f : Fin 3 → Fin 2) :
    octProj (octAct σ (octRep (octProj f))) = octProj (octAct σ f) := by
  rw [octRep_proj f]
  rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) (f 0) with h0 | h0
  · have hzero : (fun j => f j + f 0) = f := by ext j; simp [h0]
    rw [hzero]
  · have hone : (fun j => f j + f 0) = fun j => f j + 1 := by ext j; simp [h0]
    rw [hone, octAct_add_one, octProj_add_one]

private def octPerm4 (σ : OctahedralSubgroup) : Equiv.Perm (Fin 4) where
  toFun k := octProj (octAct σ (octRep k))
  invFun k := octProj (octAct σ⁻¹ (octRep k))
  left_inv k := by
    dsimp only
    rw [octProj_octAct, ← octAct_mul, inv_mul_cancel, octAct_one, octProj_rep]
  right_inv k := by
    dsimp only
    rw [octProj_octAct, ← octAct_mul, mul_inv_cancel, octAct_one, octProj_rep]

private def octSign (σ : OctahedralSubgroup) : Multiplicative (ZMod 2) :=
  Multiplicative.ofAdd (∑ i : Fin 3, ((octEps σ i : ℕ) : ZMod 2))

private def octHom : OctahedralSubgroup →* Equiv.Perm (Fin 4) × Multiplicative (ZMod 2) where
  toFun σ := (octPerm4 σ, octSign σ)
  map_one' := by
    ext
    · simp [octPerm4, octAct_one, octProj_rep]
    · simp [octSign, octEps]
  map_mul' σ τ := by
    refine Prod.ext (Equiv.Perm.ext fun k => ?_) ?_
    · change octProj (octAct (σ * τ) (octRep k)) =
          octProj (octAct σ (octRep (octProj (octAct τ (octRep k)))))
      rw [octProj_octAct, ← octAct_mul]
    · change octSign (σ * τ) = octSign σ * octSign τ
      dsimp only [octSign]
      rw [← ofAdd_add]
      congr 1
      have heps : ∀ i, octEps (σ * τ) i = octEps τ i + octEps σ (octPi τ i) := by
        intro i
        change ((σ * τ).1 (i, (0 : Fin 2))).2 = octEps τ i + octEps σ (octPi τ i)
        simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply]
        rw [oct_apply τ i 0, zero_add, oct_apply σ (octPi τ i) (octEps τ i)]
      have hcast : ∀ a b : Fin 2, (((a + b : Fin 2) : ℕ) : ZMod 2) = (a : ℕ) + (b : ℕ) := by
        decide
      simp_rw [heps, hcast, Finset.sum_add_distrib]
      rw [Equiv.sum_comp (octPi τ) (fun j => ((octEps σ j : ℕ) : ZMod 2)), add_comm]

private lemma octHom_injective : Function.Injective octHom := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  have hp : octPerm4 σ = 1 := congrArg Prod.fst hσ
  have hs : octSign σ = 1 := congrArg Prod.snd hσ
  have h0 : octProj (octAct σ (octRep 0)) = 0 := by simpa [octPerm4] using DFunLike.congr_fun hp 0
  have hc : ∀ j : Fin 3, octEps σ j = octEps σ 0 := by
    have hz : octRep 0 = (0 : Fin 3 → Fin 2) := by ext j; fin_cases j <;> rfl
    have hact0 : octAct σ (octRep 0) = fun j => octEps σ ((octPi σ)⁻¹ j) := by
      ext j; simp [octAct, hz]
    have heq := octRep_proj (octAct σ (octRep 0))
    rw [h0, hact0, hz] at heq
    have hconst : ∀ j, octEps σ ((octPi σ)⁻¹ j) = octEps σ ((octPi σ)⁻¹ 0) := by
      intro j
      have hj := congrFun heq j
      dsimp only [Pi.zero_apply] at hj
      have h2eq : ∀ a b : Fin 2, (0 : Fin 2) = a + b → a = b := by decide
      exact h2eq _ _ hj
    intro j
    have h1' := hconst (octPi σ j)
    have h2' := hconst (octPi σ 0)
    have ha : (octPi σ)⁻¹ (octPi σ j) = j := (octPi σ).symm_apply_apply j
    have hb : (octPi σ)⁻¹ (octPi σ 0) = 0 := (octPi σ).symm_apply_apply 0
    rw [ha] at h1'
    rw [hb] at h2'
    exact h1'.trans h2'.symm
  have heps0 : octEps σ 0 = 0 := by
    have hsum : (∑ i : Fin 3, ((octEps σ i : ℕ) : ZMod 2)) = 0 := by
      rw [octSign, ofAdd_eq_one] at hs
      exact hs
    simp_rw [hc] at hsum
    rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) (octEps σ 0) with h | h
    · exact h
    · simp [h] at hsum
      exact absurd hsum (by decide)
  have heps : ∀ i, octEps σ i = 0 := fun i => (hc i).trans heps0
  have hpi : octPi σ = 1 := by
    have hact_eq : ∀ f, octAct σ f = fun j => f ((octPi σ)⁻¹ j) := by
      intro f; ext j; simp [octAct, heps]
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    have hcase : ∀ k : Fin 4, octAct σ (octRep k) = octRep k ∨
        octAct σ (octRep k) = fun j => octRep k j + 1 := by
      intro k
      have hk := octRep_proj (octAct σ (octRep k))
      have hpk : octProj (octAct σ (octRep k)) = k := by
        simpa [octPerm4] using DFunLike.congr_fun hp k
      rw [hpk] at hk
      rcases hfin2 (octAct σ (octRep k) 0) with hz | hz
      · left; funext j; have := congrFun hk j
        have htmp : octRep k j = octAct σ (octRep k) j := by simpa [hz] using this
        exact htmp.symm
      · right; funext j; have hj := congrFun hk j
        rcases hfin2 (octRep k j) with hr | hr <;> rcases hfin2 (octAct σ (octRep k) j) with ha | ha <;>
          simp [hz, hr, ha] at hj ⊢
    have hpi_inv : (octPi σ)⁻¹ = 1 := by
      have hinj := (octPi σ)⁻¹.injective
      have h01 : (octPi σ)⁻¹ 0 ≠ (octPi σ)⁻¹ 1 := hinj.ne (by decide)
      have h02 : (octPi σ)⁻¹ 0 ≠ (octPi σ)⁻¹ 2 := hinj.ne (by decide)
      have h12 : (octPi σ)⁻¹ 1 ≠ (octPi σ)⁻¹ 2 := hinj.ne (by decide)
      rcases hcase 1 with h1' | h1' <;> rcases hcase 2 with h2' | h2'
      · ext j
        have a1 := congrFun h1' 0; have a2 := congrFun h1' 1; have a3 := congrFun h1' 2
        have b1 := congrFun h2' 0; have b2 := congrFun h2' 1; have b3 := congrFun h2' 2
        rw [hact_eq] at a1 a2 a3 b1 b2 b3
        fin_cases j
        · rcases hfin3 ((octPi σ)⁻¹ 0) with p0 | p0 | p0 <;> simp_all [octRep]
        · rcases hfin3 ((octPi σ)⁻¹ 1) with p1 | p1 | p1 <;> simp_all [octRep]
        · rcases hfin3 ((octPi σ)⁻¹ 2) with p2 | p2 | p2 <;> simp_all [octRep]
      · exfalso
        have c0 := congrFun h2' 0; have c1 := congrFun h2' 1; have c2 := congrFun h2' 2
        rw [hact_eq] at c0 c1 c2
        rcases hfin3 ((octPi σ)⁻¹ 0) with p0 | p0 | p0 <;>
          rcases hfin3 ((octPi σ)⁻¹ 1) with p1 | p1 | p1 <;>
          rcases hfin3 ((octPi σ)⁻¹ 2) with p2 | p2 | p2 <;> simp_all [octRep]
      · exfalso
        have c0 := congrFun h1' 0; have c1 := congrFun h1' 1; have c2 := congrFun h1' 2
        rw [hact_eq] at c0 c1 c2
        rcases hfin3 ((octPi σ)⁻¹ 0) with p0 | p0 | p0 <;>
          rcases hfin3 ((octPi σ)⁻¹ 1) with p1 | p1 | p1 <;>
          rcases hfin3 ((octPi σ)⁻¹ 2) with p2 | p2 | p2 <;> simp_all [octRep]
      · exfalso
        have c0 := congrFun h1' 0; have c1 := congrFun h1' 1; have c2 := congrFun h1' 2
        rw [hact_eq] at c0 c1 c2
        rcases hfin3 ((octPi σ)⁻¹ 0) with p0 | p0 | p0 <;>
          rcases hfin3 ((octPi σ)⁻¹ 1) with p1 | p1 | p1 <;>
          rcases hfin3 ((octPi σ)⁻¹ 2) with p2 | p2 | p2 <;> simp_all [octRep]
    exact inv_eq_one.mp hpi_inv
  apply Subtype.ext
  apply Equiv.Perm.ext
  rintro ⟨i, b⟩
  rw [oct_apply σ i b, hpi, heps i]
  simp

private noncomputable def octEquiv : OctahedralSubgroup ≃* Equiv.Perm (Fin 4) × Multiplicative (ZMod 2) :=
  MulEquiv.ofBijective octHom
    ((Fintype.bijective_iff_injective_and_card octHom).mpr ⟨octHom_injective, by
      rw [oct_card]
      decide⟩)

/-! ## Part 2: Algebraic Klein Factorization and Embedding for `a 6 ≠ 0` -/

private noncomputable def kleinE1 {F : Type*} [Field F] (a : Fin 7 → F) : F := -a 5 / a 6
private noncomputable def kleinE2 {F : Type*} [Field F] (a : Fin 7 → F) : F := (4 / 5 : F) * a 4 / a 6
private noncomputable def kleinE3 {F : Type*} [Field F] (a : Fin 7 → F) : F := -(2 / 5 : F) * a 3 / a 6

private noncomputable def kleinResolvent {F : Type*} [Field F] (a : Fin 7 → F) : F[X] :=
  X ^ 3 - Polynomial.C (kleinE1 a) * X ^ 2 + Polynomial.C (kleinE2 a) * X - Polynomial.C (kleinE3 a)

private noncomputable def kleinQuad {E : Type*} [Field E] (e1 e2 s : E) : E[X] :=
  X ^ 2 - Polynomial.C s * X + Polynomial.C ((2 * s * (e1 - s) - e2) / 4)

private lemma kleinResolvent_monic {F : Type*} [Field F] (a : Fin 7 → F) :
    (kleinResolvent a).Monic := by
  unfold kleinResolvent
  monicity!

private lemma kleinResolvent_natDegree {F : Type*} [Field F] (a : Fin 7 → F) :
    (kleinResolvent a).natDegree = 3 := by
  unfold kleinResolvent
  compute_degree!

private lemma kleinQuad_monic {E : Type*} [Field E] (e1 e2 s : E) :
    (kleinQuad e1 e2 s).Monic := by
  unfold kleinQuad
  monicity!

private lemma kleinQuad_natDegree {E : Type*} [Field E] (e1 e2 s : E) :
    (kleinQuad e1 e2 s).natDegree = 2 := by
  unfold kleinQuad
  compute_degree!

private lemma klein_coeff_relations {F : Type*} [Field F] [CharZero F] (a : Fin 7 → F)
    (ha0 : a 0 ≠ 0) (ha6 : a 6 ≠ 0) (hk : IsKleinForm a) :
    a 2 = a 6 * (5 / 16) * (4 * kleinE1 a * kleinE3 a - kleinE2 a ^ 2) ∧
    a 1 = a 6 * (1 / 16) * (kleinE1 a * kleinE2 a ^ 2 - 4 * kleinE1 a ^ 2 * kleinE3 a +
      2 * kleinE2 a * kleinE3 a) ∧
    a 0 = a 6 * (1 / 64) * (-kleinE2 a ^ 3 + 4 * kleinE1 a * kleinE2 a * kleinE3 a -
      8 * kleinE3 a ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := hk
  have ha2_eq : 50 * a 6 * a 2 = 25 * a 3 * a 5 - 10 * a 4 ^ 2 := by
    have hsyz : a 0 * (50 * a 6 * a 2 - (25 * a 3 * a 5 - 10 * a 4 ^ 2)) =
        a 4 * (10 * a 0 * a 4 - 5 * a 1 * a 3 + 2 * a 2 ^ 2) -
        a 3 * (25 * a 0 * a 5 - 5 * a 1 * a 4 + a 2 * a 3) +
        a 2 * (50 * a 0 * a 6 - 2 * a 2 * a 4 + a 3 ^ 2) := by ring
    rw [h1, h2, h3] at hsyz
    simp only [mul_zero, sub_zero, add_zero] at hsyz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsyz).resolve_left ha0)
  have ha2 : a 2 = a 6 * (5 / 16) * (4 * kleinE1 a * kleinE3 a - kleinE2 a ^ 2) := by
    calc a 2 = (50 * a 6 * a 2) / (50 * a 6) := by field_simp
      _ = (25 * a 3 * a 5 - 10 * a 4 ^ 2) / (50 * a 6) := by rw [ha2_eq]
      _ = a 6 * (5 / 16) * (4 * kleinE1 a * kleinE3 a - kleinE2 a ^ 2) := by
          simp only [kleinE1, kleinE2, kleinE3]; field_simp; ring
  have ha0_eq : 250 * a 6 ^ 2 * a 0 = -2 * a 4 ^ 3 + 5 * a 3 * a 4 * a 5 - 5 * a 3 ^ 2 * a 6 := by
    have h50 : 50 * a 0 * a 6 = 2 * a 2 * a 4 - a 3 ^ 2 := by linear_combination h3
    linear_combination 5 * a 6 * h50 + a 4 * ha2_eq / 5
  have ha0' : a 0 = a 6 * (1 / 64) * (-kleinE2 a ^ 3 + 4 * kleinE1 a * kleinE2 a * kleinE3 a -
      8 * kleinE3 a ^ 2) := by
    calc a 0 = (250 * a 6 ^ 2 * a 0) / (250 * a 6 ^ 2) := by field_simp
      _ = (-2 * a 4 ^ 3 + 5 * a 3 * a 4 * a 5 - 5 * a 3 ^ 2 * a 6) / (250 * a 6 ^ 2) := by rw [ha0_eq]
      _ = a 6 * (1 / 64) * (-kleinE2 a ^ 3 + 4 * kleinE1 a * kleinE2 a * kleinE3 a -
            8 * kleinE3 a ^ 2) := by
          simp only [kleinE1, kleinE2, kleinE3]; field_simp; ring
  have ha1 : a 1 = a 6 * (1 / 16) * (kleinE1 a * kleinE2 a ^ 2 - 4 * kleinE1 a ^ 2 * kleinE3 a +
      2 * kleinE2 a * kleinE3 a) := by
    by_cases ha4 : a 4 = 0
    · have ha3 : a 3 ≠ 0 := by
        intro h3z
        rw [ha4, h3z] at h3
        norm_num at h3
        rcases h3 with h | h
        · exact ha0 h
        · exact ha6 h
      have ha2' : 2 * a 6 * a 2 = a 3 * a 5 := by
        rw [ha4] at ha2_eq
        linear_combination ha2_eq / 25
      have h5a1 : 5 * a 1 * a 3 = 2 * a 2 ^ 2 := by
        rw [ha4] at h1
        linear_combination -h1
      have ha1_eq : 50 * a 6 ^ 2 * a 1 = 5 * a 3 * a 5 ^ 2 := by
        apply mul_right_cancel₀ ha3
        calc 50 * a 6 ^ 2 * a 1 * a 3 = 10 * a 6 ^ 2 * (5 * a 1 * a 3) := by ring
          _ = 10 * a 6 ^ 2 * (2 * a 2 ^ 2) := by rw [h5a1]
          _ = 5 * (2 * a 6 * a 2) ^ 2 := by ring
          _ = 5 * (a 3 * a 5) ^ 2 := by rw [ha2']
          _ = 5 * a 3 * a 5 ^ 2 * a 3 := by ring
      calc a 1 = (50 * a 6 ^ 2 * a 1) / (50 * a 6 ^ 2) := by field_simp
        _ = (5 * a 3 * a 5 ^ 2) / (50 * a 6 ^ 2) := by rw [ha1_eq]
        _ = a 6 * (1 / 16) * (kleinE1 a * kleinE2 a ^ 2 - 4 * kleinE1 a ^ 2 * kleinE3 a +
              2 * kleinE2 a * kleinE3 a) := by
            simp only [kleinE1, kleinE2, kleinE3, ha4]; field_simp; ring
    · have ha1_eq : 50 * a 6 ^ 2 * a 1 = -2 * a 4 ^ 2 * a 5 + 5 * a 3 * a 5 ^ 2 - 2 * a 3 * a 4 * a 6 := by
        apply mul_left_cancel₀ ha4
        have hstep : a 4 * (50 * a 6 ^ 2 * a 1) - a 4 * (-2 * a 4 ^ 2 * a 5 + 5 * a 3 * a 5 ^ 2 - 2 * a 3 * a 4 * a 6) =
            -10 * a 6 ^ 2 * (25 * a 0 * a 5 - 5 * a 1 * a 4 + a 2 * a 3) +
            a 5 * (250 * a 6 ^ 2 * a 0 - (-2 * a 4 ^ 3 + 5 * a 3 * a 4 * a 5 - 5 * a 3 ^ 2 * a 6)) +
            (a 3 * a 6 / 5) * (50 * a 6 * a 2 - (25 * a 3 * a 5 - 10 * a 4 ^ 2)) := by ring
        rw [h2, ha0_eq, ha2_eq] at hstep
        simp only [sub_self, mul_zero, add_zero] at hstep
        exact sub_eq_zero.mp hstep
      calc a 1 = (50 * a 6 ^ 2 * a 1) / (50 * a 6 ^ 2) := by field_simp
        _ = (-2 * a 4 ^ 2 * a 5 + 5 * a 3 * a 5 ^ 2 - 2 * a 3 * a 4 * a 6) / (50 * a 6 ^ 2) := by rw [ha1_eq]
        _ = a 6 * (1 / 16) * (kleinE1 a * kleinE2 a ^ 2 - 4 * kleinE1 a ^ 2 * kleinE3 a +
              2 * kleinE2 a * kleinE3 a) := by
            simp only [kleinE1, kleinE2, kleinE3]; field_simp; ring
  exact ⟨ha2, ha1, ha0'⟩

private lemma resolvent_vieta {E : Type*} [Field E] {e1 e2 e3 : E} {s : Fin 3 → E}
    (hs : (X ^ 3 - Polynomial.C e1 * X ^ 2 + Polynomial.C e2 * X - Polynomial.C e3 : E[X]) =
      ∏ i : Fin 3, (X - Polynomial.C (s i))) :
    e1 = s 0 + s 1 + s 2 ∧
    e2 = s 0 * s 1 + s 1 * s 2 + s 2 * s 0 ∧
    e3 = s 0 * s 1 * s 2 := by
  have hexp : (∏ i : Fin 3, (X - Polynomial.C (s i))) =
      X ^ 3 - Polynomial.C (s 0 + s 1 + s 2) * X ^ 2 +
      Polynomial.C (s 0 * s 1 + s 1 * s 2 + s 2 * s 0) * X - Polynomial.C (s 0 * s 1 * s 2) := by
    rw [Fin.prod_univ_three]
    simp only [map_add, map_mul]
    ring
  rw [hexp] at hs
  refine ⟨?_, ?_, ?_⟩
  · have h := congrArg (fun p : E[X] => p.coeff 2) hs
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at h
    norm_num at h
    linear_combination -h
  · have h := congrArg (fun p : E[X] => p.coeff 1) hs
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at h
    norm_num at h
    exact h
  · have h := congrArg (fun p : E[X] => p.coeff 0) hs
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at h
    norm_num at h
    exact h

private lemma klein_poly_factorization {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
    (a : Fin 7 → F) (ha0 : a 0 ≠ 0) (ha6 : a 6 ≠ 0) (hk : IsKleinForm a)
    (s : Fin 3 → E)
    (hs : (kleinResolvent a).map (algebraMap F E) = ∏ i : Fin 3, (X - Polynomial.C (s i))) :
    (kleinPoly a).map (algebraMap F E) =
      Polynomial.C (algebraMap F E (a 6)) *
      ∏ i : Fin 3, kleinQuad (algebraMap F E (kleinE1 a)) (algebraMap F E (kleinE2 a)) (s i) := by
  have hres : X ^ 3 - Polynomial.C (algebraMap F E (kleinE1 a)) * X ^ 2 +
      Polynomial.C (algebraMap F E (kleinE2 a)) * X -
      Polynomial.C (algebraMap F E (kleinE3 a)) = ∏ i : Fin 3, (X - Polynomial.C (s i)) := by
    simpa [kleinResolvent] using hs
  obtain ⟨he1, he2, he3⟩ := resolvent_vieta hres
  obtain ⟨ha2, ha1, ha0'⟩ := klein_coeff_relations a ha0 ha6 hk
  have ha3 : a 3 = -a 6 * (5 / 2) * kleinE3 a := by
    simp only [kleinE3]; field_simp
  have ha4 : a 4 = a 6 * (5 / 4) * kleinE2 a := by
    simp only [kleinE2]; field_simp
  have ha5 : a 5 = -a 6 * kleinE1 a := by
    simp only [kleinE1]; field_simp
  have h4 : (4 : E) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using (RingHom.injective (algebraMap F E)).ne (by norm_num : (4 : F) ≠ 0)
  have h16 : (16 : E) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using (RingHom.injective (algebraMap F E)).ne (by norm_num : (16 : F) ≠ 0)
  have h64 : (64 : E) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using (RingHom.injective (algebraMap F E)).ne (by norm_num : (64 : F) ≠ 0)
  have h2 : (2 : E) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using (RingHom.injective (algebraMap F E)).ne (by norm_num : (2 : F) ≠ 0)
  have h5 : (5 : E) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using (RingHom.injective (algebraMap F E)).ne (by norm_num : (5 : F) ≠ 0)
  have h4Q : ∀ e1 e2 u : E, (4 : E[X]) * kleinQuad e1 e2 u =
      4 * X ^ 2 - 4 * Polynomial.C u * X + Polynomial.C (2 * u * (e1 - u) - e2) := by
    intro e1 e2 u
    unfold kleinQuad
    have hmul : (4 : E[X]) * Polynomial.C ((2 * u * (e1 - u) - e2) / 4) =
        Polynomial.C (2 * u * (e1 - u) - e2) := by
      rw [← map_ofNat (Polynomial.C : E →+* E[X]) 4, ← map_mul, mul_div_cancel₀ _ h4]
    linear_combination hmul
  have h64_0 : (64 : E) * algebraMap F E (a 0) =
      algebraMap F E (a 6) * (-(algebraMap F E (kleinE2 a)) ^ 3 +
        4 * algebraMap F E (kleinE1 a) * algebraMap F E (kleinE2 a) * algebraMap F E (kleinE3 a) -
        8 * algebraMap F E (kleinE3 a) ^ 2) := by
    have h := congrArg (algebraMap F E) ha0'
    rw [h]
    simp only [map_mul, map_sub, map_add, map_neg, map_pow, map_div₀, map_one, map_ofNat]
    field_simp; try ring
  have h64_1 : (64 : E) * algebraMap F E (a 1) =
      4 * algebraMap F E (a 6) * (algebraMap F E (kleinE1 a) * algebraMap F E (kleinE2 a) ^ 2 -
        4 * algebraMap F E (kleinE1 a) ^ 2 * algebraMap F E (kleinE3 a) +
        2 * algebraMap F E (kleinE2 a) * algebraMap F E (kleinE3 a)) := by
    have h := congrArg (algebraMap F E) ha1
    rw [h]
    simp only [map_mul, map_sub, map_add, map_pow, map_div₀, map_one, map_ofNat]
    field_simp; try ring
  have h64_2 : (64 : E) * algebraMap F E (a 2) =
      20 * algebraMap F E (a 6) * (4 * algebraMap F E (kleinE1 a) * algebraMap F E (kleinE3 a) -
        algebraMap F E (kleinE2 a) ^ 2) := by
    have h := congrArg (algebraMap F E) ha2
    rw [h]
    simp only [map_mul, map_sub, map_pow, map_div₀, map_ofNat]
    field_simp; try ring
  have h64_3 : (64 : E) * algebraMap F E (a 3) =
      -160 * algebraMap F E (a 6) * algebraMap F E (kleinE3 a) := by
    have h := congrArg (algebraMap F E) ha3
    rw [h]
    simp only [map_mul, map_neg, map_div₀, map_ofNat]
    field_simp; try ring
  have h64_4 : (64 : E) * algebraMap F E (a 4) =
      80 * algebraMap F E (a 6) * algebraMap F E (kleinE2 a) := by
    have h := congrArg (algebraMap F E) ha4
    rw [h]
    simp only [map_mul, map_div₀, map_ofNat]
    field_simp; try ring
  have h64_5 : (64 : E) * algebraMap F E (a 5) =
      -64 * algebraMap F E (a 6) * algebraMap F E (kleinE1 a) := by
    have h := congrArg (algebraMap F E) ha5
    rw [h]
    simp only [map_mul, map_neg]; ring
  apply mul_left_cancel₀ (show (64 : E[X]) ≠ 0 by
    rw [← map_ofNat (Polynomial.C : E →+* E[X]) 64]; exact Polynomial.C_ne_zero.mpr h64)
  have hL : (64 : E[X]) * (kleinPoly a).map (algebraMap F E) =
      ∑ j : Fin 7, Polynomial.C (64 * algebraMap F E (a j)) * X ^ (j : ℕ) := by
    simp only [kleinPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, ← map_ofNat (Polynomial.C : E →+* E[X]) 64, ← map_mul]
  have hR : (64 : E[X]) * (Polynomial.C (algebraMap F E (a 6)) *
        ∏ i : Fin 3, kleinQuad (algebraMap F E (kleinE1 a)) (algebraMap F E (kleinE2 a)) (s i)) =
      Polynomial.C (algebraMap F E (a 6)) *
        ∏ i : Fin 3, (4 * X ^ 2 - 4 * Polynomial.C (s i) * X +
          Polynomial.C (2 * s i * (algebraMap F E (kleinE1 a) - s i) - algebraMap F E (kleinE2 a))) := by
    rw [Fin.prod_univ_three, Fin.prod_univ_three]
    have hmul64 : (64 : E[X]) = 4 * 4 * 4 := by norm_num
    rw [hmul64]
    have h4Q0 := h4Q (algebraMap F E (kleinE1 a)) (algebraMap F E (kleinE2 a)) (s 0)
    have h4Q1 := h4Q (algebraMap F E (kleinE1 a)) (algebraMap F E (kleinE2 a)) (s 1)
    have h4Q2 := h4Q (algebraMap F E (kleinE1 a)) (algebraMap F E (kleinE2 a)) (s 2)
    let q0 := kleinQuad (algebraMap F E (kleinE1 a)) (algebraMap F E (kleinE2 a)) (s 0)
    let q1 := kleinQuad (algebraMap F E (kleinE1 a)) (algebraMap F E (kleinE2 a)) (s 1)
    let q2 := kleinQuad (algebraMap F E (kleinE1 a)) (algebraMap F E (kleinE2 a)) (s 2)
    calc (4 * 4 * 4 : E[X]) * (Polynomial.C (algebraMap F E (a 6)) * (q0 * q1 * q2))
        = Polynomial.C (algebraMap F E (a 6)) * ((4 * q0) * (4 * q1) * (4 * q2)) := by ring
      _ = _ := by rw [h4Q0, h4Q1, h4Q2]
  rw [hL, hR, Fin.sum_univ_seven, Fin.prod_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 7) : ℕ) = 3 by rfl, show ((4 : Fin 7) : ℕ) = 4 by rfl,
    show ((5 : Fin 7) : ℕ) = 5 by rfl, show ((6 : Fin 7) : ℕ) = 6 by rfl,
    h64_0, h64_1, h64_2, h64_3, h64_4, h64_5]
  rw [he1, he2, he3]
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
  ring

private noncomputable def galActRoot {F : Type*} [Field F] (f : F[X]) (hf : f ≠ 0) :
    f.Gal →* Equiv.Perm (f.rootSet f.SplittingField) where
  toFun x :=
    ⟨fun r => ⟨x r.1, (Polynomial.mem_rootSet_of_ne hf).mpr <|
        (Polynomial.aeval_algHom_apply x.toAlgHom r.1 f).trans
          (by rw [(Polynomial.mem_rootSet_of_ne hf).mp r.2, map_zero])⟩,
     fun r => ⟨x⁻¹ r.1, (Polynomial.mem_rootSet_of_ne hf).mpr <|
        (Polynomial.aeval_algHom_apply x⁻¹.toAlgHom r.1 f).trans
          (by rw [(Polynomial.mem_rootSet_of_ne hf).mp r.2, map_zero])⟩,
     fun r => Subtype.ext (x.symm_apply_apply r.1),
     fun r => Subtype.ext (x.apply_symm_apply r.1)⟩
  map_one' := Equiv.ext fun _ => Subtype.ext rfl
  map_mul' := fun _ _ => Equiv.ext fun _ => Subtype.ext rfl

private lemma klein_resolvent_splits_and_embeds {F : Type*} [Field F] [CharZero F] (a : Fin 7 → F)
    (ha0 : a 0 ≠ 0) (ha6 : a 6 ≠ 0) (hk : IsKleinForm a) (hf_sep : (kleinPoly a).Separable) :
    ((kleinResolvent a).map (algebraMap F (kleinPoly a).SplittingField)).Splits ∧
    (∃ φ : (kleinPoly a).Gal →* OctahedralSubgroup, Function.Injective φ) := by
  let f := kleinPoly a
  let R := kleinResolvent a
  let L := f.SplittingField
  let E := (f * R).SplittingField
  have hfr_ne : f * R ≠ 0 := mul_ne_zero hf_sep.ne_zero (kleinResolvent_monic a).ne_zero
  have hf_splits : (f.map (algebraMap F E)).Splits :=
    (Polynomial.SplittingField.splits (f * R)).of_dvd (Polynomial.map_ne_zero hfr_ne)
      ((Polynomial.map_dvd_map' _).mpr (dvd_mul_right f R))
  have hR_splits : (R.map (algebraMap F E)).Splits :=
    (Polynomial.SplittingField.splits (f * R)).of_dvd (Polynomial.map_ne_zero hfr_ne)
      ((Polynomial.map_dvd_map' _).mpr (dvd_mul_left R f))
  have hR_card : (R.map (algebraMap F E)).roots.card = 3 := by
    rw [← hR_splits.natDegree_eq_card_roots, Polynomial.natDegree_map, kleinResolvent_natDegree]
  let sList := (R.map (algebraMap F E)).roots.toList
  have hsLen : sList.length = 3 := by simp [sList, hR_card]
  let s : Fin 3 → E := fun i => sList[i.1]'(by omega)
  have hs_prod : R.map (algebraMap F E) = ∏ i : Fin 3, (X - Polynomial.C (s i)) := by
    have hm : (R.map (algebraMap F E)).Monic := (kleinResolvent_monic a).map _
    rw [hR_splits.eq_prod_roots_of_monic hm]
    have hl : (R.map (algebraMap F E)).roots = Multiset.ofList sList := (Multiset.coe_toList _).symm
    rw [hl, Multiset.map_coe, Multiset.prod_coe, ← List.prod_ofFn]
    congr 1
    exact List.ext_getElem (by simp [hsLen]) (fun i h1 _ => by
      simp only [List.length_map, hsLen] at h1
      simp only [List.getElem_map]
      interval_cases i <;> rfl)
  have hf_fact := klein_poly_factorization a ha0 ha6 hk s hs_prod
  have hfa6_ne : algebraMap F E (a 6) ≠ 0 := by
    simpa only [map_zero] using (RingHom.injective (algebraMap F E)).ne ha6
  have hQ_dvd : ∀ i : Fin 3,
      kleinQuad (algebraMap F E (kleinE1 a)) (algebraMap F E (kleinE2 a)) (s i) ∣
      f.map (algebraMap F E) := by
    intro i
    rw [hf_fact]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
  have hQ_splits : ∀ i : Fin 3,
      (kleinQuad (algebraMap F E (kleinE1 a)) (algebraMap F E (kleinE2 a)) (s i)).Splits :=
    fun i => hf_splits.of_dvd (Polynomial.map_ne_zero hf_sep.ne_zero) (hQ_dvd i)
  have hQ_card : ∀ i : Fin 3,
      (kleinQuad (algebraMap F E (kleinE1 a)) (algebraMap F E (kleinE2 a)) (s i)).roots.card = 2 := by
    intro i
    rw [← (hQ_splits i).natDegree_eq_card_roots, kleinQuad_natDegree]
  let α : Fin 3 → Fin 2 → E := fun i b =>
    ((kleinQuad (algebraMap F E (kleinE1 a)) (algebraMap F E (kleinE2 a)) (s i)).roots.toList)[b.1]'(by
      rw [Multiset.length_toList, hQ_card i]; exact b.2)
  have hQ_prod : ∀ i : Fin 3,
      kleinQuad (algebraMap F E (kleinE1 a)) (algebraMap F E (kleinE2 a)) (s i) =
      (X - Polynomial.C (α i 0)) * (X - Polynomial.C (α i 1)) := by
    intro i
    have hm := kleinQuad_monic (algebraMap F E (kleinE1 a)) (algebraMap F E (kleinE2 a)) (s i)
    rw [(hQ_splits i).eq_prod_roots_of_monic hm]
    have hl : (kleinQuad (algebraMap F E (kleinE1 a)) (algebraMap F E (kleinE2 a)) (s i)).roots =
        Multiset.ofList (kleinQuad (algebraMap F E (kleinE1 a)) (algebraMap F E (kleinE2 a)) (s i)).roots.toList :=
      (Multiset.coe_toList _).symm
    rw [hl, Multiset.map_coe, Multiset.prod_coe,
      ← Fin.prod_univ_two (fun b => X - Polynomial.C (α i b)), ← List.prod_ofFn]
    congr 1
    exact List.ext_getElem (by simp [hQ_card i]) (fun b h1 _ => by
      simp only [List.length_map, Multiset.length_toList, hQ_card i] at h1
      simp only [List.getElem_map]
      interval_cases b <;> rfl)
  let m : Multiset E := (Finset.univ : Finset (Fin 3 × Fin 2)).val.map (fun p => α p.1 p.2)
  have hf_prod : f.map (algebraMap F E) =
      Polynomial.C (algebraMap F E (a 6)) * (m.map (fun r => X - Polynomial.C r)).prod := by
    have hf_fact' : f.map (algebraMap F E) =
        Polynomial.C (algebraMap F E (a 6)) *
          ∏ i : Fin 3, kleinQuad (algebraMap F E (kleinE1 a)) (algebraMap F E (kleinE2 a)) (s i) :=
      hf_fact
    rw [hf_fact']
    refine congrArg (Polynomial.C (algebraMap F E (a 6)) * ·) ?_
    change (∏ i : Fin 3, kleinQuad (algebraMap F E (kleinE1 a)) (algebraMap F E (kleinE2 a)) (s i)) =
      (((Finset.univ : Finset (Fin 3 × Fin 2)).val.map (fun p => α p.1 p.2)).map (fun r => X - Polynomial.C r)).prod
    rw [Multiset.map_map]
    change _ = ∏ p : Fin 3 × Fin 2, (X - Polynomial.C (α p.1 p.2))
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hQ_prod i, Fin.prod_univ_two]
  have hf_roots : (f.map (algebraMap F E)).roots = m := by
    rw [hf_prod, Polynomial.roots_C_mul _ hfa6_ne, Polynomial.roots_multiset_prod_X_sub_C]
  have hm_nodup : m.Nodup := by
    rw [← hf_roots]
    exact Polynomial.nodup_roots hf_sep.map
  have hα_inj : Function.Injective (fun p : Fin 3 × Fin 2 => α p.1 p.2) := by
    have hinjOn := (Multiset.nodup_map_iff_inj_on (Finset.univ : Finset (Fin 3 × Fin 2)).nodup).mp hm_nodup
    intro p q hpq
    exact hinjOn p (Finset.mem_coe.mpr (Finset.mem_univ p)) q (Finset.mem_coe.mpr (Finset.mem_univ q)) hpq
  have hs_sum : ∀ i : Fin 3, α i 0 + α i 1 = s i := by
    intro i
    have hq := hQ_prod i
    have h1 : (X ^ 2 - Polynomial.C (s i) * X +
        Polynomial.C ((2 * s i * (algebraMap F E (kleinE1 a) - s i) - algebraMap F E (kleinE2 a)) / 4)).coeff 1 = -s i := by
      simp
    have h2 : ((X - Polynomial.C (α i 0)) * (X - Polynomial.C (α i 1))).coeff 1 = -(α i 0 + α i 1) := by
      have hex : (X - Polynomial.C (α i 0)) * (X - Polynomial.C (α i 1)) =
          X ^ 2 - Polynomial.C (α i 0 + α i 1) * X + Polynomial.C (α i 0 * α i 1) := by
        simp only [map_add, map_mul]; ring
      rw [hex]
      simp
    have hc1' : -s i = -(α i 0 + α i 1) := by
      rw [← h1, ← h2]
      exact congrArg (fun p : E[X] => p.coeff 1) hq
    exact (neg_inj.mp hc1').symm
  have : Fact ((f.map (algebraMap F E)).Splits) := ⟨hf_splits⟩
  have hα_mem : ∀ p : Fin 3 × Fin 2, α p.1 p.2 ∈ f.rootSet E := by
    intro p
    rw [Polynomial.mem_rootSet_of_ne hf_sep.ne_zero]
    have hmem : α p.1 p.2 ∈ (f.map (algebraMap F E)).roots := by
      rw [hf_roots]
      exact Multiset.mem_map.mpr ⟨p, Finset.mem_univ p, rfl⟩
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    exact (Polynomial.mem_roots'.mp hmem).2
  let β : Fin 3 × Fin 2 → f.rootSet L :=
    fun p => (Polynomial.Gal.rootsEquivRoots f E).symm ⟨α p.1 p.2, hα_mem p⟩
  have hβ_bij : Function.Bijective β := by
    constructor
    · intro p q hpq
      have h1 := congrArg (fun x => ((Polynomial.Gal.rootsEquivRoots f E x : E))) hpq
      simp only [β, Equiv.apply_symm_apply] at h1
      exact hα_inj h1
    · intro y
      let yE := Polynomial.Gal.rootsEquivRoots f E y
      have hy_mem : (yE : E) ∈ (f.map (algebraMap F E)).roots := by
        have hyr := Polynomial.mem_rootSet.mp yE.2
        refine (Polynomial.mem_roots (Polynomial.map_ne_zero hf_sep.ne_zero)).mpr ?_
        rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
        exact hyr.2
      rw [hf_roots, Multiset.mem_map] at hy_mem
      rcases hy_mem with ⟨p, _, hp⟩
      refine ⟨p, ?_⟩
      apply (Polynomial.Gal.rootsEquivRoots f E).injective
      ext
      dsimp only [β]
      rw [Equiv.apply_symm_apply]
      exact hp
  let eRoot : Fin 3 × Fin 2 ≃ f.rootSet L := Equiv.ofBijective β hβ_bij
  have hβ_map : ∀ i b, algebraMap L E (β (i, b) : L) = α i b := by
    intro i b
    exact Subtype.ext_iff.mp ((Polynomial.Gal.rootsEquivRoots f E).apply_symm_apply ⟨α i b, hα_mem (i, b)⟩)
  let sL : Fin 3 → L := fun i => (β (i, 0) : L) + (β (i, 1) : L)
  have hsL_map : ∀ i, algebraMap L E (sL i) = s i := by
    intro i
    simp only [sL, map_add, hβ_map]
    exact hs_sum i
  have hR_L : R.map (algebraMap F L) = ∏ i : Fin 3, (X - Polynomial.C (sL i)) := by
    apply Polynomial.map_injective (algebraMap L E) (RingHom.injective _)
    rw [Polynomial.map_map]
    have hcomp : (algebraMap L E).comp (algebraMap F L) = algebraMap F E :=
      RingHom.ext fun x => (IsScalarTower.algebraMap_apply F L E x).symm
    rw [hcomp, hs_prod, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [hsL_map i]
  have hR_L_splits : (R.map (algebraMap F L)).Splits := by
    rw [hR_L]
    refine Polynomial.Splits.prod fun i _ => ?_
    rw [sub_eq_add_neg, ← map_neg]
    exact Polynomial.Splits.X_add_C _
  refine ⟨hR_L_splits, ?_⟩
  have hQ_L_prod : ∀ i : Fin 3,
      kleinQuad (algebraMap F L (kleinE1 a)) (algebraMap F L (kleinE2 a)) (sL i) =
      (X - Polynomial.C (β (i, 0) : L)) * (X - Polynomial.C (β (i, 1) : L)) := by
    intro i
    apply Polynomial.map_injective (algebraMap L E) (RingHom.injective _)
    simp only [kleinQuad, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_sub, map_mul,
      map_div₀, map_ofNat, hsL_map, hβ_map]
    have h1 : (algebraMap L E) (algebraMap F L (kleinE1 a)) = algebraMap F E (kleinE1 a) :=
      (IsScalarTower.algebraMap_apply F L E _).symm
    have h2 : (algebraMap L E) (algebraMap F L (kleinE2 a)) = algebraMap F E (kleinE2 a) :=
      (IsScalarTower.algebraMap_apply F L E _).symm
    rw [h1, h2]
    exact hQ_prod i
  let actPermHomF : f.Gal →* Equiv.Perm (f.rootSet L) := galActRoot f hf_sep.ne_zero
  let permFun : f.Gal → Equiv.Perm (Fin 3 × Fin 2) :=
    fun g => eRoot.symm.permCongr (actPermHomF g)
  have hperm_apply : ∀ (g : f.Gal) (p : Fin 3 × Fin 2),
      permFun g p = eRoot.symm (actPermHomF g (eRoot p)) :=
    fun g p => Equiv.permCongr_apply _ _ _
  let permHom : f.Gal →* Equiv.Perm (Fin 3 × Fin 2) :=
    { toFun := permFun
      map_one' := Equiv.Perm.ext fun p => by
        rw [hperm_apply, map_one, Equiv.Perm.one_apply, Equiv.symm_apply_apply,
          Equiv.Perm.one_apply]
      map_mul' := fun g₁ g₂ => Equiv.Perm.ext fun p => by
        rw [hperm_apply, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
          hperm_apply, hperm_apply, Equiv.apply_symm_apply] }
  have hmem : ∀ g : f.Gal, permHom g ∈ OctahedralSubgroup := by
    intro g i b
    have hR_fix : (R.map (algebraMap F L)).eval (g (sL i)) = 0 := by
      have hev : (R.map (algebraMap F L)).eval (sL i) = 0 := by
        rw [hR_L]
        fin_cases i <;> simp [Fin.prod_univ_three]
      have hgc : ∀ x : F, g (algebraMap F L x) = algebraMap F L x :=
        fun x => AlgEquiv.commutes g x
      have hmap_g : (R.map (algebraMap F L)).map (g : L →+* L) = R.map (algebraMap F L) := by
        rw [Polynomial.map_map]
        congr 1
        ext x
        exact hgc x
      calc (R.map (algebraMap F L)).eval (g (sL i))
          = ((R.map (algebraMap F L)).map (g : L →+* L)).eval (g (sL i)) := by rw [hmap_g]
        _ = g ((R.map (algebraMap F L)).eval (sL i)) := by
            have h := (Polynomial.hom_eval₂ (R.map (algebraMap F L)) (RingHom.id L) (g : L →+* L) (sL i)).symm
            rw [RingHom.comp_id] at h
            rw [Polynomial.eval_map]
            exact h
        _ = 0 := by rw [hev, map_zero]
    rw [hR_L, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hR_fix
    rcases hR_fix with ⟨j, _, hj⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
    have hQ_g : ∀ c : Fin 2, (kleinQuad (algebraMap F L (kleinE1 a)) (algebraMap F L (kleinE2 a)) (sL j)).eval
        (g (β (i, c) : L)) = 0 := by
      intro c
      have h0 : (kleinQuad (algebraMap F L (kleinE1 a)) (algebraMap F L (kleinE2 a)) (sL i)).eval
          (β (i, c) : L) = 0 := by
        rw [hQ_L_prod i]
        fin_cases c <;> simp
      have hgc : ∀ x : F, g (algebraMap F L x) = algebraMap F L x :=
        fun x => AlgEquiv.commutes g x
      have hQ_map : (kleinQuad (algebraMap F L (kleinE1 a)) (algebraMap F L (kleinE2 a)) (sL i)).map (g : L →+* L) =
          kleinQuad (algebraMap F L (kleinE1 a)) (algebraMap F L (kleinE2 a)) (sL j) := by
        simp only [kleinQuad, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
          Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_sub, map_mul,
          map_div₀, map_ofNat]
        have hgs : (g : L →+* L) (sL i) = sL j := hj
        have hge1 : (g : L →+* L) (algebraMap F L (kleinE1 a)) = algebraMap F L (kleinE1 a) := hgc _
        have hge2 : (g : L →+* L) (algebraMap F L (kleinE2 a)) = algebraMap F L (kleinE2 a) := hgc _
        rw [hge1, hge2, hgs]
      calc (kleinQuad (algebraMap F L (kleinE1 a)) (algebraMap F L (kleinE2 a)) (sL j)).eval (g (β (i, c) : L))
          = ((kleinQuad (algebraMap F L (kleinE1 a)) (algebraMap F L (kleinE2 a)) (sL i)).map (g : L →+* L)).eval (g (β (i, c) : L)) := by
            rw [hQ_map]
        _ = g ((kleinQuad (algebraMap F L (kleinE1 a)) (algebraMap F L (kleinE2 a)) (sL i)).eval (β (i, c) : L)) := by
            have h := (Polynomial.hom_eval₂
              (kleinQuad (algebraMap F L (kleinE1 a)) (algebraMap F L (kleinE2 a)) (sL i))
              (RingHom.id L) (g : L →+* L) (β (i, c) : L)).symm
            rw [RingHom.comp_id] at h
            rw [Polynomial.eval_map]
            exact h
        _ = 0 := by rw [h0, map_zero]
    have hc_fst : ∀ c : Fin 2, (permHom g (i, c)).1 = j := by
      intro c
      have hqc := hQ_g c
      rw [hQ_L_prod j] at hqc
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        mul_eq_zero, sub_eq_zero] at hqc
      have hperm : (eRoot (permHom g (i, c)) : L) = g (β (i, c) : L) := by
        change (eRoot (permFun g (i, c)) : L) = g (β (i, c) : L)
        rw [hperm_apply, Equiv.apply_symm_apply]
        rfl
      rcases hqc with h0 | h1
      · have heq : eRoot (permHom g (i, c)) = eRoot (j, 0) := Subtype.ext (hperm.trans h0)
        exact congrArg Prod.fst (eRoot.injective heq)
      · have heq : eRoot (permHom g (i, c)) = eRoot (j, 1) := Subtype.ext (hperm.trans h1)
        exact congrArg Prod.fst (eRoot.injective heq)
    exact (hc_fst b).trans (hc_fst 0).symm
  refine ⟨permHom.codRestrict OctahedralSubgroup hmem, ?_⟩
  intro g₁ g₂ hg
  have hg' : permHom g₁ = permHom g₂ := congrArg Subtype.val hg
  have hact' : actPermHomF g₁ = actPermHomF g₂ :=
    (Equiv.permCongr eRoot.symm).injective hg'
  have hroot : ∀ x ∈ f.rootSet L, g₁ x = g₂ x := fun x hx =>
    congrArg Subtype.val (Equiv.Perm.ext_iff.mp hact' ⟨x, hx⟩)
  apply AlgEquiv.ext
  intro x
  let S : Subalgebra F L :=
    { carrier := {y : L | g₁ y = g₂ y}
      mul_mem' := fun ha hb => by simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢; rw [ha, hb]
      one_mem' := by simp
      add_mem' := fun ha hb => by simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢; rw [ha, hb]
      zero_mem' := by simp
      algebraMap_mem' := fun r => by
        dsimp only [L]
        exact (AlgEquiv.commutes g₁ r).trans (AlgEquiv.commutes g₂ r).symm }
  have htop : Algebra.adjoin F (f.rootSet L : Set L) ≤ S :=
    Algebra.adjoin_le (fun y hy => hroot y hy)
  exact htop (by
    dsimp only [L]
    rw [Polynomial.IsSplittingField.adjoin_rootSet f.SplittingField f]
    trivial)

/-! ## Part 3: Reduction from `a 6 = 0` (`a 5 ≠ 0`) to `a 6 ≠ 0` over `ℚ` -/

private noncomputable def shiftY (a : Fin 7 → ℚ) (c : ℚ) (i : Fin 7) : ℚ :=
  ∑ j : Fin 7, if (j : ℕ) ≤ i then a j * (Nat.choose (6 - j) (i - j) : ℚ) * c ^ ((i : ℕ) - j) else 0

private lemma shiftY_zero (a : Fin 7 → ℚ) (c : ℚ) : shiftY a c 0 = a 0 := by
  simp [shiftY]

private lemma shiftY_six (a : Fin 7 → ℚ) (c : ℚ) :
    shiftY a c 6 = ∑ j : Fin 7, a j * c ^ (6 - (j : ℕ)) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  have h6 : ((6 : Fin 7) : ℕ) = 6 := rfl
  rw [h6, if_pos (Nat.le_of_lt_succ j.isLt), Nat.choose_self, Nat.cast_one, mul_one]

private lemma shiftY_choose_vals :
    Nat.choose 2 2 = 1 ∧ Nat.choose 3 2 = 3 ∧ Nat.choose 3 3 = 1 ∧
    Nat.choose 4 2 = 6 ∧ Nat.choose 4 3 = 4 ∧ Nat.choose 4 4 = 1 ∧
    Nat.choose 5 2 = 10 ∧ Nat.choose 5 3 = 10 ∧ Nat.choose 5 4 = 5 ∧ Nat.choose 5 5 = 1 ∧
    Nat.choose 6 2 = 15 ∧ Nat.choose 6 3 = 20 ∧ Nat.choose 6 4 = 15 ∧ Nat.choose 6 5 = 6 ∧
    Nat.choose 6 6 = 1 := by decide

private lemma shiftY_isKleinForm (a : Fin 7 → ℚ) (c : ℚ) (hk : IsKleinForm a) :
    IsKleinForm (shiftY a c) := by
  obtain ⟨h1, h2, h3⟩ := hk
  simp only [IsKleinForm, shiftY, Fin.sum_univ_seven] at *
  norm_num [Nat.choose_zero_right, Nat.choose_one_right, shiftY_choose_vals] at *
  refine ⟨?_, ?_, ?_⟩
  · linear_combination h1
  · linear_combination 2 * c * h1 + h2
  · linear_combination 2 * c ^ 2 * h1 + 2 * c * h2 + h3

private lemma kleinPoly_shiftY_eq (a : Fin 7 → ℚ) (c : ℚ) :
    kleinPoly (shiftY a c) =
      ∑ j : Fin 7, Polynomial.C (a j) * X ^ (j : ℕ) * (1 + Polynomial.C c * X) ^ (6 - (j : ℕ)) := by
  simp only [kleinPoly, shiftY, Fin.sum_univ_seven]
  norm_num [Nat.choose_zero_right, Nat.choose_one_right, shiftY_choose_vals]
  simp only [map_ofNat]
  ring

private lemma kleinPoly_shiftY_eval_of_ne {E : Type*} [Field E] [Algebra ℚ E]
    (a : Fin 7 → ℚ) (c : ℚ) (u : E) (hu : 1 + algebraMap ℚ E c * u ≠ 0) :
    (kleinPoly (shiftY a c)).eval₂ (algebraMap ℚ E) u =
      (1 + algebraMap ℚ E c * u) ^ 6 * (kleinPoly a).eval₂ (algebraMap ℚ E) (u / (1 + algebraMap ℚ E c * u)) := by
  rw [kleinPoly_shiftY_eq]
  simp only [kleinPoly, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_add, Polynomial.eval₂_one,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (j : ℕ) ≤ 6 := Nat.le_of_lt_succ j.2
  rw [div_pow, mul_left_comm]
  have hpow : (1 + algebraMap ℚ E c * u) ^ 6 =
      (1 + algebraMap ℚ E c * u) ^ (j : ℕ) * (1 + algebraMap ℚ E c * u) ^ (6 - (j : ℕ)) := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  rw [hpow]
  field_simp

private lemma kleinPoly_eval_of_shiftY {E : Type*} [Field E] [Algebra ℚ E]
    (a : Fin 7 → ℚ) (c : ℚ) (r : E) (hr : 1 - algebraMap ℚ E c * r ≠ 0) :
    (kleinPoly (shiftY a c)).eval₂ (algebraMap ℚ E) (r / (1 - algebraMap ℚ E c * r)) =
      (1 - algebraMap ℚ E c * r)⁻¹ ^ 6 * (kleinPoly a).eval₂ (algebraMap ℚ E) r := by
  have hu : 1 + algebraMap ℚ E c * (r / (1 - algebraMap ℚ E c * r)) = (1 - algebraMap ℚ E c * r)⁻¹ := by
    field_simp
    ring
  have hu_ne : 1 + algebraMap ℚ E c * (r / (1 - algebraMap ℚ E c * r)) ≠ 0 := by
    rw [hu]
    exact inv_ne_zero hr
  rw [kleinPoly_shiftY_eval_of_ne a c _ hu_ne, hu]
  have hdiv : r / (1 - algebraMap ℚ E c * r) / (1 - algebraMap ℚ E c * r)⁻¹ = r := by
    rw [div_inv_eq_mul, div_mul_cancel₀ _ hr]
  rw [hdiv]

private lemma kleinPoly_shiftY_eval_neg_inv {E : Type*} [Field E] [Algebra ℚ E]
    (a : Fin 7 → ℚ) (ha6 : a 6 = 0) (c : ℚ) (hc : c ≠ 0) :
    (kleinPoly (shiftY a c)).eval₂ (algebraMap ℚ E) (-algebraMap ℚ E c⁻¹) = 0 := by
  rw [kleinPoly_shiftY_eq]
  have h1c : 1 + algebraMap ℚ E c * (-algebraMap ℚ E c⁻¹) = 0 := by
    rw [mul_neg, ← map_mul, mul_inv_cancel₀ hc, map_one, add_neg_cancel]
  simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_add, Polynomial.eval₂_one, h1c]
  refine Finset.sum_eq_zero fun j _ => ?_
  rcases eq_or_ne j 6 with rfl | hj6
  · simp [ha6]
  · have hne : 6 - (j : ℕ) ≠ 0 := by
      have := Fin.val_ne_of_ne hj6; have := j.isLt; omega
    simp [zero_pow hne]

private lemma gal_embeds_of_mutually_splits (f g : ℚ[X])
    (hg_L : (g.map (algebraMap ℚ f.SplittingField)).Splits)
    (hf_M : (f.map (algebraMap ℚ g.SplittingField)).Splits)
    (hψ : ∃ ψ : g.Gal →* OctahedralSubgroup, Function.Injective ψ) :
    ∃ φ : f.Gal →* OctahedralSubgroup, Function.Injective φ := by
  have : Fact ((g.map (algebraMap ℚ f.SplittingField)).Splits) := ⟨hg_L⟩
  have : Fact ((f.map (algebraMap ℚ g.SplittingField)).Splits) := ⟨hf_M⟩
  have : Normal ℚ f.SplittingField := Normal.of_isSplittingField
    (hFEp := Polynomial.IsSplittingField.splittingField f)
  have : Normal ℚ g.SplittingField := Normal.of_isSplittingField
    (hFEp := Polynomial.IsSplittingField.splittingField g)
  have hsurj1 : Function.Surjective (Polynomial.Gal.restrict g f.SplittingField) :=
    Polynomial.Gal.restrict_surjective g f.SplittingField
  have hsurj2 : Function.Surjective (Polynomial.Gal.restrict f g.SplittingField) :=
    Polynomial.Gal.restrict_surjective f g.SplittingField
  have hle1 : Fintype.card g.Gal ≤ Fintype.card f.Gal := Fintype.card_le_of_surjective _ hsurj1
  have hle2 : Fintype.card f.Gal ≤ Fintype.card g.Gal := Fintype.card_le_of_surjective _ hsurj2
  have hbij : Function.Bijective (Polynomial.Gal.restrict g f.SplittingField) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj1, le_antisymm hle2 hle1⟩
  obtain ⟨ψ, hψ_inj⟩ := hψ
  exact ⟨ψ.comp (Polynomial.Gal.restrict g f.SplittingField), hψ_inj.comp hbij.injective⟩

private lemma klein_gal_embeds_of_a6_eq_zero (a : Fin 7 → ℚ)
    (ha0 : a 0 ≠ 0) (ha6 : a 6 = 0) (ha5 : a 5 ≠ 0) (hk : IsKleinForm a)
    (hf_sep : (kleinPoly a).Separable) :
    ∃ φ : (kleinPoly a).Gal →* OctahedralSubgroup, Function.Injective φ := by
  let f := kleinPoly a
  let p6 : ℚ[X] := ∑ j : Fin 7, Polynomial.C (a j) * X ^ (6 - (j : ℕ))
  have hp6_ne : p6 ≠ 0 := by
    intro hp
    have hc6 := congrArg (fun q : ℚ[X] => q.coeff 6) hp
    simp [p6, Fin.sum_univ_seven] at hc6
    exact ha0 hc6
  have hcard : p6.roots.card ≤ 6 := by
    have hd : p6.natDegree ≤ 6 := Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
    exact p6.card_roots'.trans hd
  have hex_c : ∃ c ∈ (Finset.Icc 1 7 : Finset ℕ), p6.eval (c : ℚ) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsub : ((Finset.Icc 1 7 : Finset ℕ).image (fun n : ℕ => (n : ℚ))).val ⊆ p6.roots := by
      intro x hx
      rw [Finset.mem_val, Finset.mem_image] at hx
      rcases hx with ⟨n, hn, rfl⟩
      exact (Polynomial.mem_roots hp6_ne).mpr (hall n hn)
    have hle := Multiset.card_le_card ((Multiset.le_iff_subset
      ((Finset.Icc 1 7 : Finset ℕ).image (fun n : ℕ => (n : ℚ))).nodup).mpr hsub)
    have himg : ((Finset.Icc 1 7 : Finset ℕ).image (fun n : ℕ => (n : ℚ))).card = 7 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective]
      decide
    rw [Finset.card_val, himg] at hle
    omega
  rcases hex_c with ⟨n, hn, hc_eval⟩
  let c : ℚ := n
  have hc_ne : c ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
  have hc_val : shiftY a c 6 ≠ 0 := by
    rw [shiftY_six]
    simpa [p6, c, Polynomial.eval_finsetSum] using hc_eval
  let b := shiftY a c
  let g := kleinPoly b
  have hb0 : b 0 ≠ 0 := by dsimp only [b]; rw [shiftY_zero]; exact ha0
  have hbk : IsKleinForm b := shiftY_isKleinForm a c hk
  have hg_deg : g.natDegree = 6 := by
    have hlc : g.coeff 6 ≠ 0 := by
      simp only [g, kleinPoly, Fin.sum_univ_seven]
      norm_num [Polynomial.coeff_X]
      exact hc_val
    have hle : g.natDegree ≤ 6 := Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ j.2)
    exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hlc)
  have hg_ne : g ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hg_deg; omega
  have hf_deg : f.natDegree = 5 := by
    have hlc : f.coeff 5 ≠ 0 := by
      simp only [f, kleinPoly, Fin.sum_univ_seven, ha6]
      norm_num [Polynomial.coeff_X]
      exact ha5
    have hle : f.natDegree ≤ 5 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      rcases eq_or_ne j 6 with rfl | hj6
      · simp [ha6]
      · have hj_ne : (j : ℕ) ≠ 6 := Fin.val_ne_of_ne hj6
        have hj_lt : (j : ℕ) < 7 := j.isLt
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hlc)
  let L := f.SplittingField
  have hf_L_splits : (f.map (algebraMap ℚ L)).Splits := Polynomial.SplittingField.splits f
  have hf_L_card : (f.map (algebraMap ℚ L)).roots.card = 5 := by
    rw [← hf_L_splits.natDegree_eq_card_roots, Polynomial.natDegree_map, hf_deg]
  have hf_L_nodup : (f.map (algebraMap ℚ L)).roots.Nodup := Polynomial.nodup_roots hf_sep.map
  have hp6_rel : ∀ q : ℚ, q ≠ 0 → p6.eval q = q ^ 6 * f.eval (q⁻¹) := by
    intro q hq
    simp only [p6, f, kleinPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (j : ℕ) ≤ 6 := Nat.le_of_lt_succ j.isLt
    have hpow : q ^ (6 - (j : ℕ)) = q ^ 6 * (q⁻¹) ^ (j : ℕ) := by
      rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hq), ← pow_add, Nat.sub_add_cancel hj]
    rw [hpow]
    ring
  have h1c_ne : ∀ r ∈ (f.map (algebraMap ℚ L)).roots, 1 - algebraMap ℚ L c * r ≠ 0 := by
    intro r hr hzero
    have hr_val : r = algebraMap ℚ L c⁻¹ := by
      have : algebraMap ℚ L c * r = 1 := sub_eq_zero.mp hzero |>.symm
      have hcl_ne : algebraMap ℚ L c ≠ 0 := by
        simpa only [map_zero] using (RingHom.injective (algebraMap ℚ L)).ne hc_ne
      calc r = (algebraMap ℚ L c)⁻¹ * (algebraMap ℚ L c * r) := by
            rw [← mul_assoc, inv_mul_cancel₀ hcl_ne, one_mul]
        _ = (algebraMap ℚ L c)⁻¹ := by rw [this, mul_one]
        _ = algebraMap ℚ L c⁻¹ := (map_inv₀ (algebraMap ℚ L) c).symm
    have hev' : f.eval c⁻¹ = 0 := by
      apply (RingHom.injective (algebraMap ℚ L))
      rw [map_zero]
      change (algebraMap ℚ L) (f.eval₂ (RingHom.id ℚ) c⁻¹) = 0
      rw [Polynomial.hom_eval₂, RingHom.comp_id, ← hr_val, ← Polynomial.eval_map]
      exact (Polynomial.mem_roots (Polynomial.map_ne_zero hf_sep.ne_zero)).mp hr
    have := hp6_rel c hc_ne
    rw [hev', mul_zero] at this
    exact hc_eval this
  let uMap : L → L := fun r => r / (1 - algebraMap ℚ L c * r)
  have hg_minus_c : (g.map (algebraMap ℚ L)).eval (-algebraMap ℚ L c⁻¹) = 0 := by
    rw [Polynomial.eval_map]
    exact kleinPoly_shiftY_eval_neg_inv a ha6 c hc_ne
  let mG : Multiset L := (-algebraMap ℚ L c⁻¹) ::ₘ (f.map (algebraMap ℚ L)).roots.map uMap
  have hmG_nodup : mG.Nodup := by
    rw [Multiset.nodup_cons]
    constructor
    · intro hmem
      rcases Multiset.mem_map.mp hmem with ⟨r, hr, hru⟩
      have hne := h1c_ne r hr
      have h1 : algebraMap ℚ L c * uMap r = -1 := by
        rw [hru, mul_neg, ← map_mul, mul_inv_cancel₀ hc_ne, map_one]
      have h2 : algebraMap ℚ L c * r = -1 * (1 - algebraMap ℚ L c * r) := by
        have h3 : (algebraMap ℚ L c * r) / (1 - algebraMap ℚ L c * r) = -1 := by
          simpa only [uMap, mul_div_assoc'] using h1
        exact (div_eq_iff hne).mp h3
      have h10 : (1 : L) = 0 := by linear_combination h2
      exact one_ne_zero h10
    · refine Multiset.Nodup.map_on ?_ hf_L_nodup
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 := h1c_ne r₁ hr₁
      have h2 := h1c_ne r₂ hr₂
      have hinj : ∀ r, 1 - algebraMap ℚ L c * r ≠ 0 → uMap r / (1 + algebraMap ℚ L c * uMap r) = r := by
        intro r hr
        have hden : 1 + algebraMap ℚ L c * uMap r = (1 - algebraMap ℚ L c * r)⁻¹ := by
          apply mul_right_cancel₀ hr
          calc (1 + algebraMap ℚ L c * uMap r) * (1 - algebraMap ℚ L c * r)
              = (1 - algebraMap ℚ L c * r) + algebraMap ℚ L c * (uMap r * (1 - algebraMap ℚ L c * r)) := by ring
            _ = (1 - algebraMap ℚ L c * r) + algebraMap ℚ L c * r := by
                dsimp only [uMap]; rw [div_mul_cancel₀ _ hr]
            _ = 1 := by ring
            _ = (1 - algebraMap ℚ L c * r)⁻¹ * (1 - algebraMap ℚ L c * r) := (inv_mul_cancel₀ hr).symm
        rw [hden, div_inv_eq_mul]
        dsimp only [uMap]
        exact div_mul_cancel₀ _ hr
      rw [← hinj r₁ h1, ← hinj r₂ h2, heq]
  have hmG_card : mG.card = 6 := by simp [mG, hf_L_card]
  have hmG_sub : mG ≤ (g.map (algebraMap ℚ L)).roots := by
    refine Multiset.le_iff_subset hmG_nodup |>.mpr fun u hu => ?_
    rw [Polynomial.mem_roots (Polynomial.map_ne_zero hg_ne)]
    rcases Multiset.mem_cons.mp hu with rfl | hu'
    · exact hg_minus_c
    · rcases Multiset.mem_map.mp hu' with ⟨r, hr, rfl⟩
      rw [Polynomial.IsRoot, Polynomial.eval_map, kleinPoly_eval_of_shiftY a c r (h1c_ne r hr)]
      have hev : f.eval₂ (algebraMap ℚ L) r = 0 := by
        rw [← Polynomial.eval_map]
        exact (Polynomial.mem_roots (Polynomial.map_ne_zero hf_sep.ne_zero)).mp hr
      rw [hev, mul_zero]
  have hg_L_splits : (g.map (algebraMap ℚ L)).Splits := by
    have hdeg_le : (g.map (algebraMap ℚ L)).natDegree ≤ mG.card := by
      rw [Polynomial.natDegree_map, hg_deg, hmG_card]
    have hcard_le : mG.card ≤ (g.map (algebraMap ℚ L)).roots.card := Multiset.card_le_card hmG_sub
    rw [Polynomial.splits_iff_card_roots]
    exact le_antisymm ((g.map (algebraMap ℚ L)).card_roots') (hdeg_le.trans hcard_le)
  have hg_sep : g.Separable := by
    rw [← Polynomial.separable_map (algebraMap ℚ L),
      ← Polynomial.nodup_roots_iff_of_splits (Polynomial.map_ne_zero hg_ne) hg_L_splits]
    have hcard_eq : mG.card = (g.map (algebraMap ℚ L)).roots.card := by
      rw [hmG_card, ← hg_L_splits.natDegree_eq_card_roots, Polynomial.natDegree_map, hg_deg]
    rw [← Multiset.eq_of_le_of_card_le hmG_sub hcard_eq.ge]
    exact hmG_nodup
  let M := g.SplittingField
  classical
  have hg_M_splits : (g.map (algebraMap ℚ M)).Splits := Polynomial.SplittingField.splits g
  have hg_M_card : (g.map (algebraMap ℚ M)).roots.card = 6 := by
    rw [← hg_M_splits.natDegree_eq_card_roots, Polynomial.natDegree_map, hg_deg]
  have hg_M_nodup : (g.map (algebraMap ℚ M)).roots.Nodup := Polynomial.nodup_roots hg_sep.map
  have hmc_M : -algebraMap ℚ M c⁻¹ ∈ (g.map (algebraMap ℚ M)).roots := by
    rw [Polynomial.mem_roots (Polynomial.map_ne_zero hg_ne), Polynomial.IsRoot, Polynomial.eval_map]
    exact kleinPoly_shiftY_eval_neg_inv a ha6 c hc_ne
  let restM := (g.map (algebraMap ℚ M)).roots.erase (-algebraMap ℚ M c⁻¹)
  have hrestM_card : restM.card = 5 := by
    rw [Multiset.card_erase_of_mem hmc_M, hg_M_card]
    rfl
  have hrestM_nodup : restM.Nodup := hg_M_nodup.erase _
  have hrestM_ne : ∀ u ∈ restM, 1 + algebraMap ℚ M c * u ≠ 0 := by
    intro u hu hzero
    have hu_eq : u = -algebraMap ℚ M c⁻¹ := by
      have h1 : algebraMap ℚ M c * u = -1 := eq_neg_of_add_eq_zero_right hzero
      have hcm_ne : algebraMap ℚ M c ≠ 0 := by
        simpa only [map_zero] using (RingHom.injective (algebraMap ℚ M)).ne hc_ne
      calc u = (algebraMap ℚ M c)⁻¹ * (algebraMap ℚ M c * u) := by
            rw [← mul_assoc, inv_mul_cancel₀ hcm_ne, one_mul]
        _ = -(algebraMap ℚ M c)⁻¹ := by rw [h1, mul_neg, mul_one]
        _ = -algebraMap ℚ M c⁻¹ := by rw [map_inv₀]
    rw [hu_eq] at hu
    have hc1 : (g.map (algebraMap ℚ M)).roots.count (-algebraMap ℚ M c⁻¹) ≤ 1 :=
      Multiset.nodup_iff_count_le_one.mp hg_M_nodup _
    have hc0 : restM.count (-algebraMap ℚ M c⁻¹) = 0 := by
      dsimp only [restM]
      rw [Multiset.count_erase_self]
      omega
    exact absurd (Multiset.count_pos.mpr hu) (by omega)
  let rMapM : M → M := fun u => u / (1 + algebraMap ℚ M c * u)
  let mF : Multiset M := restM.map rMapM
  have hmF_nodup : mF.Nodup := by
    refine Multiset.Nodup.map_on ?_ hrestM_nodup
    intro u₁ hu₁ u₂ hu₂ heq
    have h1 := hrestM_ne u₁ hu₁
    have h2 := hrestM_ne u₂ hu₂
    have hinj : ∀ u, 1 + algebraMap ℚ M c * u ≠ 0 →
        rMapM u / (1 - algebraMap ℚ M c * rMapM u) = u := by
      intro u hu
      have hden : 1 - algebraMap ℚ M c * rMapM u = (1 + algebraMap ℚ M c * u)⁻¹ := by
        apply mul_right_cancel₀ hu
        calc (1 - algebraMap ℚ M c * rMapM u) * (1 + algebraMap ℚ M c * u)
            = (1 + algebraMap ℚ M c * u) - algebraMap ℚ M c * (rMapM u * (1 + algebraMap ℚ M c * u)) := by ring
          _ = (1 + algebraMap ℚ M c * u) - algebraMap ℚ M c * u := by
              dsimp only [rMapM]; rw [div_mul_cancel₀ _ hu]
          _ = 1 := by ring
          _ = (1 + algebraMap ℚ M c * u)⁻¹ * (1 + algebraMap ℚ M c * u) := (inv_mul_cancel₀ hu).symm
      rw [hden, div_inv_eq_mul]
      dsimp only [rMapM]
      exact div_mul_cancel₀ _ hu
    rw [← hinj u₁ h1, ← hinj u₂ h2, heq]
  have hf_M_splits : (f.map (algebraMap ℚ M)).Splits := by
    have hsub : mF ≤ (f.map (algebraMap ℚ M)).roots := by
      refine Multiset.le_iff_subset hmF_nodup |>.mpr fun r hr => ?_
      rcases Multiset.mem_map.mp hr with ⟨u, hu, rfl⟩
      rw [Polynomial.mem_roots (Polynomial.map_ne_zero hf_sep.ne_zero)]
      have hgu : (g.map (algebraMap ℚ M)).eval u = 0 :=
        (Polynomial.mem_roots (Polynomial.map_ne_zero hg_ne)).mp (Multiset.mem_of_mem_erase hu)
      rw [Polynomial.eval_map, kleinPoly_shiftY_eval_of_ne a c u (hrestM_ne u hu)] at hgu
      have hpow_ne : (1 + algebraMap ℚ M c * u) ^ 6 ≠ 0 := pow_ne_zero 6 (hrestM_ne u hu)
      rw [Polynomial.IsRoot, Polynomial.eval_map]
      exact (mul_eq_zero.mp hgu).resolve_left hpow_ne
    have hcard_le : 5 ≤ (f.map (algebraMap ℚ M)).roots.card := by
      have := Multiset.card_le_card hsub
      simpa [mF, hrestM_card] using this
    rw [Polynomial.splits_iff_card_roots, Polynomial.natDegree_map, hf_deg]
    exact le_antisymm ((f.map (algebraMap ℚ M)).card_roots'.trans (by rw [Polynomial.natDegree_map, hf_deg])) hcard_le
  exact gal_embeds_of_mutually_splits f g hg_L_splits hf_M_splits
    (klein_resolvent_splits_and_embeds b hb0 hc_val hbk hg_sep).2

/-! ## Part 4: Exact Galois Group of the Generic Klein Form over `ℚ(a_0, a_1, a_2, a_3)` -/

private noncomputable def cubicDisc {F : Type*} [CommRing F] (e1 e2 e3 : F) : F :=
  e1 ^ 2 * e2 ^ 2 - 4 * e2 ^ 3 - 4 * e1 ^ 3 * e3 - 27 * e3 ^ 2 + 18 * e1 * e2 * e3

private lemma cubicDisc_eq_prod_sq {E : Type*} [CommRing E] (s : Fin 3 → E) :
    cubicDisc (s 0 + s 1 + s 2) (s 0 * s 1 + s 1 * s 2 + s 2 * s 0) (s 0 * s 1 * s 2) =
      ((s 0 - s 1) * (s 1 - s 2) * (s 2 - s 0)) ^ 2 := by
  simp only [cubicDisc]
  ring

private lemma cubic_deriv_prod_eq {E : Type*} [CommRing E] (s : Fin 3 → E) :
    let e1 := s 0 + s 1 + s 2
    let e2 := s 0 * s 1 + s 1 * s 2 + s 2 * s 0
    (3 * s 0 ^ 2 - 2 * e1 * s 0 + e2) *
    (3 * s 1 ^ 2 - 2 * e1 * s 1 + e2) *
    (3 * s 2 ^ 2 - 2 * e1 * s 2 + e2) =
      -((s 0 - s 1) * (s 1 - s 2) * (s 2 - s 0)) ^ 2 := by
  ring

private noncomputable def mvX (i : Fin 4) : MvPolynomial (Fin 4) ℚ := MvPolynomial.X i

private noncomputable def mvP4 : MvPolynomial (Fin 4) ℚ := 5 * mvX 1 * mvX 3 - 2 * mvX 2 ^ 2
private noncomputable def mvP5 : MvPolynomial (Fin 4) ℚ := 5 * mvX 1 * mvP4 - 10 * mvX 0 * mvX 2 * mvX 3
private noncomputable def mvP6 : MvPolynomial (Fin 4) ℚ := 2 * mvX 2 * mvP4 - 10 * mvX 0 * mvX 3 ^ 2
private noncomputable def mvN1 : MvPolynomial (Fin 4) ℚ := -2 * mvP5
private noncomputable def mvN2 : MvPolynomial (Fin 4) ℚ := 40 * mvX 0 * mvP4
private noncomputable def mvN3 : MvPolynomial (Fin 4) ℚ := -200 * mvX 0 ^ 2 * mvX 3

private noncomputable def mvD : MvPolynomial (Fin 4) ℚ :=
  mvN1 ^ 2 * mvN2 ^ 2 - 4 * mvN2 ^ 3 * mvP6 - 4 * mvN1 ^ 3 * mvN3 -
    27 * mvN3 ^ 2 * mvP6 ^ 2 + 18 * mvN1 * mvN2 * mvN3 * mvP6

private noncomputable def mvEval0 : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] ℚ :=
  MvPolynomial.aeval (![7, -4, -40, -20] : Fin 4 → ℚ)

private lemma mvEval0_vals :
    mvEval0 mvP4 = -2800 ∧ mvEval0 mvP5 = 0 ∧ mvEval0 mvP6 = 196000 ∧
    mvEval0 mvN1 = 0 ∧ mvEval0 mvN2 = -784000 ∧ mvEval0 mvN3 = 196000 := by
  have h0 : (![7, -4, -40, -20] : Fin 4 → ℚ) 0 = 7 := rfl
  have h1 : (![7, -4, -40, -20] : Fin 4 → ℚ) 1 = -4 := rfl
  have h2 : (![7, -4, -40, -20] : Fin 4 → ℚ) 2 = -40 := rfl
  have h3 : (![7, -4, -40, -20] : Fin 4 → ℚ) 3 = -20 := rfl
  simp only [mvEval0, mvP4, mvP5, mvP6, mvN1, mvN2, mvN3, mvX]
  simp only [map_mul, map_sub, map_neg, map_pow, map_ofNat, MvPolynomial.aeval_X, h0, h1, h2, h3]
  norm_num

private lemma mvEval0_mvD : mvEval0 mvD = 229 * 196000 ^ 4 := by
  simp only [mvD, map_add, map_sub, map_mul, map_pow, map_ofNat,
    mvEval0_vals.2.2.1, mvEval0_vals.2.2.2.1, mvEval0_vals.2.2.2.2.1, mvEval0_vals.2.2.2.2.2]
  norm_num

private lemma genericKleinCoeffs_0_ne : genericKleinCoeffs 0 ≠ 0 := by
  simp only [genericKleinCoeffs, kleinExtend]
  simpa only [map_zero] using (IsFractionRing.injective (MvPolynomial (Fin 4) ℚ) GenericBase).ne
    (MvPolynomial.X_ne_zero 0)

private lemma genericKleinCoeffs_isKlein : IsKleinForm genericKleinCoeffs := by
  have h0 := genericKleinCoeffs_0_ne
  simp only [IsKleinForm, genericKleinCoeffs, kleinExtend] at h0 ⊢
  refine ⟨?_, ?_, ?_⟩ <;> (try field_simp [h0]) <;> ring

private lemma genericKleinCoeffs_fracs :
    let m : MvPolynomial (Fin 4) ℚ → GenericBase := algebraMap (MvPolynomial (Fin 4) ℚ) GenericBase
    genericKleinCoeffs 4 = m mvP4 / (10 * m (mvX 0)) ∧
    genericKleinCoeffs 5 = m mvP5 / (250 * m (mvX 0) ^ 2) ∧
    genericKleinCoeffs 6 = m mvP6 / (500 * m (mvX 0) ^ 2) := by
  have h0 : algebraMap (MvPolynomial (Fin 4) ℚ) GenericBase (mvX 0) ≠ 0 :=
    genericKleinCoeffs_0_ne
  dsimp only
  simp only [genericKleinCoeffs, kleinExtend, mvP4, mvP5, mvP6, mvX, map_mul, map_sub, map_pow,
    map_ofNat]
  refine ⟨?_, ?_, ?_⟩
  · trivial
  · try field_simp [h0]; ring
  · try field_simp [h0]; ring

private lemma mvP6_ne_zero : algebraMap (MvPolynomial (Fin 4) ℚ) GenericBase mvP6 ≠ 0 := by
  intro h
  have heq := (IsFractionRing.injective (MvPolynomial (Fin 4) ℚ) GenericBase) (h.trans (map_zero _).symm)
  have := congrArg mvEval0 heq
  rw [mvEval0_vals.2.2.1, map_zero] at this
  norm_num at this

private lemma genericKleinCoeffs_6_ne : genericKleinCoeffs 6 ≠ 0 := by
  rw [genericKleinCoeffs_fracs.2.2]
  have h0 : algebraMap (MvPolynomial (Fin 4) ℚ) GenericBase (mvX 0) ≠ 0 :=
    genericKleinCoeffs_0_ne
  exact div_ne_zero mvP6_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h0))

private lemma generic_resolvent_coeffs :
    let m : MvPolynomial (Fin 4) ℚ → GenericBase := algebraMap (MvPolynomial (Fin 4) ℚ) GenericBase
    kleinE1 genericKleinCoeffs = m mvN1 / m mvP6 ∧
    kleinE2 genericKleinCoeffs = m mvN2 / m mvP6 ∧
    kleinE3 genericKleinCoeffs = m mvN3 / m mvP6 := by
  have h0 : algebraMap (MvPolynomial (Fin 4) ℚ) GenericBase (mvX 0) ≠ 0 :=
    genericKleinCoeffs_0_ne
  have hp6 := mvP6_ne_zero
  have h3 : genericKleinCoeffs 3 = algebraMap (MvPolynomial (Fin 4) ℚ) GenericBase (mvX 3) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [kleinE1, genericKleinCoeffs_fracs.2.1, genericKleinCoeffs_fracs.2.2]
    simp only [mvN1, map_mul, map_neg, map_ofNat]
    field_simp [h0, hp6]
    ring
  · rw [kleinE2, genericKleinCoeffs_fracs.1, genericKleinCoeffs_fracs.2.2]
    simp only [mvN2, map_mul, map_ofNat]
    field_simp [h0, hp6]
    ring
  · rw [kleinE3, h3, genericKleinCoeffs_fracs.2.2]
    simp only [mvN3, map_mul, map_neg, map_pow, map_ofNat]
    field_simp [h0, hp6]
    ring

private lemma generic_resolvent_irreducible : Irreducible (kleinResolvent genericKleinCoeffs) := by
  have hdeg : (kleinResolvent genericKleinCoeffs).natDegree = 3 := kleinResolvent_natDegree _
  rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro r hr_mem
  have hr : (kleinResolvent genericKleinCoeffs).eval r = 0 :=
    (Polynomial.mem_roots (kleinResolvent_monic _).ne_zero).mp hr_mem
  let u : GenericBase := algebraMap (MvPolynomial (Fin 4) ℚ) GenericBase mvP6 * r
  have hp6_ne := mvP6_ne_zero
  have hu_eq : u ^ 3 - algebraMap _ GenericBase mvN1 * u ^ 2 +
      algebraMap _ GenericBase (mvN2 * mvP6) * u - algebraMap _ GenericBase (mvN3 * mvP6 ^ 2) = 0 := by
    have hev : (kleinResolvent genericKleinCoeffs).eval r = 0 := hr
    simp only [kleinResolvent, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      generic_resolvent_coeffs.1, generic_resolvent_coeffs.2.1, generic_resolvent_coeffs.2.2] at hev
    field_simp [hp6_ne] at hev
    simp only [u, map_mul, map_pow]
    linear_combination (algebraMap (MvPolynomial (Fin 4) ℚ) GenericBase mvP6) ^ 2 * hev
  have hu_int : IsIntegral (MvPolynomial (Fin 4) ℚ) u := by
    refine ⟨X ^ 3 - Polynomial.C mvN1 * X ^ 2 + Polynomial.C (mvN2 * mvP6) * X - Polynomial.C (mvN3 * mvP6 ^ 2),
      by monicity!, ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X]
    simpa only [map_mul, map_pow] using hu_eq
  obtain ⟨U, hU⟩ := (isIntegrallyClosed_iff GenericBase).mp inferInstance hu_int
  have hU_mv : U ^ 3 - mvN1 * U ^ 2 + mvN2 * mvP6 * U - mvN3 * mvP6 ^ 2 = 0 := by
    apply IsFractionRing.injective (MvPolynomial (Fin 4) ℚ) GenericBase
    rw [map_zero, map_sub, map_add, map_sub, map_pow, map_mul, map_mul, map_mul, map_mul, map_pow, hU]
    simpa only [map_mul, map_pow] using hu_eq
  have hq : (mvEval0 U / 196000) ^ 3 - 4 * (mvEval0 U / 196000) - 1 = 0 := by
    have hev := congrArg mvEval0 hU_mv
    simp only [map_zero, map_sub, map_add, map_pow, map_mul,
      mvEval0_vals.2.2.1, mvEval0_vals.2.2.2.1, mvEval0_vals.2.2.2.2.1, mvEval0_vals.2.2.2.2.2] at hev
    field_simp
    linarith
  set q : ℚ := mvEval0 U / 196000
  have hnum_den : q.num ^ 3 - 4 * q.num * (q.den : ℤ) ^ 2 - (q.den : ℤ) ^ 3 = 0 := by
    have hq' : ((q.num : ℚ) / (q.den : ℚ)) ^ 3 - 4 * ((q.num : ℚ) / (q.den : ℚ)) - 1 = 0 := by
      simpa [Rat.num_div_den] using hq
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    field_simp at hq'
    exact_mod_cast (by linarith : ((q.num : ℚ) ^ 3 - 4 * (q.num : ℚ) * (q.den : ℚ) ^ 2 - (q.den : ℚ) ^ 3) = 0)
  have hdvd_den : q.den ∣ q.num.natAbs ^ 3 := by
    have hz : (q.den : ℤ) ∣ q.num ^ 3 := ⟨4 * q.num * (q.den : ℤ) + (q.den : ℤ) ^ 2, by linarith⟩
    rw [← Int.natAbs_dvd_natAbs] at hz
    simpa [Int.natAbs_pow] using hz
  have hden_eq1 : q.den = 1 :=
    (q.reduced.symm.pow_right 3).eq_one_of_dvd hdvd_den
  rw [hden_eq1] at hnum_den
  norm_num at hnum_den
  have hnum_dvd : q.num ∣ 1 := ⟨q.num ^ 2 - 4, by linear_combination -hnum_den⟩
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hnum_dvd) with h1 | h1 <;> rw [h1] at hnum_den <;> norm_num at hnum_den

private lemma generic_resolvent_disc_not_isSquare :
    ¬ IsSquare (cubicDisc (kleinE1 genericKleinCoeffs) (kleinE2 genericKleinCoeffs)
      (kleinE3 genericKleinCoeffs)) := by
  rintro ⟨w, hw⟩
  have hp6_ne := mvP6_ne_zero
  have hd_eq : algebraMap (MvPolynomial (Fin 4) ℚ) GenericBase mvD =
      (algebraMap (MvPolynomial (Fin 4) ℚ) GenericBase mvP6 ^ 2 * w) ^ 2 := by
    rw [← pow_two] at hw
    simp only [cubicDisc, generic_resolvent_coeffs.1, generic_resolvent_coeffs.2.1,
      generic_resolvent_coeffs.2.2] at hw
    simp only [mvD, map_add, map_sub, map_mul, map_pow, map_ofNat]
    field_simp [hp6_ne] at hw ⊢
    linear_combination hw
  have hw_int : IsIntegral (MvPolynomial (Fin 4) ℚ)
      (algebraMap (MvPolynomial (Fin 4) ℚ) GenericBase mvP6 ^ 2 * w) := by
    refine ⟨X ^ 2 - Polynomial.C mvD, by monicity!, ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X, sub_eq_zero]
    exact hd_eq.symm
  obtain ⟨W, hW⟩ := (isIntegrallyClosed_iff GenericBase).mp inferInstance hw_int
  have hW_mv : mvD = W ^ 2 := by
    apply IsFractionRing.injective (MvPolynomial (Fin 4) ℚ) GenericBase
    rw [map_pow, hW]
    exact hd_eq
  have hev : (mvEval0 W / 196000 ^ 2) ^ 2 = 229 := by
    have h := congrArg mvEval0 hW_mv
    rw [mvEval0_mvD, map_pow] at h
    field_simp
    linarith
  set q : ℚ := mvEval0 W / 196000 ^ 2
  have hnd : q.num ^ 2 = 229 * (q.den : ℤ) ^ 2 := by
    have hq' : ((q.num : ℚ) / (q.den : ℚ)) ^ 2 = 229 := by simpa [Rat.num_div_den] using hev
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    field_simp at hq'
    exact_mod_cast (by linarith : (q.num : ℚ) ^ 2 = 229 * (q.den : ℚ) ^ 2)
  have hnat : q.num.natAbs ^ 2 = 229 * q.den ^ 2 := by
    have h := congrArg Int.natAbs hnd
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h
  have hp229 : Nat.Prime 229 := by norm_num
  have h229_n : 229 ∣ q.num.natAbs :=
    hp229.dvd_of_dvd_pow ⟨q.den ^ 2, hnat⟩
  rcases h229_n with ⟨k, hk⟩
  have hnat2 : q.den ^ 2 = 229 * k ^ 2 := by
    rw [hk] at hnat
    linarith
  have h229_d : 229 ∣ q.den :=
    hp229.dvd_of_dvd_pow ⟨k ^ 2, hnat2⟩
  have h229_gcd : 229 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd ⟨k, hk⟩ h229_d
  rw [q.reduced] at h229_gcd
  exact hp229.not_dvd_one h229_gcd

private lemma generic_resolvent_finrank :
    Module.finrank GenericBase (kleinResolvent genericKleinCoeffs).SplittingField = 6 := by
  let R := kleinResolvent genericKleinCoeffs
  have hR_irr := generic_resolvent_irreducible
  have hR_sep : R.Separable := hR_irr.separable
  have hdvd3 : 3 ∣ Nat.card R.Gal := by
    have h := Polynomial.Gal.prime_degree_dvd_card hR_irr (by rw [kleinResolvent_natDegree]; decide)
    simpa [R, kleinResolvent_natDegree] using h
  let K3 := R.SplittingField
  have hR_splits : (R.map (algebraMap GenericBase K3)).Splits := Polynomial.SplittingField.splits R
  have : Fact ((R.map (algebraMap GenericBase K3)).Splits) := ⟨hR_splits⟩
  have hR_card : (R.map (algebraMap GenericBase K3)).roots.card = 3 := by
    rw [← hR_splits.natDegree_eq_card_roots, Polynomial.natDegree_map, kleinResolvent_natDegree]
  let s : Fin 3 → K3 := fun i => (R.map (algebraMap GenericBase K3)).roots.toList[i.1]'(by
    rw [Multiset.length_toList, hR_card]; exact i.2)
  have hs_prod : R.map (algebraMap GenericBase K3) = ∏ i : Fin 3, (X - Polynomial.C (s i)) := by
    rw [hR_splits.eq_prod_roots_of_monic ((kleinResolvent_monic _).map _)]
    have hl : (R.map (algebraMap GenericBase K3)).roots =
        Multiset.ofList (R.map (algebraMap GenericBase K3)).roots.toList := (Multiset.coe_toList _).symm
    rw [hl, Multiset.map_coe, Multiset.prod_coe, ← List.prod_ofFn]
    congr 1
    exact List.ext_getElem (by simp [hR_card]) (fun i h1 h2 => by
      simp only [List.getElem_map, List.getElem_ofFn, s])
  have hs_nodup : (R.map (algebraMap GenericBase K3)).roots.Nodup := Polynomial.nodup_roots hR_sep.map
  have hs_inj : Function.Injective s := by
    intro i j hij
    have hnodup_list : (R.map (algebraMap GenericBase K3)).roots.toList.Nodup :=
      Multiset.coe_nodup.mp (by simpa using hs_nodup)
    exact Fin.ext (List.Nodup.getElem_inj_iff hnodup_list |>.mp hij)
  have hR_rootSet : ∀ i : Fin 3, s i ∈ R.rootSet K3 := by
    intro i
    rw [Polynomial.mem_rootSet_of_ne (kleinResolvent_monic _).ne_zero, Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map, hs_prod, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hdvd2 : 2 ∣ Nat.card R.Gal := by
    by_contra hnot2
    have hodd : Odd (Nat.card R.Gal) := Nat.not_even_iff_odd.mp (fun ⟨k, hk⟩ => hnot2 ⟨k, by omega⟩)
    let δ : K3 := (s 0 - s 1) * (s 1 - s 2) * (s 2 - s 0)
    have hδ_sq : δ ^ 2 = algebraMap GenericBase K3
        (cubicDisc (kleinE1 genericKleinCoeffs) (kleinE2 genericKleinCoeffs)
          (kleinE3 genericKleinCoeffs)) := by
      have hres : X ^ 3 - Polynomial.C (algebraMap GenericBase K3 (kleinE1 genericKleinCoeffs)) * X ^ 2 +
          Polynomial.C (algebraMap GenericBase K3 (kleinE2 genericKleinCoeffs)) * X -
          Polynomial.C (algebraMap GenericBase K3 (kleinE3 genericKleinCoeffs)) =
          ∏ i : Fin 3, (X - Polynomial.C (s i)) := by
        simpa [R, kleinResolvent] using hs_prod
      obtain ⟨he1, he2, he3⟩ := resolvent_vieta hres
      simp only [cubicDisc, map_add, map_sub, map_mul, map_pow, map_ofNat]
      rw [he1, he2, he3]
      exact (cubicDisc_eq_prod_sq s).symm
    have hδ_fix : ∀ g : R.Gal, g δ = δ := by
      intro g
      -- g permutes {s 0, s 1, s 2} via a permutation π : Equiv.Perm (Fin 3)
      have hs_bij : Function.Bijective (fun i : Fin 3 => (⟨s i, hR_rootSet i⟩ : R.rootSet K3)) := by
        refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij =>
          hs_inj (congrArg Subtype.val hij), ?_⟩
        rw [Fintype.card_fin]
        have : Fintype.card (R.rootSet K3) = 3 := by
          rw [Polynomial.card_rootSet_eq_natDegree hR_sep (Polynomial.SplittingField.splits R),
            kleinResolvent_natDegree]
        exact this.symm
      let eR : Fin 3 ≃ R.rootSet K3 := Equiv.ofBijective _ hs_bij
      let actRoot (x : R.Gal) (r : R.rootSet K3) : R.rootSet K3 :=
        ⟨x r.1, by
          have hr := (Polynomial.mem_rootSet_of_ne (kleinResolvent_monic _).ne_zero).mp r.2
          rw [Polynomial.mem_rootSet_of_ne (kleinResolvent_monic _).ne_zero]
          dsimp only [K3] at hr ⊢
          exact (Polynomial.aeval_algHom_apply x.toAlgHom r.1 _).trans (by rw [hr, map_zero])⟩
      let actPermHom : R.Gal →* Equiv.Perm (R.rootSet K3) :=
        { toFun := fun x =>
            ⟨actRoot x, actRoot x⁻¹,
              fun r => Subtype.ext (x.symm_apply_apply r.1),
              fun r => Subtype.ext (x.apply_symm_apply r.1)⟩
          map_one' := Equiv.ext fun _ => Subtype.ext rfl
          map_mul' := fun _ _ => Equiv.ext fun _ => Subtype.ext rfl }
      let permFun : R.Gal → Equiv.Perm (Fin 3) :=
        fun x => eR.symm.permCongr (actPermHom x)
      have hperm_apply : ∀ (x : R.Gal) (m : Fin 3),
          permFun x m = eR.symm (actPermHom x (eR m)) :=
        fun x m => Equiv.permCongr_apply _ _ _
      let permHom : R.Gal →* Equiv.Perm (Fin 3) :=
        { toFun := permFun
          map_one' := by
            ext m
            rw [hperm_apply, map_one, Equiv.Perm.one_apply, Equiv.symm_apply_apply,
              Equiv.Perm.one_apply]
          map_mul' := fun g₁ g₂ => by
            ext m
            rw [hperm_apply, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
              hperm_apply, hperm_apply, Equiv.apply_symm_apply] }
      let π := permHom g
      have hπ_odd : π ^ (Nat.card R.Gal) = 1 := by
        rw [← map_pow, Nat.card_eq_fintype_card, pow_card_eq_one, map_one]
      have hsgn : Equiv.Perm.sign π = 1 := by
        have h1 : (Equiv.Perm.sign π) ^ (Nat.card R.Gal) = 1 := by
          rw [← map_pow, hπ_odd, map_one]
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs1 | hs1
        · exact hs1
        · rw [hs1, Odd.neg_one_pow hodd] at h1
          contradiction
      have hg_s : ∀ i : Fin 3, g (s i) = s (π i) := by
        intro i
        have hperm : (eR (π i) : K3) = g (s i) := by
          change (eR (permFun g i) : K3) = g (s i)
          rw [hperm_apply, Equiv.apply_symm_apply]
          rfl
        exact hperm.symm
      have hδ_perm : ∀ p : Equiv.Perm (Fin 3), Equiv.Perm.sign p = 1 →
          (s (p 0) - s (p 1)) * (s (p 1) - s (p 2)) * (s (p 2) - s (p 0)) =
          (s 0 - s 1) * (s 1 - s 2) * (s 2 - s 0) := by
        intro p hp
        have hcases : ∀ q : Equiv.Perm (Fin 3), Equiv.Perm.sign q = 1 →
            (q 0 = 0 ∧ q 1 = 1 ∧ q 2 = 2) ∨ (q 0 = 1 ∧ q 1 = 2 ∧ q 2 = 0) ∨
            (q 0 = 2 ∧ q 1 = 0 ∧ q 2 = 1) := by decide
        rcases hcases p hp with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
          rw [h0, h1, h2] <;> ring
      calc g δ = (g (s 0) - g (s 1)) * (g (s 1) - g (s 2)) * (g (s 2) - g (s 0)) := by
            simp [δ]
        _ = (s (π 0) - s (π 1)) * (s (π 1) - s (π 2)) * (s (π 2) - s (π 0)) := by
            rw [hg_s 0, hg_s 1, hg_s 2]
        _ = δ := hδ_perm π hsgn
    have hIsGal : IsGalois GenericBase K3 := IsGalois.of_separable_splitting_field hR_sep
    have hδ_bot : δ ∈ (⊥ : IntermediateField GenericBase K3) := by
      rw [← IsGalois.fixedField_top (F := GenericBase) (E := K3)]
      intro g
      exact hδ_fix g.1
    obtain ⟨d, hd⟩ := IntermediateField.mem_bot.mp hδ_bot
    apply generic_resolvent_disc_not_isSquare
    refine ⟨d, ?_⟩
    apply RingHom.injective (algebraMap GenericBase K3)
    rw [map_mul, ← pow_two, hd, hδ_sq]
  have hle6 : Nat.card R.Gal ≤ 6 := by
    classical
    have hinj := Polynomial.Gal.galActionHom_injective R K3
    have hle := Nat.card_le_card_of_injective _ hinj
    have hc : Nat.card (Equiv.Perm (R.rootSet K3)) ≤ 6 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm]
      have hr : Fintype.card (R.rootSet K3) ≤ 3 := by
        rw [Polynomial.card_rootSet_eq_natDegree hR_sep (Polynomial.SplittingField.splits R),
          kleinResolvent_natDegree]
      calc (Fintype.card (R.rootSet K3)).factorial ≤ Nat.factorial 3 := Nat.factorial_le hr
        _ = 6 := by decide
    exact hle.trans hc
  have hdvd6 : 6 ∣ Nat.card R.Gal := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd hdvd2 hdvd3
  have hpos : 0 < Nat.card R.Gal := Nat.card_pos
  have hcard6 : Nat.card R.Gal = 6 := le_antisymm hle6 (Nat.le_of_dvd hpos hdvd6)
  rw [← Polynomial.Gal.card_of_separable hR_sep, hcard6]

private lemma kleinQuad_separable_of_deriv_ne {E : Type*} [Field E] [CharZero E]
    (e1 e2 si : E) (hd_ne : 3 * si ^ 2 - 2 * e1 * si + e2 ≠ 0) :
    (kleinQuad e1 e2 si).Separable := by
  let d := 3 * si ^ 2 - 2 * e1 * si + e2
  show IsCoprime (kleinQuad e1 e2 si) (Polynomial.derivative (kleinQuad e1 e2 si))
  refine ⟨Polynomial.C (-4 * d⁻¹), Polynomial.C d⁻¹ * (2 * X - Polynomial.C si), ?_⟩
  have hder : Polynomial.derivative (kleinQuad e1 e2 si) = 2 * X - Polynomial.C si := by
    simp [kleinQuad]
    ring
  rw [hder]
  have hconst : (2 * si * (e1 - si) - e2) / 4 = (si ^ 2 - d) / 4 := by
    dsimp only [d]; ring
  have hq_eq : kleinQuad e1 e2 si = X ^ 2 - Polynomial.C si * X + Polynomial.C ((si ^ 2 - d) / 4) := by
    simp only [kleinQuad, hconst]
  rw [hq_eq]
  have hring :
      Polynomial.C (-4 * d⁻¹) * (X ^ 2 - Polynomial.C si * X + Polynomial.C ((si ^ 2 - d) / 4)) +
        Polynomial.C d⁻¹ * (2 * X - Polynomial.C si) * (2 * X - Polynomial.C si) =
      (Polynomial.C (-4 * d⁻¹) + 4 * Polynomial.C d⁻¹) * X ^ 2 +
        (-(Polynomial.C (-4 * d⁻¹) * Polynomial.C si) - 4 * Polynomial.C d⁻¹ * Polynomial.C si) * X +
        (Polynomial.C (-4 * d⁻¹) * Polynomial.C ((si ^ 2 - d) / 4) + Polynomial.C d⁻¹ * Polynomial.C si ^ 2) := by
    ring
  rw [hring]
  have h2 : Polynomial.C (-4 * d⁻¹) + 4 * Polynomial.C d⁻¹ = 0 := by
    rw [show (4 : E[X]) = Polynomial.C 4 from rfl, ← map_mul, ← map_add,
      show -4 * d⁻¹ + 4 * d⁻¹ = 0 by ring, map_zero]
  have h1 : -(Polynomial.C (-4 * d⁻¹) * Polynomial.C si) - 4 * Polynomial.C d⁻¹ * Polynomial.C si = 0 := by
    rw [show (4 : E[X]) = Polynomial.C 4 from rfl, ← map_mul, ← map_neg,
      ← map_mul, ← map_mul, ← map_sub,
      show -(-4 * d⁻¹ * si) - 4 * d⁻¹ * si = 0 by ring, map_zero]
  have h0 : Polynomial.C (-4 * d⁻¹) * Polynomial.C ((si ^ 2 - d) / 4) +
      Polynomial.C d⁻¹ * Polynomial.C si ^ 2 = 1 := by
    rw [← map_pow, ← map_mul, ← map_mul, ← map_add]
    calc Polynomial.C (-4 * d⁻¹ * ((si ^ 2 - d) / 4) + d⁻¹ * si ^ 2)
        = Polynomial.C (d⁻¹ * d) := by congr 1; ring
      _ = 1 := by rw [inv_mul_cancel₀ hd_ne, map_one]
  rw [h2, h1, h0]
  ring

private lemma kleinQuad_isCoprime {E : Type*} [Field E] [CharZero E]
    (s : Fin 3 → E) (hs_inj : Function.Injective s)
    {i j : Fin 3} (hij : i ≠ j) :
    IsCoprime (kleinQuad (s 0 + s 1 + s 2) (s 0 * s 1 + s 1 * s 2 + s 2 * s 0) (s i))
      (kleinQuad (s 0 + s 1 + s 2) (s 0 * s 1 + s 1 * s 2 + s 2 * s 0) (s j)) := by
  let e1 := s 0 + s 1 + s 2
  let e2 := s 0 * s 1 + s 1 * s 2 + s 2 * s 0
  have hex3 : ∀ u v : Fin 3, u ≠ v → ∃ k : Fin 3, k ≠ u ∧ k ≠ v := by decide
  rcases hex3 i j hij with ⟨k, hki, hkj⟩
  have hsi_j : s i ≠ s j := hs_inj.ne hij
  have hsk_i : s k ≠ s i := hs_inj.ne hki
  have hsk_j : s k ≠ s j := hs_inj.ne hkj
  have hsum : e1 = s i + s j + s k := by
    dsimp only [e1]
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
    rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
      first | exact False.elim (hij rfl) | exact False.elim (hki rfl) | exact False.elim (hkj rfl) | ring
  have hprod2 : e2 = s i * s j + s j * s k + s k * s i := by
    dsimp only [e2]
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
    rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
      first | exact False.elim (hij rfl) | exact False.elim (hki rfl) | exact False.elim (hkj rfl) | ring
  let val := (s k - s i) * (s k - s j) / 4
  have hval_ne : val ≠ 0 := div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hsk_i) (sub_ne_zero.mpr hsk_j)) (by norm_num)
  have hdiff : kleinQuad e1 e2 (s i) - kleinQuad e1 e2 (s j) =
      Polynomial.C (s j - s i) * (X - Polynomial.C (s k / 2)) := by
    have h1 : kleinQuad e1 e2 (s i) - kleinQuad e1 e2 (s j) =
        Polynomial.C (s j - s i) * X + Polynomial.C ((2 * s i * (e1 - s i) - e2) / 4 - (2 * s j * (e1 - s j) - e2) / 4) := by
      simp only [kleinQuad, map_sub]; ring
    have h2 : Polynomial.C (s j - s i) * (X - Polynomial.C (s k / 2)) =
        Polynomial.C (s j - s i) * X + Polynomial.C (-((s j - s i) * (s k / 2))) := by
      rw [mul_sub, sub_eq_add_neg, ← map_mul, ← map_neg]
    rw [h1, h2]
    congr 2
    rw [hsum, hprod2]
    ring
  have hdiv_i : kleinQuad e1 e2 (s i) - Polynomial.C val =
      (X - Polynomial.C (s k / 2)) * (X + Polynomial.C (s k / 2 - s i)) := by
    have h1 : kleinQuad e1 e2 (s i) - Polynomial.C val =
        X ^ 2 - Polynomial.C (s i) * X - Polynomial.C (val - (2 * s i * (e1 - s i) - e2) / 4) := by
      simp only [kleinQuad, map_sub]; ring
    have h2 : (X - Polynomial.C (s k / 2)) * (X + Polynomial.C (s k / 2 - s i)) =
        X ^ 2 - Polynomial.C (s i) * X - Polynomial.C ((s k / 2) * (s k / 2 - s i)) := by
      have hc1 : Polynomial.C (s k / 2 - s i) - Polynomial.C (s k / 2) = -Polynomial.C (s i) := by
        rw [← map_sub, ← map_neg]; congr 1; ring
      calc (X - Polynomial.C (s k / 2)) * (X + Polynomial.C (s k / 2 - s i))
          = X ^ 2 + (Polynomial.C (s k / 2 - s i) - Polynomial.C (s k / 2)) * X -
            Polynomial.C (s k / 2) * Polynomial.C (s k / 2 - s i) := by ring
        _ = X ^ 2 - Polynomial.C (s i) * X - Polynomial.C ((s k / 2) * (s k / 2 - s i)) := by
            rw [hc1, ← map_mul]; ring
    rw [h1, h2]
    congr 2
    dsimp only [val]
    rw [hsum, hprod2]
    ring
  let A := Polynomial.C val⁻¹ - Polynomial.C ((val * (s j - s i))⁻¹) * (X + Polynomial.C (s k / 2 - s i))
  let B := Polynomial.C ((val * (s j - s i))⁻¹) * (X + Polynomial.C (s k / 2 - s i))
  refine ⟨A, B, ?_⟩
  have hcomb : A * kleinQuad e1 e2 (s i) + B * kleinQuad e1 e2 (s j) =
      Polynomial.C val⁻¹ * kleinQuad e1 e2 (s i) -
      Polynomial.C ((val * (s j - s i))⁻¹) * (X + Polynomial.C (s k / 2 - s i)) *
        (kleinQuad e1 e2 (s i) - kleinQuad e1 e2 (s j)) := by
    simp only [A, B]; ring
  rw [hcomb, hdiff]
  have h1 : Polynomial.C ((val * (s j - s i))⁻¹) * (X + Polynomial.C (s k / 2 - s i)) *
      (Polynomial.C (s j - s i) * (X - Polynomial.C (s k / 2))) =
      Polynomial.C val⁻¹ * (kleinQuad e1 e2 (s i) - Polynomial.C val) := by
    rw [hdiv_i]
    have hc : Polynomial.C ((val * (s j - s i))⁻¹) * Polynomial.C (s j - s i) = Polynomial.C val⁻¹ := by
      rw [← map_mul]
      congr 1
      have hji : s j - s i ≠ 0 := sub_ne_zero.mpr hsi_j.symm
      field_simp [hval_ne, hji]
    calc Polynomial.C ((val * (s j - s i))⁻¹) * (X + Polynomial.C (s k / 2 - s i)) *
          (Polynomial.C (s j - s i) * (X - Polynomial.C (s k / 2)))
        = (Polynomial.C ((val * (s j - s i))⁻¹) * Polynomial.C (s j - s i)) *
          ((X - Polynomial.C (s k / 2)) * (X + Polynomial.C (s k / 2 - s i))) := by ring
      _ = Polynomial.C val⁻¹ * ((X - Polynomial.C (s k / 2)) * (X + Polynomial.C (s k / 2 - s i))) := by
          rw [hc]
  rw [h1]
  calc Polynomial.C val⁻¹ * kleinQuad e1 e2 (s i) -
      Polynomial.C val⁻¹ * (kleinQuad e1 e2 (s i) - Polynomial.C val)
      = Polynomial.C val⁻¹ * Polynomial.C val := by ring
    _ = Polynomial.C (val⁻¹ * val) := (map_mul _ _ _).symm
    _ = 1 := by rw [inv_mul_cancel₀ hval_ne, map_one]

private lemma genericKleinPoly_separable : (kleinPoly genericKleinCoeffs).Separable := by
  let R := kleinResolvent genericKleinCoeffs
  let K3 := R.SplittingField
  have hR_sep : R.Separable := generic_resolvent_irreducible.separable
  have hR_splits : (R.map (algebraMap GenericBase K3)).Splits := Polynomial.SplittingField.splits R
  have hR_card : (R.map (algebraMap GenericBase K3)).roots.card = 3 := by
    rw [← hR_splits.natDegree_eq_card_roots, Polynomial.natDegree_map, kleinResolvent_natDegree]
  let s : Fin 3 → K3 := fun i => (R.map (algebraMap GenericBase K3)).roots.toList[i.1]'(by
    rw [Multiset.length_toList, hR_card]; exact i.2)
  have hs_prod : R.map (algebraMap GenericBase K3) = ∏ i : Fin 3, (X - Polynomial.C (s i)) := by
    rw [hR_splits.eq_prod_roots_of_monic ((kleinResolvent_monic _).map _)]
    have hl : (R.map (algebraMap GenericBase K3)).roots =
        Multiset.ofList (R.map (algebraMap GenericBase K3)).roots.toList := (Multiset.coe_toList _).symm
    rw [hl, Multiset.map_coe, Multiset.prod_coe, ← List.prod_ofFn]
    congr 1
    exact List.ext_getElem (by simp [hR_card]) (fun i h1 h2 => by
      simp only [List.getElem_map, List.getElem_ofFn, s])
  have hs_nodup : (R.map (algebraMap GenericBase K3)).roots.Nodup := Polynomial.nodup_roots hR_sep.map
  have hs_inj : Function.Injective s := by
    intro i j hij
    have hnodup_list : (R.map (algebraMap GenericBase K3)).roots.toList.Nodup :=
      Multiset.coe_nodup.mp (by simpa using hs_nodup)
    exact Fin.ext (List.Nodup.getElem_inj_iff hnodup_list |>.mp hij)
  have hres : X ^ 3 - Polynomial.C (algebraMap GenericBase K3 (kleinE1 genericKleinCoeffs)) * X ^ 2 +
      Polynomial.C (algebraMap GenericBase K3 (kleinE2 genericKleinCoeffs)) * X -
      Polynomial.C (algebraMap GenericBase K3 (kleinE3 genericKleinCoeffs)) =
      ∏ i : Fin 3, (X - Polynomial.C (s i)) := by
    simpa [R, kleinResolvent] using hs_prod
  obtain ⟨he1, he2, he3⟩ := resolvent_vieta hres
  have hf_fact := klein_poly_factorization genericKleinCoeffs genericKleinCoeffs_0_ne
    genericKleinCoeffs_6_ne genericKleinCoeffs_isKlein s hs_prod
  rw [← Polynomial.separable_map (algebraMap GenericBase K3), hf_fact]
  have ha6_ne : algebraMap GenericBase K3 (genericKleinCoeffs 6) ≠ 0 := by
    simpa only [map_zero] using
      (RingHom.injective (algebraMap GenericBase K3)).ne genericKleinCoeffs_6_ne
  have hC_sep : (Polynomial.C (algebraMap GenericBase K3 (genericKleinCoeffs 6))).Separable :=
    (Polynomial.separable_C _).mpr ha6_ne.isUnit
  have hC_cop : ∀ p : K3[X], IsCoprime (Polynomial.C (algebraMap GenericBase K3 (genericKleinCoeffs 6))) p := by
    intro p
    obtain ⟨u, hu⟩ := Polynomial.isUnit_C.mpr ha6_ne.isUnit
    exact ⟨(u⁻¹ : K3[X]ˣ), 0, by rw [← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one, zero_mul, add_zero]⟩
  refine hC_sep.mul ?_ (hC_cop _)
  have hs01 : s 0 ≠ s 1 := hs_inj.ne (by decide)
  have hs12 : s 1 ≠ s 2 := hs_inj.ne (by decide)
  have hs20 : s 2 ≠ s 0 := hs_inj.ne (by decide)
  have hprod_ne : -((s 0 - s 1) * (s 1 - s 2) * (s 2 - s 0)) ^ 2 ≠ 0 := by
    simp [sub_ne_zero.mpr hs01, sub_ne_zero.mpr hs12, sub_ne_zero.mpr hs20]
  have hQ_sep : ∀ i : Fin 3,
      (kleinQuad (algebraMap GenericBase K3 (kleinE1 genericKleinCoeffs))
        (algebraMap GenericBase K3 (kleinE2 genericKleinCoeffs)) (s i)).Separable := by
    intro i
    refine kleinQuad_separable_of_deriv_ne _ _ (s i) ?_
    rw [he1, he2]
    have hprod_val : (3 * s 0 ^ 2 - 2 * (s 0 + s 1 + s 2) * s 0 + (s 0 * s 1 + s 1 * s 2 + s 2 * s 0)) *
        (3 * s 1 ^ 2 - 2 * (s 0 + s 1 + s 2) * s 1 + (s 0 * s 1 + s 1 * s 2 + s 2 * s 0)) *
        (3 * s 2 ^ 2 - 2 * (s 0 + s 1 + s 2) * s 2 + (s 0 * s 1 + s 1 * s 2 + s 2 * s 0)) ≠ 0 := by
      rw [cubic_deriv_prod_eq s]
      exact hprod_ne
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl <;> intro h0 <;> simp [h0] at hprod_val
  have hQ_cop : ∀ {i j : Fin 3}, i ≠ j →
      IsCoprime (kleinQuad (algebraMap GenericBase K3 (kleinE1 genericKleinCoeffs))
        (algebraMap GenericBase K3 (kleinE2 genericKleinCoeffs)) (s i))
        (kleinQuad (algebraMap GenericBase K3 (kleinE1 genericKleinCoeffs))
          (algebraMap GenericBase K3 (kleinE2 genericKleinCoeffs)) (s j)) := by
    intro i j hij
    rw [he1, he2]
    exact kleinQuad_isCoprime s hs_inj hij
  rw [Fin.prod_univ_three]
  exact ((hQ_sep 0).mul (hQ_sep 1) (hQ_cop (by decide))).mul (hQ_sep 2)
    ((hQ_cop (by decide)).mul_left (hQ_cop (by decide)))

private lemma quad_step_linear_indep {F L : Type*} [Field F] [CharZero F] [Field L] [Algebra F L]
    {d : F} (hd : ¬ IsSquare d) {x : L} (hx : x ^ 2 = algebraMap F L d) :
    2 ≤ Module.finrank F F⟮x⟯ ∧
    ∀ u : F⟮x⟯, ∃ a b : F, (u : L) = algebraMap F L a + algebraMap F L b * x := by
  have hint : IsIntegral F x := ⟨X ^ 2 - Polynomial.C d, by monicity!, by
    simp [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X, hx]⟩
  have : FiniteDimensional F F⟮x⟯ := IntermediateField.adjoin.finiteDimensional hint
  have hlin : LinearIndependent F (fun i : Fin 2 => if i = 0 then (1 : F⟮x⟯) else IntermediateField.AdjoinSimple.gen F x) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hL := congrArg (F⟮x⟯.val) hc
    simp only [Fin.sum_univ_two, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
      map_add, map_mul, map_zero, Algebra.smul_def, mul_one,
      AlgHom.commutes] at hL
    have hgen : F⟮x⟯.val (IntermediateField.AdjoinSimple.gen F x) = x := rfl
    rw [hgen] at hL
    have hb0 : c 1 = 0 := by
      by_contra h1
      apply hd
      refine ⟨-c 0 / c 1, ?_⟩
      apply RingHom.injective (algebraMap F L)
      have hx_eq : x = algebraMap F L (-c 0 / c 1) := by
        rw [map_div₀, map_neg]
        have hc1_ne : algebraMap F L (c 1) ≠ 0 := by
          simpa only [map_zero] using (RingHom.injective (algebraMap F L)).ne h1
        apply eq_div_of_mul_eq hc1_ne
        linear_combination hL
      rw [← pow_two, map_pow, ← hx_eq, hx]
    have ha0 : c 0 = 0 := by
      rw [hb0, map_zero, zero_mul, add_zero] at hL
      exact (RingHom.injective (algebraMap F L)) (hL.trans (map_zero _).symm)
    fin_cases i <;> assumption
  have hrank : 2 ≤ Module.finrank F F⟮x⟯ := by
    simpa using hlin.fintype_card_le_finrank
  refine ⟨hrank, fun u => ?_⟩
  let S : IntermediateField F L :=
    { carrier := {y : L | ∃ a b : F, y = algebraMap F L a + algebraMap F L b * x}
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        exact ⟨a₁ + a₂, b₁ + b₂, by simp only [map_add]; ring⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        refine ⟨a₁ * a₂ + d * b₁ * b₂, a₁ * b₂ + a₂ * b₁, ?_⟩
        simp only [map_add, map_mul]
        calc (algebraMap F L a₁ + algebraMap F L b₁ * x) * (algebraMap F L a₂ + algebraMap F L b₂ * x)
            = algebraMap F L a₁ * algebraMap F L a₂ +
              algebraMap F L b₁ * algebraMap F L b₂ * x ^ 2 +
              (algebraMap F L a₁ * algebraMap F L b₂ + algebraMap F L a₂ * algebraMap F L b₁) * x := by ring
          _ = _ := by rw [hx]; ring
      algebraMap_mem' := fun a => ⟨a, 0, by simp⟩
      inv_mem' := by
        rintro y ⟨a, b, rfl⟩
        by_cases hy : algebraMap F L a + algebraMap F L b * x = 0
        · rw [hy, inv_zero]; exact ⟨0, 0, by simp⟩
        have hdenom : a ^ 2 - d * b ^ 2 ≠ 0 := by
          intro hz
          by_cases hb : b = 0
          · rw [hb] at hz; simp at hz
            apply hy; simp [hz, hb]
          · apply hd
            refine ⟨a / b, ?_⟩
            field_simp [hb]
            linear_combination -hz
        refine ⟨a / (a ^ 2 - d * b ^ 2), -b / (a ^ 2 - d * b ^ 2), ?_⟩
        have hmul : (algebraMap F L a + algebraMap F L b * x) *
            (algebraMap F L (a / (a ^ 2 - d * b ^ 2)) +
              algebraMap F L (-b / (a ^ 2 - d * b ^ 2)) * x) = 1 := by
          have hdL : algebraMap F L (a ^ 2 - d * b ^ 2) ≠ 0 := by
            simpa only [map_zero] using (RingHom.injective (algebraMap F L)).ne hdenom
          simp only [map_div₀, map_neg, map_sub, map_pow, map_mul]
          calc (algebraMap F L a + algebraMap F L b * x) *
                (algebraMap F L a / (algebraMap F L a ^ 2 - algebraMap F L d * algebraMap F L b ^ 2) +
                  -(algebraMap F L b) / (algebraMap F L a ^ 2 - algebraMap F L d * algebraMap F L b ^ 2) * x)
              = (algebraMap F L a ^ 2 - algebraMap F L b ^ 2 * x ^ 2) /
                (algebraMap F L a ^ 2 - algebraMap F L d * algebraMap F L b ^ 2) := by ring
            _ = (algebraMap F L a ^ 2 - algebraMap F L d * algebraMap F L b ^ 2) /
                (algebraMap F L a ^ 2 - algebraMap F L d * algebraMap F L b ^ 2) := by rw [hx]; ring
            _ = 1 := div_self (by simpa [map_sub, map_pow, map_mul] using hdL)
        exact inv_eq_of_mul_eq_one_right hmul }
  have hxS : x ∈ S := ⟨0, 1, by simp⟩
  have hle : F⟮x⟯ ≤ S := IntermediateField.adjoin_le_iff.mpr (by simpa using hxS)
  exact hle u.2

private lemma quad_step_not_square {F L : Type*} [Field F] [CharZero F] [Field L] [Algebra F L]
    {d : F} (hd : ¬ IsSquare d) {x : L} (hx : x ^ 2 = algebraMap F L d)
    {d' : F} (hd' : ¬ IsSquare d') (hdd' : ¬ IsSquare (d * d')) :
    ¬ IsSquare (algebraMap F F⟮x⟯ d') := by
  rintro ⟨u, hu⟩
  obtain ⟨a, b, hab⟩ := (quad_step_linear_indep hd hx).2 u
  have huL : (u : L) ^ 2 = algebraMap F L d' := by
    have := congrArg (fun z : F⟮x⟯ => (z : L)) hu.symm
    simpa [pow_two] using this
  rw [hab] at huL
  have hlin : (algebraMap F L (a ^ 2 + d * b ^ 2 - d')) + algebraMap F L (2 * a * b) * x = 0 := by
    calc _ = (algebraMap F L a + algebraMap F L b * x) ^ 2 - algebraMap F L d' -
            (algebraMap F L b ^ 2 * (x ^ 2 - algebraMap F L d)) := by
          simp only [map_sub, map_add, map_pow, map_mul, map_ofNat]; ring
      _ = 0 := by rw [huL, hx]; ring
  have h2ab : 2 * a * b = 0 := by
    by_contra hne
    apply hd
    refine ⟨-(a ^ 2 + d * b ^ 2 - d') / (2 * a * b), ?_⟩
    apply RingHom.injective (algebraMap F L)
    have hx_eq : x = algebraMap F L (-(a ^ 2 + d * b ^ 2 - d') / (2 * a * b)) := by
      have hneL : algebraMap F L (2 * a * b) ≠ 0 := by
        simpa only [map_zero] using (RingHom.injective (algebraMap F L)).ne hne
      rw [map_div₀, map_neg]
      apply eq_div_of_mul_eq hneL
      linear_combination hlin
    rw [← pow_two, map_pow, ← hx_eq, hx]
  have hab0 : a = 0 ∨ b = 0 := by
    rcases mul_eq_zero.mp h2ab with ha | hb
    · left; exact (mul_eq_zero.mp ha).resolve_left (by norm_num)
    · right; exact hb
  rcases hab0 with rfl | rfl
  · simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul, add_zero, map_zero] at hlin
    have hdb : d * b ^ 2 = d' := by
      apply RingHom.injective (algebraMap F L)
      simpa [sub_eq_zero] using hlin
    apply hdd'
    exact ⟨d * b, by linear_combination -d * hdb⟩
  · simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul, add_zero, map_zero] at hlin
    have ha2 : a ^ 2 = d' := by
      apply RingHom.injective (algebraMap F L)
      simpa [sub_eq_zero] using hlin
    apply hd'
    exact ⟨a, by rw [← ha2, pow_two]⟩

private lemma kummer_three_step {K : Type*} [Field K] [CharZero K] {L : Type*} [Field L]
    [Algebra K L] [FiniteDimensional K L] (d : Fin 3 → K) (r : Fin 3 → L)
    (hr : ∀ i, r i ^ 2 = algebraMap K L (d i))
    (hnsq : ∀ mask : Fin 3 → Bool, (∃ i, mask i = true) →
      ¬ IsSquare (∏ i : Fin 3, if mask i then d i else 1)) :
    8 ≤ Module.finrank K L := by
  have h0_nsq : ¬ IsSquare (d 0) := by
    simpa [Fin.prod_univ_three] using hnsq (fun i => decide (i = 0)) ⟨0, rfl⟩
  have h1_nsq : ¬ IsSquare (d 1) := by
    simpa [Fin.prod_univ_three] using hnsq (fun i => decide (i = 1)) ⟨1, rfl⟩
  have h01_nsq : ¬ IsSquare (d 0 * d 1) := by
    have h := hnsq (fun i => decide (i = 0 ∨ i = 1)) ⟨0, rfl⟩
    simpa [Fin.prod_univ_three] using h
  have h2_nsq : ¬ IsSquare (d 2) := by
    simpa [Fin.prod_univ_three] using hnsq (fun i => decide (i = 2)) ⟨2, rfl⟩
  have h02_nsq : ¬ IsSquare (d 0 * d 2) := by
    have h := hnsq (fun i => decide (i = 0 ∨ i = 2)) ⟨0, rfl⟩
    simpa [Fin.prod_univ_three] using h
  have h12_nsq : ¬ IsSquare (d 1 * d 2) := by
    have h := hnsq (fun i => decide (i = 1 ∨ i = 2)) ⟨1, rfl⟩
    simpa [Fin.prod_univ_three] using h
  have h012_nsq : ¬ IsSquare (d 0 * d 1 * d 2) := by
    have h := hnsq (fun _ => true) ⟨0, rfl⟩
    simpa [Fin.prod_univ_three, mul_assoc] using h
  let F1 := K⟮r 0⟯
  have hF1_rank : 2 ≤ Module.finrank K F1 := (quad_step_linear_indep h0_nsq (hr 0)).1
  have h1_F1 : ¬ IsSquare (algebraMap K F1 (d 1)) :=
    quad_step_not_square h0_nsq (hr 0) h1_nsq h01_nsq
  have h2_F1 : ¬ IsSquare (algebraMap K F1 (d 2)) :=
    quad_step_not_square h0_nsq (hr 0) h2_nsq h02_nsq
  have h12_F1 : ¬ IsSquare (algebraMap K F1 (d 1) * algebraMap K F1 (d 2)) := by
    rw [← map_mul]
    exact quad_step_not_square h0_nsq (hr 0) h12_nsq (by simpa [mul_assoc] using h012_nsq)
  let F2 := F1⟮r 1⟯
  have hF2_rank : 2 ≤ Module.finrank F1 F2 :=
    (quad_step_linear_indep h1_F1 (hr 1)).1
  have h2_F2 : ¬ IsSquare (algebraMap F1 F2 (algebraMap K F1 (d 2))) :=
    quad_step_not_square h1_F1 (hr 1) h2_F1 h12_F1
  let F3 := F2⟮r 2⟯
  have hF3_rank : 2 ≤ Module.finrank F2 F3 :=
    (quad_step_linear_indep h2_F2 (hr 2)).1
  have : Module.Finite F2 F3 := by
    refine IntermediateField.adjoin.finiteDimensional
      ⟨X ^ 2 - Polynomial.C (algebraMap F1 F2 (algebraMap K F1 (d 2))), by monicity!, ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
    rw [hr 2, ← IsScalarTower.algebraMap_apply F1 F2 L, ← IsScalarTower.algebraMap_apply K F1 L,
      sub_self]
  have : Module.Finite K F2 := Module.Finite.trans F1 F2
  let : Algebra K F3 := RingHom.toAlgebra ((algebraMap F2 F3).comp (algebraMap K F2))
  have : IsScalarTower K F2 F3 := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hmul1 : Module.finrank K F2 = Module.finrank K F1 * Module.finrank F1 F2 :=
    (Module.finrank_mul_finrank K F1 F2).symm
  have hmul2 : Module.finrank K F3 = Module.finrank K F2 * Module.finrank F2 F3 :=
    (Module.finrank_mul_finrank K F2 F3).symm
  let f3L : F3 →ₗ[K] L :=
    { toFun := fun z => (z : L)
      map_add' := fun _ _ => rfl
      map_smul' := fun c z => by
        simp only [RingHom.id_apply, Algebra.smul_def]
        rfl }
  have hle_F3 : Module.finrank K F3 ≤ Module.finrank K L :=
    LinearMap.finrank_le_finrank_of_injective (f := f3L) (fun _ _ h => Subtype.ext h)
  nlinarith [hF1_rank, hF2_rank, hF3_rank, hmul1, hmul2, hle_F3]

private lemma mul_bound_near {a b a0 b0 ε δ B : ℝ}
    (ha : -ε < a - a0 ∧ a - a0 < ε) (hb : -δ < b - b0 ∧ b - b0 < δ)
    (hB : ε * |b0| + δ * |a0| + ε * δ ≤ B) :
    -B < a * b - a0 * b0 ∧ a * b - a0 * b0 < B := by
  have h1 : |a - a0| < ε := abs_lt.mpr ha
  have h2 : |b - b0| < δ := abs_lt.mpr hb
  have hε : 0 < ε := lt_of_le_of_lt (abs_nonneg _) h1
  have hδ : 0 < δ := lt_of_le_of_lt (abs_nonneg _) h2
  have hm : |a - a0| * |b - b0| < ε * δ :=
    calc |a - a0| * |b - b0| ≤ ε * |b - b0| := mul_le_mul_of_nonneg_right h1.le (abs_nonneg _)
      _ < ε * δ := mul_lt_mul_of_pos_left h2 hε
  have h1b : |a - a0| * |b0| ≤ ε * |b0| := mul_le_mul_of_nonneg_right h1.le (abs_nonneg _)
  have h2a : |a0| * |b - b0| ≤ δ * |a0| := by
    rw [mul_comm δ]; exact mul_le_mul_of_nonneg_left h2.le (abs_nonneg _)
  have h3 : |a * b - a0 * b0| < ε * |b0| + δ * |a0| + ε * δ := by
    have : a * b - a0 * b0 = (a - a0) * (b - b0) + (a - a0) * b0 + a0 * (b - b0) := by ring
    rw [this]
    have htr : |(a - a0) * (b - b0) + (a - a0) * b0 + a0 * (b - b0)| ≤
        |(a - a0) * (b - b0)| + |(a - a0) * b0| + |a0 * (b - b0)| := by
      calc |(a - a0) * (b - b0) + (a - a0) * b0 + a0 * (b - b0)|
          ≤ |(a - a0) * (b - b0) + (a - a0) * b0| + |a0 * (b - b0)| := abs_add_le _ _
        _ ≤ |(a - a0) * (b - b0)| + |(a - a0) * b0| + |a0 * (b - b0)| := by
            linarith [abs_add_le ((a - a0) * (b - b0)) ((a - a0) * b0)]
    rw [abs_mul, abs_mul, abs_mul] at htr
    linarith
  exact abs_lt.mp (lt_of_lt_of_le h3 hB)

private lemma real_embedding_near_target :
    ∃ ι : GenericBase →ₐ[ℚ] ℝ,
      |ι (kleinE1 genericKleinCoeffs)| < 1 / 100 ∧
      |ι (kleinE2 genericKleinCoeffs) + 4| < 1 / 100 ∧
      |ι (kleinE3 genericKleinCoeffs) - 1| < 1 / 100 := by
  obtain ⟨sB, hsB⟩ := exists_isTranscendenceBasis ℚ ℝ
  have hsB_inf : Infinite sB := by
    by_contra hfin
    have : Finite sB := not_infinite_iff_finite.mp hfin
    let A := IntermediateField.adjoin ℚ (Set.range ((↑) : sB → ℝ))
    have hA_cnt : Countable A := by
      have hcnt_mv : Countable (MvPolynomial sB ℚ) :=
        Function.Injective.countable
          (f := (AddMonoidAlgebra.coeff : MvPolynomial sB ℚ → (sB →₀ ℕ) →₀ ℚ))
          (fun ⟨_⟩ ⟨_⟩ h => congrArg AddMonoidAlgebra.ofCoeff h)
      let ev : MvPolynomial sB ℚ →ₐ[ℚ] ℝ := MvPolynomial.aeval ((↑) : sB → ℝ)
      let K0 : IntermediateField ℚ ℝ :=
        { carrier := {x : ℝ | ∃ p q : MvPolynomial sB ℚ, ev q ≠ 0 ∧ x = ev p / ev q}
          add_mem' := by
            rintro _ _ ⟨p1, q1, hq1, rfl⟩ ⟨p2, q2, hq2, rfl⟩
            refine ⟨p1 * q2 + p2 * q1, q1 * q2, ?_, ?_⟩
            · rw [map_mul]; exact mul_ne_zero hq1 hq2
            · rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hq1 hq2]; ring
          zero_mem' := ⟨0, 1, by simp, by simp⟩
          mul_mem' := by
            rintro _ _ ⟨p1, q1, hq1, rfl⟩ ⟨p2, q2, hq2, rfl⟩
            exact ⟨p1 * p2, q1 * q2, by rw [map_mul]; exact mul_ne_zero hq1 hq2,
              by rw [map_mul, map_mul, div_mul_div_comm]⟩
          one_mem' := ⟨1, 1, by simp, by simp⟩
          algebraMap_mem' := fun r => ⟨MvPolynomial.C r, 1, by simp, by simp [ev]⟩
          inv_mem' := by
            rintro _ ⟨p, q, hq, rfl⟩
            by_cases hp : ev p = 0
            · exact ⟨0, 1, by simp, by simp [hp]⟩
            · exact ⟨q, p, hp, by rw [inv_div]⟩ }
      have hAK0 : A ≤ K0 := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        exact ⟨MvPolynomial.X i, 1, by simp, by simp [ev]⟩
      let f : MvPolynomial sB ℚ × MvPolynomial sB ℚ → ℝ := fun pq => ev pq.1 / ev pq.2
      have hsub : (A : Set ℝ) ⊆ Set.range f := fun x hx => by
        obtain ⟨p, q, _, rfl⟩ := hAK0 hx
        exact ⟨(p, q), rfl⟩
      exact ((Set.countable_range f).mono hsub).to_subtype
    have hA_alg : Algebra.IsAlgebraic A ℝ := hsB.isAlgebraic_field
    have hR_le : Cardinal.mk ℝ ≤ Cardinal.mk A ⊔ Cardinal.aleph0 :=
      Algebra.IsAlgebraic.cardinalMk_le_max A ℝ
    have hA_le : Cardinal.mk A ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
    have hR_le_al : Cardinal.mk ℝ ≤ Cardinal.aleph0 := hR_le.trans (sup_le hA_le le_rfl)
    have hR_gt : Cardinal.aleph0 < Cardinal.mk ℝ := Cardinal.aleph0_lt_mk_iff.mpr inferInstance
    exact not_le_of_gt hR_gt hR_le_al
  let t : Fin 4 → ℝ := fun i => (Infinite.natEmbedding sB i).1
  have ht_inj : Function.Injective (fun i : Fin 4 => Infinite.natEmbedding sB i) :=
    (Infinite.natEmbedding sB).injective.comp Fin.val_injective
  have ht_indep : AlgebraicIndependent ℚ t := by
    change AlgebraicIndependent ℚ (Subtype.val ∘ fun i : Fin 4 => Infinite.natEmbedding sB i)
    exact hsB.1.comp _ ht_inj
  let M : ℝ := |t 0| + |t 1| + |t 2| + |t 3| + 1
  obtain ⟨N, hN⟩ := exists_nat_gt (10000 * M)
  have hN_pos : (0 : ℝ) < N := by
    have hM : 0 < M := by positivity
    linarith
  have hN_ne : (N : ℚ) ≠ 0 := by exact_mod_cast hN_pos.ne'
  let c : Fin 4 → ℚ := ![7, -4, -40, -20]
  let x : Fin 4 → ℝ := fun i => (c i : ℝ) + t i / N
  have hx_bound : ∀ i : Fin 4, |x i - (c i : ℝ)| < 1 / 10000 := by
    intro i
    simp only [x, add_sub_cancel_left, abs_div, abs_of_pos hN_pos]
    rw [div_lt_div_iff₀ hN_pos (by norm_num : (0 : ℝ) < 10000)]
    have hti : |t i| < M := by
      fin_cases i <;> dsimp [M] <;> linarith [abs_nonneg (t 0), abs_nonneg (t 1), abs_nonneg (t 2), abs_nonneg (t 3)]
    nlinarith
  have hx_indep : AlgebraicIndependent ℚ x := by
    let τ : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 4) ℚ :=
      MvPolynomial.aeval (fun i => MvPolynomial.C (c i) + MvPolynomial.C (1 / (N : ℚ)) * MvPolynomial.X i)
    let τinv : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 4) ℚ :=
      MvPolynomial.aeval (fun i => MvPolynomial.C (N : ℚ) * (MvPolynomial.X i - MvPolynomial.C (c i)))
    have hτ_inv : ∀ p, τinv (τ p) = p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a => simp [τ, τinv]
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p i hp =>
        simp only [map_mul, hp]
        congr 1
        simp only [τ, τinv, MvPolynomial.aeval_X, MvPolynomial.aeval_C, map_add, map_mul,
          MvPolynomial.algebraMap_eq]
        rw [← mul_assoc, ← MvPolynomial.C_mul, one_div_mul_cancel hN_ne, map_one]
        ring
    have hcomp : ∀ p, MvPolynomial.aeval x p = MvPolynomial.aeval t (τ p) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a => simp [τ]
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p i hp =>
        simp only [map_mul, hp, MvPolynomial.aeval_X, τ, map_add]
        congr 1
        have hrat : ∀ q : ℚ, algebraMap ℚ ℝ q = (q : ℝ) := fun _ => rfl
        simp only [x, MvPolynomial.aeval_C, hrat]
        push_cast
        ring
    rw [algebraicIndependent_iff_injective_aeval]
    intro p₁ p₂ hp
    rw [hcomp p₁, hcomp p₂] at hp
    have hτp : τ p₁ = τ p₂ := algebraicIndependent_iff_injective_aeval.mp ht_indep hp
    have := congrArg τinv hτp
    rwa [hτ_inv, hτ_inv] at this
  let ι : GenericBase →ₐ[ℚ] ℝ :=
    IsFractionRing.liftAlgHom (algebraicIndependent_iff_injective_aeval.mp hx_indep)
  have hx_eval : ∀ i : Fin 4, ι (algebraMap (MvPolynomial (Fin 4) ℚ) GenericBase (mvX i)) = x i := by
    intro i; simp [ι, mvX]
  have h0b := hx_bound 0; have h1b := hx_bound 1; have h2b := hx_bound 2; have h3b := hx_bound 3
  simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Rat.cast_ofNat,
    Rat.cast_neg, abs_lt] at h0b h1b h2b h3b
  have hx03 := mul_bound_near h0b h3b
    (by norm_num : (1 / 10000 : ℝ) * |-20| + (1 / 10000) * |7| + (1 / 10000) * (1 / 10000) ≤ 1 / 100)
  rw [show (7 : ℝ) * -20 = -140 by norm_num] at hx03
  have hx02 := mul_bound_near h0b h2b
    (by norm_num : (1 / 10000 : ℝ) * |-40| + (1 / 10000) * |7| + (1 / 10000) * (1 / 10000) ≤ 1 / 100)
  rw [show (7 : ℝ) * -40 = -280 by norm_num] at hx02
  have hx023 := mul_bound_near hx02 h3b
    (by norm_num : (1 / 100 : ℝ) * |-20| + (1 / 10000) * |-280| + (1 / 100) * (1 / 10000) ≤ 1 / 2)
  rw [show (-280 : ℝ) * -20 = 5600 by norm_num] at hx023
  have hx13 := mul_bound_near h1b h3b
    (by norm_num : (1 / 10000 : ℝ) * |-20| + (1 / 10000) * |-4| + (1 / 10000) * (1 / 10000) ≤ 1 / 100)
  rw [show (-4 : ℝ) * -20 = 80 by norm_num] at hx13
  have hx22 := mul_bound_near h2b h2b
    (by norm_num : (1 / 10000 : ℝ) * |-40| + (1 / 10000) * |-40| + (1 / 10000) * (1 / 10000) ≤ 1 / 100)
  rw [show (-40 : ℝ) * -40 = 1600 by norm_num] at hx22
  have hP4 : -(1 / 10 : ℝ) < ι (algebraMap _ GenericBase mvP4) + 2800 ∧
      ι (algebraMap _ GenericBase mvP4) + 2800 < 1 / 10 := by
    have hrew : ι (algebraMap _ GenericBase mvP4) = 5 * (x 1 * x 3) - 2 * (x 2 * x 2) := by
      simp only [mvP4, map_sub, map_mul, map_pow, map_ofNat, hx_eval]; ring
    rw [hrew]
    constructor <;> linarith [hx13.1, hx13.2, hx22.1, hx22.2]
  have hP4' : -(1 / 10 : ℝ) < ι (algebraMap _ GenericBase mvP4) - (-2800) ∧
      ι (algebraMap _ GenericBase mvP4) - (-2800) < 1 / 10 := by
    simpa [sub_neg_eq_add] using hP4
  have hP5a := mul_bound_near h1b hP4'
    (by norm_num : (1 / 10000 : ℝ) * |-2800| + (1 / 10) * |-4| + (1 / 10000) * (1 / 10) ≤ 1)
  have hP5 : -(10 : ℝ) < ι (algebraMap _ GenericBase mvP5) ∧
      ι (algebraMap _ GenericBase mvP5) < 10 := by
    have hrew : ι (algebraMap _ GenericBase mvP5) =
        5 * (x 1 * ι (algebraMap _ GenericBase mvP4)) - 10 * ((x 0 * x 2) * x 3) := by
      simp only [mvP5, map_sub, map_mul, map_ofNat, hx_eval]; ring
    rw [hrew]
    constructor <;> linarith [hP5a.1, hP5a.2, hx023.1, hx023.2]
  have hP6a := mul_bound_near h2b hP4'
    (by norm_num : (1 / 10000 : ℝ) * |-2800| + (1 / 10) * |-40| + (1 / 10000) * (1 / 10) ≤ 5)
  have hP6b := mul_bound_near hx03 h3b
    (by norm_num : (1 / 100 : ℝ) * |-20| + (1 / 10000) * |-140| + (1 / 100) * (1 / 10000) ≤ 1 / 2)
  have hP6 : -(20 : ℝ) < ι (algebraMap _ GenericBase mvP6) - 196000 ∧
      ι (algebraMap _ GenericBase mvP6) - 196000 < 20 := by
    have hrew : ι (algebraMap _ GenericBase mvP6) =
        2 * (x 2 * ι (algebraMap _ GenericBase mvP4)) - 10 * ((x 0 * x 3) * x 3) := by
      simp only [mvP6, map_sub, map_mul, map_pow, map_ofNat, hx_eval]; ring
    rw [hrew]
    constructor <;> linarith [hP6a.1, hP6a.2, hP6b.1, hP6b.2]
  have hN1 : -(20 : ℝ) < ι (algebraMap _ GenericBase mvN1) ∧
      ι (algebraMap _ GenericBase mvN1) < 20 := by
    have hrew : ι (algebraMap _ GenericBase mvN1) = -2 * ι (algebraMap _ GenericBase mvP5) := by
      simp only [mvN1, map_mul, map_neg, map_ofNat]
    rw [hrew]
    constructor <;> linarith [hP5.1, hP5.2]
  have hN2a := mul_bound_near h0b hP4'
    (by norm_num : (1 / 10000 : ℝ) * |-2800| + (1 / 10) * |7| + (1 / 10000) * (1 / 10) ≤ 2)
  have hN2 : -(100 : ℝ) < ι (algebraMap _ GenericBase mvN2) + 784000 ∧
      ι (algebraMap _ GenericBase mvN2) + 784000 < 100 := by
    have hrew : ι (algebraMap _ GenericBase mvN2) = 40 * (x 0 * ι (algebraMap _ GenericBase mvP4)) := by
      simp only [mvN2, map_mul, map_ofNat, hx_eval]; ring
    rw [hrew]
    constructor <;> linarith [hN2a.1, hN2a.2]
  have hN3a := mul_bound_near h0b hx03
    (by norm_num : (1 / 10000 : ℝ) * |-140| + (1 / 100) * |7| + (1 / 10000) * (1 / 100) ≤ 1 / 2)
  have hN3 : -(200 : ℝ) < ι (algebraMap _ GenericBase mvN3) - 196000 ∧
      ι (algebraMap _ GenericBase mvN3) - 196000 < 200 := by
    have hrew : ι (algebraMap _ GenericBase mvN3) = -200 * (x 0 * (x 0 * x 3)) := by
      simp only [mvN3, map_mul, map_neg, map_pow, map_ofNat, hx_eval]; ring
    rw [hrew]
    constructor <;> linarith [hN3a.1, hN3a.2]
  have hP6_pos : 195000 < ι (algebraMap _ GenericBase mvP6) := by linarith only [hP6.1]
  have hP6_pos0 : 0 < ι (algebraMap _ GenericBase mvP6) := by linarith only [hP6_pos]
  have hP6_abs : |ι (algebraMap _ GenericBase mvP6)| = ι (algebraMap _ GenericBase mvP6) :=
    abs_of_pos hP6_pos0
  refine ⟨ι, ?_, ?_, ?_⟩
  · have he1 : ι (kleinE1 genericKleinCoeffs) =
        ι (algebraMap _ GenericBase mvN1) / ι (algebraMap _ GenericBase mvP6) := by
      rw [generic_resolvent_coeffs.1, map_div₀]
    have hnum : |ι (algebraMap _ GenericBase mvN1)| < 20 := abs_lt.mpr ⟨hN1.1, hN1.2⟩
    rw [he1, abs_div, hP6_abs, div_lt_div_iff₀ hP6_pos0 (by norm_num)]
    linarith only [hnum, hP6_pos]
  · have he2 : ι (kleinE2 genericKleinCoeffs) + 4 =
        (ι (algebraMap _ GenericBase mvN2) + 4 * ι (algebraMap _ GenericBase mvP6)) /
          ι (algebraMap _ GenericBase mvP6) := by
      rw [generic_resolvent_coeffs.2.1, map_div₀]
      field_simp [hP6_pos.ne']
    have hnum : |ι (algebraMap _ GenericBase mvN2) + 4 * ι (algebraMap _ GenericBase mvP6)| < 200 :=
      abs_lt.mpr (by constructor <;> linarith only [hP6.1, hP6.2, hN2.1, hN2.2])
    rw [he2, abs_div, hP6_abs, div_lt_div_iff₀ hP6_pos0 (by norm_num)]
    linarith only [hnum, hP6_pos]
  · have he3 : ι (kleinE3 genericKleinCoeffs) - 1 =
        (ι (algebraMap _ GenericBase mvN3) - ι (algebraMap _ GenericBase mvP6)) /
          ι (algebraMap _ GenericBase mvP6) := by
      rw [generic_resolvent_coeffs.2.2, map_div₀]
      field_simp [hP6_pos.ne']
    have hnum : |ι (algebraMap _ GenericBase mvN3) - ι (algebraMap _ GenericBase mvP6)| < 300 :=
      abs_lt.mpr (by constructor <;> linarith only [hP6.1, hP6.2, hN3.1, hN3.2])
    rw [he3, abs_div, hP6_abs, div_lt_div_iff₀ hP6_pos0 (by norm_num)]
    linarith only [hnum, hP6_pos]

private lemma generic_klein_gal_equiv :
    Nonempty ((kleinPoly genericKleinCoeffs).Gal ≃* OctahedralSubgroup) := by
  let f := kleinPoly genericKleinCoeffs
  let R := kleinResolvent genericKleinCoeffs
  have hf_sep := genericKleinPoly_separable
  have hR_irr := generic_resolvent_irreducible
  have hR_sep : R.Separable := hR_irr.separable
  obtain ⟨hR_L_splits, ⟨φ, hφ_inj⟩⟩ :=
    klein_resolvent_splits_and_embeds genericKleinCoeffs genericKleinCoeffs_0_ne
      genericKleinCoeffs_6_ne genericKleinCoeffs_isKlein hf_sep
  let L := f.SplittingField
  let K3 := R.SplittingField
  have : Fact ((R.map (algebraMap GenericBase L)).Splits) := ⟨hR_L_splits⟩
  -- Build K3 →ₐ[GenericBase] L and show 8 ≤ finrank K3 L!
  -- First, embed GenericBase →ₐ[ℚ] ℝ near (7, -4, -40, -20)
  obtain ⟨ι, he1b, he2b, he3b⟩ := real_embedding_near_target
  let e1' := ι (kleinE1 genericKleinCoeffs)
  let e2' := ι (kleinE2 genericKleinCoeffs)
  let e3' := ι (kleinE3 genericKleinCoeffs)
  let Rreal : ℝ[X] := X ^ 3 - Polynomial.C e1' * X ^ 2 + Polynomial.C e2' * X - Polynomial.C e3'
  have hRreal_eq : R.map (ι : GenericBase →+* ℝ) = Rreal := by
    simp [R, Rreal, kleinResolvent, e1', e2', e3']
  let gfun : ℝ → ℝ := fun t => Rreal.eval t
  have hg_cont : Continuous gfun := Rreal.continuous
  have hg_eval : ∀ t : ℝ, gfun t = t ^ 3 - e1' * t ^ 2 + e2' * t - e3' := by
    intro t; simp [gfun, Rreal]
  rw [abs_lt] at he1b he2b he3b
  have hm2 : gfun (-2) < 0 := by rw [hg_eval]; linarith
  have hm32 : 0 < gfun (-3 / 2) := by rw [hg_eval]; linarith
  have hm12 : 0 < gfun (-1 / 2) := by rw [hg_eval]; linarith
  have hp12 : gfun (1 / 2) < 0 := by rw [hg_eval]; linarith
  have hp32 : gfun (3 / 2) < 0 := by rw [hg_eval]; linarith
  have hp3 : 0 < gfun 3 := by rw [hg_eval]; linarith
  obtain ⟨r0, hr0_mem, hr0_root⟩ := intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ -3 / 2)
    hg_cont.continuousOn ⟨hm2.le, hm32.le⟩
  obtain ⟨r1, hr1_mem, hr1_root⟩ := intermediate_value_Icc' (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
    hg_cont.continuousOn ⟨hp12.le, hm12.le⟩
  obtain ⟨r2, hr2_mem, hr2_root⟩ := intermediate_value_Icc (by norm_num : (3 / 2 : ℝ) ≤ 3)
    hg_cont.continuousOn ⟨hp32.le, hp3.le⟩
  have hr01 : r0 < r1 := by linarith [hr0_mem.2, hr1_mem.1]
  have hr12 : r1 < r2 := by linarith [hr1_mem.2, hr2_mem.1]
  have hr02 : r0 < r2 := hr01.trans hr12
  have hRreal_prod : Rreal = (X - Polynomial.C r0) * (X - Polynomial.C r1) * (X - Polynomial.C r2) := by
    have hr0_ev : Rreal.eval r0 = 0 := hr0_root
    have hr1_ev : Rreal.eval r1 = 0 := hr1_root
    have hr2_ev : Rreal.eval r2 = 0 := hr2_root
    obtain ⟨q1, hq1⟩ := Polynomial.dvd_iff_isRoot.mpr hr0_ev
    have hq1_r1 : q1.eval r1 = 0 := by
      have h := congrArg (Polynomial.eval r1) hq1
      rw [hr1_ev, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (sub_ne_zero.mpr hr01.ne')
    obtain ⟨q2, hq2⟩ := Polynomial.dvd_iff_isRoot.mpr hq1_r1
    have hq2_r2 : q2.eval r2 = 0 := by
      have h := congrArg (Polynomial.eval r2) (hq1.trans (by rw [hq2]))
      rw [hr2_ev, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C] at h
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left
        (sub_ne_zero.mpr hr02.ne'))).resolve_left (sub_ne_zero.mpr hr12.ne')
    obtain ⟨q3, hq3⟩ := Polynomial.dvd_iff_isRoot.mpr hq2_r2
    have hq : Rreal = (X - Polynomial.C r0) * (X - Polynomial.C r1) * (X - Polynomial.C r2) * q3 := by
      rw [hq1, hq2, hq3]; ring
    have hmon : Rreal.Monic := by unfold Rreal; monicity!
    have hpm : ((X - Polynomial.C r0) * (X - Polynomial.C r1) * (X - Polynomial.C r2)).Monic := by
      monicity!
    have hdeg3 : Rreal.natDegree = 3 := by unfold Rreal; compute_degree!
    have hpdeg : ((X - Polynomial.C r0) * (X - Polynomial.C r1) * (X - Polynomial.C r2)).natDegree = 3 := by
      compute_degree!
    have hq0 : q3.natDegree = 0 := by
      have hqne : q3 ≠ 0 := fun hz => by rw [hz, mul_zero] at hq; exact hmon.ne_zero hq
      have := Polynomial.natDegree_mul hpm.ne_zero hqne
      rw [← hq, hdeg3, hpdeg] at this; omega
    obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hq0
    have hlc := congrArg Polynomial.leadingCoeff hq
    rw [hmon.leadingCoeff, Polynomial.leadingCoeff_mul, hpm.leadingCoeff, one_mul,
      Polynomial.leadingCoeff_C] at hlc
    rw [hq, ← hlc, map_one, mul_one]
  have hRreal_splits : Rreal.Splits := by
    rw [hRreal_prod]
    have hsp : ∀ a : ℝ, (X - Polynomial.C a).Splits := fun a => by
      rw [sub_eq_add_neg, ← map_neg]; exact Polynomial.Splits.X_add_C (-a)
    exact ((hsp r0).mul (hsp r1)).mul (hsp r2)
  -- Lift K3 into ℝ via IsSplittingField.lift!
  let : Algebra GenericBase ℝ := ι.toRingHom.toAlgebra
  have hR_real_splits : (R.map (algebraMap GenericBase ℝ)).Splits := by
    change (R.map (ι : GenericBase →+* ℝ)).Splits
    rw [hRreal_eq]
    exact hRreal_splits
  let φR : K3 →ₐ[GenericBase] ℝ := Polynomial.IsSplittingField.lift K3 R hR_real_splits
  -- Roots s : Fin 3 → K3 of R in K3
  have hR_K3_splits : (R.map (algebraMap GenericBase K3)).Splits := Polynomial.SplittingField.splits R
  have : Fact ((R.map (algebraMap GenericBase K3)).Splits) := ⟨hR_K3_splits⟩
  have hR_K3_card : (R.map (algebraMap GenericBase K3)).roots.card = 3 := by
    rw [← hR_K3_splits.natDegree_eq_card_roots, Polynomial.natDegree_map, kleinResolvent_natDegree]
  let s : Fin 3 → K3 := fun i => (R.map (algebraMap GenericBase K3)).roots.toList[i.1]'(by
    rw [Multiset.length_toList, hR_K3_card]; exact i.2)
  have hs_prod : R.map (algebraMap GenericBase K3) = ∏ i : Fin 3, (X - Polynomial.C (s i)) := by
    rw [hR_K3_splits.eq_prod_roots_of_monic ((kleinResolvent_monic _).map _)]
    have hl : (R.map (algebraMap GenericBase K3)).roots =
        Multiset.ofList (R.map (algebraMap GenericBase K3)).roots.toList := (Multiset.coe_toList _).symm
    rw [hl, Multiset.map_coe, Multiset.prod_coe, ← List.prod_ofFn]
    congr 1
    exact List.ext_getElem (by simp [hR_K3_card]) (fun i h1 h2 => by
      simp only [List.getElem_map, List.getElem_ofFn, s])
  have hs_nodup : (R.map (algebraMap GenericBase K3)).roots.Nodup := Polynomial.nodup_roots hR_sep.map
  have hs_inj : Function.Injective s := by
    intro i j hij
    have hnodup_list : (R.map (algebraMap GenericBase K3)).roots.toList.Nodup :=
      Multiset.coe_nodup.mp (by simpa using hs_nodup)
    exact Fin.ext (List.Nodup.getElem_inj_iff hnodup_list |>.mp hij)
  have hφR_map : ∀ i, Rreal.eval (φR (s i)) = 0 := by
    intro i
    rw [← hRreal_eq]
    calc (R.map (ι : GenericBase →+* ℝ)).eval (φR (s i))
        = ((R.map (algebraMap GenericBase K3)).map (φR : K3 →+* ℝ)).eval (φR (s i)) := by
            rw [Polynomial.map_map]
            congr 2
            ext x
            exact (φR.commutes x).symm
      _ = (∏ j : Fin 3, (X - Polynomial.C (φR (s j)))).eval (φR (s i)) := by
            rw [hs_prod, Polynomial.map_prod]
            simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
            rfl
      _ = 0 := by
            rw [Polynomial.eval_prod]
            exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  -- Define δ : Fin 3 → K3 by δ i = 3 * s i ^ 2 - 2 * e1 * s i + e2
  let e1K3 := algebraMap GenericBase K3 (kleinE1 genericKleinCoeffs)
  let e2K3 := algebraMap GenericBase K3 (kleinE2 genericKleinCoeffs)
  let δ : Fin 3 → K3 := fun i => 3 * s i ^ 2 - 2 * e1K3 * s i + e2K3
  -- Notice in L (since K3 embeds in L via IsScalarTower GenericBase K3 L), each Q_i splits in L!
  have hf_L_fact := klein_poly_factorization genericKleinCoeffs genericKleinCoeffs_0_ne
    genericKleinCoeffs_6_ne genericKleinCoeffs_isKlein
    (fun i => algebraMap K3 L (s i)) (by
      calc Polynomial.map (algebraMap GenericBase L) (kleinResolvent genericKleinCoeffs)
          = (R.map (algebraMap GenericBase K3)).map (algebraMap K3 L) := by
              rw [Polynomial.map_map]
              congr 1
              ext x
              exact IsScalarTower.algebraMap_apply GenericBase K3 L x
        _ = (∏ i : Fin 3, (X - Polynomial.C (s i))).map (algebraMap K3 L) := by rw [hs_prod]
        _ = ∏ i : Fin 3, (X - Polynomial.C (algebraMap K3 L (s i))) := by
              simp [Polynomial.map_prod])
  have hf_L_splits : (f.map (algebraMap GenericBase L)).Splits := Polynomial.SplittingField.splits f
  have hQ_L_splits : ∀ i : Fin 3,
      (kleinQuad (algebraMap GenericBase L (kleinE1 genericKleinCoeffs))
        (algebraMap GenericBase L (kleinE2 genericKleinCoeffs)) (algebraMap K3 L (s i))).Splits := by
    intro i
    apply hf_L_splits.of_dvd (Polynomial.map_ne_zero hf_sep.ne_zero)
    rw [hf_L_fact]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
  -- Extract square roots rL i : L with rL i ^ 2 = algebraMap K3 L (δ i)
  have hδ_sqrt : ∀ i : Fin 3, ∃ rL : L, rL ^ 2 = algebraMap K3 L (δ i) := by
    intro i
    have hQs := hQ_L_splits i
    have hcard2 : (kleinQuad (algebraMap GenericBase L (kleinE1 genericKleinCoeffs))
        (algebraMap GenericBase L (kleinE2 genericKleinCoeffs)) (algebraMap K3 L (s i))).roots.card = 2 := by
      rw [← hQs.natDegree_eq_card_roots, kleinQuad_natDegree]
    have hne0 : 0 < (kleinQuad (algebraMap GenericBase L (kleinE1 genericKleinCoeffs))
        (algebraMap GenericBase L (kleinE2 genericKleinCoeffs)) (algebraMap K3 L (s i))).roots.card :=
      hcard2 ▸ (by norm_num : 0 < 2)
    obtain ⟨α, hα⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hne0)
    have hev : (kleinQuad (algebraMap GenericBase L (kleinE1 genericKleinCoeffs))
        (algebraMap GenericBase L (kleinE2 genericKleinCoeffs)) (algebraMap K3 L (s i))).eval α = 0 :=
      (Polynomial.mem_roots (kleinQuad_monic _ _ _).ne_zero).mp hα
    refine ⟨2 * α - algebraMap K3 L (s i), ?_⟩
    simp only [kleinQuad, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hev
    simp only [δ, e1K3, e2K3, map_add, map_sub, map_mul, map_pow, map_ofNat]
    have h1 : algebraMap K3 L (algebraMap GenericBase K3 (kleinE1 genericKleinCoeffs)) =
        algebraMap GenericBase L (kleinE1 genericKleinCoeffs) :=
      (IsScalarTower.algebraMap_apply GenericBase K3 L _).symm
    have h2 : algebraMap K3 L (algebraMap GenericBase K3 (kleinE2 genericKleinCoeffs)) =
        algebraMap GenericBase L (kleinE2 genericKleinCoeffs) :=
      (IsScalarTower.algebraMap_apply GenericBase K3 L _).symm
    rw [h1, h2]
    linear_combination 4 * hev
  choose rL hrL using hδ_sqrt
  -- Now prove none of the 7 nonempty products of δ is a square in K3!
  have hφR_δ : ∀ i, φR (δ i) = 3 * (φR (s i)) ^ 2 - 2 * e1' * (φR (s i)) + e2' := by
    intro i
    simp only [δ, e1K3, e2K3, e1', e2', map_add, map_sub, map_mul, map_pow, map_ofNat]
    rw [φR.commutes, φR.commutes]
    rfl
  -- Find i₁ with φR (s i₁) = r1, and check signs of φR (δ i)
  have hex_i1 : ∃ i₁ : Fin 3, φR (s i₁) = r1 := by
    by_contra hnone
    push Not at hnone
    have hmem2 : ∀ i : Fin 3, φR (s i) = r0 ∨ φR (s i) = r2 := by
      intro i
      have hi := hφR_map i
      rw [hRreal_prod] at hi
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        mul_eq_zero, sub_eq_zero] at hi
      rcases hi with (h0 | h1) | h2
      · exact Or.inl h0
      · exact False.elim (hnone i h1)
      · exact Or.inr h2
    -- 3 distinct values φR (s i) cannot all be in {r0, r2}!
    have hinj : Function.Injective (fun i => φR (s i)) :=
      fun i j h => hs_inj (φR.injective h)
    rcases hmem2 0 with h0 | h0 <;> rcases hmem2 1 with h1 | h1 <;> rcases hmem2 2 with h2 | h2
    · exact (by decide : (0 : Fin 3) ≠ 1) (hinj (h0.trans h1.symm))
    · exact (by decide : (0 : Fin 3) ≠ 1) (hinj (h0.trans h1.symm))
    · exact (by decide : (0 : Fin 3) ≠ 2) (hinj (h0.trans h2.symm))
    · exact (by decide : (1 : Fin 3) ≠ 2) (hinj (h1.trans h2.symm))
    · exact (by decide : (1 : Fin 3) ≠ 2) (hinj (h1.trans h2.symm))
    · exact (by decide : (0 : Fin 3) ≠ 2) (hinj (h0.trans h2.symm))
    · exact (by decide : (0 : Fin 3) ≠ 1) (hinj (h0.trans h1.symm))
    · exact (by decide : (0 : Fin 3) ≠ 1) (hinj (h0.trans h1.symm))
  rcases hex_i1 with ⟨i₁, hi₁⟩
  -- Pick i₀ ≠ i₁ (so φR (s i₀) = r0 or r2!)
  have hex_i0 : ∃ i₀ : Fin 3, i₀ ≠ i₁ := by
    fin_cases i₁ <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
  rcases hex_i0 with ⟨i₀, hi₀₁⟩
  have hφ_i1_neg : φR (δ i₁) < 0 := by
    rw [hφR_δ i₁, hi₁]
    nlinarith only [he1b.1, he1b.2, he2b.1, he2b.2, hr1_mem.1, hr1_mem.2]
  have hφ_i0_pos : 0 < φR (δ i₀) := by
    have hne : φR (s i₀) ≠ r1 := fun h => hi₀₁ (hs_inj (φR.injective (h.trans hi₁.symm)))
    have hi0 := hφR_map i₀
    rw [hRreal_prod] at hi0
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      mul_eq_zero, sub_eq_zero] at hi0
    rw [hφR_δ i₀]
    rcases hi0 with (h0 | h1) | h2
    · rw [h0]
      nlinarith only [he1b.1, he1b.2, he2b.1, he2b.2, hr0_mem.1, hr0_mem.2]
    · exact False.elim (hne h1)
    · rw [h2]
      nlinarith only [he1b.1, he1b.2, he2b.1, he2b.2, hr2_mem.1, hr2_mem.2]
  have hdvd3 : 3 ∣ Fintype.card R.Gal := by
    have h := Polynomial.Gal.prime_degree_dvd_card hR_irr (by rw [kleinResolvent_natDegree]; decide)
    rw [Nat.card_eq_fintype_card] at h
    simpa [R, kleinResolvent_natDegree] using h
  obtain ⟨g, hg_ord⟩ := exists_prime_orderOf_dvd_card 3 hdvd3
  have hR_root : ∀ m : Fin 3, s m ∈ R.rootSet K3 := fun m => by
    rw [Polynomial.mem_rootSet_of_ne (kleinResolvent_monic _).ne_zero, Polynomial.aeval_def,
      Polynomial.eval₂_eq_eval_map, hs_prod, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp)
  have hbij : Function.Bijective (fun m : Fin 3 => (⟨s m, hR_root m⟩ : R.rootSet K3)) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h => hs_inj (congrArg Subtype.val h), ?_⟩
    rw [Fintype.card_fin, Polynomial.card_rootSet_eq_natDegree hR_sep (Polynomial.SplittingField.splits R),
      kleinResolvent_natDegree]
  let eR : Fin 3 ≃ R.rootSet K3 := Equiv.ofBijective _ hbij
  let actRootR (x : R.Gal) (r : R.rootSet K3) : R.rootSet K3 :=
    ⟨x r.1, by
      have hr := (Polynomial.mem_rootSet_of_ne (kleinResolvent_monic _).ne_zero).mp r.2
      rw [Polynomial.mem_rootSet_of_ne (kleinResolvent_monic _).ne_zero]
      dsimp only [K3] at hr ⊢
      exact (Polynomial.aeval_algHom_apply x.toAlgHom r.1 _).trans (by rw [hr, map_zero])⟩
  let actPermHomR : R.Gal →* Equiv.Perm (R.rootSet K3) :=
    { toFun := fun x =>
        ⟨actRootR x, actRootR x⁻¹,
          fun r => Subtype.ext (x.symm_apply_apply r.1),
          fun r => Subtype.ext (x.apply_symm_apply r.1)⟩
      map_one' := Equiv.ext fun _ => Subtype.ext rfl
      map_mul' := fun _ _ => Equiv.ext fun _ => Subtype.ext rfl }
  have hact_inj : Function.Injective actPermHomR := by
    intro g₁ g₂ h
    have hroot : ∀ x ∈ R.rootSet K3, g₁ x = g₂ x := fun x hx =>
      congrArg Subtype.val (Equiv.Perm.ext_iff.mp h ⟨x, hx⟩)
    apply AlgEquiv.ext
    intro x
    let S : Subalgebra GenericBase K3 :=
      { carrier := {y : K3 | g₁ y = g₂ y}
        mul_mem' := fun ha hb => by simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢; rw [ha, hb]
        one_mem' := by simp
        add_mem' := fun ha hb => by simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢; rw [ha, hb]
        zero_mem' := by simp
        algebraMap_mem' := fun r => by
          dsimp only [K3]
          exact (AlgEquiv.commutes g₁ r).trans (AlgEquiv.commutes g₂ r).symm }
    have htop : Algebra.adjoin GenericBase (R.rootSet K3 : Set K3) ≤ S :=
      Algebra.adjoin_le (fun y hy => hroot y hy)
    exact htop (by
      dsimp only [K3]
      rw [Polynomial.IsSplittingField.adjoin_rootSet R.SplittingField R]
      trivial)
  let permFunR : R.Gal → Equiv.Perm (Fin 3) :=
    fun x => eR.symm.permCongr (actPermHomR x)
  have hpermR_apply : ∀ (x : R.Gal) (m : Fin 3),
      permFunR x m = eR.symm (actPermHomR x (eR m)) :=
    fun x m => Equiv.permCongr_apply _ _ _
  let permHomR : R.Gal →* Equiv.Perm (Fin 3) :=
    { toFun := permFunR
      map_one' := by
        ext m
        rw [hpermR_apply, map_one, Equiv.Perm.one_apply, Equiv.symm_apply_apply,
          Equiv.Perm.one_apply]
      map_mul' := fun x₁ x₂ => by
        ext m
        rw [hpermR_apply, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
          hpermR_apply, hpermR_apply, Equiv.apply_symm_apply] }
  let π := permHomR g
  have hπ_ord : orderOf π = 3 := by
    have hinj : Function.Injective permHomR :=
      (Equiv.permCongr eR.symm).injective.comp hact_inj
    have h := orderOf_injective permHomR hinj g
    rw [hg_ord] at h
    exact h
  have hπ_cyc : ∀ a b : Fin 3, ∃ n : ℕ, (π ^ n) a = b := by
    have hne : ∀ a : Fin 3, π a ≠ a := by
      intro a ha
      have h2 : orderOf π ∣ 2 := by
        have hle : ∀ (x : Fin 3) (p : Equiv.Perm (Fin 3)), p x = x → p ^ 2 = 1 := by decide
        exact orderOf_dvd_of_pow_eq_one (hle a π ha)
      rw [hπ_ord] at h2
      norm_num at h2
    intro a b
    by_cases h0 : a = b
    · exact ⟨0, by simp [h0]⟩
    · by_cases h1 : π a = b
      · exact ⟨1, by simp [h1]⟩
      · refine ⟨2, ?_⟩
        have hne1 : π a ≠ a := hne a
        have hne2 : (π ^ 2) a ≠ π a := by
          simpa [pow_two] using hne (π a)
        have hne0 : (π ^ 2) a ≠ a := by
          intro heq
          have h3 : (π ^ 3) a = a := by
            have hpow := pow_orderOf_eq_one π
            rw [hπ_ord] at hpow
            simp [hpow]
          rw [pow_succ', Equiv.Perm.mul_apply, heq] at h3
          exact hne a h3
        have hfin3 : ∀ x y z w : Fin 3, y ≠ x → z ≠ y → z ≠ x → x ≠ w → y ≠ w → z = w := by
          intro ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ ⟨w, hw⟩ hx1 hx2 hx3 hx4 hx5
          simp only [Fin.ext_iff, ne_eq] at hx1 hx2 hx3 hx4 hx5 ⊢
          omega
        exact hfin3 a (π a) ((π ^ 2) a) b hne1 hne2 hne0 h0 h1
  have hgn_s : ∀ (n : ℕ) (m : Fin 3), (g ^ n) (s m) = s ((π ^ n) m) := by
    intro n m
    have hperm : (eR ((π ^ n) m) : K3) = (g ^ n) (s m) := by
      have hm : (π ^ n) m = permFunR (g ^ n) m := by
        rw [show π ^ n = permHomR (g ^ n) by simp [π, map_pow]]
        rfl
      rw [hm, hpermR_apply, Equiv.apply_symm_apply]
      rfl
    exact hperm.symm
  have hgn_δ : ∀ (n : ℕ) (m : Fin 3), (g ^ n) (δ m) = δ ((π ^ n) m) := by
    intro n m
    have hgc : ∀ x : GenericBase, (g ^ n) (algebraMap GenericBase K3 x) = algebraMap GenericBase K3 x :=
      fun x => (g ^ n).commutes x
    simp only [δ, e1K3, e2K3, map_add, map_sub, map_mul, map_pow, map_ofNat]
    rw [hgc, hgc, hgn_s n m]
  have hδ_neg_nsq : ∀ i : Fin 3, ¬ IsSquare (δ i) := by
    intro i ⟨w, hw⟩
    obtain ⟨n, hn⟩ := hπ_cyc i i₁
    have hgδ : (g ^ n) (δ i) = δ i₁ := by rw [hgn_δ n i, hn]
    have hsq : φR (δ i₁) = (φR ((g ^ n) w)) ^ 2 := by
      rw [← hgδ, hw, ← pow_two, map_pow, map_pow]
    linarith [sq_nonneg (φR ((g ^ n) w)), hφ_i1_neg]
  have hδ_pair_nsq : ∀ i j : Fin 3, i ≠ j → ¬ IsSquare (δ i * δ j) := by
    intro i j hij ⟨w, hw⟩
    have hex3 : ∀ u v : Fin 3, u ≠ v → ∃ k : Fin 3, k ≠ u ∧ k ≠ v := by
      intro u v huv
      fin_cases u <;> fin_cases v <;> simp at huv ⊢ <;> decide
    rcases hex3 i j hij with ⟨k, hki, hkj⟩
    rcases hex3 i₀ i₁ hi₀₁ with ⟨k₀, hk00, hk01⟩
    obtain ⟨n, hn⟩ := hπ_cyc k k₀
    let gn := g ^ n
    have hpair_set : ((π ^ n) i = i₀ ∧ (π ^ n) j = i₁) ∨ ((π ^ n) i = i₁ ∧ (π ^ n) j = i₀) := by
      have hi_ne : (π ^ n) i ≠ k₀ := by rw [← hn]; exact (π ^ n).injective.ne hki.symm
      have hj_ne : (π ^ n) j ≠ k₀ := by rw [← hn]; exact (π ^ n).injective.ne hkj.symm
      have hij_ne : (π ^ n) i ≠ (π ^ n) j := (π ^ n).injective.ne hij
      have hpair3 : ∀ u v w p q : Fin 3,
          p ≠ w → q ≠ w → p ≠ q → u ≠ w → v ≠ w → u ≠ v →
          (p = u ∧ q = v) ∨ (p = v ∧ q = u) := by
        intro ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ ⟨p, hp⟩ ⟨q, hq⟩ h1 h2 h3 h4 h5 h6
        simp only [Fin.ext_iff, ne_eq] at h1 h2 h3 h4 h5 h6 ⊢
        omega
      exact hpair3 i₀ i₁ k₀ ((π ^ n) i) ((π ^ n) j) hi_ne hj_ne hij_ne hk00.symm hk01.symm hi₀₁
    have hmul_gn : (g ^ n) (δ i * δ j) = δ ((π ^ n) i) * δ ((π ^ n) j) := by
      rw [map_mul, hgn_δ n i, hgn_δ n j]
    have hsq : φR (δ i₀ * δ i₁) = (φR (gn w)) ^ 2 := by
      rcases hpair_set with ⟨hi', hj'⟩ | ⟨hi', hj'⟩
      · calc φR (δ i₀ * δ i₁) = φR (δ ((π ^ n) i) * δ ((π ^ n) j)) := by rw [hi', hj']
          _ = φR (gn (δ i * δ j)) := by dsimp only [gn]; rw [← hmul_gn]
          _ = (φR (gn w)) ^ 2 := by rw [hw, ← pow_two, map_pow, map_pow]
      · calc φR (δ i₀ * δ i₁) = φR (δ ((π ^ n) j) * δ ((π ^ n) i)) := by rw [hi', hj']
          _ = φR (gn (δ j * δ i)) := by
            dsimp only [gn]
            rw [mul_comm (δ ((π ^ n) j)) (δ ((π ^ n) i)), mul_comm (δ j) (δ i), ← hmul_gn]
          _ = (φR (gn w)) ^ 2 := by rw [mul_comm (δ j) (δ i), hw, ← pow_two, map_pow, map_pow]
    rw [map_mul] at hsq
    nlinarith only [hsq, sq_nonneg (φR (gn w)), hφ_i0_pos, hφ_i1_neg]
  have hδ_all_nsq : ¬ IsSquare (δ 0 * δ 1 * δ 2) := by
    rintro ⟨w, hw⟩
    have hprod_eq : δ 0 * δ 1 * δ 2 = -((s 0 - s 1) * (s 1 - s 2) * (s 2 - s 0)) ^ 2 := by
      have hres : X ^ 3 - Polynomial.C e1K3 * X ^ 2 + Polynomial.C e2K3 * X -
          Polynomial.C (algebraMap GenericBase K3 (kleinE3 genericKleinCoeffs)) =
          ∏ i : Fin 3, (X - Polynomial.C (s i)) := by
        simpa only [R, kleinResolvent, e1K3, e2K3, Polynomial.map_sub, Polynomial.map_add,
          Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C] using hs_prod
      obtain ⟨he1, he2, _⟩ := resolvent_vieta hres
      have hc := cubic_deriv_prod_eq s
      rw [← he1, ← he2] at hc
      exact hc
    have hφR_inj : Function.Injective φR := RingHom.injective φR.toRingHom
    have hs01 : φR (s 0) ≠ φR (s 1) := fun h => (by decide : (0 : Fin 3) ≠ 1) (hs_inj (hφR_inj h))
    have hs12 : φR (s 1) ≠ φR (s 2) := fun h => (by decide : (1 : Fin 3) ≠ 2) (hs_inj (hφR_inj h))
    have hs20 : φR (s 2) ≠ φR (s 0) := fun h => (by decide : (2 : Fin 3) ≠ 0) (hs_inj (hφR_inj h))
    have hpos : 0 < ((φR (s 0) - φR (s 1)) * (φR (s 1) - φR (s 2)) * (φR (s 2) - φR (s 0))) ^ 2 :=
      sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hs01) (sub_ne_zero.mpr hs12))
        (sub_ne_zero.mpr hs20))
    have hsq := congrArg φR hw
    rw [hprod_eq, map_neg, map_pow, map_mul, map_mul, map_sub, map_sub, map_sub, ← pow_two, map_pow] at hsq
    linarith only [hsq, hpos, sq_nonneg (φR w)]
  have hnsq : ∀ mask : Fin 3 → Bool, (∃ i, mask i = true) →
      ¬ IsSquare (∏ i : Fin 3, if mask i then δ i else 1) := by
    intro mask ⟨i, hi⟩
    cases h0 : mask 0 <;> cases h1 : mask 1 <;> cases h2 : mask 2 <;>
      simp only [Fin.prod_univ_three, h0, h1, h2, Bool.false_eq_true, ↓reduceIte, mul_one, one_mul]
    · have hfalse : ∀ x : Fin 3, mask x = false := fun x => by
        fin_cases x
        · exact h0
        · exact h1
        · exact h2
      exact absurd (hi.symm.trans (hfalse i)) (by decide)
    · exact hδ_neg_nsq 2
    · exact hδ_neg_nsq 1
    · exact hδ_pair_nsq 1 2 (by decide)
    · exact hδ_neg_nsq 0
    · exact hδ_pair_nsq 0 2 (by decide)
    · exact hδ_pair_nsq 0 1 (by decide)
    · exact hδ_all_nsq
  have : FiniteDimensional GenericBase L := Polynomial.IsSplittingField.finiteDimensional L f
  have : FiniteDimensional K3 L := FiniteDimensional.right GenericBase K3 L
  have h8 : 8 ≤ Module.finrank K3 L := kummer_three_step δ rL hrL hnsq
  have h6 : Module.finrank GenericBase K3 = 6 := generic_resolvent_finrank
  have htower : Module.finrank GenericBase L = Module.finrank GenericBase K3 * Module.finrank K3 L :=
    (Module.finrank_mul_finrank GenericBase K3 L).symm
  have h48_le : 48 ≤ Nat.card f.Gal := by
    rw [Polynomial.Gal.card_of_separable hf_sep]
    nlinarith only [htower, h6, h8]
  have hcard_le : Nat.card f.Gal ≤ 48 :=
    (Nat.card_le_card_of_injective _ hφ_inj).trans_eq oct_nat_card
  have hnat_eq : Nat.card f.Gal = Nat.card OctahedralSubgroup :=
    (le_antisymm hcard_le h48_le).trans oct_nat_card.symm
  classical
  have hcard_eq : Fintype.card f.Gal = Fintype.card OctahedralSubgroup := by
    simpa only [Nat.card_eq_fintype_card] using hnat_eq
  exact ⟨MulEquiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard_eq⟩)⟩

end OMA.P_mo_269299

section
open OMA.P_mo_269299 OMA.S_mo_269299

theorem OMA.solution : type_of% @OMA.S_mo_269299.main := by
  refine ⟨?_, genericKleinPoly_separable, generic_klein_gal_equiv, ⟨octEquiv⟩⟩
  intro a ha0 ha65 hk f hf_sep
  let aq : Fin 7 → ℚ := fun i => (a i : ℚ)
  have haq0 : aq 0 ≠ 0 := Int.cast_ne_zero.mpr ha0
  have haqk : IsKleinForm aq := by
    obtain ⟨h1, h2, h3⟩ := hk
    dsimp only [IsKleinForm, aq]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩
  have hembed : ∃ φ : f.Gal →* OctahedralSubgroup, Function.Injective φ := by
    by_cases ha6 : a 6 = 0
    · have ha5 : a 5 ≠ 0 := ha65.resolve_left (not_not.mpr ha6)
      exact klein_gal_embeds_of_a6_eq_zero aq haq0 (Int.cast_eq_zero.mpr ha6)
        (Int.cast_ne_zero.mpr ha5) haqk hf_sep
    · exact (klein_resolvent_splits_and_embeds aq haq0 (Int.cast_ne_zero.mpr ha6) haqk hf_sep).2
  rcases hembed with ⟨φ, hφ⟩
  exact ⟨@Group.isSolvable_of_isSolvable_injective _ _ _ _ φ hφ oct_isSolvable, φ, hφ⟩

end

