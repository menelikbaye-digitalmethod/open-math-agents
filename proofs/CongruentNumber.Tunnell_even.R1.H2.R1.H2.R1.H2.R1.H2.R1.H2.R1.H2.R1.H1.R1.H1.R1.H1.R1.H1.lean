import OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Multiplicativity of the Herbrand quotient

For a short exact sequence `1 → U → J → C → 1` of modules over a finite group and the
two endomorphisms `n` (norm) and `b = g - 1`, which satisfy `n ∘ b = 1 = b ∘ n`, the
hexagon of Tate groups is exact. We avoid quotient groups: each of the six orders
`[ker d : im e]` is split as a product of two relative indices through an intermediate
subgroup, and the six factors are matched in pairs using `Subgroup.relIndex_comap`.
-/

namespace OMA.HerbrandHexagon

variable {U J C : Type} [CommGroup U] [CommGroup J] [CommGroup C]

theorem relIndex_map_map_of_ker_le {A B : Type} [Group A] [Group B] (f : A →* B)
    (H K : Subgroup A) (h : f.ker ≤ H) : (H.map f).relIndex (K.map f) = H.relIndex K := by
  rw [← Subgroup.relIndex_comap, Subgroup.comap_map_eq, sup_eq_left.mpr h]

/-- The connecting map, as an equality of indices. -/
theorem conn (i : U →* J) (j : J →* C) (hi : Function.Injective i) (hj : Function.Surjective j)
    (hij : i.range = j.ker) (dU : U →* U) (dJ : J →* J) (dC : C →* C)
    (hid : ∀ x, i (dU x) = dJ (i x)) (hjd : ∀ x, j (dJ x) = dC (j x)) :
    (dJ.ker.map j).relIndex dC.ker = dU.range.relIndex (dJ.range.comap i) := by
  have hT : dC.ker.comap j = i.range.comap dJ := by
    ext y
    simp only [Subgroup.mem_comap, MonoidHom.mem_ker, hij, ← hjd]
  have h1 : (dJ.ker.map j).relIndex dC.ker = (dJ.ker ⊔ j.ker).relIndex (dC.ker.comap j) := by
    rw [← Subgroup.comap_map_eq, Subgroup.relIndex_comap,
      Subgroup.map_comap_eq_self_of_surjective hj]
  have h2 : (dJ.ker ⊔ j.ker).relIndex (i.range.comap dJ)
      = ((dJ.ker ⊔ j.ker).map dJ).relIndex ((i.range.comap dJ).map dJ) :=
    (relIndex_map_map_of_ker_le dJ _ _ le_sup_left).symm
  have h3 : (dJ.ker ⊔ j.ker).map dJ = dU.range.map i := by
    apply le_antisymm
    · rw [Subgroup.map_le_iff_le_comap]
      apply sup_le
      · intro y hy
        rw [Subgroup.mem_comap, MonoidHom.mem_ker.mp hy]
        exact one_mem _
      · intro y hy
        rw [← hij] at hy
        obtain ⟨x, rfl⟩ := hy
        exact ⟨dU x, ⟨x, rfl⟩, hid x⟩
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨i x, Subgroup.mem_sup_right (hij ▸ ⟨x, rfl⟩), (hid x).symm⟩
  have h4 : (i.range.comap dJ).map dJ = (dJ.range.comap i).map i := by
    rw [Subgroup.map_comap_eq, Subgroup.map_comap_eq, inf_comm]
  rw [h1, hT, h2, h3, h4, Subgroup.relIndex_map_map_of_injective _ _ hi]

/-- Half of the hexagon. -/
theorem half (i : U →* J) (j : J →* C) (hi : Function.Injective i) (hj : Function.Surjective j)
    (hij : i.range = j.ker) (dU eU : U →* U) (dJ eJ : J →* J) (dC eC : C →* C)
    (hid : ∀ x, i (dU x) = dJ (i x)) (hie : ∀ x, i (eU x) = eJ (i x))
    (hjd : ∀ x, j (dJ x) = dC (j x)) (hje : ∀ x, j (eJ x) = eC (j x))
    (hJ : ∀ x, dJ (eJ x) = 1) :
    ∃ B D : ℕ,
      eU.range.relIndex dU.ker = eU.range.relIndex (eJ.range.comap i) * B ∧
      eJ.range.relIndex dJ.ker = B * D ∧
      eC.range.relIndex dC.ker = D * dU.range.relIndex (dJ.range.comap i) := by
  refine ⟨(eJ.range.comap i).relIndex dU.ker,
    (eC.range.comap j ⊓ dJ.ker).relIndex dJ.ker, ?_, ?_, ?_⟩
  · refine (Subgroup.relIndex_mul_relIndex _ _ _ ?_ ?_).symm
    · rintro _ ⟨x, rfl⟩
      exact ⟨i x, (hie x).symm⟩
    · rintro x ⟨y, hy⟩
      apply hi
      rw [hid, ← hy, hJ, map_one]
  · have hQ : eC.range.comap j ⊓ dJ.ker = dU.ker.map i ⊔ eJ.range := by
      apply le_antisymm
      · rintro y ⟨hy1, hy2⟩
        obtain ⟨c, hc⟩ := hy1
        obtain ⟨y', rfl⟩ := hj c
        have hk : y / eJ y' ∈ j.ker := by
          rw [MonoidHom.mem_ker, map_div, hje, hc, div_self']
        rw [← hij] at hk
        obtain ⟨x, hx⟩ := hk
        have hy : y = i x * eJ y' := by rw [hx, div_mul_cancel]
        rw [hy]
        refine Subgroup.mul_mem_sup ⟨x, ?_, rfl⟩ ⟨y', rfl⟩
        apply hi
        have h2 : dJ y = 1 := hy2
        rw [hid, hx, map_div, h2, hJ, div_one, map_one]
      · apply sup_le
        · rintro _ ⟨x, hx, rfl⟩
          refine ⟨⟨1, ?_⟩, ?_⟩
          · have : i x ∈ j.ker := hij ▸ ⟨x, rfl⟩
            rw [map_one, MonoidHom.mem_ker.mp this]
          · have hx' : dU x = 1 := hx
            show dJ (i x) = 1
            rw [← hid, hx', map_one]
        · rintro _ ⟨y, rfl⟩
          exact ⟨⟨j y, (hje y).symm⟩, hJ y⟩
    have hB : (eJ.range.comap i).relIndex dU.ker
        = eJ.range.relIndex (eC.range.comap j ⊓ dJ.ker) := by
      rw [hQ, Subgroup.relIndex_sup_right, Subgroup.relIndex_comap]
    rw [hB]
    refine (Subgroup.relIndex_mul_relIndex _ _ _ ?_ inf_le_right).symm
    rw [hQ]
    exact le_sup_right
  · have hD : (eC.range.comap j ⊓ dJ.ker).relIndex dJ.ker = eC.range.relIndex (dJ.ker.map j) := by
      rw [Subgroup.inf_relIndex_right, Subgroup.relIndex_comap]
    rw [hD, ← conn i j hi hj hij dU dJ dC hid hjd]
    refine (Subgroup.relIndex_mul_relIndex _ _ _ ?_ ?_).symm
    · rintro _ ⟨c, rfl⟩
      obtain ⟨y, rfl⟩ := hj c
      exact ⟨eJ y, hJ y, hje y⟩
    · rintro _ ⟨y, hy, rfl⟩
      rw [MonoidHom.mem_ker, ← hjd, MonoidHom.mem_ker.mp hy, map_one]

theorem hexagon (i : U →* J) (j : J →* C) (hi : Function.Injective i)
    (hj : Function.Surjective j)
    (hij : i.range = j.ker) (bU nU : U →* U) (bJ nJ : J →* J) (bC nC : C →* C)
    (hib : ∀ x, i (bU x) = bJ (i x)) (hin : ∀ x, i (nU x) = nJ (i x))
    (hjb : ∀ x, j (bJ x) = bC (j x)) (hjn : ∀ x, j (nJ x) = nC (j x))
    (hJ : ∀ x, bJ (nJ x) = 1) (hJ' : ∀ x, nJ (bJ x) = 1)
    (u1 : 0 < nU.range.relIndex bU.ker) (u2 : 0 < bU.range.relIndex nU.ker)
    (v1 : 0 < nJ.range.relIndex bJ.ker) (v2 : 0 < bJ.range.relIndex nJ.ker) :
    0 < nC.range.relIndex bC.ker ∧ 0 < bC.range.relIndex nC.ker ∧
    nJ.range.relIndex bJ.ker * bU.range.relIndex nU.ker * bC.range.relIndex nC.ker
      = bJ.range.relIndex nJ.ker * nU.range.relIndex bU.ker * nC.range.relIndex bC.ker := by
  obtain ⟨B, D, e1, e2, e3⟩ := half i j hi hj hij bU nU bJ nJ bC nC hib hin hjb hjn hJ
  obtain ⟨B', D', f1, f2, f3⟩ := half i j hi hj hij nU bU nJ bJ nC bC hin hib hjn hjb hJ'
  rw [e1] at u1
  rw [f1] at u2
  rw [e2] at v1
  rw [f2] at v2
  rw [e1, e2, e3, f1, f2, f3]
  have a1 := Nat.pos_of_mul_pos_left u1
  have a2 := Nat.pos_of_mul_pos_right u1
  have a3 := Nat.pos_of_mul_pos_left u2
  have a4 := Nat.pos_of_mul_pos_right u2
  have a5 := Nat.pos_of_mul_pos_left v1
  have a6 := Nat.pos_of_mul_pos_left v2
  exact ⟨Nat.mul_pos a5 a4, Nat.mul_pos a6 a2, by ring⟩

section action

variable (G M : Type) [Group G] [CommGroup M] [MulDistribMulAction G M]

abbrev act (s : G) : M →* M := MulDistribMulAction.toMonoidEnd G M s

theorem bb_apply (g : G) (x : M) : (act G M g / MonoidHom.id M) x = g • x / x := rfl

variable [Fintype G]

theorem nrm_apply (x : M) : (∏ s : G, act G M s) x = ∏ s : G, s • x := by
  rw [MonoidHom.finsetProd_apply]
  rfl

theorem bb_nrm (g : G) (x : M) : (act G M g / MonoidHom.id M) ((∏ s : G, act G M s) x) = 1 := by
  rw [bb_apply, nrm_apply, div_eq_one, Finset.smul_prod']
  simp only [smul_smul]
  exact Fintype.prod_equiv (Equiv.mulLeft g) _ _ (fun s => rfl)

theorem nrm_bb (g : G) (x : M) : (∏ s : G, act G M s) ((act G M g / MonoidHom.id M) x) = 1 := by
  rw [bb_apply, map_div, div_eq_one, nrm_apply, nrm_apply]
  simp only [smul_smul]
  exact Fintype.prod_equiv (Equiv.mulRight g) _ _ (fun s => rfl)

end action

end OMA.HerbrandHexagon

open OMA.HerbrandHexagon in
theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro G U J C _ _ _ _ _ _ _ _ g _ i j hi hj hii hjs hij idx u v w
  refine hexagon i j hii hjs hij (act G U g / MonoidHom.id U) (∏ s : G, act G U s)
    (act G J g / MonoidHom.id J) (∏ s : G, act G J s)
    (act G C g / MonoidHom.id C) (∏ s : G, act G C s) ?_ ?_ ?_ ?_
    (bb_nrm G J g) (nrm_bb G J g)
  · intro x
    rw [bb_apply, bb_apply, map_div, hi]
  · intro x
    rw [nrm_apply, nrm_apply, map_prod]
    simp only [hi]
  · intro x
    rw [bb_apply, bb_apply, map_div, hj]
  · intro x
    rw [nrm_apply, nrm_apply, map_prod]
    simp only [hj]
