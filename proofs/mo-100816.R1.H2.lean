import OMAReductions.R_mo_100816_R1

-- Step `mo-100816.R1.H2`: for every `k`, eventually `k ^ n ≤ |A n|`. The whole problem
-- `mo-100816` (`k ^ n = o(|A n|)` for every `k`) is already proved on main
-- (`proofs/mo-100816.lean`, by @Kay0k1, which adapts Carles Marín's matrix-tree theorem under
-- the Apache License 2.0, reproduced below). This file reuses that proof verbatim, renaming its
-- final theorem, and reads off the eventual bound from the little-o with constant 1.
/-
The general matrix-tree theorem below is adapted for this Mathlib revision from
https://github.com/karlesmarin/formalizations/tree/b22d35c505ef75fcf17920dd47b30eebb4fee450
Copyright 2026 Carles Marín. Released under the Apache License, Version 2.0.

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      'License' shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      'Licensor' shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      'Legal Entity' shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      'control' means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      'You' (or 'Your') shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      'Source' form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      'Object' form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      'Work' shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      'Derivative Works' shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      'Contribution' shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, 'submitted'
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as 'Not a Contribution.'

      'Contributor' shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a 'NOTICE' text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an 'AS IS' BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets '[]'
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same 'printed page' as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the 'License');
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an 'AS IS' BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

section
open Equiv Finset

namespace Matrix

variable {R : Type*} [CommRing R] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]


theorem det_mul_eq_sum_det_submatrix_mul_prod (A : Matrix m n R) (B : Matrix n m R) :
    (A * B).det = ∑ g : m → n, (A.submatrix id g).det * ∏ i, B (g i) i := by
  conv_lhs => rw [det_apply']
  simp_rw [mul_apply, Fintype.prod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [det_apply', Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [submatrix_apply, id_eq, Finset.prod_mul_distrib]
  ring

omit [Fintype n] in

private theorem fiberSum (A : Matrix m n R) (B : Matrix n m R)
    (φ : Fin (Fintype.card m) → n) :
    ∑ π : Equiv.Perm (Fin (Fintype.card m)),
        (A.submatrix id fun j => φ (π (Fintype.equivFin m j))).det
          * ∏ i, B (φ (π (Fintype.equivFin m i))) i
      = (A.submatrix (Fintype.equivFin m).symm φ).det
          * (B.submatrix φ (Fintype.equivFin m).symm).det := by
  set e := Fintype.equivFin m
  have hA : ∀ π : Equiv.Perm (Fin (Fintype.card m)),
      (A.submatrix id fun j => φ (π (e j))).det
        = ((Equiv.Perm.sign π : ℤ) : R) * (A.submatrix e.symm φ).det := by
    intro π
    have e1 : (A.submatrix id fun j => φ (π (e j)))
        = ((A.submatrix e.symm φ).submatrix id ⇑π).submatrix ⇑e ⇑e := by
      ext i j; simp [submatrix_apply]
    rw [e1, Matrix.det_submatrix_equiv_self e, det_permute']
  have hB : ∀ π : Equiv.Perm (Fin (Fintype.card m)),
      (∏ i, B (φ (π (e i))) i) = ∏ a, B (φ (π a)) (e.symm a) :=
    fun π => Fintype.prod_equiv e _ _ fun i => by simp
  simp_rw [hA, hB]
  rw [det_apply' (B.submatrix φ e.symm), Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp only [submatrix_apply]
  ring

section Regroup

variable [LinearOrder n]

omit [DecidableEq m] [Fintype n] in
private theorem card_image_univ {g : m → n} (hg : Function.Injective g) :
    (Finset.image g Finset.univ).card = Fintype.card m := by
  rw [Finset.card_image_of_injective _ hg, Finset.card_univ]


private noncomputable def cbPerm {g : m → n} (hg : Function.Injective g) :
    Equiv.Perm (Fin (Fintype.card m)) :=
  Equiv.ofBijective
    (fun a => ((Finset.image g Finset.univ).orderIsoOfFin (card_image_univ hg)).symm
      ⟨g ((Fintype.equivFin m).symm a), Finset.mem_image_of_mem g (Finset.mem_univ _)⟩)
    (Function.Injective.bijective_of_finite (by
      intro a b hab
      have h3 := ((Finset.image g Finset.univ).orderIsoOfFin
        (card_image_univ hg)).symm.injective hab
      exact (Fintype.equivFin m).symm.injective (hg (Subtype.ext_iff.mp h3))))

omit [DecidableEq m] [Fintype n] in
private theorem cbPerm_spec {g : m → n} (hg : Function.Injective g) (j : m) :
    (Finset.image g Finset.univ).orderEmbOfFin (card_image_univ hg)
      (cbPerm hg (Fintype.equivFin m j)) = g j := by
  rw [← Finset.coe_orderIsoOfFin_apply]
  simp only [cbPerm, Equiv.ofBijective_apply, Equiv.symm_apply_apply,
    OrderIso.apply_symm_apply]

omit [DecidableEq m] [Fintype n] in
private theorem image_comp_orderEmbOfFin (S : Finset n) (hS : S.card = Fintype.card m)
    (π : Equiv.Perm (Fin (Fintype.card m))) :
    Finset.image (fun j => S.orderEmbOfFin hS (π (Fintype.equivFin m j))) Finset.univ = S := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩; exact S.orderEmbOfFin_mem hS _
  · intro hx
    have hx' : x ∈ Finset.image (S.orderEmbOfFin hS) Finset.univ := by
      rw [Finset.image_orderEmbOfFin_univ]; exact hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx'
    obtain ⟨a, ha⟩ := hx'
    exact ⟨(Fintype.equivFin m).symm (π.symm a), by
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact ha⟩


theorem det_mul_cauchyBinet (A : Matrix m n R) (B : Matrix n m R) :
    (A * B).det =
      ∑ S : {s : Finset n // s.card = Fintype.card m},
        (A.submatrix (Fintype.equivFin m).symm (S.1.orderEmbOfFin S.2)).det *
        (B.submatrix (S.1.orderEmbOfFin S.2) (Fintype.equivFin m).symm).det := by
  classical
  rw [det_mul_eq_sum_det_submatrix_mul_prod]
  simp_rw [← fiberSum A B]
  rw [Finset.sum_sigma']
  have hvanish : ∀ g : m → n, ¬ Function.Injective g →
      (A.submatrix id g).det * ∏ i, B (g i) i = 0 := by
    intro g hg
    rw [Function.not_injective_iff] at hg
    obtain ⟨a, b, hgab, hab⟩ := hg
    rw [det_zero_of_column_eq hab fun x => by simp [submatrix_apply, hgab], zero_mul]
  rw [← Finset.sum_subset (Finset.filter_subset (fun g => Function.Injective g) Finset.univ)
    (fun g _ hgf => hvanish g fun hinj => hgf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj⟩))]
  symm
  refine Finset.sum_bij
    (fun p _ => fun j => p.1.1.orderEmbOfFin p.1.2 (p.2 (Fintype.equivFin m j)))
    ?hi ?inj ?surj ?h
  case hi =>
    intro p _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun a b hab => ?_⟩
    exact (Fintype.equivFin m).injective
      (p.2.injective ((p.1.1.orderEmbOfFin p.1.2).injective hab))
  case inj =>
    rintro ⟨⟨S1, hS1⟩, π1⟩ _ ⟨⟨S2, hS2⟩, π2⟩ _ heq
    dsimp only at heq
    have hSeq : S1 = S2 := by
      rw [← image_comp_orderEmbOfFin S1 hS1 π1, ← image_comp_orderEmbOfFin S2 hS2 π2, heq]
    subst hSeq
    have hπ : π1 = π2 := by
      refine Equiv.ext fun a => ?_
      have h3 := congrFun heq ((Fintype.equivFin m).symm a)
      simp only [Equiv.apply_symm_apply] at h3
      exact (S1.orderEmbOfFin hS1).injective h3
    rw [hπ]
  case surj =>
    intro g hg
    rw [Finset.mem_filter] at hg
    refine ⟨⟨⟨Finset.image g Finset.univ, card_image_univ hg.2⟩, cbPerm hg.2⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
    funext j
    exact cbPerm_spec hg.2 j
  case h =>
    intro p _
    rfl

end Regroup

end Matrix
end

section
open Finset Matrix Sym2

namespace SimpleGraph

variable (R : Type*) {α : Type*} (G : SimpleGraph α)


def orientedIncMatrix [Zero R] [One R] [Neg R] [LinearOrder α] [DecidableRel G.Adj] :
    Matrix α (Sym2 α) R :=
  .of fun v e => if e ∈ G.incidenceSet v then (if v = e.sup then 1 else -1) else 0

variable {R}

section Ring

variable [Ring R] [LinearOrder α] [DecidableRel G.Adj] {u v w : α} {e : Sym2 α}

theorem orientedIncMatrix_apply :
    G.orientedIncMatrix R v e
      = if e ∈ G.incidenceSet v then (if v = e.sup then 1 else -1) else 0 := rfl

theorem orientedIncMatrix_of_notMem_incidenceSet (h : e ∉ G.incidenceSet v) :
    G.orientedIncMatrix R v e = 0 := by
  rw [orientedIncMatrix_apply, if_neg h]


theorem orientedIncMatrix_mul_self :
    G.orientedIncMatrix R v e * G.orientedIncMatrix R v e = G.incMatrix R v e := by
  rw [orientedIncMatrix_apply, incMatrix_apply']
  by_cases h : e ∈ G.incidenceSet v
  · rw [if_pos h, if_pos h]
    by_cases hs : v = e.sup <;> simp [hs]
  · simp [h]


theorem orientedIncMatrix_apply_mul_apply_of_adj (hadj : G.Adj u w) :
    G.orientedIncMatrix R u s(u, w) * G.orientedIncMatrix R w s(u, w) = -1 := by
  have hne : u ≠ w := hadj.ne
  have hu : s(u, w) ∈ G.incidenceSet u := G.mk'_mem_incidenceSet_left_iff.2 hadj
  have hw : s(u, w) ∈ G.incidenceSet w := G.mk'_mem_incidenceSet_right_iff.2 hadj
  rw [orientedIncMatrix_apply, orientedIncMatrix_apply, if_pos hu, if_pos hw, sup_mk]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs : u ⊔ w = w := sup_eq_right.2 hlt.le
    rw [if_neg (fun h => hlt.ne (h.trans hs)), if_pos hs.symm]
    simp
  · have hs : u ⊔ w = u := sup_eq_left.2 hgt.le
    rw [if_pos hs.symm, if_neg (fun h => hgt.ne (h.trans hs))]
    simp


theorem orientedIncMatrix_apply_add_apply_of_adj (hadj : G.Adj u w) :
    G.orientedIncMatrix R u s(u, w) + G.orientedIncMatrix R w s(u, w) = 0 := by
  have hne : u ≠ w := hadj.ne
  have hu : s(u, w) ∈ G.incidenceSet u := G.mk'_mem_incidenceSet_left_iff.2 hadj
  have hw : s(u, w) ∈ G.incidenceSet w := G.mk'_mem_incidenceSet_right_iff.2 hadj
  rw [orientedIncMatrix_apply, orientedIncMatrix_apply, if_pos hu, if_pos hw, sup_mk]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs : u ⊔ w = w := sup_eq_right.2 hlt.le
    rw [if_neg (fun h => hlt.ne (h.trans hs)), if_pos hs.symm]
    simp
  · have hs : u ⊔ w = u := sup_eq_left.2 hgt.le
    rw [if_pos hs.symm, if_neg (fun h => hgt.ne (h.trans hs))]
    simp


theorem orientedIncMatrix_apply_mul_apply_of_ne (hne : u ≠ w) (he : e ≠ s(u, w)) :
    G.orientedIncMatrix R u e * G.orientedIncMatrix R w e = 0 := by
  by_cases hu : e ∈ G.incidenceSet u
  · by_cases hw : e ∈ G.incidenceSet w
    · exact absurd (G.incidenceSet_inter_incidenceSet_subset hne ⟨hu, hw⟩) he
    · rw [G.orientedIncMatrix_of_notMem_incidenceSet hw, mul_zero]
  · rw [G.orientedIncMatrix_of_notMem_incidenceSet hu, zero_mul]

end Ring

section Lap

variable [Ring R] [Fintype α] [LinearOrder α] [DecidableRel G.Adj]


theorem orientedIncMatrix_mul_transpose :
    G.orientedIncMatrix R * (G.orientedIncMatrix R)ᵀ = G.lapMatrix R := by
  ext u w
  rw [mul_apply]
  simp_rw [transpose_apply]
  by_cases huw : u = w
  · subst huw
    simp_rw [G.orientedIncMatrix_mul_self]
    rw [sum_incMatrix_apply, lapMatrix, Matrix.sub_apply, degMatrix, diagonal_apply_eq,
      adjMatrix_apply, if_neg (G.irrefl), sub_zero]
  · rw [lapMatrix, Matrix.sub_apply, degMatrix, diagonal_apply_ne _ huw, adjMatrix_apply, zero_sub]
    by_cases hadj : G.Adj u w
    · rw [if_pos hadj, Finset.sum_eq_single s(u, w)
        (fun e _ he => G.orientedIncMatrix_apply_mul_apply_of_ne huw he)
        (fun he => absurd (mem_univ _) he)]
      exact G.orientedIncMatrix_apply_mul_apply_of_adj hadj
    · rw [if_neg hadj, neg_zero]
      refine Finset.sum_eq_zero fun e _ => ?_
      rcases eq_or_ne e s(u, w) with rfl | he
      · rw [G.orientedIncMatrix_of_notMem_incidenceSet
          (fun hmem => hadj (G.mk'_mem_incidenceSet_left_iff.1 hmem)), zero_mul]
      · exact G.orientedIncMatrix_apply_mul_apply_of_ne huw he

end Lap

end SimpleGraph
end

section
open Finset Matrix Sym2

namespace SimpleGraph


scoped instance sym2LinearOrder {V : Type*} [LinearOrder V] : LinearOrder (Sym2 V) :=
  LinearOrder.lift' (fun e => toLex (e.inf, e.sup)) fun e₁ e₂ h =>
    Sym2.inf_eq_inf_and_sup_eq_sup.1 (by
      have := toLex.injective h
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩)

variable (R : Type*) {V : Type*} (G : SimpleGraph V)
variable [Fintype V] [LinearOrder V] [DecidableRel G.Adj] (v₀ : V)


def reducedIncMatrix [Zero R] [One R] [Neg R] : Matrix {v // v ≠ v₀} (Sym2 V) R :=
  (G.orientedIncMatrix R).submatrix Subtype.val id


def reducedLapMatrix [AddGroupWithOne R] : Matrix {v // v ≠ v₀} {v // v ≠ v₀} R :=
  (G.lapMatrix R).submatrix Subtype.val Subtype.val

variable {R}


theorem reducedLapMatrix_eq_mul_transpose [Ring R] :
    G.reducedLapMatrix R v₀ = G.reducedIncMatrix R v₀ * (G.reducedIncMatrix R v₀)ᵀ := by
  rw [reducedLapMatrix, ← orientedIncMatrix_mul_transpose,
    submatrix_mul _ _ _ id _ Function.bijective_id, reducedIncMatrix, transpose_submatrix]


theorem det_reducedLapMatrix_eq_sum_sq [CommRing R] :
    (G.reducedLapMatrix R v₀).det
      = ∑ S : {s : Finset (Sym2 V) // s.card = Fintype.card {v // v ≠ v₀}},
          ((G.reducedIncMatrix R v₀).submatrix
            (Fintype.equivFin {v // v ≠ v₀}).symm (S.1.orderEmbOfFin S.2)).det ^ 2 := by
  rw [reducedLapMatrix_eq_mul_transpose, Matrix.det_mul_cauchyBinet]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [sq]
  congr 1
  rw [← Matrix.det_transpose, transpose_submatrix, Matrix.transpose_transpose]

end SimpleGraph
end

section
open Finset Matrix Sym2

namespace SimpleGraph

variable {V : Type*} {H : SimpleGraph V} {v₀ : V}


theorem Connected.exists_adj_dist_succ (hconn : H.Connected) {u : V} (hu : u ≠ v₀) :
    ∃ w, H.Adj u w ∧ H.dist w v₀ + 1 = H.dist u v₀ := by
  obtain ⟨p, hp⟩ := (hconn u v₀).exists_walk_length_eq_dist
  cases p with
  | nil => exact absurd rfl hu
  | @cons _ w _ h q =>
    refine ⟨w, h, le_antisymm ?_ ?_⟩
    · -- dist w v₀ + 1 ≤ dist u v₀ : the tail of a geodesic bounds dist w v₀
      have hq : H.dist w v₀ ≤ q.length := dist_le q
      have : q.length + 1 = H.dist u v₀ := by simpa using hp
      omega
    · -- dist u v₀ ≤ dist w v₀ + 1 : prepend the edge to a geodesic from w
      obtain ⟨r, hr⟩ := (hconn w v₀).exists_walk_length_eq_dist
      have := dist_le (Walk.cons h r)
      simpa [hr] using this

variable (hconn : H.Connected) (v₀)


noncomputable def treeParent (u : {v : V // v ≠ v₀}) : V :=
  (hconn.exists_adj_dist_succ u.2).choose

theorem treeParent_adj (u : {v : V // v ≠ v₀}) : H.Adj ↑u (treeParent v₀ hconn u) :=
  (hconn.exists_adj_dist_succ u.2).choose_spec.1

theorem treeParent_dist (u : {v : V // v ≠ v₀}) :
    H.dist (treeParent v₀ hconn u) v₀ + 1 = H.dist ↑u v₀ :=
  (hconn.exists_adj_dist_succ u.2).choose_spec.2


noncomputable def parentEdge (u : {v : V // v ≠ v₀}) : Sym2 V :=
  s(↑u, treeParent v₀ hconn u)

theorem parentEdge_mem_edgeSet (u : {v : V // v ≠ v₀}) :
    parentEdge v₀ hconn u ∈ H.edgeSet := (treeParent_adj v₀ hconn u)


theorem parentEdge_injective : Function.Injective (parentEdge v₀ hconn) := by
  intro u u' h
  rw [parentEdge, parentEdge, Sym2.eq_iff] at h
  rcases h with ⟨h₁, _⟩ | ⟨h₁, h₂⟩
  · exact Subtype.ext h₁
  · -- u = parent u' and parent u = u' force dist u = dist u + 2
    have d₁ := treeParent_dist v₀ hconn u
    have d₂ := treeParent_dist v₀ hconn u'
    rw [← h₁] at d₂
    rw [h₂] at d₁
    omega


theorem eq_or_dist_lt_of_mem_parentEdge {x : V} {w : {v : V // v ≠ v₀}}
    (hx : x ∈ parentEdge v₀ hconn w) :
    x = ↑w ∨ H.dist x v₀ < H.dist ↑w v₀ := by
  rw [parentEdge, Sym2.mem_iff] at hx
  rcases hx with rfl | rfl
  · exact Or.inl rfl
  · right
    have := treeParent_dist v₀ hconn w
    omega



section PartB

variable {R : Type*} {V : Type*} {G : SimpleGraph V}
variable [Fintype V] [LinearOrder V] [DecidableRel G.Adj] {v₀ : V}

variable (R G v₀)


theorem det_minor_eq_zero_of_not_subset_edgeSet [CommRing R]
    (S : Finset (Sym2 V)) (hS : S.card = Fintype.card {v // v ≠ v₀})
    (hx : ¬ ↑S ⊆ G.edgeSet) :
    ((G.reducedIncMatrix R v₀).submatrix
      (Fintype.equivFin {v // v ≠ v₀}).symm (S.orderEmbOfFin hS)).det = 0 := by
  obtain ⟨x, hxS, hxE⟩ := Set.not_subset.1 hx
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, S.orderEmbOfFin hS j₀ = x := by
    have hx' : x ∈ Set.range (S.orderEmbOfFin hS) := (S.range_orderEmbOfFin hS).symm ▸ hxS
    exact hx'
  refine det_eq_zero_of_column_eq_zero j₀ fun i => ?_
  rw [submatrix_apply, hj₀, reducedIncMatrix, submatrix_apply]
  exact G.orientedIncMatrix_of_notMem_incidenceSet fun hmem =>
    hxE (G.incidenceSet_subset _ hmem)


theorem det_minor_eq_zero_of_not_connected [CommRing R] [IsDomain R]
    (S : Finset (Sym2 V)) (hS : S.card = Fintype.card {v // v ≠ v₀})
    (hsub : ↑S ⊆ G.edgeSet) (hdis : ¬ (fromEdgeSet (↑S : Set (Sym2 V))).Connected) :
    ((G.reducedIncMatrix R v₀).submatrix
      (Fintype.equivFin {v // v ≠ v₀}).symm (S.orderEmbOfFin hS)).det = 0 := by
  classical
  set H : SimpleGraph V := fromEdgeSet (↑S : Set (Sym2 V)) with hH
  -- a vertex unreachable from the root
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, ¬ H.Reachable v₀ u₀ := by
    by_contra hall
    push Not at hall
    have : Nonempty V := ⟨v₀⟩
    exact hdis ⟨fun u v => (hall u).symm.trans (hall v)⟩
  have hu₀v₀ : u₀ ≠ v₀ := by rintro rfl; exact hu₀ (Reachable.refl u₀)
  -- the component indicator, on all of V
  set wt : V → R := fun v => if H.Reachable v u₀ then 1 else 0 with hwt
  have hwt_v₀ : wt v₀ = 0 := if_neg fun h => hu₀ h
  -- the full-vertex-sum of any S-edge column against wt vanishes
  have hcol : ∀ x ∈ S, ∑ v, wt v * G.orientedIncMatrix R v x = 0 := by
    intro x hxS
    induction x with | _ a b =>
    have hGadj : G.Adj a b := G.mem_edgeSet.1 (hsub hxS)
    have hHadj : H.Adj a b := by
      rw [hH, fromEdgeSet_adj]; exact ⟨hxS, hGadj.ne⟩
    have hsupp : ∀ v ∈ (Finset.univ : Finset V), v ∉ ({a, b} : Finset V) →
        wt v * G.orientedIncMatrix R v s(a, b) = 0 := by
      intro v _ hv
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      rw [G.orientedIncMatrix_of_notMem_incidenceSet, mul_zero]
      intro hmem
      rcases (Sym2.mem_iff).1 hmem.2 with rfl | rfl
      · exact hv.1 rfl
      · exact hv.2 rfl
    rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset V)) hsupp,
      Finset.sum_pair hGadj.ne]
    have hreach : wt a = wt b := by
      simp only [hwt]
      by_cases h : H.Reachable a u₀
      · rw [if_pos h, if_pos (hHadj.symm.reachable.trans h)]
      · rw [if_neg h, if_neg fun h' => h (hHadj.reachable.trans h')]
    rw [hreach, ← mul_add, orientedIncMatrix_apply_add_apply_of_adj _ hGadj, mul_zero]
  -- transport to a vecMul kernel vector of the minor
  rw [← Matrix.exists_vecMul_eq_zero_iff]
  set e := Fintype.equivFin {v : V // v ≠ v₀} with he
  refine ⟨fun i => wt ↑(e.symm i), ?_, ?_⟩
  · intro hzero
    have h1 : wt ↑(e.symm (e ⟨u₀, hu₀v₀⟩)) = (0 : R) := congrFun hzero (e ⟨u₀, hu₀v₀⟩)
    rw [Equiv.symm_apply_apply] at h1
    have : wt u₀ = 1 := if_pos (Reachable.refl u₀)
    rw [this] at h1
    exact one_ne_zero h1
  · funext j
    have hxS : S.orderEmbOfFin hS j ∈ S := S.orderEmbOfFin_mem hS j
    have hsum := hcol _ hxS
    rw [Matrix.vecMul, Pi.zero_apply]
    simp only [dotProduct, submatrix_apply, reducedIncMatrix]
    -- sum over the subtype = sum over V minus the (vanishing) root term
    calc ∑ i, wt ↑(e.symm i)
          * G.orientedIncMatrix R ↑(e.symm i) (S.orderEmbOfFin hS j)
        = ∑ u : {v : V // v ≠ v₀}, wt ↑u
          * G.orientedIncMatrix R ↑u (S.orderEmbOfFin hS j) :=
          Fintype.sum_equiv e.symm _ _ fun i => rfl
      _ = ∑ v ∈ Finset.univ.erase v₀, wt v
          * G.orientedIncMatrix R v (S.orderEmbOfFin hS j) := by
          exact (Finset.sum_subtype (Finset.univ.erase v₀)
            (fun x => by simp [Finset.mem_erase])
            (fun v => wt v * G.orientedIncMatrix R v (S.orderEmbOfFin hS j))).symm
      _ = 0 := by
          have h2 : (∑ v ∈ Finset.univ.erase v₀,
                wt v * G.orientedIncMatrix R v (S.orderEmbOfFin hS j))
              + wt v₀ * G.orientedIncMatrix R v₀ (S.orderEmbOfFin hS j)
              = ∑ v, wt v * G.orientedIncMatrix R v (S.orderEmbOfFin hS j) :=
            Finset.sum_erase_add Finset.univ _ (Finset.mem_univ v₀)
          rw [hwt_v₀, zero_mul, add_zero] at h2
          rw [h2]
          exact hsum

end PartB



section PartC

variable {R : Type*} {V : Type*} {G : SimpleGraph V}
variable [Fintype V] [LinearOrder V] [DecidableRel G.Adj] {v₀ : V}

variable (R G v₀)


theorem sq_det_minor_eq_one_of_connected [CommRing R]
    (S : Finset (Sym2 V)) (hS : S.card = Fintype.card {v // v ≠ v₀})
    (hsub : ↑S ⊆ G.edgeSet) (hconn : (fromEdgeSet (↑S : Set (Sym2 V))).Connected) :
    ((G.reducedIncMatrix R v₀).submatrix
      (Fintype.equivFin {v // v ≠ v₀}).symm (S.orderEmbOfFin hS)).det ^ 2 = 1 := by
  classical
  set k := Fintype.card {v : V // v ≠ v₀} with hk
  set e := Fintype.equivFin {v : V // v ≠ v₀} with he
  set M := (G.reducedIncMatrix R v₀).submatrix e.symm (S.orderEmbOfFin hS) with hM
  -- parent edges live in S
  have hpe_mem : ∀ u : {v : V // v ≠ v₀}, parentEdge v₀ hconn u ∈ S := by
    intro u
    have h1 : (fromEdgeSet (↑S : Set (Sym2 V))).Adj ↑u (treeParent v₀ hconn u) :=
      treeParent_adj v₀ hconn u
    rw [fromEdgeSet_adj] at h1
    rw [parentEdge]
    exact Finset.mem_coe.1 h1.1
  -- parent edges are G-edges, incident to their vertex
  have hpe_inc : ∀ u : {v : V // v ≠ v₀}, parentEdge v₀ hconn u ∈ G.incidenceSet ↑u := by
    intro u
    exact ⟨hsub (hpe_mem u), by rw [parentEdge]; exact Sym2.mem_mk_left _ _⟩
  -- the sorting key
  set key : {v : V // v ≠ v₀} → ℕ ×ₗ V :=
    fun u => toLex ((fromEdgeSet (↑S : Set (Sym2 V))).dist ↑u v₀, ↑u) with hkey
  have hkey_inj : Function.Injective key := by
    intro u u' h
    have h2 := congrArg (Prod.snd ∘ ofLex) h
    exact Subtype.ext h2
  -- entry analysis: a nonzero entry against a parent edge forces equality or a key drop
  have hentry : ∀ u w : {v : V // v ≠ v₀},
      G.orientedIncMatrix R ↑u (parentEdge v₀ hconn w) ≠ 0 → u = w ∨ key u < key w := by
    intro u w hne
    have hmem : ↑u ∈ parentEdge v₀ hconn w := by
      by_contra hmem
      exact hne (G.orientedIncMatrix_of_notMem_incidenceSet fun hinc => hmem hinc.2)
    rcases eq_or_dist_lt_of_mem_parentEdge v₀ hconn hmem with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Prod.Lex.toLex_lt_toLex.2 (Or.inl h))
  -- squared diagonal entries are 1
  have hdiag : ∀ u : {v : V // v ≠ v₀},
      G.orientedIncMatrix R ↑u (parentEdge v₀ hconn u) ^ 2 = 1 := by
    intro u
    rw [sq, G.orientedIncMatrix_mul_self, G.incMatrix_of_mem_incidenceSet (hpe_inc u)]
  -- the parent-edge bijection onto S, as an equiv to Fin k
  have hbij : Function.Bijective
      (fun u : {v : V // v ≠ v₀} => (⟨parentEdge v₀ hconn u, hpe_mem u⟩ : {x // x ∈ S})) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun u u' h => parentEdge_injective v₀ hconn (Subtype.ext_iff.1 h), ?_⟩
    rw [Fintype.card_coe, hS]
  set ce : {v : V // v ≠ v₀} ≃ Fin k :=
    (Equiv.ofBijective _ hbij).trans (S.orderIsoOfFin hS).toEquiv.symm with hce
  have hce_apply : ∀ u, S.orderEmbOfFin hS (ce u) = parentEdge v₀ hconn u := by
    intro u
    rw [← Finset.coe_orderIsoOfFin_apply]
    simp [hce]
  -- the recolumned matrix is M reindexed by (e, ce)
  set T : Matrix {v : V // v ≠ v₀} {v : V // v ≠ v₀} R :=
    Matrix.of fun u w => G.orientedIncMatrix R ↑u (parentEdge v₀ hconn w) with hT
  have hTM : T = M.submatrix e ce := by
    ext u w
    rw [hT, hM]
    simp only [Matrix.of_apply, submatrix_apply, Equiv.symm_apply_apply,
      reducedIncMatrix, hce_apply]
    rfl
  -- det T = ± det M, so the squares agree
  have hdet_sq : T.det ^ 2 = M.det ^ 2 := by
    have hsplit : T = (M.submatrix e e).submatrix id ⇑(ce.trans e.symm) := by
      rw [hTM]; ext u w
      simp only [Matrix.submatrix_apply, id_eq, Equiv.trans_apply, Equiv.apply_symm_apply]
    rw [hsplit, det_permute', Matrix.det_submatrix_equiv_self, mul_pow]
    have hsgn : ((Equiv.Perm.sign (ce.trans e.symm) : ℤ) : R) ^ 2 = 1 := by
      rw [← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, Int.cast_one]
    rw [hsgn, one_mul]
  -- sort the index by the key: an equiv Fin k ≃ {v ≠ v₀} along which the key is strictly mono
  have hkeycard : (Finset.univ.image key).card = k := by
    rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_univ]
  have hbij2 : Function.Bijective
      (fun u : {v : V // v ≠ v₀} =>
        (⟨key u, Finset.mem_image_of_mem key (Finset.mem_univ u)⟩ :
          {x // x ∈ Finset.univ.image key})) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun u u' h => hkey_inj (Subtype.ext_iff.1 h), ?_⟩
    rw [Fintype.card_coe, hkeycard]
  set σ : Fin k ≃ {v : V // v ≠ v₀} :=
    ((Finset.univ.image key).orderIsoOfFin hkeycard).toEquiv.trans
      (Equiv.ofBijective _ hbij2).symm with hσ
  have hσ_key : ∀ i, key (σ i) = (Finset.univ.image key).orderEmbOfFin hkeycard i := by
    intro i
    rw [← Finset.coe_orderIsoOfFin_apply]
    have h3 : (⟨key (σ i), Finset.mem_image_of_mem key (Finset.mem_univ _)⟩ :
        {x // x ∈ Finset.univ.image key})
        = (Finset.univ.image key).orderIsoOfFin hkeycard i := by
      rw [hσ]
      exact (Equiv.ofBijective _ hbij2).apply_symm_apply _
    exact Subtype.ext_iff.1 h3
  have hσ_mono : StrictMono fun i => key (σ i) := by
    intro i j hij
    show key (σ i) < key (σ j)
    rw [hσ_key, hσ_key]
    exact ((Finset.univ.image key).orderEmbOfFin hkeycard).strictMono hij
  -- triangularity of the sorted matrix
  have htri : (T.submatrix σ σ).BlockTriangular id := by
    intro i j hji
    by_contra hne
    rcases hentry (σ i) (σ j) hne with h | h
    · exact absurd (σ.injective h) (fun h' => absurd (h' ▸ hji) (lt_irrefl _))
    · exact absurd (hσ_mono.lt_iff_lt.1 h) (not_lt.2 hji.le)
  -- assemble
  have hdet' : (T.submatrix σ σ).det = T.det := Matrix.det_submatrix_equiv_self σ T
  rw [← hdet_sq, ← hdet', Matrix.det_of_isUpperTriangular htri, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [submatrix_apply]
  exact hdiag (σ i)

end PartC



section Dichotomy

variable (R : Type*) {V : Type*} (G : SimpleGraph V)
variable [Fintype V] [LinearOrder V] [DecidableRel G.Adj] (v₀ : V)

open scoped Classical in

theorem sq_det_minor_eq_ite [CommRing R] [IsDomain R]
    (S : Finset (Sym2 V)) (hS : S.card = Fintype.card {v // v ≠ v₀}) :
    ((G.reducedIncMatrix R v₀).submatrix
      (Fintype.equivFin {v // v ≠ v₀}).symm (S.orderEmbOfFin hS)).det ^ 2
      = if ↑S ⊆ G.edgeSet ∧ (fromEdgeSet (↑S : Set (Sym2 V))).Connected then 1 else 0 := by
  classical
  by_cases hsub : (↑S : Set (Sym2 V)) ⊆ G.edgeSet
  · by_cases hconn : (fromEdgeSet (↑S : Set (Sym2 V))).Connected
    · rw [if_pos ⟨hsub, hconn⟩]
      exact sq_det_minor_eq_one_of_connected R G v₀ S hS hsub hconn
    · rw [if_neg fun h => hconn h.2,
        det_minor_eq_zero_of_not_connected R G v₀ S hS hsub hconn]
      ring
  · rw [if_neg fun h => hsub h.1,
      det_minor_eq_zero_of_not_subset_edgeSet R G v₀ S hS hsub]
    ring

end Dichotomy

end SimpleGraph
end

section
open Finset Matrix Sym2

namespace SimpleGraph

variable (R : Type*) {V : Type*} (G : SimpleGraph V)
variable [Fintype V] [LinearOrder V] [DecidableRel G.Adj] (v₀ : V)


theorem card_ne_root_add_one : Fintype.card {v : V // v ≠ v₀} + 1 = Fintype.card V := by
  classical
  have h1 : Fintype.card {v : V // v ≠ v₀}
      = Fintype.card V - Fintype.card {v : V // v = v₀} :=
    Fintype.card_subtype_compl _
  rw [Fintype.card_subtype_eq] at h1
  have h2 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨v₀⟩
  omega

omit [DecidableRel G.Adj] in

theorem connected_fromEdgeSet_iff_isTree (S : Finset (Sym2 V))
    (hS : S.card = Fintype.card {v : V // v ≠ v₀}) (hsub : ↑S ⊆ G.edgeSet) :
    (fromEdgeSet (↑S : Set (Sym2 V))).Connected ↔ (fromEdgeSet (↑S : Set (Sym2 V))).IsTree := by
  constructor
  · intro hconn
    rw [isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    have hno_diag : (↑S : Set (Sym2 V)) \ Sym2.diagSet = ↑S :=
      sdiff_eq_left.mpr (Set.disjoint_left.mpr fun e heS hediag =>
        G.not_isDiag_of_mem_edgeSet (hsub heS) hediag)
    have hcard_edge : Nat.card (fromEdgeSet (↑S : Set (Sym2 V))).edgeSet = S.card := by
      rw [edgeSet_fromEdgeSet, hno_diag, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rw [hcard_edge, hS, Nat.card_eq_fintype_card]
    exact card_ne_root_add_one v₀
  · exact fun h => h.connected

open scoped Classical in

theorem det_reducedLapMatrix_eq_card_spanningTrees [CommRing R] [IsDomain R] :
    (G.reducedLapMatrix R v₀).det
      = ((Finset.univ.filter
          (fun S : {s : Finset (Sym2 V) // s.card = Fintype.card {v : V // v ≠ v₀}} =>
            ↑S.1 ⊆ G.edgeSet ∧ (fromEdgeSet (↑S.1 : Set (Sym2 V))).IsTree)).card : R) := by
  rw [det_reducedLapMatrix_eq_sum_sq]
  calc ∑ S : {s : Finset (Sym2 V) // s.card = Fintype.card {v : V // v ≠ v₀}},
        ((G.reducedIncMatrix R v₀).submatrix
          (Fintype.equivFin {v : V // v ≠ v₀}).symm (S.1.orderEmbOfFin S.2)).det ^ 2
      = ∑ S : {s : Finset (Sym2 V) // s.card = Fintype.card {v : V // v ≠ v₀}},
          if ↑S.1 ⊆ G.edgeSet ∧ (fromEdgeSet (↑S.1 : Set (Sym2 V))).IsTree
            then (1 : R) else 0 := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [sq_det_minor_eq_ite R G v₀ S.1 S.2]
        refine if_congr (and_congr_right fun hsub => ?_) rfl rfl
        exact connected_fromEdgeSet_iff_isTree G v₀ S.1 S.2 hsub
    _ = _ := by
        rw [Finset.sum_boole]

end SimpleGraph
end

/-! The spanning-tree spectrum argument specializes Vishesh Jain, arXiv:2605.25088, to bounded alphabets. -/
namespace SpanningSpectrum
open SimpleGraph Matrix Finset
open scoped BigOperators

private abbrev Trees {V:Type*} (G:SimpleGraph V) := {H:SimpleGraph V // H≤G ∧ H.IsTree}
private noncomputable def count {V:Type*} (G:SimpleGraph V) := Nat.card (Trees G)

private theorem edgeCard {V:Type*} [Fintype V] [DecidableEq V] (v:V) (H:SimpleGraph V) (ht:H.IsTree)
    [Fintype H.edgeSet] : H.edgeFinset.card=Fintype.card {u:V // u≠v} := by
  have hh := (SimpleGraph.isTree_iff_connected_and_card.mp ht).2
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,←H.edgeFinset_card] at hh
  rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]
  omega

private theorem treeDet {V:Type*} [Fintype V] [LinearOrder V] (G:SimpleGraph V)
    [DecidableRel G.Adj] (v:V) : (G.reducedLapMatrix ℤ v).det=(count G:ℤ) := by
  classical
  rw [G.det_reducedLapMatrix_eq_card_spanningTrees]
  congr 1
  let k := Fintype.card {u:V // u≠v}
  let good := Finset.univ.filter (fun S:{s:Finset (Sym2 V)//s.card=k} =>
    (S.1:Set (Sym2 V))⊆G.edgeSet ∧ (fromEdgeSet (S.1:Set (Sym2 V))).IsTree)
  change good.card=Nat.card (Trees G)
  have ok (S:good) : (S.val.val:Set (Sym2 V))⊆G.edgeSet ∧ (fromEdgeSet (S.val.val:Set (Sym2 V))).IsTree :=
    (Finset.mem_filter.mp S.property).2
  have ed (S:good) : (fromEdgeSet (S.val.val:Set (Sym2 V))).edgeSet=S.val.val := by
    rw [edgeSet_fromEdgeSet]; exact sdiff_eq_left.mpr (Set.disjoint_left.mpr fun x hx hd => G.not_isDiag_of_mem_edgeSet ((ok S).1 hx) hd)
  let e : good ≃ Trees G := {
    toFun := fun S => ⟨fromEdgeSet (S.val.val:Set (Sym2 V)),edgeSet_subset_edgeSet.mp (by rw [ed]; exact (ok S).1),(ok S).2⟩
    invFun := fun H => ⟨⟨H.val.edgeFinset,edgeCard v H.val H.property.2⟩,by
      apply Finset.mem_filter.mpr; exact ⟨Finset.mem_univ _,by simpa using edgeSet_mono H.property.1,by simpa using H.property.2⟩⟩
    left_inv := fun S => by apply Subtype.ext; apply Subtype.ext; apply Finset.coe_injective; simp [ed]
    right_inv := fun H => by apply Subtype.ext; simp }
  rw [←Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]

/-- Root each spanning tree. The choice of one parent neighbor per vertex determines its entire edge set. -/
private theorem parentBound {V:Type*} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
    [DecidableRel G.Adj] (v:V) : count G≤∏u:{z:V // z≠v},G.degree u.val := by
  classical
  let N := {z:V // z≠v}
  let f (H:Trees G) (u:N) : G.neighborSet u.val :=
    ⟨treeParent v H.property.2.connected u,H.property.1 (treeParent_adj v H.property.2.connected u)⟩
  have allEdges (H:Trees G) : H.val.edgeFinset=Finset.univ.image (parentEdge v H.property.2.connected) := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro e he; obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp he; exact H.val.mem_edgeFinset.mpr (parentEdge_mem_edgeSet v H.property.2.connected u)
    · rw [edgeCard v H.val H.property.2,Finset.card_image_of_injective _ (parentEdge_injective v H.property.2.connected),Finset.card_univ]
  have inj : Function.Injective f := by
    intro H T h
    apply Subtype.ext; apply edgeFinset_inj.mp; rw [allEdges,allEdges]
    congr 1
    funext u; change s(u.val,(f H u).val)=s(u.val,(f T u).val); rw [h]
  have b := Nat.card_le_card_of_injective f inj
  change Nat.card (Trees G)≤_
  refine b.trans (le_of_eq ?_)
  rw [Nat.card_eq_fintype_card,Fintype.card_pi]
  apply Finset.prod_congr rfl; intro u _
  rw [←SimpleGraph.card_neighborSet_eq_degree]

private theorem count_pos {V:Type*} [Finite V] {G:SimpleGraph V} (h:G.Connected) : 0<count G := by
  classical
  obtain ⟨H,hle,ht⟩ := h.exists_isTree_le
  letI : Nonempty (Trees G) := ⟨⟨H,hle,ht⟩⟩
  exact Nat.card_pos

private theorem mappedCount {V W:Type*} (e:V≃W) (G:SimpleGraph V) : count (G.map e)=count G := by
  classical
  have back (H:SimpleGraph V) : (H.map e).map e.symm=H := by rw [SimpleGraph.map_map]; simpa using (SimpleGraph.map_id H)
  have forth (H:SimpleGraph W) : (H.map e.symm).map e=H := by rw [SimpleGraph.map_map]; simpa using (SimpleGraph.map_id H)
  apply Nat.card_congr
  exact {
    toFun := fun H => ⟨H.val.map e.symm,by simpa only [back] using SimpleGraph.map_monotone e.symm H.property.1,(Iso.map e.symm H.val).isTree_iff.mp H.property.2⟩
    invFun := fun H => ⟨H.val.map e,SimpleGraph.map_monotone e H.property.1,(Iso.map e H.val).isTree_iff.mp H.property.2⟩
    left_inv := fun H => Subtype.ext (forth _)
    right_inv := fun H => Subtype.ext (back _) }

private theorem member {V:Type*} [Fintype V] (G:SimpleGraph V) (h:G.Connected) {n:ℕ}
    (hn:Fintype.card V=n) : count G∈OMA.S_mo_100816.A n := by
  let e := Fintype.equivFinOfCardEq hn
  exact ⟨G.map e,(Iso.map e G).connected_iff.mp h, by
    rw [←mappedCount e G]; rfl⟩

private def adjacent {n:ℕ} (i j:Fin n) : Prop := i.val+1=j.val ∨ j.val+1=i.val
private instance {n:ℕ} (i j:Fin n) : Decidable (adjacent i j) := by unfold adjacent; infer_instance
private def tri {n:ℕ} (w:Fin n→ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if i=j then w i else if adjacent i j then -1 else 0
private abbrev tail {n:ℕ} (w:Fin (n+1)→ℕ) : Fin n→ℕ := fun i=>w i.succ
private noncomputable def K {n:ℕ} (w:Fin n→ℕ) := (tri w).det
private theorem tri_succ {n:ℕ} (w:Fin (n+1)→ℕ) (i j:Fin n) :
    tri w i.succ j.succ=tri (tail w) i j := by simp [tri,adjacent,tail,Fin.val_succ]
private theorem K0 (w:Fin 0→ℕ) : K w=1 := Matrix.det_isEmpty
private theorem K1 (w:Fin 1→ℕ) : K w=(w 0:ℤ) := by simp [K,Matrix.det_unique,tri]
private theorem recurrence {n:ℕ} (w:Fin (n+2)→ℕ) :
    K w=(w 0:ℤ)*K (tail w)-K (tail (tail w)) := by
  let T := tri w
  have far (j:Fin n) : T 0 j.succ.succ=0 ∧ T j.succ.succ 0=0 := by
    have ne : (0:Fin (n+2))≠j.succ.succ := by exact Fin.ne_of_lt (by simp)
    simp [T,tri,ne,ne.symm,adjacent,Fin.val_succ]
  have sub0 : T.submatrix Fin.succ Fin.succ=tri (tail w) := by
    ext i j; simp [T,tri_succ]
  let M := T.submatrix Fin.succ (1:Fin (n+2)).succAbove
  have sub1 : M.submatrix Fin.succ Fin.succ=tri (tail (tail w)) := by
    ext i j; simp [M,T,tri_succ]
  have off : T 0 1= -1 ∧ T 1 0= -1 := by simp [T,tri,adjacent]
  have dM : M.det= -K (tail (tail w)) := by
    rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ]
    have zero (i:Fin n) : M i.succ 0=0 := by simpa [M] using (far i).2
    have one : M 0 0= -1 := by simpa [M] using off.2
    simp [zero,one,sub1,K]
  change T.det=_
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ,Fin.sum_univ_succ]
  have one : T 0 0=w 0 := by simp [T,tri]
  simp [fun j => (far j).1,one,off.1,sub0,show (T.submatrix Fin.succ (1:Fin (n+2)).succAbove).det= -K (tail (tail w)) from dM,K]
  ring

private theorem Kstrict : ∀ {n:ℕ} (w:Fin (n+1)→ℕ), (∀ i,3≤w i) →
    0<K (tail w) ∧ K (tail w)<K w := by
  intro n
  induction n with
  | zero =>
    intro w hw; rw [K0,K1]; have := hw 0; omega
  | succ n ih =>
    intro w hw
    obtain ⟨pos,lt⟩ := ih (tail w) (fun i => hw i.succ)
    have h : (3:ℤ)≤w 0 := by exact_mod_cast hw 0
    rw [recurrence]; constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0≤K (tail w))]

/-- The two consecutive continuants determine the word because the previous continuant is strictly between zero and the current denominator. -/
private theorem decode : ∀ {n:ℕ} (w v:Fin (n+1)→ℕ), (∀ i,3≤w i) → (∀ i,3≤v i) →
    K w=K v → K (tail w)=K (tail v) → w=v := by
  intro n; induction n with
  | zero =>
    intro w v hw hv h _
    rw [K1,K1] at h; funext i; fin_cases i; exact_mod_cast h
  | succ n ih =>
    intro w v hw hv h ht
    have hw' := Kstrict (tail w) (fun i => hw i.succ)
    have hv' := Kstrict (tail v) (fun i => hv i.succ)
    have hp := (Kstrict v hv).1
    rw [recurrence,recurrence,ht] at h
    rw [ht] at hw'
    have hhead : w 0=v 0 := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with lt|lt
      · have d : (w 0:ℤ)+1≤v 0 := by exact_mod_cast lt
        nlinarith [mul_le_mul_of_nonneg_right d hp.le]
      · have d : (v 0:ℤ)+1≤w 0 := by exact_mod_cast lt
        nlinarith [mul_le_mul_of_nonneg_right d hp.le]
    rw [hhead] at h
    have e := ih (tail w) (tail v) (fun i=>hw i.succ) (fun i=>hv i.succ) ht (by linarith)
    funext j; exact Fin.cases hhead (fun i=>congrFun e i) j
private def twinMatrix {U H:Type*} (X:Matrix U U ℤ) (R:Matrix U H ℤ) (S:Matrix H U ℤ) (Y:Matrix H H ℤ) :=
  Matrix.fromBlocks X (fromCols (0:Matrix U U ℤ) R) (fromRows (0:Matrix U U ℤ) S) (fromBlocks X R S Y)

/-- Subtracting one identical copy from the other exposes its determinant as a factor. Both basis changes are unitriangular. -/
private theorem twinDiv {U H:Type*} [Fintype U] [Fintype H] [DecidableEq U] [DecidableEq H]
    (X:Matrix U U ℤ) (R:Matrix U H ℤ) (S:Matrix H U ℤ) (Y:Matrix H H ℤ) :
    X.det∣(twinMatrix X R S Y).det := by
  let L := twinMatrix X R S Y
  let B : Matrix (U⊕H) U ℤ := fromRows (-1:Matrix U U ℤ) 0
  let T : Matrix (U⊕(U⊕H)) (U⊕(U⊕H)) ℤ := fromBlocks 1 0 B 1
  let V : Matrix (U⊕(U⊕H)) (U⊕(U⊕H)) ℤ := fromBlocks 1 0 (-B) 1
  have t : T.det=1 := by simp [T,det_fromBlocks_zero₁₂]
  have v : V.det=1 := by simp [V,det_fromBlocks_zero₁₂]
  let C := fromCols (0:Matrix U U ℤ) R
  let D := fromBlocks X R S Y
  have cb : C*B=0 := by simp [C,B,fromCols_mul_fromRows]
  have db : fromRows (0:Matrix U U ℤ) S+D*B=B*X := by
    rw [show D*B=fromRows (-X) (-S) by simp [D,B,fromBlocks_mul_fromRows]]
    simp only [B,fromRows_mul,neg_mul,one_mul,zero_mul]
    ext (i|i) j <;> simp
  have alg : V*(L*T)=fromBlocks X C 0 ((-B)*C+D) := by
    dsimp only [V,L,twinMatrix,T]; change fromBlocks 1 0 (-B) 1*(fromBlocks X C (fromRows 0 S) D*fromBlocks 1 0 B 1)=_
    simp [fromBlocks_multiply,cb,db,Matrix.neg_mul]
  have h := congrArg Matrix.det alg
  rw [Matrix.det_mul,Matrix.det_mul,t,v,one_mul,mul_one,det_fromBlocks_zero₂₁] at h
  exact ⟨_,h⟩

open scoped Classical
private abbrev Core (U H:Type*) := U ⊕ (U ⊕ H)
private def coreAdj {U H:Type*} (D:SimpleGraph U) (L:U→Finset H) : Core U H → Core U H → Prop
  | .inl u,.inl v => D.Adj u v
  | .inr (.inl u),.inr (.inl v) => D.Adj u v
  | .inl u,.inr (.inr h) | .inr (.inl u),.inr (.inr h) => h∈L u
  | .inr (.inr h),.inl u | .inr (.inr h),.inr (.inl u) => h∈L u
  | _,_ => False
private def twinGraph {U H:Type*} (D:SimpleGraph U) (L:U→Finset H) : SimpleGraph (Option (Core U H)) where
  Adj
    | none,none => False
    | none,some _ | some _,none => True
    | some x,some y => coreAdj D L x y
  symm := by
    constructor
    rintro (_|x) (_|y) <;> try exact id
    rcases x with u|(u|h) <;> rcases y with v|(v|k) <;> first | exact fun h => D.adj_symm h | exact id
  loopless := by
    constructor; rintro (_|x)
    · exact id
    · rcases x with u|(u|h) <;> first | exact D.irrefl | exact id

private theorem twinConnected {U H:Type*} (D:SimpleGraph U) (L:U→Finset H) :
    (twinGraph D L).Connected := by
  have reach (x:Option (Core U H)) : (twinGraph D L).Reachable none x := by
    cases x with
    | none => exact .refl _
    | some x => exact (show (twinGraph D L).Adj none (some x) from trivial).reachable
  exact ⟨fun x y=>(reach x).symm.trans (reach y)⟩

private noncomputable def flag (P:Prop) : ℕ := if P then 1 else 0
private theorem flagEq (p:Prop) [Decidable p] : flag p=if p then 1 else 0 := by by_cases h:p <;> simp [flag,h]
private noncomputable def offDiag (P:Prop) : ℤ := if P then -1 else 0
private theorem degSum {V:Type*} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (v:V) :
    G.degree v=∑w:V,flag (G.Adj v w) := by
  calc
    _ = ∑w:V,if G.Adj v w then 1 else 0 := by
      rw [Finset.sum_boole,←G.card_neighborFinset_eq_degree]
      congr 1; ext x; simp
    _ = _ := Finset.sum_congr rfl fun _ _=>(flagEq _).symm

private theorem twinDegree {U H:Type*} [Fintype U] [Fintype H] (D:SimpleGraph U)
    (L:U→Finset H) (u:U) :
    (twinGraph D L).degree (some (.inl u))=1+D.degree u+(L u).card ∧
    (twinGraph D L).degree (some (.inr (.inl u)))=1+D.degree u+(L u).card := by
  classical
  have sum : (∑h:H,flag (h∈L u))=(L u).card := by
    calc
      _ = ∑h:H,if h∈L u then 1 else 0 := Finset.sum_congr rfl fun _ _=>flagEq _
      _ = _ := by simp
  constructor <;> rw [degSum,Fintype.sum_option,Fintype.sum_sum_type,Fintype.sum_sum_type]
  · change flag True+((∑j,flag (D.Adj u j))+((∑_:U,flag False)+∑h:H,flag (h∈L u)))=_
    rw [←degSum D u,sum]; simp [flag]; omega
  · change flag True+((∑_:U,flag False)+((∑j,flag (D.Adj u j))+∑h:H,flag (h∈L u)))=_
    rw [←degSum D u,sum]; simp [flag]; omega

private def nonroot (I:Type*) : I≃{u:Option I//u≠none} where
  toFun x := ⟨some x,by simp⟩
  invFun x := x.val.get (Option.isSome_iff_ne_none.mpr x.property)
  left_inv := fun _=>rfl
  right_inv := by rintro ⟨_|x,h⟩; exact (h rfl).elim; rfl

private noncomputable def deleted {U H:Type*} [Fintype U] [Fintype H] (D:SimpleGraph U) (L:U→Finset H) :=
  ((twinGraph D L).lapMatrix ℤ).submatrix some some

private theorem deletedDet {U H:Type*} [Fintype U] [Fintype H] (D:SimpleGraph U) (L:U→Finset H) :
    (deleted D L).det=(count (twinGraph D L):ℤ) := by
  classical
  let V := Option (Core U H)
  letI : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  rw [←treeDet (twinGraph D L) none]
  convert! Matrix.det_submatrix_equiv_self (nonroot (Core U H)) ((twinGraph D L).reducedLapMatrix ℤ none) using 2
  ext i j
  dsimp only [deleted,reducedLapMatrix,submatrix_apply,nonroot,Equiv.coe_fn_mk]
  congr!

private noncomputable def localBlock {U H:Type*} [Fintype U] (D:SimpleGraph U) (L:U→Finset H) :
    Matrix U U ℤ := fun i j=>if i=j then (1+D.degree i+(L i).card:ℕ) else offDiag (D.Adj i j)

private theorem blockDiv {U H:Type*} [Fintype U] [Fintype H] (D:SimpleGraph U) (L:U→Finset H) :
    (localBlock D L).det∣(count (twinGraph D L):ℤ) := by
  classical
  let G := twinGraph D L
  let R : Matrix U H ℤ := fun u h=>offDiag (h∈L u)
  let S := R.transpose
  let Y : Matrix H H ℤ := fun h k=>deleted D L (.inr (.inr h)) (.inr (.inr k))
  have entry (i j:Option (Core U H)) : G.lapMatrix ℤ i j=
      (if i=j then (G.degree i:ℤ) else 0)-(if G.Adj i j then 1 else 0) := by
    simp [SimpleGraph.lapMatrix,SimpleGraph.degMatrix,Matrix.diagonal_apply,SimpleGraph.adjMatrix_apply]
  have de (x y:Core U H) : deleted D L x y=
      if x=y then (G.degree (some x):ℤ) else offDiag (coreAdj D L x y) := by
    change G.lapMatrix ℤ _ _=_
    rw [entry]
    by_cases h:x=y
    · subst y; rw [if_pos rfl,if_pos rfl,if_neg G.irrefl,sub_zero]
    · rw [if_neg h,if_neg (fun hh=>h (Option.some.inj hh))]
      change 0-(if coreAdj D L x y then 1 else 0)=_
      unfold offDiag; split_ifs <;> simp
  have form : deleted D L=twinMatrix (localBlock D L) R S Y := by
    ext x y
    rcases x with u|(u|h) <;> rcases y with v|(v|k)
    all_goals first | rfl | skip
    all_goals rw [de]
    · change (if Sum.inl u=Sum.inl v then _ else offDiag (D.Adj u v))=localBlock D L u v
      by_cases h:u=v
      · subst v; simp only [if_pos rfl,localBlock,G,(twinDegree D L u).1]
      · rw [if_neg (fun e=>h (Sum.inl.inj e)),localBlock,if_neg h]
    · rw [if_neg (by simp)]; exact if_neg id
    · rw [if_neg (by simp)]; rfl
    · rw [if_neg (by simp)]; exact if_neg id
    · change (if Sum.inr (Sum.inl u)=Sum.inr (Sum.inl v) then _ else offDiag (D.Adj u v))=localBlock D L u v
      by_cases h:u=v
      · subst v; simp only [if_pos rfl,localBlock,G,(twinDegree D L u).2]
      · rw [if_neg (fun e=>h (Sum.inl.inj (Sum.inr.inj e))),localBlock,if_neg h]
    · rw [if_neg (by simp)]; rfl
    · rw [if_neg (by simp)]; rfl
    · rw [if_neg (by simp)]; rfl
  rw [←deletedDet,form]
  exact twinDiv _ _ _ _
private theorem pathDegree {n:ℕ} (u:Fin n) : (pathGraph n).degree u≤2 := by
  classical
  let f (x:(pathGraph n).neighborSet u) : Bool := decide (x.val.val+1=u.val)
  have inj : Function.Injective f := by
    intro x y he
    have hx := pathGraph_adj.mp x.property
    have hy := pathGraph_adj.mp y.property
    apply Subtype.ext; apply Fin.ext
    by_cases h:x.val.val+1=u.val <;> by_cases k:y.val.val+1=u.val <;> simp [f,h,k] at he <;> omega
  rw [←SimpleGraph.card_neighborSet_eq_degree]; exact (Fintype.card_le_of_injective f inj).trans_eq (by decide)

private abbrev positions (m:ℕ) := Fin (m+1) ⊕ Fin m
private def paths (m:ℕ) := (pathGraph (m+1)).sum (pathGraph m)
private def word {m q:ℕ} (w:Fin (m+1)→Fin q) (i:Fin (m+1)) := (w i).val+3
private def letter {m q:ℕ} (w:Fin (m+1)→Fin q) : positions m→ℕ := Sum.elim (word w) (tail (word w))
private theorem letterBounds {m q:ℕ} (w:Fin (m+1)→Fin q) (i:positions m) :
    3≤letter w i ∧ letter w i≤q+2 := by
  cases i with
  | inl i => have := (w i).isLt; dsimp [letter,word]; omega
  | inr i => have := (w i.succ).isLt; dsimp [letter,word,tail]; omega
private theorem pathsDegree {m:ℕ} (i:positions m) : (paths m).degree i≤2 := by
  classical
  rw [degSum,Fintype.sum_sum_type]
  cases i with
  | inl i =>
    simpa only [paths,SimpleGraph.sum_adj,Finset.sum_const_zero,add_zero,←degSum,show flag False=0 by simp [flag]] using pathDegree i
  | inr i =>
    simpa only [paths,SimpleGraph.sum_adj,Finset.sum_const_zero,zero_add,←degSum,show flag False=0 by simp [flag]] using pathDegree i

private noncomputable def links {m q a:ℕ} (w:Fin (m+1)→Fin q) (ha:q+2≤a) (i:positions m) : Finset (Fin a) :=
  Finset.Iio ⟨letter w i-1-(paths m).degree i,by have := letterBounds w i; omega⟩
private theorem fixedDegree {m q a:ℕ} (w:Fin (m+1)→Fin q) (ha:q+2≤a) (i:positions m) :
    1+(paths m).degree i+(links w ha i).card=letter w i := by
  rw [links,Fin.card_Iio]; dsimp
  have := pathsDegree i; have := letterBounds w i; omega
private theorem twoBlocks {m q a:ℕ} (w:Fin (m+1)→Fin q) (ha:q+2≤a) :
    localBlock (paths m) (links w ha)=fromBlocks (tri (word w)) 0 0 (tri (tail (word w))) := by
  ext i j; rcases i with i|i <;> rcases j with j|j
  all_goals simp only [localBlock,fixedDegree]
  all_goals simp [paths,letter,tri,adjacent,pathGraph_adj,offDiag]

private noncomputable def total {m q a:ℕ} (w:Fin (m+1)→Fin q) (ha:q+2≤a) :=
  count (twinGraph (paths m) (links w ha))

set_option maxHeartbeats 1500000 in
private theorem properties {m q a n:ℕ} (w:Fin (m+1)→Fin q) (ha:q+2≤a) (hn:n=4*m+3+a) :
    total w ha∈OMA.S_mo_100816.A n ∧ 0<total w ha ∧
    (K (word w)).natAbs∣total w ha ∧ (K (tail (word w))).natAbs∣total w ha ∧
    total w ha≤(q+2)^(4*m+2)*n^a := by
  classical
  let D := paths m
  let L := links w ha
  let G := twinGraph D L
  let U := positions m
  let I := Core U (Fin a)
  have sz : Fintype.card (Option I)=n := by simp [I,U,Core,positions,hn]; omega
  have conn : G.Connected := twinConnected _ _
  have div : (localBlock (paths m) (links w ha)).det∣(total w ha:ℤ) := by
    convert! blockDiv D L using 2 <;> congr!
  rw [twoBlocks,Matrix.det_fromBlocks_zero₁₂] at div
  have d1 := Int.natAbs_dvd_natAbs.mpr ((dvd_mul_right _ _).trans div)
  have d2 := Int.natAbs_dvd_natAbs.mpr ((dvd_mul_left _ _).trans div)
  refine ⟨member G conn sz,count_pos conn,by simpa [K] using d1,by simpa [K] using d2,?_⟩
  have bound := parentBound G none
  let f (u:I) := G.degree (some u)
  have transport := Fintype.prod_equiv (nonroot I) f (fun u=>G.degree u.val) (fun _=>rfl)
  rw [←transport] at bound
  have forU (u:U) : f (.inl u)≤q+2 ∧ f (.inr (.inl u))≤q+2 := by
    dsimp only [f,G,D,L]
    rw [(twinDegree _ _ _).1,(twinDegree _ _ _).2,fixedDegree]
    exact ⟨(letterBounds _ _).2,(letterBounds _ _).2⟩
  have forH (h:Fin a) : f (.inr (.inr h))≤n := (G.degree_lt_card_verts _).le.trans_eq sz
  apply bound.trans
  have split : (∏j:U⊕Fin a,f (.inr j))=(∏j:U,f (.inr (.inl j)))*(∏j:Fin a,f (.inr (.inr j))) := Fintype.prod_sum_type _
  rw [Fintype.prod_sum_type,split]
  have b1 := Finset.prod_le_prod' (s:=Finset.univ) (fun u _=> (forU u).1)
  have b2 := Finset.prod_le_prod' (s:=Finset.univ) (fun u _=> (forU u).2)
  have b3 := Finset.prod_le_prod' (s:=Finset.univ) (fun h _=> forH h)
  refine (Nat.mul_le_mul b1 (Nat.mul_le_mul b2 b3)).trans_eq ?_
  simp [U,positions,←mul_assoc,←pow_add]; ring_nf <;> simp
open Filter Asymptotics
private theorem polyPow (C d:ℕ) : ∀ᶠ n:ℕ in atTop,C*n^d≤2^n := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) d (by norm_num : (1:ℝ)<2)).const_mul_left (C:ℝ)
  filter_upwards [h.def zero_lt_one] with n hn
  simp only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(C:ℝ)*(n:ℝ)^d),
    abs_of_nonneg (by positivity : (0:ℝ)≤2^n),one_mul] at hn
  exact_mod_cast hn

/-- Large primes absorb all divisor multiplicities. Only a fixed finite set of small primes contributes a constant. -/
private theorem divisorBound : ∃ C:ℕ,∀ t:ℕ,0<t → t.divisors.card^32≤C*t := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (polyPow (2^32) 32)
  let A := (N+2)^32
  let B : ℕ := 2^32
  have apos : 0<A := by dsimp [A]; positivity
  have uniform (e:ℕ) : (e+1)^32≤A*2^e := by
    by_cases h:max N 1≤e
    · have h' := hN e (by omega)
      have hd : (e+1)^32≤(2*e)^32 := Nat.pow_le_pow_left (by omega) _
      rw [mul_pow] at hd
      exact (hd.trans h').trans (Nat.le_mul_of_pos_left _ apos)
    · have hh : e+1≤N+2 := by omega
      exact (Nat.pow_le_pow_left hh 32).trans (Nat.le_mul_of_pos_right _ (by positivity))
  refine ⟨A^B,?_⟩
  intro t ht
  let s := t.primeFactors
  have single (p:ℕ) (hp:p∈s) :
      (t.factorization p+1)^32≤(if p<B then A else 1)*p^(t.factorization p) := by
    let e := t.factorization p
    have pr := (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases h:p<B
    · rw [if_pos h]; exact (uniform e).trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left pr _))
    · rw [if_neg h,one_mul]
      have h' := Nat.pow_le_pow_left (show e+1≤2^e from e.lt_two_pow_self) 32
      calc
        _ ≤ (2^e)^32 := h'
        _ = B^e := by rw [←pow_mul,Nat.mul_comm e 32]; exact pow_mul 2 32 e
        _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  have small : (s.filter (·<B)).card≤B := by
    have inc : s.filter (·<B)⊆Finset.range B := fun x hx=>Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
    simpa using Finset.card_le_card inc
  have mult := Finset.prod_le_prod' single
  rw [Nat.card_divisors ht.ne',←Finset.prod_pow]
  apply mult.trans
  rw [Finset.prod_mul_distrib,←Nat.prod_primeFactors_pow_factorization ht.ne']
  apply Nat.mul_le_mul_right
  have cut : (∏p∈s,if p<B then A else 1)=A^(s.filter (·<B)).card := by
    simp [←Finset.prod_filter]
  rw [cut]; exact Nat.pow_le_pow_right (by omega) small

private noncomputable def pair {m q:ℕ} (w:Fin (m+1)→Fin q) : ℕ×ℕ :=
  ((K (word w)).natAbs,(K (tail (word w))).natAbs)
private theorem pairInj {m q:ℕ} : Function.Injective (pair (m:=m) (q:=q)) := by
  intro w v eq
  have a := congrArg Prod.fst eq; have b := congrArg Prod.snd eq
  have wh (i) : 3≤word w i := by simp [word]
  have vh (i) : 3≤word v i := by simp [word]
  have wp := Kstrict (word w) wh; have vp := Kstrict (word v) vh
  have recov {x y:ℤ} (hx:0<x) (hy:0<y) (eq:x.natAbs=y.natAbs) : x=y := by
    have hh := congrArg (fun a:ℕ=>(a:ℤ)) eq
    simpa [Int.natCast_natAbs,abs_of_pos hx,abs_of_pos hy] using hh
  have E := decode (word w) (word v) wh vh (recov (by omega) (by omega) a) (recov wp.1 vp.1 b)
  funext i; apply Fin.ext; have h := congrFun E i; dsimp [word] at h; omega

private theorem finiteA (n:ℕ) : (OMA.S_mo_100816.A n).Finite := by
  apply (Set.finite_range (OMA.S_mo_100816.spanningTreeCount (n:=n))).subset
  rintro x ⟨G,_,rfl⟩; exact ⟨G,rfl⟩

/-- A tree count has at most the square of its divisor count many words because the two decoded continuants both divide it. -/
private theorem countWords {m q a n:ℕ} (hq:2≤q) (ha:q+2≤a) (hn:n=4*m+3+a) :
    ∃ t:ℕ,0<t ∧ t≤(q+2)^(4*m+2)*n^a ∧
      q^(m+1)≤(OMA.S_mo_100816.A n).ncard*t.divisors.card^2 := by
  classical
  let W := Fin (m+1)→Fin q
  let f (w:W) := total w ha
  let V := Finset.univ.image f
  have mem (w:W) : f w∈V := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  let z : W := fun _=>⟨0,by omega⟩
  obtain ⟨t,ht,largest⟩ := V.exists_max_image (fun x=>x.divisors.card) ⟨f z,mem z⟩
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp ht
  have prop := properties v ha hn
  refine ⟨f v,prop.2.1,prop.2.2.2.2,?_⟩
  let encode (w:W) : Σ i:V, (↑i.val.divisors × ↑i.val.divisors) :=
    ⟨⟨f w,mem w⟩,⟨(pair w).1,Nat.mem_divisors.mpr ⟨(properties w ha hn).2.2.1,(properties w ha hn).2.1.ne'⟩⟩,
      ⟨(pair w).2,Nat.mem_divisors.mpr ⟨(properties w ha hn).2.2.2.1,(properties w ha hn).2.1.ne'⟩⟩⟩
  have inject : Function.Injective encode := by
    intro w u he
    exact pairInj (congrArg (fun t:Σ i:V, (↑i.val.divisors × ↑i.val.divisors)=> (t.2.1.val,t.2.2.val)) he)
  have h := Fintype.card_le_of_injective encode inject
  simp only [W,Fintype.card_pi,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Fintype.card_sigma,Fintype.card_prod,Fintype.card_coe] at h
  have vsize : V.card≤(OMA.S_mo_100816.A n).ncard := by
    rw [←Set.ncard_coe_finset]; apply Set.ncard_le_ncard _ (finiteA n)
    rintro x hx; obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hx; exact (properties w ha hn).1
  calc
    _ ≤ _ := h
    _ ≤ ∑_:V,(f v).divisors.card^2 := Finset.sum_le_sum fun u _=>by
      rw [sq]; exact Nat.mul_le_mul (largest _ u.property) (largest _ u.property)
    _ ≤ _ := by simpa using Nat.mul_le_mul_right ((f v).divisors.card^2) vsize
private theorem spectrumLower (C m q a n t:ℕ) (hq:2≤q) (ht:0<t)
    (div:t.divisors.card^32≤C*t)
    (bound:t≤(q+2)^(4*m+2)*n^a)
    (counted:q^(m+1)≤(OMA.S_mo_100816.A n).ncard*t.divisors.card^2) :
    q^(16*m+24)≤(OMA.S_mo_100816.A n).ncard^32*(C^2*n^(2*a)) := by
  let b := (OMA.S_mo_100816.A n).ncard
  have q2 : q+2≤q^2 := by nlinarith
  have bp : t≤(q^2)^(4*m+2)*n^a := bound.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left q2 _))
  have expq : ((q^2)^(4*m+2))^2=q^(16*m+8) := by rw [←pow_mul,←pow_mul]; congr 1; omega
  have expn : (n^a)^2=n^(2*a) := by rw [←pow_mul,Nat.mul_comm a]
  have pos : 0<q^(16*m+8) := pow_pos (by omega) _
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    q^(16*m+8)*q^(16*m+24) = (q^(m+1))^32 := by rw [←pow_add,←pow_mul]; congr 1; omega
    _ ≤ (b*t.divisors.card^2)^32 := Nat.pow_le_pow_left counted _
    _ = b^32*(t.divisors.card^32)^2 := by ring
    _ ≤ b^32*(C*t)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left div _)
    _ ≤ b^32*(C*((q^2)^(4*m+2)*n^a))^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ bp) _)
    _ = _ := by rw [mul_pow,mul_pow,expq,expn]; ring

private theorem eventuallyLarge (k:ℕ) : ∀ᶠ n:ℕ in atTop,(k+1)^n≤(OMA.S_mo_100816.A n).ncard := by
  obtain ⟨C,hC⟩ := divisorBound
  let q := 2*(k+1)^32
  have hq : 2≤q := by dsimp [q]; have := Nat.one_le_pow 32 (k+1) (by omega); omega
  filter_upwards [polyPow (C^2) (2*(q+5)),Filter.eventually_ge_atTop (4*(q+6)+q+5)] with n poly large
  let m := (n-q-5)/4
  let a := n-(4*m+3)
  have hn : n=4*m+3+a := by dsimp [a,m]; omega
  have ha : q+2≤a := by dsimp [a,m]; omega
  have amax : a≤q+5 := by dsimp [a,m]; omega
  have mlarge : q+5≤ m := by dsimp [m]; omega
  have nl : n≤16*m+24 := by omega
  obtain ⟨t,ht,bt,cnt⟩ := countWords (m:=m) hq ha hn
  have h := spectrumLower C m q a n t hq ht (hC t ht) bt cnt
  have en : C^2*n^(2*a)≤2^n :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega :2*a≤2*(q+5)))).trans poly
  have htop : q^n≤(OMA.S_mo_100816.A n).ncard^32*2^n :=
    (Nat.pow_le_pow_right (by omega) nl).trans (h.trans (Nat.mul_le_mul_left _ en))
  rw [show q=2*(k+1)^32 by rfl,mul_pow,mul_comm (2^n)] at htop
  have hsmall := Nat.le_of_mul_le_mul_right htop (show 0<2^n by positivity)
  rw [←pow_mul,Nat.mul_comm 32,pow_mul] at hsmall
  exact (Nat.pow_le_pow_iff_left (by decide : 32≠0)).mp hsmall

end SpanningSpectrum

open Filter Asymptotics SpanningSpectrum in
theorem mo100816_root_main : type_of% @OMA.S_mo_100816.main := by
  intro k
  have less := isLittleO_pow_pow_of_lt_left (show 0≤(k:ℝ) by positivity) (show (k:ℝ)<(k+1:ℝ) by linarith)
  apply less.trans_isBigO
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [eventuallyLarge k] with n hn
  simp only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(k+1:ℝ)^n)]
  exact_mod_cast hn

open Filter Asymptotics in
theorem OMA.solution : OMA.R_mo_100816_R1.H2 := by
  intro k
  have h := (mo100816_root_main k).bound (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp h
  refine ⟨M, fun n hn => ?_⟩
  have := hM n hn
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at this
  exact this
