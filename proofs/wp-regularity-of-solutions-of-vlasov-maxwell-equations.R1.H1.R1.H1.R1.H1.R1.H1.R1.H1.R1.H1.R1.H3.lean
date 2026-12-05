import OMAReductions.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
/- Physical finite-prefix adaptation of OpenAI, openai/math@3344da59991ed94f9ba711217b29c1d760badfa6. Modified for SI units and finitely many species.
Credit: @my-other-github-account
Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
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

      (d) If the Work includes a "NOTICE" text file as part of its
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
      Contributor provides its Contributions) on an "AS IS" BASIS,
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
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
/- Modified: single-file physical all-order Picard jet estimate. -/
open _root_ renaming ContDiff → Zz0
open _root_ renaming NormedAddCommGroup → Zz1
open _root_ renaming iteratedFDeriv → Zz2
open _root_ renaming ContinuousLinearMap → Zz3
open _root_ renaming continuous_const → Zz4
open _root_ renaming contDiff_const → Zz5
open _root_ renaming NormedSpace → Zz6
open _root_ renaming mul_le_mul_of_nonneg_left → Zz7
open _root_ renaming DifferentiableAt → Zz8
open _root_ renaming Continuous → Zz9
open _root_ renaming ContDiffOn → Zz10
open _root_ renaming continuous_subtype_val → Zz11
open _root_ renaming contDiff_fst → Zz12
open _root_ renaming continuous_fst → Zz13
open _root_ renaming contDiff_snd → Zz14
open _root_ renaming HasDerivWithinAt → Zz15
open _root_ renaming HasCompactSupport → Zz16
open _root_ renaming norm_nonneg → Zz17
open _root_ renaming continuous_snd → Zz18
open _root_ renaming ContinuousOn → Zz19
open _root_ renaming continuous_id → Zz20
open _root_ renaming HasDerivAt → Zz21
open _root_ renaming le_max_right → Zz22
open _root_ renaming contDiff_id → Zz23
open _root_ renaming HasFDerivAt → Zz24
open _root_ renaming smul_eq_mul → Zz25
open _root_ renaming mul_le_mul_of_nonneg_right → Zz26
open _root_ renaming mul_nonneg → Zz27
open _root_ renaming ContDiffAt → Zz28
section
namespace OAI
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace RVMS
abbrev Vec := EuclideanSpace ℝ (Fin 3)
abbrev Phase := Vec × Vec
abbrev Particle := ℝ × Phase → ℝ
abbrev Field := ℝ × Vec → Vec
def q (v: Vec): ℝ := Real.sqrt (1 + ‖v‖ ^ 2)
def velocity (v: Vec): Vec := (q v)⁻¹ • v
def basis (i: Fin 3): Vec := WithLp.toLp 2 (Pi.single i (1: ℝ))
def cross (a b: Vec): Vec := WithLp.toLp 2
  ![a 1 * b 2 - a 2 * b 1,a 2 * b 0 - a 0 * b 2,
    a 0 * b 1 - a 1 * b 0]
def j565 (g: Vec → ℝ) (x: Vec) (i: Fin 3): ℝ :=
  fderiv ℝ g x (basis i)
def divergence (F: Vec → Vec) (x: Vec): ℝ :=
  ∑ i: Fin 3,j565 (fun y => F y i) x i
structure Species (ι: Type) [Fintype ι] where
  kappa: ι → ℝ
  weight: ι → ℝ
  kappa_ne: ∀ a,kappa a ≠ 0
  weight_ne: ∀ a,weight a ≠ 0
  ratio_pos: ∀ a,0 < weight a / kappa a
variable {ι: Type} [Fintype ι]
def rho (σ: Species ι) (g: ι → Phase → ℝ) (x: Vec): ℝ :=
  ∑ a,σ.weight a * ∫ v: Vec,g a (x,v)
def current (σ: Species ι) (g: ι → Phase → ℝ) (x: Vec): Vec :=
  ∑ a,σ.weight a • ∫ v: Vec,g a (x,v) • velocity v
structure Datum (ι: Type) where
  f₀: ι → Phase → ℝ
  E₀: Vec → Vec
  B₀: Vec → Vec
def j2 (F: Vec → Vec): Prop :=
  Zz0 ℝ ∞ F ∧ ∀ n: ℕ,∃ C: ℝ,∀ x: Vec,
    ‖Zz2 ℝ n F x‖ ≤ C
def Admissible (σ: Species ι) (d: Datum ι): Prop :=
  (∀ a,Zz0 ℝ ∞ (d.f₀ a)) ∧ (∀ a,Zz16 (d.f₀ a)) ∧ (∀ a z,0 ≤ d.f₀ a z) ∧
  j2 d.E₀ ∧ j2 d.B₀ ∧
  MemLp d.E₀ 2 volume ∧ MemLp d.B₀ 2 volume ∧
  (∀ x,divergence d.E₀ x = rho σ d.f₀ x) ∧
  (∀ x,divergence d.B₀ x = 0)
structure Solution (ι: Type) where
  f: ι → Particle
  E: Field
  B: Field
def TimeContinuousL2 (F: Field): Prop :=
  ∃ F₂: ℝ → Lp Vec 2 (volume: Measure Vec),
    Zz19 F₂ (Ici 0) ∧
    ∀ t,0 ≤ t → (F₂ t: Vec → Vec) =ᵐ[volume] (fun x => F (t,x))
def CompactOnFiniteHorizons (s: Solution ι): Prop :=
  ∀ T: ℝ,0 ≤ T → ∃ K: Set Phase,IsCompact K ∧
    ∀ a,∀ t ∈ Icc 0 T,tsupport (fun z => s.f a (t,z)) ⊆ K
end RVMS
end
end OAI
end
section
namespace OAI
noncomputable section
open MeasureTheory Set
open scoped ContDiff
open Filter Set
open scoped Topology
open scoped Topology ContDiff
open scoped Topology ContDiff RealInnerProductSpace
open Set MeasureTheory Metric
open scoped Topology Pointwise
open Set MeasureTheory Filter
open scoped Topology NNReal
namespace RVM
variable {E: Type*} [Zz1 E] [Zz6 ℝ E]
lemma q458 {f: E → E} {s: Set E} {L: ℝ≥0}
    (hs: Convex ℝ s) (hf: ∀ x ∈ s,Zz8 ℝ f x)
    (hL: LipschitzOnWith L (fderiv ℝ f) s) {x y: E} (hx: x ∈ s) (hy: y ∈ s) :
    ‖f y-f x-fderiv ℝ f x (y-x)‖ ≤ L * ‖y-x‖^2 := by
  have hsub: segment ℝ x y ⊆ s := hs.segment_subset hx hy
  have hseg (z: E) (hz: z ∈ segment ℝ x y): ‖z-x‖ ≤ ‖y-x‖ := by
    simpa only [Metric.mem_closedBall,dist_eq_norm] using ((convex_closedBall x ‖y-x‖).segment_subset (by simp: x ∈ Metric.closedBall x ‖y-x‖)
      (by simp [dist_eq_norm]: y ∈ Metric.closedBall x ‖y-x‖)) hz
  have h := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => hf z (hsub hz))
    (fun z hz => (hL.norm_sub_le (hsub hz) hx).trans
      (Zz7 (hseg z hz) L.2))
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  simpa [pow_two,mul_assoc] using h
lemma q482
    {f: ℝ → E → E} {x y: ℝ → E} {A D: ℝ → E →L[ℝ] E}
    {a b K ε: ℝ} {v: E}
    (hx: Zz19 x (Icc a b)) (hy: Zz19 y (Icc a b))
    (hA: Zz19 A (Icc a b))
    (hxd: ∀ t ∈ Ico a b,Zz15 x (f t (x t)) (Ici t) t)
    (hyd: ∀ t ∈ Ico a b,Zz15 y (f t (y t)) (Ici t) t)
    (hAd: ∀ t ∈ Ico a b,Zz15 A ((D t).comp (A t)) (Ici t) t)
    (hinit: y a-x a = A a v)
    (hK: ∀ t ∈ Ico a b,‖D t‖ ≤ K)
    (hε: ∀ t ∈ Ico a b,‖f t (y t)-f t (x t)-D t (y t-x t)‖ ≤ ε) :
    ∀ t ∈ Icc a b,‖y t-x t-A t v‖ ≤ gronwallBound 0 K ε (t-a) := by
  have hd: ∀ t ∈ Ico a b,Zz15
      (fun s => y s-x s-A s v)
      (f t (y t)-f t (x t)-D t (A t v)) (Ici t) t := by
    intro t ht
    convert! ((hyd t ht).sub (hxd t ht)).sub ((hAd t ht).clm_apply (hasDerivWithinAt_const t (Ici t) v)) using 1; simp
  apply norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0)
    ((hy.sub hx).sub (hA.clm_apply continuousOn_const)) hd
  · change ‖y a-x a-A a v‖ ≤ 0
    rw [hinit,sub_self,norm_zero]
  · intro t ht
    have heq: f t (y t)-f t (x t)-D t (A t v) =
        D t (y t-x t-A t v) + (f t (y t)-f t (x t)-D t (y t-x t)) := by
      simp only [map_sub]
      abel
    rw [heq]
    calc
      _ ≤ ‖D t (y t-x t-A t v)‖ + ‖f t (y t)-f t (x t)-D t (y t-x t)‖ := norm_add_le _ _
      _ ≤ K*‖y t-x t-A t v‖ + ε := add_le_add
        (((D t).le_opNorm _).trans (Zz26 (hK t ht) (Zz17 _)))
        (hε t ht)
lemma q266 {g: E → E} {x: E} {A: E →L[ℝ] E}
    {C: ℝ} (_hC: 0 ≤ C)
    (h: ∀ᶠ y in 𝓝 x,‖g y-g x-A (y-x)‖ ≤ C*‖y-x‖^2): Zz24 g A x := by
  rw [hasFDerivAt_iff_tendsto]
  apply squeeze_zero' (g := fun y => C*‖y-x‖) (Eventually.of_forall (fun y => Zz27 (inv_nonneg.mpr (Zz17 _))
    (Zz17 _))) ?_ ?_
  · filter_upwards [h] with y hy
    calc
      ‖y-x‖⁻¹*‖g y-g x-A (y-x)‖ ≤ ‖y-x‖⁻¹*(C*‖y-x‖^2) :=
        Zz7 hy (inv_nonneg.mpr (Zz17 _))
      _ ≤ C*‖y-x‖ := by
        by_cases heq: y = x
        · simp [heq]
        · have hh: ‖y-x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr heq)
          exact le_of_eq (by field_simp)
  · have ht: Tendsto (fun y: E => C*‖y-x‖) (𝓝 x) (𝓝 (C*‖x-x‖)) := by
      exact (continuous_const.mul (continuous_id.sub Zz4).norm).tendsto x
    simpa using ht
end RVM
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
namespace RVM
lemma q371 {E: Type*} [Zz1 E]
    [Zz6 ℝ E] [CompleteSpace E]
    {f: ℝ → E → E} {tmin tmax: ℝ} {t₀: Icc tmin tmax}
    {x₀: E} {a r L K: ℝ≥0}
    (hf: IsPicardLindelof f t₀ x₀ a r L K) :
    ∃ α: E → ℝ → E,
      (∀ x ∈ closedBall x₀ r,α x t₀ = x ∧
        (∀ t ∈ Icc tmin tmax,Zz15 (α x) (f t (α x t)) (Icc tmin tmax) t) ∧
        ∀ t,α x t ∈ closedBall x₀ a) ∧
      ∃ L': ℝ≥0,∀ t ∈ Icc tmin tmax,LipschitzOnWith L' (α · t) (closedBall x₀ r) := by
  classical
  have (x) (hx: x ∈ closedBall x₀ r) := FunSpace.exists_isFixedPt_next hf hx
  choose α hα using this
  set α' := fun (x: E) ↦ if hx: x ∈ closedBall x₀ r then
    α x hx |>.compProj else 0 with hα'
  refine ⟨α',fun x hx ↦ ⟨?_,fun t ht ↦ ?_,fun t => ?_⟩,?_⟩
  · rw [hα']
    beta_reduce
    rw [dif_pos hx,FunSpace.compProj_val,← hα,FunSpace.next_apply₀]
  · rw [hα']
    beta_reduce
    rw [dif_pos hx,FunSpace.compProj_apply]
    apply hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry
      (α x hx |>.continuous_compProj.continuousOn)
      (fun _ ht' ↦ α x hx |>.compProj_mem_closedBall hf.mul_max_le)
      x ht |>.congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hα]
    rw [FunSpace.compProj_of_mem ht',FunSpace.next_apply]
  · simp only [hα',dif_pos hx]
    exact (α x hx).compProj_mem_closedBall hf.mul_max_le
  · obtain ⟨L',h⟩ := FunSpace.exists_forall_closedBall_funSpace_dist_le_mul hf
    refine ⟨L',fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    simp_rw [hα']
    rw [dif_pos hx,dif_pos hy,FunSpace.compProj_apply,FunSpace.compProj_apply,
      ← FunSpace.toContinuousMap_apply_eq_apply,← FunSpace.toContinuousMap_apply_eq_apply]
    have: Nonempty (Icc tmin tmax) := ⟨t₀⟩
    apply ContinuousMap.dist_le_iff_of_nonempty.mp
    exact h x y hx hy (α x hx) (α y hy) (hα x hx) (hα y hy)
variable {E: Type*} [Zz1 E] [Zz6 ℝ E]
    [FiniteDimensional ℝ E]
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
section
open MeasureTheory Set
open scoped ContDiff
open Filter Set
open scoped Topology
open scoped Topology ContDiff
open scoped Topology ContDiff RealInnerProductSpace
open Set MeasureTheory Metric
open scoped Topology Pointwise
open Set MeasureTheory Filter
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
namespace RVM
variable {E: Type*} [Zz1 E] [Zz6 ℝ E]
    [FiniteDimensional ℝ E]
end RVM
open Set MeasureTheory
namespace RVM
def j203 (ι: Type*) [Fintype ι] [DecidableEq ι] :
    ContinuousMultilinearMap ℝ (fun _: ι => ι → ℝ) ℝ where
  toMultilinearMap := Matrix.detRowAlternating.toMultilinearMap
  cont := continuous_id.matrix_det
lemma q154 {ι: Type*} [Fintype ι] [DecidableEq ι]
    {A: ℝ → Matrix ι ι ℝ} {A': Matrix ι ι ℝ} {t: ℝ}
    (hA: Zz21 A A' t) :
    Zz21 (fun s => (A s).det)
      (∑ i,((A t).updateRow i (A' i)).det) t := by
  have h := ((j203 ι).hasFDerivAt (A t)).comp_hasDerivAt t hA
  have hd: ((j203 ι).linearDeriv (A t)) A' =
      ∑ i,((A t).updateRow i (A' i)).det := by
    erw [ContinuousMultilinearMap.linearDeriv_apply]
    rfl
  rw [hd] at h
  exact h
lemma q156 {ι: Type*} [Fintype ι] [DecidableEq ι]
    (A C: Matrix ι ι ℝ) :
    (∑ i,(A.updateRow i ((C*A) i)).det) = C.trace * A.det := by
  have hrow (i: ι): (C*A) i = ∑ j,C i j • A j := by
    ext k
    simp [Matrix.mul_apply,Finset.sum_apply]
  simp_rw [hrow,Matrix.det_updateRow_sum,Zz25]
  rw [← Finset.sum_mul]
  rfl
lemma q157 {ι: Type*} [Fintype ι] [DecidableEq ι]
    {A: ℝ → Matrix ι ι ℝ} {C: Matrix ι ι ℝ} {t: ℝ}
    (hA: Zz21 A (C*A t) t) :
    Zz21 (fun s => (A s).det) (C.trace*(A t).det) t := by
  simpa only [q156] using q154 hA
lemma q155 {ι: Type*} [Fintype ι] [DecidableEq ι]
    {A C: ℝ → Matrix ι ι ℝ} {a b: ℝ} (hab: a ≤ b)
    (hA: Zz19 A (Icc a b)) (hinit: A a = 1)
    (hder: ∀ t ∈ Ioo a b,Zz21 A (C t*A t) t)
    (htrace: ∀ t ∈ Ioo a b,(C t).trace = 0) :
    ∀ t ∈ Icc a b,(A t).det = 1 := by
  have hcont: Zz19 (fun t => (A t).det) (Icc a b) :=
    continuous_id.matrix_det.comp_continuousOn hA
  have hz: ∀ t ∈ Ioo a b,Zz21 (fun s => (A s).det) 0 t := by
    intro t ht
    simpa [htrace t ht] using q157 (hder t ht)
  rcases hab.eq_or_lt with heq | hlt
  · subst b
    intro t ht
    have: t = a := le_antisymm ht.2 ht.1
    simp [this,hinit]
  obtain ⟨c,hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo a b).isPreconnected
    (fun x hx => (hz x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hz x hx).deriv)
  have heq: EqOn (fun t => (A t).det) (fun _ => c) (Icc a b) := by
    rw [← closure_Ioo hlt.ne] at hcont ⊢
    exact Set.EqOn.of_subset_closure hc hcont continuousOn_const subset_closure Subset.rfl
  have ha := heq (left_mem_Icc.mpr hab)
  have hc1: c = 1 := by simpa [hinit] using ha.symm
  intro t ht
  exact (heq ht).trans hc1
end RVM
end
open MeasureTheory Set
open scoped ContDiff
open Filter Set
open scoped Topology
open scoped Topology ContDiff
open scoped Topology ContDiff RealInnerProductSpace
open Set MeasureTheory Metric
open scoped Topology Pointwise
open Set MeasureTheory Filter
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open Set MeasureTheory
namespace RVM
variable {E: Type*} [Zz1 E] [Zz6 ℝ E]
    [FiniteDimensional ℝ E]
def j274 {ι: Type*} [Fintype ι] [DecidableEq ι]
    (b: Module.Basis ι ℝ E): (E →L[ℝ] E) →L[ℝ] Matrix ι ι ℝ :=
  ((LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap
lemma q206 {ι: Type*} [Fintype ι] [DecidableEq ι]
    (b: Module.Basis ι ℝ E) (A: E →L[ℝ] E) :
    j274 b A = LinearMap.toMatrix b b A.toLinearMap := rfl
lemma q207 {ι: Type*} [Fintype ι] [DecidableEq ι]
    (b: Module.Basis ι ℝ E) (A C: E →L[ℝ] E) :
    j274 b (C.comp A) = j274 b C * j274 b A := by
  exact LinearMap.toMatrix_comp b b b _ _
lemma q254 {ι: Type*} [Fintype ι] [DecidableEq ι]
    (b: Module.Basis ι ℝ E) {A: ℝ → E →L[ℝ] E} {D: E →L[ℝ] E} {t: ℝ}
    (hA: Zz21 A D t) :
    Zz21 (fun s => j274 b (A s)) (j274 b D) t := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have hd: Zz21 (fun s => A s (b j)) (D (b j)) t := by
    simpa using hA.clm_apply (hasDerivAt_const t (b j))
  have hh := (b.coord i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd
  simpa only [Function.comp_def,q206,LinearMap.toMatrix_apply,
    LinearMap.coe_toContinuousLinearMap',Module.Basis.coord_apply,ContinuousLinearMap.coe_coe] using hh
lemma q153
    {A C: ℝ → E →L[ℝ] E} {a b: ℝ} (hab: a ≤ b)
    (hA: Zz19 A (Icc a b)) (hinit: A a = ContinuousLinearMap.id ℝ E)
    (hder: ∀ t ∈ Ioo a b,Zz21 A ((C t).comp (A t)) t)
    (htrace: ∀ t ∈ Ioo a b,LinearMap.trace ℝ E (C t).toLinearMap = 0) :
    ∀ t ∈ Icc a b,(A t).det = 1 := by
  let e := Module.finBasis ℝ E
  have h := q155 hab
    ((j274 e).continuous.comp_continuousOn hA)
    (show j274 e (A a) = 1 by
      rw [hinit,q206]
      exact LinearMap.toMatrix_id _)
    (A := fun t => j274 e (A t))
    (C := fun t => j274 e (C t))
    (fun t ht => by
      have hh := q254 e (hder t ht)
      simpa only [q207] using hh)
    (fun t ht => by
      rw [q206,← LinearMap.trace_eq_matrix_trace ℝ e]
      exact htrace t ht)
  simpa only [q206,LinearMap.det_toMatrix] using h
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace RVM
abbrev Vec := EuclideanSpace ℝ (Fin 3)
abbrev Phase := Vec × Vec
abbrev Particle := ℝ × Phase → ℝ
abbrev Field := ℝ × Vec → Vec
def q (v: Vec): ℝ := Real.sqrt (1 + ‖v‖ ^ 2)
def velocity (v: Vec): Vec := (q v)⁻¹ • v
def basis (i: Fin 3): Vec := WithLp.toLp 2 (Pi.single i (1: ℝ))
def dot (a b: Vec): ℝ := ∑ i: Fin 3,a i * b i
def cross (a b: Vec): Vec := WithLp.toLp 2
  ![a 1 * b 2 - a 2 * b 1,a 2 * b 0 - a 0 * b 2,
    a 0 * b 1 - a 1 * b 0]
def j565 (g: Vec → ℝ) (x: Vec) (i: Fin 3): ℝ :=
  fderiv ℝ g x (basis i)
def divergence (F: Vec → Vec) (x: Vec): ℝ :=
  ∑ i: Fin 3,j565 (fun y => F y i) x i
def curl (F: Vec → Vec) (x: Vec): Vec := WithLp.toLp 2
  ![j565 (fun y => F y 2) x 1 - j565 (fun y => F y 1) x 2,
    j565 (fun y => F y 0) x 2 - j565 (fun y => F y 2) x 0,
    j565 (fun y => F y 1) x 0 - j565 (fun y => F y 0) x 1]
def rho (g: Phase → ℝ) (x: Vec): ℝ := ∫ v: Vec,g (x,v)
def current (g: Phase → ℝ) (x: Vec): Vec :=
  ∫ v: Vec,g (x,v) • velocity v
structure Datum where
  f₀: Phase → ℝ
  E₀: Vec → Vec
  B₀: Vec → Vec
def j2 (F: Vec → Vec): Prop :=
  Zz0 ℝ ∞ F ∧ ∀ n: ℕ,∃ C: ℝ,∀ x: Vec,
    ‖Zz2 ℝ n F x‖ ≤ C
structure Solution where
  f: Particle
  E: Field
  B: Field
def j466: Set (ℝ × Phase) := {z | 0 ≤ z.1}
def j310: Set (ℝ × Vec) := {z | 0 ≤ z.1}
def CompactOnFiniteHorizons (s: Solution): Prop :=
  ∀ T: ℝ,0 ≤ T → ∃ K: Set Phase,IsCompact K ∧
    ∀ t ∈ Icc 0 T,tsupport (fun z => s.f (t,z)) ⊆ K
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace RVM
lemma q_pos (v: Vec): 0 < q v := by
  exact Real.sqrt_pos.2 (by positivity)
lemma q_sq (v: Vec): q v ^ 2 = 1 + ‖v‖ ^ 2 := by
  exact Real.sq_sqrt (by positivity)
lemma norm_lt_q (v: Vec): ‖v‖ < q v := by
  have hp := q_pos v
  have hs := q_sq v
  nlinarith [sq_nonneg ‖v‖,Zz17 v]
lemma q359 (v: Vec): ‖velocity v‖ < 1 := by
  rw [velocity,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 (q_pos v))]
  rw [← div_eq_inv_mul]
  exact (div_lt_one (q_pos v)).2 (norm_lt_q v)
lemma dot_comm (a b: Vec): dot a b = dot b a := by
  simp only [dot,mul_comm]
lemma dot_sub_left (a b c: Vec): dot (a - b) c = dot a c - dot b c := by
  simp [dot,sub_mul,Finset.sum_sub_distrib]
lemma q193 (r: ℝ) (a b: Vec): dot (r • a) b = r * dot a b := by
  simp [dot,mul_assoc,Finset.mul_sum]
lemma q194 (r: ℝ) (a b: Vec): dot a (r • b) = r * dot a b := by
  rw [dot_comm,q193,dot_comm b a]
lemma dot_eq_inner (a b: Vec): dot a b = inner ℝ a b := by
  simp [dot,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm]
lemma dot_self (a: Vec): dot a a = ‖a‖ ^ 2 := by
  rw [dot_eq_inner,real_inner_self_eq_norm_sq]
lemma dot_le_norm (a b: Vec): dot a b ≤ ‖a‖ * ‖b‖ := by
  rw [dot_eq_inner]
  exact real_inner_le_norm a b
lemma q38 (v n: Vec) (hn: ‖n‖ = 1) :
    0 < 1 - dot n (velocity v) := by
  have h := dot_le_norm n (velocity v)
  rw [hn,one_mul] at h
  linarith [q359 v]
lemma q253 {f g: ℝ → Vec} {f' g': Vec} {s: ℝ}
    (hf: Zz21 f f' s) (hg: Zz21 g g' s) :
    Zz21 (fun t => dot (f t) (g t))
      (dot (f s) g' + dot f' (g s)) s := by
  simpa only [dot_eq_inner] using hf.inner ℝ hg
open scoped Topology
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace RVM
open scoped Topology
lemma q260 {V: ℝ → Vec} {K: Vec} {s: ℝ}
    (hV: Zz21 V K s) :
    Zz21 (fun t => q (V t)) (dot (velocity (V s)) K) s := by
  have hp: 1+‖V s‖^2 ≠ 0 := ne_of_gt (by positivity)
  have h := ((hV.norm_sq).const_add 1).sqrt hp
  convert h using 1 <;> try rfl
  rw [velocity,q193,dot_eq_inner]
  dsimp [q]
  have hq: Real.sqrt (1+‖V s‖^2) ≠ 0 := ne_of_gt (q_pos (V s))
  field_simp
lemma q261 {V: ℝ → Vec} {K: Vec} {s: ℝ}
    (hV: Zz21 V K s) :
    Zz21 (fun t => velocity (V t))
      ((q (V s))⁻¹ • (K-dot (velocity (V s)) K • velocity (V s))) s := by
  have hq := q260 hV
  have h := (hq.inv (ne_of_gt (q_pos (V s)))).smul hV
  convert h using 1 <;> try rfl
  ext i
  simp only [Pi.inv_apply,velocity,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,Zz25]
  ring
lemma contDiff_q {k: ℕ∞ω}: Zz0 ℝ k q := by
  exact ((Zz5: Zz0 ℝ k (fun _: Vec => (1: ℝ))).add
    (contDiff_id.norm_sq ℝ)).sqrt (fun v => by positivity)
lemma q96 {k: ℕ∞ω}: Zz0 ℝ k velocity := by
  exact (contDiff_q.inv (fun v => ne_of_gt (q_pos v))).smul Zz23
lemma q63 {k: ℕ∞ω}: Zz0 ℝ k (fun z: Vec × Vec => cross z.1 z.2) := by
  apply contDiff_euclidean.mpr
  intro i
  fin_cases i
  · change Zz0 ℝ k (fun z: Vec × Vec => z.1 1 * z.2 2 - z.1 2 * z.2 1)
    fun_prop
  · change Zz0 ℝ k (fun z: Vec × Vec => z.1 2 * z.2 0 - z.1 0 * z.2 2)
    fun_prop
  · change Zz0 ℝ k (fun z: Vec × Vec => z.1 0 * z.2 1 - z.1 1 * z.2 0)
    fun_prop
lemma sum_basis (v: Vec): ∑ i: Fin 3,v i • basis i = v := by
  ext j
  simp [basis,Pi.single_apply]
lemma q18 (L: Vec →L[ℝ] ℝ) (v: Vec) :
    L v = ∑ i: Fin 3,v i * L (basis i) := by
  conv_lhs => rw [← sum_basis v]
  simp only [map_sum,map_smul,Zz25]
lemma q367 {s: Solution}
    (hreg: Zz10 ℝ 1 s.f j466) {t: ℝ} (ht: 0 < t) (x v: Vec) :
    Zz8 ℝ s.f (t,x,v) := by
  have hnhds: j466 ∈ nhds (t,x,v) := by
    have hopen: IsOpen {z: ℝ × Phase | 0 < z.1} :=
      isOpen_lt Zz4 Zz13
    apply Filter.mem_of_superset (hopen.mem_nhds ht)
    intro z hz
    change 0 ≤ z.1
    exact le_of_lt hz
  exact ((hreg (t,x,v) ht.le).contDiffAt hnhds).differentiableAt (by norm_num)
lemma q125 (a b: Vec) :
    dot (cross a b) (cross a b) = dot a a * dot b b - (dot a b)^2 := by
  simp [dot,cross,Fin.sum_univ_succ]
  ring
lemma q341 (a b: Vec): ‖cross a b‖ ≤ ‖a‖*‖b‖ := by
  have h := q125 a b
  simp only [dot_self] at h
  nlinarith [Zz17 (cross a b),Zz17 a,Zz17 b,
    Zz27 (Zz17 a) (Zz17 b),sq_nonneg (dot a b)]
lemma q237 (v h: Vec) :
    fderiv ℝ velocity v h = (q v)⁻¹ • (h-dot (velocity v) h • velocity v) := by
  have hc: Zz21 (fun r: ℝ => v+r • h) h 0 := by
    have hh := (hasDerivAt_const (0: ℝ) v).add
      ((hasDerivAt_id (0: ℝ)).smul_const h)
    change Zz21 (fun r: ℝ => v+r • h) (0+(1: ℝ) • h) 0 at hh
    simpa only [zero_add,one_smul] using hh
  have hv: Zz24 velocity (fderiv ℝ velocity v) (v+(0: ℝ) • h) := by
    simpa only [zero_smul,add_zero] using
      (q96.differentiable (by simp: (1: ℕ∞ω) ≠ 0) v).hasFDerivAt
  have h₁ := hv.comp_hasDerivAt 0 hc
  have h₂ := q261 hc
  have he := h₁.unique h₂
  simpa using he
lemma q443 (v: Vec) (i j: Fin 3) :
    j565 (fun w => velocity w j) v i =
      (q v)⁻¹ * ((if i=j then 1 else 0)-velocity v i*velocity v j) := by
  have hv: Zz8 ℝ velocity v := q96.differentiable (by simp: (1: ℕ∞ω) ≠ 0) v
  have hj := (PiLp.proj 2 (𝕜 := ℝ) (fun _: Fin 3 => ℝ) j).hasFDerivAt.comp v hv.hasFDerivAt
  have hp := congrArg (fun L: Vec →L[ℝ] ℝ => L (basis i)) hj.fderiv
  have h: j565 (fun w => velocity w j) v i =
      (fderiv ℝ velocity v (basis i)) j := by
    convert hp using 1 <;> rfl
  rw [h,q237]
  simp [basis,dot,eq_comm]
lemma q438 {f g: Vec → ℝ} {x: Vec}
    (hf: Zz8 ℝ f x) (hg: Zz8 ℝ g x) (i: Fin 3) :
    j565 (fun y => f y*g y) x i =
      f x*j565 g x i+g x*j565 f x i := by
  change fderiv ℝ (f*g) x (basis i) = _
  rw [fderiv_mul hf hg]
  rfl
lemma q439 {f g: Vec → ℝ} {x: Vec}
    (hf: Zz8 ℝ f x) (hg: Zz8 ℝ g x) (i: Fin 3) :
    j565 (fun y => f y-g y) x i =
      j565 f x i-j565 g x i := by
  change fderiv ℝ (f-g) x (basis i) = _
  rw [fderiv_sub hf hg]
  rfl
lemma q189 (v B: Vec) :
    divergence (fun w => cross (velocity w) B) v = 0 := by
  have hd (j: Fin 3): Zz8 ℝ (fun w: Vec => velocity w j) v :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _: Fin 3 => ℝ) j).differentiableAt.comp v
      (q96.differentiable (by simp: (1: ℕ∞ω) ≠ 0) v)
  simp only [divergence,Fin.sum_univ_succ]
  change j565 (fun w => velocity w 1 * B 2 - velocity w 2 * B 1) v 0 +
    (j565 (fun w => velocity w 2 * B 0 - velocity w 0 * B 2) v 1 +
    (j565 (fun w => velocity w 0 * B 1 - velocity w 1 * B 0) v 2 + 0)) = 0
  simp only [q439 ((hd _).mul_const _) ((hd _).mul_const _),
    q438 (hd _) (differentiableAt_const _),q443]
  simp [j565]
  ring
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace RVM
open scoped Topology
lemma q296 {g: Vec → ℝ}
    (hg: Zz0 ℝ 1 g) (hc: Zz16 g) (v: Vec) :
    (∫ x,fderiv ℝ g x v) = 0 := by
  have hid: Integrable (fun x => fderiv ℝ g x v) :=
    ((hg.continuous_fderiv (by simp)).clm_apply Zz4).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume: Measure Vec)) (f := fun _ => (1: ℝ)) (g := g) (v := v)
    (by simp)
    (by simpa using hid)
    (by simpa using hg.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const 1)
    (fun x _ => hg.differentiable (by simp) x)
  simpa using h
lemma q297 {F: Vec → Vec}
    (hF: Zz0 ℝ 1 F) (hc: Zz16 F) :
    (∫ x,divergence F x) = 0 := by
  have hfi (i: Fin 3): Zz0 ℝ 1 (fun x => F x i) :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _: Fin 3 => ℝ) i).contDiff.comp hF
  have hci (i: Fin 3): Zz16 (fun x => F x i) := by
    exact hc.comp_left (g := fun v: Vec => v i) (by simp)
  have hi (i: Fin 3): Integrable (fun x => j565 (fun y => F y i) x i) :=
    (((hfi i).continuous_fderiv (by simp)).clm_apply Zz4).integrable_of_hasCompactSupport
      ((hci i).fderiv_apply ℝ (basis i))
  rw [show (fun x => divergence F x) =
    (fun x => ∑ i: Fin 3,j565 (fun y => F y i) x i) from rfl,
    integral_finsetSum _ (fun i _ => hi i)]
  simp only [j565,q296 (hfi _) (hci _),
    Finset.sum_const_zero]
lemma q300 {F g: Vec → ℝ}
    (hF: Zz0 ℝ 1 F) (hg: Zz0 ℝ 1 g) (hc: Zz16 g)
    (i: Fin 3) :
    (∫ v,F v * j565 g v i) =
      -(∫ v,j565 F v i * g v) := by
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact (((hF.continuous_fderiv (by simp)).clm_apply Zz4).mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact (hF.continuous.mul
      ((hg.continuous_fderiv (by simp)).clm_apply Zz4)).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ (basis i)).mul_left
  · exact (hF.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact fun x _ => hF.differentiable (by simp) x
  · exact fun x _ => hg.differentiable (by simp) x
lemma q233 (v h: Vec): fderiv ℝ q v h = dot (velocity v) h := by
  have hc: Zz21 (fun r: ℝ => v+r • h) h 0 := by
    have hh := (hasDerivAt_const (0: ℝ) v).add
      ((hasDerivAt_id (0: ℝ)).smul_const h)
    change Zz21 (fun r: ℝ => v+r • h) (0+(1: ℝ) • h) 0 at hh
    simpa only [zero_add,one_smul] using hh
  have hv: Zz24 q (fderiv ℝ q v) (v+(0: ℝ) • h) := by
    simpa only [zero_smul,add_zero] using
      (contDiff_q.differentiable (by simp: (1: ℕ∞ω) ≠ 0) v).hasFDerivAt
  have h₁ := hv.comp_hasDerivAt 0 hc
  have h₂ := q260 hc
  have he := h₁.unique h₂
  simpa using he
lemma q81 (E B: Vec) {k: ℕ∞ω} :
    Zz0 ℝ k (fun v => E+cross (velocity v) B) := by
  exact contDiff_const.add (q63.comp (q96.prodMk Zz5))
lemma q188 (v E B: Vec) :
    divergence (fun w => E+cross (velocity w) B) v = 0 := by
  have hh (i: Fin 3): j565 (fun w => (E+cross (velocity w) B) i) v i =
      j565 (fun w => cross (velocity w) B i) v i := by
    simp only [PiLp.add_apply,j565]
    rw [fderiv_const_add]
  simpa only [divergence,hh] using q189 v B
lemma q264
    {H W: Type*} [Zz1 H] [Zz6 ℝ H]
    [Zz1 W] [Zz6 ℝ W] [CompleteSpace W]
    {U: Set H} {K: Set Vec} {F: H × Vec → W} {p: H}
    (hU: IsOpen U) (hK: IsCompact K) (hp: p ∈ U)
    (hF: Zz10 ℝ 1 F (U ×ˢ univ))
    (hzero: ∀ x ∈ U,∀ v ∉ K,F (x,v) = 0) :
    Zz24 (fun x => ∫ v: Vec,F (x,v))
      ((∫ v: Vec,fderiv ℝ F (p,v)).comp (ContinuousLinearMap.inl ℝ H Vec)) p := by
  have h := hasFDerivAt_convolution_right_with_param
    (μ := (volume: Measure Vec)) (ContinuousLinearMap.lsmul ℝ ℝ: ℝ →L[ℝ] W →L[ℝ] W)
    (g := fun x v => F (x,v)) hU hK (fun x v hx hv => hzero x hx v hv)
    (locallyIntegrable_const (1: ℝ)) hF (p,0) hp
  have hi: Zz24 (fun x: H => (x,(0: Vec)))
      (ContinuousLinearMap.inl ℝ H Vec) p := by
    convert (hasFDerivAt_id p).prodMk (hasFDerivAt_const (0: Vec) p) using 1 <;> rfl
  have hc := h.comp p hi
  have hls: (ContinuousLinearMap.lsmul ℝ ℝ: ℝ →L[ℝ] W →L[ℝ] W) 1 =
      ContinuousLinearMap.id ℝ W := by ext w; simp
  change Zz24 (fun x => convolution (fun _ => (1: ℝ)) (fun v => F (x,v))
    (ContinuousLinearMap.lsmul ℝ ℝ) volume 0)
    ((convolution (fun _ => (1: ℝ)) (fun v => fderiv ℝ F (p,v))
      (ContinuousLinearMap.precompR (H × Vec) (ContinuousLinearMap.lsmul ℝ ℝ)) volume 0).comp
      (ContinuousLinearMap.inl ℝ H Vec)) p at hc
  simp only [convolution_def,zero_sub,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.precompR_apply,ContinuousLinearMap.compL_apply,hls,
    ContinuousLinearMap.id_comp] at hc
  have hn (x: H): (∫ v: Vec,F (x,-v)) = ∫ v: Vec,F (x,v) :=
    integral_neg_eq_self (fun v: Vec => F (x,v)) volume
  have hn': (∫ v: Vec,fderiv ℝ F (p,-v)) = ∫ v: Vec,fderiv ℝ F (p,v) :=
    integral_neg_eq_self (fun v: Vec => fderiv ℝ F (p,v)) volume
  simpa only [hn,hn'] using hc
lemma q22 {W: Type*} [Zero W]
    {K: Set Vec} {g: Vec → W} (hK: IsCompact K)
    (hz: ∀ v ∉ K,g v = 0): Zz16 g := by
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hK.isClosed
  intro v hv
  by_contra hn
  exact hv (hz v hn)
lemma q23
    {H W: Type*} [Zz1 H] [Zz6 ℝ H]
    [Zz1 W] [Zz6 ℝ W]
    {U: Set H} {K: Set Vec} {F: H × Vec → W} {p: H}
    (hU: IsOpen U) (hK: IsCompact K) (hp: p ∈ U)
    (hzero: ∀ x ∈ U,∀ v ∉ K,F (x,v) = 0) :
    Zz16 (fun v: Vec => fderiv ℝ F (p,v)) := by
  apply q22 hK
  intro v hv
  have hn: U ×ˢ Kᶜ ∈ 𝓝 (p,v) :=
    (hU.prod hK.isClosed.isOpen_compl).mem_nhds ⟨hp,hv⟩
  have hz: F =ᶠ[𝓝 (p,v)] (fun _ => 0) := by
    filter_upwards [hn] with y hy
    exact hzero y.1 hy.1 y.2 hy.2
  simpa only [fderiv_const_apply] using hz.fderiv_eq (𝕜 := ℝ)
lemma q284
    {H W: Type*} [Zz1 H] [Zz6 ℝ H]
    [Zz1 W] [Zz6 ℝ W]
    {U: Set H} {K: Set Vec} {F: H × Vec → W} {p: H}
    (hU: IsOpen U) (hK: IsCompact K) (hp: p ∈ U)
    (hF: Zz10 ℝ 1 F (U ×ˢ univ))
    (hzero: ∀ x ∈ U,∀ v ∉ K,F (x,v) = 0) :
    Integrable (fun v: Vec => fderiv ℝ F (p,v)) := by
  have hc: Zz9 (fun v: Vec => fderiv ℝ F (p,v)) :=
    (hF.continuousOn_fderiv_of_isOpen (hU.prod isOpen_univ) le_rfl).comp_continuous
      (continuous_const.prodMk Zz20) (fun _ => ⟨hp,mem_univ _⟩)
  exact hc.integrable_of_hasCompactSupport (q23 hU hK hp hzero)
lemma q228
    {H W: Type*} [Zz1 H] [Zz6 ℝ H]
    [Zz1 W] [Zz6 ℝ W] [CompleteSpace W]
    {U: Set H} {K: Set Vec} {F: H × Vec → W} {p: H}
    (hU: IsOpen U) (hK: IsCompact K) (hp: p ∈ U)
    (hF: Zz10 ℝ 1 F (U ×ˢ univ))
    (hzero: ∀ x ∈ U,∀ v ∉ K,F (x,v) = 0) (b: H) :
    fderiv ℝ (fun x => ∫ v: Vec,F (x,v)) p b =
      ∫ v: Vec,fderiv ℝ F (p,v) (b,0) := by
  rw [(q264 hU hK hp hF hzero).fderiv]
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply] using
    (ContinuousLinearMap.integral_apply (q284 hU hK hp hF hzero) (b,0))
lemma q239 {H: Type*} [Zz1 H] [Zz6 ℝ H]
    {F: H × Vec → ℝ} {w: Vec → ℝ} {p: H} {v: Vec}
    (hF: Zz8 ℝ F (p,v)) (hw: Zz8 ℝ w v) (b: H) :
    fderiv ℝ (fun z: H × Vec => w z.2 * F z) (p,v) (b,0) =
      w v * fderiv ℝ F (p,v) (b,0) := by
  have hdw := hw.hasFDerivAt.comp (p,v) (hasFDerivAt_snd (𝕜 := ℝ) (p := (p,v)))
  have he := congrArg (fun L: (H × Vec) →L[ℝ] ℝ => L (b,0)) (hdw.mul hF.hasFDerivAt).fderiv
  change fderiv ℝ (fun z: H × Vec => w z.2 * F z) (p,v) (b,0) =
    w v * fderiv ℝ F (p,v) (b,0) + F (p,v) * fderiv ℝ w v 0 at he
  simpa only [map_zero,mul_zero,add_zero] using he
lemma q238
    {H: Type*} [Zz1 H] [Zz6 ℝ H]
    {U: Set H} {K: Set Vec} {F: H × Vec → ℝ} {p: H} {w: Vec → ℝ}
    (hU: IsOpen U) (hK: IsCompact K) (hp: p ∈ U)
    (hF: Zz10 ℝ 1 F (U ×ˢ univ)) (hw: Zz0 ℝ 1 w)
    (hzero: ∀ x ∈ U,∀ v ∉ K,F (x,v) = 0) (b: H) :
    fderiv ℝ (fun x => ∫ v: Vec,w v * F (x,v)) p b =
      ∫ v: Vec,w v * fderiv ℝ F (p,v) (b,0) := by
  have hG: Zz10 ℝ 1 (fun z: H × Vec => w z.2 * F z) (U ×ˢ univ) :=
    (hw.comp Zz14).contDiffOn.mul hF
  rw [q228 hU hK hp hG
    (fun x hx v hv => by simp only [hzero x hx v hv,mul_zero])]
  apply integral_congr_ae
  filter_upwards [] with v
  exact q239
    (((hF (p,v) ⟨hp,mem_univ _⟩).contDiffAt
      ((hU.prod isOpen_univ).mem_nhds ⟨hp,mem_univ _⟩)).differentiableAt (by simp))
    (hw.differentiable (by simp) v) b
lemma q285
    {H: Type*} [Zz1 H] [Zz6 ℝ H]
    {U: Set H} {K: Set Vec} {F: H × Vec → ℝ} {p: H} {w: Vec → ℝ}
    (hU: IsOpen U) (hK: IsCompact K) (hp: p ∈ U)
    (hF: Zz10 ℝ 1 F (U ×ˢ univ)) (hw: Zz9 w)
    (hzero: ∀ x ∈ U,∀ v ∉ K,F (x,v) = 0) (b: H × Vec) :
    Integrable (fun v => w v * fderiv ℝ F (p,v) b) := by
  have hc: Zz9 (fun v: Vec => fderiv ℝ F (p,v)) :=
    (hF.continuousOn_fderiv_of_isOpen (hU.prod isOpen_univ) le_rfl).comp_continuous
      (continuous_const.prodMk Zz20) (fun _ => ⟨hp,mem_univ _⟩)
  apply (hw.mul (hc.clm_apply Zz4)).integrable_of_hasCompactSupport
  apply (q23 hU hK hp hzero).comp_left
    (g := fun L: (H × Vec) →L[ℝ] ℝ => L b) (by simp) |>.mul_left
def j463 (f: Particle): (ℝ × Vec) × Vec → ℝ :=
  fun z => f (z.1.1,z.1.2,z.2)
lemma q87 {k: ℕ∞ω} :
    Zz0 ℝ k (fun z: (ℝ × Vec) × Vec => (z.1.1,z.1.2,z.2)) :=
  contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk Zz14)
lemma q368 {s: Solution} {t: ℝ} (x: Vec)
    (hf: Zz10 ℝ 1 s.f j466)
    (hc: CompactOnFiniteHorizons s) (ht: 0 < t) :
    ∃ (U: Set (ℝ × Vec)) (K: Set Vec),
      IsOpen U ∧ IsCompact K ∧ (t,x) ∈ U ∧
      Zz10 ℝ 1 (j463 s.f) (U ×ˢ univ) ∧
      ∀ p ∈ U,∀ v ∉ K,j463 s.f (p,v) = 0 := by
  obtain ⟨K₀,hK₀,hzero⟩ := hc (t+1) (by linarith)
  let U: Set (ℝ × Vec) := {p | p.1 ∈ Ioo 0 (t+1)}
  refine ⟨U,Prod.snd '' K₀,isOpen_Ioo.preimage Zz13,
    hK₀.image Zz18,⟨ht,by linarith⟩,?_,?_⟩
  · exact hf.comp q87.contDiffOn (fun z hz => le_of_lt hz.1.1)
  · intro p hp v hv
    change s.f (p.1,p.2,v) = 0
    by_contra hn
    have hh: (p.2,v) ∈ tsupport (fun z => s.f (p.1,z)) := subset_tsupport _ hn
    have hm := hzero p.1 ⟨le_of_lt hp.1,le_of_lt hp.2⟩ hh
    exact hv ⟨(p.2,v),hm,rfl⟩
lemma q231 {f: Particle} {t: ℝ} {x v u K: Vec}
    (hf: Zz8 ℝ f (t,x,v)) :
    fderiv ℝ (j463 f) ((t,x),v) ((1,u),K) =
      fderiv ℝ f (t,x,v) (1,u,K) := by
  let A: ((ℝ × Vec) × Vec) →L[ℝ] (ℝ × Phase) :=
    ((ContinuousLinearMap.fst ℝ ℝ Vec).comp
      (ContinuousLinearMap.fst ℝ (ℝ × Vec) Vec)).prod
      (((ContinuousLinearMap.snd ℝ ℝ Vec).comp
        (ContinuousLinearMap.fst ℝ (ℝ × Vec) Vec)).prod
          (ContinuousLinearMap.snd ℝ (ℝ × Vec) Vec))
  have hA: Zz24 (fun z: (ℝ × Vec) × Vec => (z.1.1,z.1.2,z.2)) A
      ((t,x),v) :=
    hasFDerivAt_fst.fst.prodMk (hasFDerivAt_fst.snd.prodMk hasFDerivAt_snd)
  have he := congrArg (fun L: ((ℝ × Vec) × Vec) →L[ℝ] ℝ => L ((1,u),K))
    (hf.hasFDerivAt.comp ((t,x),v) hA).fderiv
  exact he
lemma q51
    {H W: Type*} [Zz1 H] [Zz6 ℝ H]
    [Zz1 W] [Zz6 ℝ W] [CompleteSpace W]
    {n: ℕ∞} {U: Set H} {K: Set Vec} {F: H × Vec → W}
    (hU: IsOpen U) (hK: IsCompact K)
    (hF: Zz10 ℝ n F (U ×ˢ univ))
    (hzero: ∀ x ∈ U,∀ v ∉ K,F (x,v) = 0) :
    Zz10 ℝ n (fun x => ∫ v: Vec,F (x,v)) U := by
  have h := contDiffOn_convolution_right_with_param_comp
    (μ := (volume: Measure Vec)) (ContinuousLinearMap.lsmul ℝ ℝ: ℝ →L[ℝ] W →L[ℝ] W)
    (v := fun _: H => (0: Vec)) contDiffOn_const (g := fun x v => F (x,v))
    hU hK (fun x v hx hv => hzero x hx v hv) (locallyIntegrable_const (1: ℝ)) hF
  have hn (x: H): convolution (fun _: Vec => (1: ℝ)) (fun v => F (x,v))
      (ContinuousLinearMap.lsmul ℝ ℝ) volume 0 = ∫ v: Vec,F (x,v) := by
    simp only [convolution_def,zero_sub,ContinuousLinearMap.lsmul_apply,one_smul]
    exact integral_neg_eq_self (fun v: Vec => F (x,v)) volume
  simpa only [hn] using h
lemma q303 {g: Vec → Vec} (hg: Integrable g) (i: Fin 3) :
    (∫ v: Vec,g v) i = ∫ v: Vec,g v i := by
  exact ((PiLp.proj 2 (𝕜 := ℝ) (fun _: Fin 3 => ℝ) i).integral_comp_comm hg).symm
def j464 (s: Solution) (p: ℝ × Vec): ℝ :=
  ∫ v: Vec,q v * s.f (p.1,p.2,v)
def j465 (s: Solution) (p: ℝ × Vec): Vec :=
  ∫ v: Vec,s.f (p.1,p.2,v) • v
def j600 (s: Solution) (p: ℝ × Vec): ℝ :=
  (‖s.E p‖^2 + ‖s.B p‖^2)/2 + j464 s p
def j601 (s: Solution) (p: ℝ × Vec): Vec :=
  cross (s.E p) (s.B p) + j465 s p
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology ContDiff
open scoped Topology ContDiff RealInnerProductSpace
open Set MeasureTheory Metric
open scoped Topology Pointwise
open Set MeasureTheory Filter
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open Set MeasureTheory
open scoped ContDiff
namespace RVM
lemma q466 {E F: Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (L: (E × F) →ₗ[ℝ] E × F) :
    LinearMap.trace ℝ (E × F) L =
      LinearMap.trace ℝ E ((LinearMap.fst ℝ E F).comp (L.comp (LinearMap.inl ℝ E F))) +
      LinearMap.trace ℝ F ((LinearMap.snd ℝ E F).comp (L.comp (LinearMap.inr ℝ E F))) := by
  have heq: L = (LinearMap.inl ℝ E F).comp ((LinearMap.fst ℝ E F).comp L) +
      (LinearMap.inr ℝ E F).comp ((LinearMap.snd ℝ E F).comp L) := by
    ext z <;> simp
  calc
    _ = LinearMap.trace ℝ (E × F) ((LinearMap.inl ℝ E F).comp ((LinearMap.fst ℝ E F).comp L)) +
        LinearMap.trace ℝ (E × F) ((LinearMap.inr ℝ E F).comp ((LinearMap.snd ℝ E F).comp L)) := by
      conv_lhs => rw [heq,map_add]
    _ = _ := congrArg₂ (· + ·)
      (LinearMap.trace_comp_comm' (LinearMap.inl ℝ E F) ((LinearMap.fst ℝ E F).comp L)).symm
      (LinearMap.trace_comp_comm' (LinearMap.inr ℝ E F) ((LinearMap.snd ℝ E F).comp L)).symm
lemma q464 {F: Vec → Vec} {x: Vec} (hF: Zz8 ℝ F x) :
    LinearMap.trace ℝ Vec (fderiv ℝ F x).toLinearMap = divergence F x := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  unfold Matrix.trace divergence j565
  apply Finset.sum_congr rfl
  intro i _
  have hd := (PiLp.proj 2 (𝕜 := ℝ) (fun _: Fin 3 => ℝ) i).hasFDerivAt.comp x hF.hasFDerivAt
  have hd': fderiv ℝ (fun y => F y i) x = (PiLp.proj 2 (𝕜 := ℝ) (fun _: Fin 3 => ℝ) i).comp (fderiv ℝ F x) := hd.fderiv
  rw [hd']
  simp only [Matrix.diag_apply,LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_coe,PiLp.proj_apply]
  rfl
def j406 (E B: Vec → Vec) (z: Phase): Phase :=
  (velocity z.2,E z.1 + cross (velocity z.2) (B z.1))
lemma q465 {E B: Vec → Vec} (hE: Differentiable ℝ E)
    (hB: Differentiable ℝ B) (z: Phase) :
    LinearMap.trace ℝ Phase (fderiv ℝ (j406 E B) z).toLinearMap = 0 := by
  have hF: Zz8 ℝ (j406 E B) z := by
    exact (q96.differentiable (by simp: (1: ℕ∞ω) ≠ 0) z.2 |>.comp z differentiableAt_snd).prodMk
      (((hE z.1).comp z differentiableAt_fst).add
        ((q63.differentiable (by simp: (1: ℕ∞ω) ≠ 0) _).comp z
          ((q96.differentiable (by simp: (1: ℕ∞ω) ≠ 0) z.2 |>.comp z differentiableAt_snd).prodMk
            ((hB z.1).comp z differentiableAt_fst))))
  let D := fderiv ℝ (j406 E B) z
  have hleft: (LinearMap.fst ℝ Vec Vec).comp (D.toLinearMap.comp (LinearMap.inl ℝ Vec Vec)) = 0 := by
    have hd := hF.hasFDerivAt.fst.comp (f := fun x: Vec => (x,z.2)) z.1
      ((hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1))
    have hc: Zz24 (fun _: Vec => velocity z.2) (0: Vec →L[ℝ] Vec) z.1 := hasFDerivAt_const _ _
    have hh := hd.unique hc
    exact congrArg ContinuousLinearMap.toLinearMap hh
  have hright: (LinearMap.snd ℝ Vec Vec).comp (D.toLinearMap.comp (LinearMap.inr ℝ Vec Vec)) =
      (fderiv ℝ (fun v => E z.1 + cross (velocity v) (B z.1)) z.2).toLinearMap := by
    have hd := hF.hasFDerivAt.snd.comp (f := fun v: Vec => (z.1,v)) z.2
      ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))
    exact congrArg ContinuousLinearMap.toLinearMap hd.fderiv.symm
  rw [q466,hleft,hright,map_zero,zero_add,
    q464 ((q81 (E z.1) (B z.1)).differentiable
      (by simp: (1: ℕ∞ω) ≠ 0) z.2)]
  exact q188 z.2 (E z.1) (B z.1)
end RVM
open Set MeasureTheory Metric
open scoped Topology ContDiff NNReal
namespace RVM
lemma q211 {H: Type*} [Zz1 H]
    [Zz6 ℝ H] [FiniteDimensional ℝ H] {f: ℝ × H → H}
    {a b t₀ L: ℝ} (hab: a ≤ b) (ht₀: t₀ ∈ Icc a b) (hL: 0 ≤ L)
    (hf: Zz10 ℝ 1 f (Icc a b ×ˢ (univ: Set H)))
    (hb: ∀ t ∈ Icc a b,∀ z,‖f (t,z)‖ ≤ L) (z₀: H) :
    ∃ α: ℝ → H,α t₀ = z₀ ∧
      ∀ t ∈ Icc a b,Zz15 α (f (t,α t)) (Icc a b) t := by
  let R: ℝ≥0 := ⟨L*(b-a),Zz27 hL (sub_nonneg.mpr hab)⟩
  have hsub: Icc a b ×ˢ closedBall z₀ (R:ℝ) ⊆ Icc a b ×ˢ (univ: Set H) :=
    prod_mono_right (subset_univ _)
  obtain ⟨K,hK⟩ := (hf.mono hsub).exists_lipschitzOnWith (by norm_num)
    ((convex_Icc a b).prod (convex_closedBall z₀ (R:ℝ)))
    (isCompact_Icc.prod (isCompact_closedBall z₀ (R:ℝ)))
  have hpic: IsPicardLindelof (fun t z => f (t,z)) ⟨t₀,ht₀⟩ z₀ R 0 ⟨L,hL⟩ K := by
    refine ⟨?_,?_,?_,?_⟩
    · intro t ht
      apply LipschitzOnWith.of_dist_le_mul
      intro z hz w hw
      simpa using hK.dist_le_mul (t,z) (show (t,z) ∈ Icc a b ×ˢ closedBall z₀ (R:ℝ) from ⟨ht,hz⟩)
        (t,w) (show (t,w) ∈ Icc a b ×ˢ closedBall z₀ (R:ℝ) from ⟨ht,hw⟩)
    · intro z _
      exact hf.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        (fun t ht => ⟨ht,mem_univ z⟩)
    · intro t ht z _
      exact hb t ht z
    · change L * max (b-t₀) (t₀-a) ≤ (R:ℝ)-0
      simp only [sub_zero]
      exact Zz7 (max_le (by linarith [ht₀.1]) (by linarith [ht₀.2])) hL
  exact hpic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
def j176 (E B: Field) (χ: Vec → ℝ) (p: ℝ × Phase): Phase :=
  (velocity p.2.2,χ p.2.1 • (E (p.1,p.2.1)+cross (velocity p.2.2) (B (p.1,p.2.1))))
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology ContDiff
open scoped Topology ContDiff RealInnerProductSpace
open scoped Topology Pointwise
open Set MeasureTheory Filter
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open scoped Topology ContDiff NNReal
open Set MeasureTheory
namespace RVM
end RVM
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace RVM
section TimeFlow
variable {E: Type*} [Zz1 E] [Zz6 ℝ E]
  [FiniteDimensional ℝ E]
lemma q152 (L: (ℝ × E) →ₗ[ℝ] (ℝ × E))
    (hL: (LinearMap.fst ℝ ℝ E).comp L = LinearMap.fst ℝ ℝ E) :
    L.det = ((LinearMap.snd ℝ ℝ E).comp (L.comp (LinearMap.inr ℝ ℝ E))).det := by
  classical
  let b := Module.Basis.singleton Unit ℝ
  let c := Module.finBasis ℝ E
  let C := (LinearMap.snd ℝ ℝ E).comp (L.comp (LinearMap.inl ℝ ℝ E))
  let D := (LinearMap.snd ℝ ℝ E).comp (L.comp (LinearMap.inr ℝ ℝ E))
  have hf (z: ℝ × E): (L z).1 = z.1 := LinearMap.congr_fun hL z
  have hm: LinearMap.toMatrix (b.prod c) (b.prod c) L =
      Matrix.fromBlocks 1 0 (LinearMap.toMatrix b c C) (LinearMap.toMatrix c c D) := by
    ext (i | i) (j | j)
    · simp [LinearMap.toMatrix,b,hf]
    · simp [LinearMap.toMatrix,b,hf]
    · simp [LinearMap.toMatrix,C]
    · simp [LinearMap.toMatrix,D]
  rw [← LinearMap.det_toMatrix (b.prod c),hm,Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one,one_mul,LinearMap.det_toMatrix]
end TimeFlow
def j400 (E B: Field) (z: ℝ × Phase): Phase :=
  j406 (fun x => E (z.1,x)) (fun x => B (z.1,x)) z.2
lemma q82 {E B: Field} {k: ℕ∞ω}
    (hE: Zz0 ℝ k E) (hB: Zz0 ℝ k B): Zz0 ℝ k (j400 E B) := by
  have hx: Zz0 ℝ k (fun z: ℝ × Phase => (z.1,z.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp Zz14)
  have hu: Zz0 ℝ k (fun z: ℝ × Phase => velocity z.2.2) :=
    q96.comp (contDiff_snd.comp Zz14)
  exact hu.prodMk ((hE.comp hx).add (q63.comp (hu.prodMk (hB.comp hx))))
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology ContDiff RealInnerProductSpace
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open scoped Topology ContDiff NNReal
open Set MeasureTheory
open Set MeasureTheory Filter
open scoped Topology ContDiff
open Set MeasureTheory Metric Filter ODE
open scoped Topology NNReal ContDiff
namespace RVM
variable {E: Type*} [Zz1 E] [Zz6 ℝ E]
  [FiniteDimensional ℝ E]
lemma q212 {f: ℝ × E → E} {T L: ℝ}
    (hT: 0 ≤ T) (hL: 0 ≤ L)
    (hf: Zz10 ℝ 1 f (Icc 0 T ×ˢ (univ: Set E)))
    (hb: ∀ t ∈ Icc 0 T,∀ z,‖f (t,z)‖ ≤ L) (x₀: E) :
    ∃ α: E → ℝ → E,∃ K: ℝ≥0,
      (∀ x ∈ closedBall x₀ (1/2: ℝ),α x 0 = x ∧
        ∀ t ∈ Icc 0 T,Zz15 (α x) (f (t,α x t)) (Icc 0 T) t) ∧
      ∀ t ∈ Icc 0 T,LipschitzOnWith K (α · t) (closedBall x₀ (1/2: ℝ)) := by
  let R: ℝ≥0 := ⟨L*T+1/2,by positivity⟩
  have hsub: Icc 0 T ×ˢ closedBall x₀ (R:ℝ) ⊆ Icc 0 T ×ˢ (univ: Set E) :=
    prod_mono_right (subset_univ _)
  obtain ⟨K,hK⟩ := (hf.mono hsub).exists_lipschitzOnWith (by norm_num)
    ((convex_Icc 0 T).prod (convex_closedBall x₀ (R:ℝ)))
    (isCompact_Icc.prod (isCompact_closedBall x₀ (R:ℝ)))
  have hpic: IsPicardLindelof (fun t z => f (t,z)) ⟨0,⟨le_rfl,hT⟩⟩
      x₀ R (1/2) ⟨L,hL⟩ K := by
    refine ⟨?_,?_,?_,?_⟩
    · intro t ht
      apply LipschitzOnWith.of_dist_le_mul
      intro z hz w hw
      simpa using hK.dist_le_mul (t,z) (show (t,z) ∈ Icc 0 T ×ˢ closedBall x₀ (R:ℝ) from ⟨ht,hz⟩)
        (t,w) (show (t,w) ∈ Icc 0 T ×ˢ closedBall x₀ (R:ℝ) from ⟨ht,hw⟩)
    · intro z _
      exact hf.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        (fun t ht => ⟨ht,mem_univ z⟩)
    · intro t ht z _
      exact hb t ht z
    · change L * max (T-0) (0-0) ≤ (R:ℝ)-(1/2:ℝ≥0)
      simp only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,sub_zero,max_eq_left hT]
      change L*T ≤ L*T+1/2-1/2
      linarith
  obtain ⟨α,hα,K',hK'⟩ := q371 hpic
  refine ⟨α,K',?_,?_⟩
  · intro x hx
    exact ⟨(hα x (by simpa using hx)).1,(hα x (by simpa using hx)).2.1⟩
  · simpa using hK'
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
namespace RVM
open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology ContDiff RealInnerProductSpace
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open scoped Topology ContDiff NNReal
open Set MeasureTheory
open Set MeasureTheory Filter
open scoped Topology ContDiff
open Set MeasureTheory Metric Filter ODE
open scoped Topology NNReal ContDiff
section WithinFlow
variable {E: Type*} [Zz1 E] [Zz6 ℝ E]
def j562 (f: ℝ × E → E) (z: ℝ × E): E →L[ℝ] E :=
  fderiv ℝ (fun x => f (z.1,x)) z.2
lemma q267 {f: ℝ × E → E} {T: ℝ}
    (hf: Zz10 ℝ 1 f (Icc 0 T ×ˢ (univ: Set E))) {t: ℝ} (ht: t ∈ Icc 0 T) (x: E) :
    Zz24 (fun y => f (t,y))
      ((fderivWithin ℝ f (Icc 0 T ×ˢ (univ: Set E)) (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x := by
  have hh := (hf.differentiableOn (by norm_num) (t,x) ⟨ht,mem_univ x⟩).hasFDerivWithinAt
  exact hh.comp_hasFDerivAt x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
    (Filter.Eventually.of_forall (fun _ => ⟨ht,mem_univ _⟩))
lemma q57 {f: ℝ × E → E} {T: ℝ} (hT: 0 < T)
    (hf: Zz10 ℝ 2 f (Icc 0 T ×ˢ (univ: Set E))) :
    Zz10 ℝ 1 (j562 f) (Icc 0 T ×ˢ (univ: Set E)) := by
  have hu: UniqueDiffOn ℝ (Icc 0 T ×ˢ (univ: Set E)) :=
    (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hh := (hf.fderivWithin hu (m := 1) (by norm_num)).clm_comp
    (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ E))
  apply hh.congr
  intro z hz
  exact (q267 (hf.of_le (by norm_num)) hz.1 z.2).fderiv
def j665 (f: ℝ × E → E) (χ: (E →L[ℝ] E) → ℝ)
    (z: ℝ × (E × (E →L[ℝ] E))): E × (E →L[ℝ] E) :=
  (f (z.1,z.2.1),χ z.2.2 • (j562 f (z.1,z.2.1)).comp z.2.2)
lemma q58 {f: ℝ × E → E} {χ: (E →L[ℝ] E) → ℝ}
    {T: ℝ} (hT: 0 < T) (hf: Zz10 ℝ 2 f (Icc 0 T ×ˢ (univ: Set E)))
    (hχ: Zz0 ℝ 1 χ) :
    Zz10 ℝ 1 (j665 f χ)
      (Icc 0 T ×ˢ (univ: Set (E × (E →L[ℝ] E)))) := by
  have hp: Zz0 ℝ 1 (fun z: ℝ × (E × (E →L[ℝ] E)) => (z.1,z.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp Zz14)
  have hm: MapsTo (fun z: ℝ × (E × (E →L[ℝ] E)) => (z.1,z.2.1))
      (Icc 0 T ×ˢ (univ: Set (E × (E →L[ℝ] E)))) (Icc 0 T ×ˢ (univ: Set E)) :=
    fun _ h => ⟨h.1,mem_univ _⟩
  exact ((hf.of_le (by norm_num)).comp hp.contDiffOn hm).prodMk
    (((hχ.comp (contDiff_snd.comp Zz14)).contDiffOn).smul
      (((q57 hT hf).comp hp.contDiffOn hm).clm_comp
        (contDiff_snd.comp Zz14).contDiffOn))
omit [Zz6 ℝ E] in
lemma q111 {F: Type*} [PseudoMetricSpace F]
    {α: E → ℝ → F} {J: Set ℝ} {S: Set E} {L: ℝ≥0}
    (hc: ∀ x ∈ S,Zz19 (α x) J)
    (hl: ∀ t ∈ J,LipschitzOnWith L (α · t) S) :
    Zz19 (fun z: ℝ × E => α z.2 z.1) (J ×ˢ S) := by
  intro z hz
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ,hδ,htime⟩ := Metric.continuousWithinAt_iff.mp (hc z.2 hz.2 z.1 hz.1) (ε/2) (by positivity)
  refine ⟨min δ (ε/(2*((L:ℝ)+1))),lt_min hδ (by positivity),?_⟩
  intro y hy hdist
  have hd₁: dist y.1 z.1 < δ :=
    (le_max_left _ _).trans_lt ((show max (dist y.1 z.1) (dist y.2 z.2) < _ from hdist).trans_le (min_le_left _ _))
  have hd₂: dist y.2 z.2 < ε/(2*((L:ℝ)+1)) :=
    (Zz22 _ _).trans_lt ((show max (dist y.1 z.1) (dist y.2 z.2) < _ from hdist).trans_le (min_le_right _ _))
  have hx: (L:ℝ)*dist y.2 z.2 < ε/2 := by
    have hh := (lt_div_iff₀ (show 0 < 2*((L:ℝ)+1) by positivity)).mp hd₂
    nlinarith [dist_nonneg (x := y.2) (y := z.2)]
  exact (dist_triangle _ (α z.2 y.1) _).trans_lt
    (add_lt_add_of_le_of_lt ((hl y.1 hy.1).dist_le_mul y.2 hy.2 z.2 hz.2)
      (htime hy.1 hd₁) |>.trans_le (by linarith))
lemma q269 {f: ℝ × E → E} {α: E → ℝ → E}
    {A: E → ℝ → (E →L[ℝ] E)} {T r: ℝ} {x₀ x: E} {t: ℝ}
    (hf: Zz19 f (Icc 0 T ×ˢ (univ: Set E)))
    (hαc: Zz19 (fun z: ℝ × E => α z.2 z.1) (Icc 0 T ×ˢ ball x₀ r))
    (hAc: Zz19 (fun z: ℝ × E => A z.2 z.1) (Icc 0 T ×ˢ ball x₀ r))
    (hαd: ∀ y ∈ ball x₀ r,∀ s ∈ Icc 0 T,
      Zz15 (α y) (f (s,α y s)) (Icc 0 T) s)
    (hAd: ∀ s ∈ Icc 0 T,∀ y ∈ ball x₀ r,Zz24 (α · s) (A y s) y)
    (ht: t ∈ Ioo 0 T) (hx: x ∈ ball x₀ r) :
    HasStrictFDerivAt (fun z: ℝ × E => α z.2 z.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ (f (t,α x t))).coprod (A x t)) (t,x) := by
  have hn: Icc 0 T ×ˢ ball x₀ r ∈ 𝓝 (t,x) :=
    prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) (isOpen_ball.mem_nhds hx)
  have hni: Ioo 0 T ×ˢ ball x₀ r ∈ 𝓝 (t,x) :=
    (isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨ht,hx⟩
  have hfc: ContinuousAt (fun z: ℝ × E => f (z.1,α z.2 z.1)) (t,x) := by
    apply (hf.comp (continuousOn_fst.prodMk hαc) (fun z hz => ⟨hz.1,mem_univ _⟩)).continuousAt hn
  apply hasStrictFDerivAt_uncurry_coprod (f := fun s y => α y s) (u := (t,x))
    (f₁ := fun s y => ContinuousLinearMap.toSpanSingleton ℝ (f (s,α y s)))
    (f₂ := fun s y => A y s)
  · filter_upwards [hni] with z hz
    exact ((hαd z.2 hz.2 z.1 (Ioo_subset_Icc_self hz.1)).hasDerivAt
      (Icc_mem_nhds hz.1.1 hz.1.2)).hasFDerivAt
  · filter_upwards [hn] with z hz
    exact hAd z.1 hz.1 z.2 hz.2
  · exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := E)).continuous.continuousAt.comp hfc
  · exact hAc.continuousAt hn
variable [FiniteDimensional ℝ E]
lemma q506 {f: ℝ × E → E} {T L K: ℝ}
    (hL: 0 ≤ L) (hK: 0 ≤ K) (hb: ∀ t ∈ Icc 0 T,∀ x,‖f (t,x)‖ ≤ L)
    (hd: ∀ t ∈ Icc 0 T,∀ x,‖j562 f (t,x)‖ ≤ K)
    (χ: ContDiffBump (0: E →L[ℝ] E)) {t: ℝ} (ht: t ∈ Icc 0 T) (z: E × (E →L[ℝ] E)) :
    ‖j665 f χ (t,z)‖ ≤ max L (K*χ.rOut) := by
  change max ‖f (t,z.1)‖ ‖χ z.2 • (j562 f (t,z.1)).comp z.2‖ ≤ _
  refine max_le ((hb t ht _).trans (le_max_left _ _)) ?_
  by_cases hz: χ z.2 = 0
  · simp only [hz,zero_smul,norm_zero]
    exact hL.trans (le_max_left _ _)
  have hnorm: ‖z.2‖ ≤ χ.rOut := by
    have hh: z.2 ∈ Metric.ball 0 χ.rOut := by rwa [← χ.support_eq]
    exact (show ‖z.2‖ < χ.rOut by simpa only [Metric.mem_ball,dist_zero_right] using hh).le
  calc
    _ = χ z.2 * ‖(j562 f (t,z.1)).comp z.2‖ := by rw [norm_smul,Real.norm_of_nonneg χ.nonneg]
    _ ≤ ‖(j562 f (t,z.1)).comp z.2‖ := mul_le_of_le_one_left (Zz17 _) χ.le_one
    _ ≤ ‖j562 f (t,z.1)‖ * ‖z.2‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ K*χ.rOut := mul_le_mul (hd t ht _) hnorm (Zz17 _) hK
    _ ≤ _ := Zz22 _ _
lemma q222 {f: ℝ × E → E} {T L K: ℝ}
    (hT: 0 < T) (hL: 0 ≤ L) (hK: 0 ≤ K)
    (hf: Zz10 ℝ 2 f (Icc 0 T ×ˢ (univ: Set E)))
    (hb: ∀ t ∈ Icc 0 T,∀ x,‖f (t,x)‖ ≤ L)
    (hd: ∀ t ∈ Icc 0 T,∀ x,‖j562 f (t,x)‖ ≤ K) (x₀: E) :
    ∃ α: E → ℝ → E,∃ A: E → ℝ → (E →L[ℝ] E),∃ L': ℝ≥0,
      (∀ x ∈ closedBall x₀ (1/2: ℝ),α x 0 = x ∧ A x 0 = ContinuousLinearMap.id ℝ E ∧
        (∀ t ∈ Icc 0 T,Zz15 (α x) (f (t,α x t)) (Icc 0 T) t) ∧
        (∀ t ∈ Icc 0 T,Zz15 (A x)
          ((j562 f (t,α x t)).comp (A x t)) (Icc 0 T) t) ∧
        ∀ t ∈ Icc 0 T,α x t ∈ closedBall x₀ (L*T+1/2)) ∧
      ∀ t ∈ Icc 0 T,LipschitzOnWith L' (α · t) (closedBall x₀ (1/2: ℝ)) ∧
        LipschitzOnWith L' (A · t) (closedBall x₀ (1/2: ℝ)) := by
  let χ: ContDiffBump (0: E →L[ℝ] E) :=
    ⟨Real.exp (K*T)+1,Real.exp (K*T)+2,by positivity,by linarith⟩
  let M := max L (K*χ.rOut)
  let z₀: E × (E →L[ℝ] E) := (x₀,ContinuousLinearMap.id ℝ E)
  obtain ⟨β,L',hβ,hLip⟩ := q212 hT.le
    (hL.trans (le_max_left L (K*χ.rOut)))
    (q58 hT hf χ.contDiff)
    (fun _ ht z => q506 hL hK hb hd χ ht z) z₀
  let α: E → ℝ → E := fun x t => (β (x,ContinuousLinearMap.id ℝ E) t).1
  let A: E → ℝ → (E →L[ℝ] E) := fun x t => (β (x,ContinuousLinearMap.id ℝ E) t).2
  have hmem {x: E} (hx: x ∈ closedBall x₀ (1/2: ℝ)) :
      (x,ContinuousLinearMap.id ℝ E) ∈ closedBall z₀ (1/2: ℝ) := by
    simpa only [z₀,Metric.mem_closedBall,Prod.dist_eq,dist_self,max_eq_left (dist_nonneg: 0 ≤ dist x x₀)] using hx
  have hα₀ {x: E} (hx: x ∈ closedBall x₀ (1/2: ℝ)): α x 0 = x :=
    congrArg Prod.fst (hβ _ (hmem hx)).1
  have hA₀ {x: E} (hx: x ∈ closedBall x₀ (1/2: ℝ)): A x 0 = ContinuousLinearMap.id ℝ E :=
    congrArg Prod.snd (hβ _ (hmem hx)).1
  have hαd {x: E} (hx: x ∈ closedBall x₀ (1/2: ℝ)) {t: ℝ} (ht: t ∈ Icc 0 T) :
      Zz15 (α x) (f (t,α x t)) (Icc 0 T) t :=
    ((hβ _ (hmem hx)).2 t ht).fst
  have hAd {x: E} (hx: x ∈ closedBall x₀ (1/2: ℝ)) {t: ℝ} (ht: t ∈ Icc 0 T) :
      Zz15 (A x) (χ (A x t) • (j562 f (t,α x t)).comp (A x t)) (Icc 0 T) t :=
    ((hβ _ (hmem hx)).2 t ht).snd
  have hAbound {x: E} (hx: x ∈ closedBall x₀ (1/2: ℝ)) {t: ℝ} (ht: t ∈ Icc 0 T) :
      ‖A x t‖ ≤ Real.exp (K*T) := by
    have hh := norm_le_gronwallBound_of_norm_deriv_right_le
      (HasDerivWithinAt.continuousOn (fun t ht => hAd hx ht))
      (fun t ht => (hAd hx (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
      (δ := 1) (K := K) (ε := 0)
      (by rw [hA₀ hx]; exact ContinuousLinearMap.norm_id_le)
      (fun t ht => by
        rw [norm_smul,Real.norm_of_nonneg χ.nonneg,add_zero]
        calc
          _ ≤ ‖(j562 f (t,α x t)).comp (A x t)‖ := mul_le_of_le_one_left (Zz17 _) χ.le_one
          _ ≤ ‖j562 f (t,α x t)‖ * ‖A x t‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ K*‖A x t‖ := Zz26 (hd t (Ico_subset_Icc_self ht) _) (Zz17 _)) t ht
    rw [gronwallBound_ε0,one_mul,sub_zero] at hh
    exact hh.trans (Real.exp_le_exp.mpr (Zz7 ht.2 hK))
  have hone {x: E} (hx: x ∈ closedBall x₀ (1/2: ℝ)) {t: ℝ} (ht: t ∈ Icc 0 T) :
      χ (A x t) = 1 := by
    apply χ.one_of_mem_closedBall
    simp only [Metric.mem_closedBall,dist_zero_right]
    exact (hAbound hx ht).trans (by dsimp [χ]; linarith)
  refine ⟨α,A,L',?_,?_⟩
  · intro x hx
    refine ⟨hα₀ hx,hA₀ hx,(fun _ ht => hαd hx ht),?_,?_⟩
    · intro t ht
      simpa only [hone hx ht,one_smul] using hAd hx ht
    · intro t ht
      have hl: LipschitzOnWith ⟨L,hL⟩ (α x) (Icc 0 T) :=
        (convex_Icc 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
          (fun s hs => hαd hx hs) (fun s _ => by exact_mod_cast hb s (by assumption) (α x s))
      have hh := hl.dist_le_mul t ht 0 (show 0 ∈ Icc 0 T from ⟨le_rfl,hT.le⟩)
      rw [hα₀ hx,Real.dist_eq,sub_zero,abs_of_nonneg ht.1] at hh
      change dist (α x t) x₀ ≤ L*T+1/2
      exact (dist_triangle _ x _).trans (add_le_add
        (hh.trans (Zz7 ht.2 hL)) hx)
  · intro t ht
    constructor
    · apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      exact (le_max_left _ _).trans (by
        simpa [Prod.dist_eq] using (hLip t ht).dist_le_mul _ (hmem hx) _ (hmem hy))
    · apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      exact (Zz22 _ _).trans (by
        simpa [Prod.dist_eq] using (hLip t ht).dist_le_mul _ (hmem hx) _ (hmem hy))
lemma q268 {f: ℝ × E → E}
    {x₀: E} {r R T: ℝ} (hT: 0 < T)
    (hf: Zz10 ℝ 2 f (Icc 0 T ×ˢ (univ: Set E)))
    {α: E → ℝ → E} {A: E → ℝ → (E →L[ℝ] E)} {L: ℝ≥0}
    (hsol: ∀ x ∈ closedBall x₀ r,α x 0 = x ∧ A x 0 = ContinuousLinearMap.id ℝ E ∧
      (∀ t ∈ Icc 0 T,Zz15 (α x) (f (t,α x t)) (Icc 0 T) t) ∧
      (∀ t ∈ Icc 0 T,Zz15 (A x)
        ((j562 f (t,α x t)).comp (A x t)) (Icc 0 T) t) ∧
      ∀ t ∈ Icc 0 T,α x t ∈ closedBall x₀ R)
    (hLip: ∀ t ∈ Icc 0 T,LipschitzOnWith L (α · t) (closedBall x₀ r))
    {x: E} (hx: x ∈ ball x₀ r) {t: ℝ} (ht: t ∈ Icc 0 T) :
    Zz24 (fun y => α y t) (A x t) x := by
  have hx' := ball_subset_closedBall hx
  have hdf := q57 hT hf
  have hsub: Icc 0 T ×ˢ closedBall x₀ R ⊆ Icc 0 T ×ˢ (univ: Set E) :=
    prod_mono Subset.rfl (subset_univ _)
  obtain ⟨LD,hLD⟩ := (hdf.mono hsub).exists_lipschitzOnWith (by norm_num)
    ((convex_Icc 0 T).prod (convex_closedBall x₀ R)) (isCompact_Icc.prod (isCompact_closedBall x₀ R))
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod (isCompact_closedBall x₀ R)).bddAbove_image
    (hdf.continuousOn.mono hsub).norm
  have hLDslice (s: ℝ) (hs: s ∈ Icc 0 T) :
      LipschitzOnWith LD (j562 f ∘ (fun x => (s,x))) (closedBall x₀ R) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [Function.comp_apply,Prod.dist_eq,dist_self,max_eq_right (dist_nonneg: 0 ≤ dist x y)]
      using hLD.dist_le_mul (s,x) ⟨hs,hx⟩ (s,y) ⟨hs,hy⟩
  let K := max 1 M
  have hK: 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C: ℝ := ((LD: ℝ)*(L: ℝ)^2)/K * (Real.exp (K*t)-1)
  have hC: 0 ≤ C := by
    dsimp [C]
    exact Zz27 (div_nonneg (Zz27 LD.2 (sq_nonneg _)) hK.le)
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (Zz27 hK.le ht.1)))
  apply q266 hC
  filter_upwards [closedBall_mem_nhds_of_mem hx] with y hy
  have hxs := hsol x hx'
  have hys := hsol y hy
  have hdα (z: E) (hz: z ∈ closedBall x₀ r) (s: ℝ) (hs: s ∈ Ico 0 T) :
      Zz15 (α z) (f (s,α z s)) (Ici s) s :=
    ((hsol z hz).2.2.1 s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)
  have hdA (s: ℝ) (hs: s ∈ Ico 0 T) :
      Zz15 (A x) ((j562 f (s,α x s)).comp (A x s)) (Ici s) s :=
    (hxs.2.2.2.1 s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)
  have hb := q482 (f := fun t x => f (t,x))
    (D := fun s => j562 f (s,α x s))
    (HasDerivWithinAt.continuousOn hxs.2.2.1)
    (HasDerivWithinAt.continuousOn hys.2.2.1)
    (HasDerivWithinAt.continuousOn hxs.2.2.2.1)
    (hdα x hx') (hdα y hy) hdA
    (v := y-x) (K := K) (ε := (LD: ℝ)*(L: ℝ)^2*‖y-x‖^2)
    (by simp [hxs.1,hys.1,hxs.2.1])
    (fun s hs => (hM ⟨(s,α x s),⟨Ico_subset_Icc_self hs,hxs.2.2.2.2 s (Ico_subset_Icc_self hs)⟩,rfl⟩).trans (Zz22 _ _))
    (fun s hs => ?_)
  · have hb' := hb t ht
    apply hb'.trans_eq
    rw [gronwallBound_of_K_ne_0 hK.ne']
    dsimp [C]
    ring_nf
  · have hTaylor := q458
      (convex_closedBall x₀ R)
      (fun z _ => (q267 (hf.of_le (by norm_num)) (Ico_subset_Icc_self hs) z).differentiableAt)
      (hLDslice s (Ico_subset_Icc_self hs)) (hxs.2.2.2.2 s (Ico_subset_Icc_self hs)) (hys.2.2.2.2 s (Ico_subset_Icc_self hs))
    apply hTaylor.trans
    have hn := (hLip s (Ico_subset_Icc_self hs)).norm_sub_le hy hx'
    have hsq: ‖α y s-α x s‖^2 ≤ ((L: ℝ)*‖y-x‖)^2 :=
      sq_le_sq₀ (Zz17 _) (Zz27 L.2 (Zz17 _)) |>.mpr hn
    calc
      _ ≤ (LD: ℝ)*((L: ℝ)*‖y-x‖)^2 := Zz7 hsq LD.2
      _ = _ := by ring
lemma q244 {f: ℝ × E → E}
    {x₀: E} {r R T: ℝ}
    (hf: Zz10 ℝ 1 f (Icc 0 T ×ˢ (univ: Set E))) {α: E → ℝ → E}
    (hinit: ∀ x ∈ closedBall x₀ r,α x 0 = x)
    (hder: ∀ x ∈ closedBall x₀ r,∀ t ∈ Icc 0 T,
      Zz15 (α x) (f (t,α x t)) (Icc 0 T) t)
    (hrange: ∀ x ∈ closedBall x₀ r,∀ t ∈ Icc 0 T,α x t ∈ closedBall x₀ R)
    {t: ℝ} (ht: t ∈ Icc 0 T): Set.InjOn (fun x => α x t) (closedBall x₀ r) := by
  obtain ⟨K,hK⟩ := (hf.mono (prod_mono Subset.rfl (subset_univ (closedBall x₀ R)))).exists_lipschitzOnWith
    (by norm_num) ((convex_Icc 0 T).prod (convex_closedBall x₀ R))
    (isCompact_Icc.prod (isCompact_closedBall x₀ R))
  have hKslice (s: ℝ) (hs: s ∈ Icc 0 T) :
      LipschitzOnWith K (fun x => f (s,x)) (closedBall x₀ R) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [Prod.dist_eq,dist_self,max_eq_right (dist_nonneg: 0 ≤ dist x y)]
      using hK.dist_le_mul (s,x) ⟨hs,hx⟩ (s,y) ⟨hs,hy⟩
  have hsub: Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hd (x: E) (hx: x ∈ closedBall x₀ r) (s: ℝ) (hs: s ∈ Ioc 0 t) :
      Zz15 (α x) (f (s,α x s)) (Iic s) s :=
    ((hder x hx s (hsub (Ioc_subset_Icc_self hs))).mono hsub).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLE_of_mem hs)
  intro x hx y hy heq
  have hu := ODE_solution_unique_of_mem_Icc_left
    (v := fun s x => f (s,x)) (s := fun _ => closedBall x₀ R)
    (fun s hs => hKslice s (hsub (Ioc_subset_Icc_self hs)))
    ((HasDerivWithinAt.continuousOn (hder x hx)).mono hsub) (hd x hx)
    (fun s hs => hrange x hx s (hsub (Ioc_subset_Icc_self hs)))
    ((HasDerivWithinAt.continuousOn (hder y hy)).mono hsub) (hd y hy)
    (fun s hs => hrange y hy s (hsub (Ioc_subset_Icc_self hs))) heq (show 0 ∈ Icc 0 t from ⟨le_rfl,ht.1⟩)
  simpa [hinit x hx,hinit y hy] using hu
lemma q213 {f: ℝ × E → E} {T L: ℝ}
    (hT: 0 < T) (hL: 0 ≤ L)
    (hf: Zz10 ℝ 2 f (Icc 0 T ×ˢ (univ: Set E)))
    (hb: ∀ t ∈ Icc 0 T,∀ x,‖f (t,x)‖ ≤ L) (x₀: E) :
    ∃ α: E → ℝ → E,∃ A: E → ℝ → (E →L[ℝ] E),∃ L': ℝ≥0,
      (∀ x ∈ closedBall x₀ (1/2: ℝ),α x 0 = x ∧ A x 0 = ContinuousLinearMap.id ℝ E ∧
        (∀ t ∈ Icc 0 T,Zz15 (α x) (f (t,α x t)) (Icc 0 T) t) ∧
        (∀ t ∈ Icc 0 T,Zz15 (A x)
          ((j562 f (t,α x t)).comp (A x t)) (Icc 0 T) t) ∧
        ∀ t ∈ Icc 0 T,α x t ∈ closedBall x₀ (L*T+1/2)) ∧
      ∀ t ∈ Icc 0 T,LipschitzOnWith L' (α · t) (closedBall x₀ (1/2: ℝ)) ∧
        LipschitzOnWith L' (A · t) (closedBall x₀ (1/2: ℝ)) := by
  let χ: ContDiffBump x₀ := ⟨L*T+1,L*T+2,by positivity,by linarith⟩
  let g: ℝ × E → E := fun z => χ z.2 • f z
  have hg: Zz10 ℝ 2 g (Icc 0 T ×ˢ (univ: Set E)) :=
    (χ.contDiff.comp Zz14).contDiffOn.smul hf
  have hgb (t: ℝ) (ht: t ∈ Icc 0 T) (x: E): ‖g (t,x)‖ ≤ L := by
    change ‖χ x • f (t,x)‖ ≤ L
    rw [norm_smul,Real.norm_of_nonneg χ.nonneg]
    exact (mul_le_of_le_one_left (Zz17 _) χ.le_one).trans (hb t ht x)
  obtain ⟨K,hK⟩ := (isCompact_Icc.prod (isCompact_closedBall x₀ χ.rOut)).bddAbove_image
    ((q57 hT hg).continuousOn.mono
      (prod_mono Subset.rfl (subset_univ _))).norm
  have hd (t: ℝ) (ht: t ∈ Icc 0 T) (x: E): ‖j562 g (t,x)‖ ≤ max 0 K := by
    by_cases hx: x ∈ closedBall x₀ χ.rOut
    · exact (hK ⟨(t,x),⟨ht,hx⟩,rfl⟩).trans (Zz22 _ _)
    have he: (fun y => g (t,y)) =ᶠ[𝓝 x] 0 := by
      have hn: x ∉ tsupport (χ: E → ℝ) := by rwa [χ.tsupport_eq]
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
      change χ y • f (t,y) = 0
      simp only [hy,Pi.zero_apply,zero_smul]
    have hzero: j562 g (t,x) = 0 := by
      change fderiv ℝ (fun y => g (t,y)) x = 0
      rw [he.fderiv_eq]
      simp
    rw [hzero,norm_zero]
    exact le_max_left _ _
  obtain ⟨α,A,L',hsol,hLip⟩ := q222 hT hL
    (le_max_left 0 K) hg hgb hd x₀
  have hlocal {x: E} (hx: x ∈ closedBall x₀ (1/2: ℝ)) {t: ℝ} (ht: t ∈ Icc 0 T) :
      (fun y => g (t,y)) =ᶠ[𝓝 (α x t)] (fun y => f (t,y)) := by
    have hm: α x t ∈ ball x₀ χ.rIn := by
      have hh := (hsol x hx).2.2.2.2 t ht
      change dist (α x t) x₀ < L*T+1
      change dist (α x t) x₀ ≤ L*T+1/2 at hh
      linarith
    filter_upwards [χ.eventuallyEq_one_of_mem_ball hm] with y hy
    change χ y • f (t,y) = f (t,y)
    rw [hy]
    exact one_smul ℝ (f (t,y))
  refine ⟨α,A,L',?_,hLip⟩
  intro x hx
  have hh := hsol x hx
  refine ⟨hh.1,hh.2.1,?_,?_,hh.2.2.2.2⟩
  · intro t ht
    simpa only [(hlocal hx ht).eq_of_nhds] using hh.2.2.1 t ht
  · intro t ht
    have he: j562 g (t,α x t) = j562 f (t,α x t) :=
      (hlocal hx ht).fderiv_eq
    simpa only [he] using hh.2.2.2.1 t ht
lemma q214 {f: ℝ × E → E} {T L: ℝ}
    (hT: 0 < T) (hL: 0 ≤ L)
    (hf: Zz10 ℝ 2 f (Icc 0 T ×ˢ (univ: Set E)))
    (hb: ∀ t ∈ Icc 0 T,∀ x,‖f (t,x)‖ ≤ L)
    (hdiv: ∀ t ∈ Icc 0 T,∀ x,LinearMap.trace ℝ E (j562 f (t,x)).toLinearMap = 0)
    (x₀: E) :
    ∃ α: E → ℝ → E,∃ A: E → ℝ → (E →L[ℝ] E),
      (∀ x ∈ ball x₀ (1/2: ℝ),α x 0 = x ∧
        (∀ t ∈ Icc 0 T,Zz15 (α x) (f (t,α x t)) (Icc 0 T) t) ∧
        (∀ t ∈ Icc 0 T,Zz24 (fun y => α y t) (A x t) x) ∧
        (∀ t ∈ Icc 0 T,(A x t).det = 1) ∧
        ∀ t ∈ Ioo 0 T,HasStrictFDerivAt (fun z: ℝ × E => α z.2 z.1)
          ((ContinuousLinearMap.toSpanSingleton ℝ (f (t,α x t))).coprod (A x t)) (t,x)) ∧
      ∀ t ∈ Icc 0 T,Set.InjOn (fun x => α x t) (ball x₀ (1/2: ℝ)) := by
  obtain ⟨α,A,L',hsol,hLip⟩ := q213 hT hL hf hb x₀
  have hαc := q111 (fun x hx =>
    HasDerivWithinAt.continuousOn (hsol x hx).2.2.1) (fun t ht => (hLip t ht).1)
  have hAc := q111 (fun x hx =>
    HasDerivWithinAt.continuousOn (hsol x hx).2.2.2.1) (fun t ht => (hLip t ht).2)
  have hAd: ∀ t ∈ Icc 0 T,∀ x ∈ ball x₀ (1/2: ℝ),Zz24 (α · t) (A x t) x :=
    fun _ ht _ hx => q268 hT hf hsol (fun t ht => (hLip t ht).1) hx ht
  refine ⟨α,A,?_,?_⟩
  · intro x hx
    have hh := hsol x (ball_subset_closedBall hx)
    refine ⟨hh.1,hh.2.2.1,(fun t ht => hAd t ht x hx),?_,?_⟩
    · exact q153 hT.le
        (HasDerivWithinAt.continuousOn hh.2.2.2.1) hh.2.1
        (fun t ht => (hh.2.2.2.1 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
        (fun t ht => hdiv t (Ioo_subset_Icc_self ht) _)
    · intro t ht
      exact q269 hf.continuousOn
        (hαc.mono (Set.prod_mono Subset.rfl ball_subset_closedBall))
        (hAc.mono (Set.prod_mono Subset.rfl ball_subset_closedBall))
        (fun y hy => (hsol y (ball_subset_closedBall hy)).2.2.1) hAd ht hx
  · intro t ht
    exact (q244 (hf.of_le (by norm_num))
      (fun x hx => (hsol x hx).1) (fun x hx => (hsol x hx).2.2.1)
      (fun x hx => (hsol x hx).2.2.2.2) ht).mono ball_subset_closedBall
end WithinFlow
lemma q133 {E B: Field} {χ: Vec → ℝ} {T: ℝ}
    (hE: Zz10 ℝ 2 E (Icc 0 T ×ˢ (univ: Set Vec))) (hB: Zz10 ℝ 2 B (Icc 0 T ×ˢ (univ: Set Vec)))
    (hχ: Zz0 ℝ 2 χ) :
    Zz10 ℝ 2 (j176 E B χ) (Icc 0 T ×ˢ (univ: Set Phase)) := by
  have hx: Zz0 ℝ 2 (fun p: ℝ × Phase => (p.1,p.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp Zz14)
  have hm: MapsTo (fun p: ℝ × Phase => (p.1,p.2.1))
      (Icc 0 T ×ˢ (univ: Set Phase)) (Icc 0 T ×ˢ (univ: Set Vec)) := fun _ hp => ⟨hp.1,mem_univ _⟩
  have hu: Zz0 ℝ 2 (fun p: ℝ × Phase => velocity p.2.2) :=
    q96.comp (contDiff_snd.comp Zz14)
  exact hu.contDiffOn.prodMk
    ((hχ.comp (contDiff_fst.comp Zz14)).contDiffOn.smul
      ((hE.comp hx.contDiffOn hm).add
        (q63.contDiffOn.comp (hu.contDiffOn.prodMk (hB.comp hx.contDiffOn hm))
          (mapsTo_univ _ _))))
lemma q131 {E B: Field} {T: ℝ} (_hT: 0 ≤ T) {x₀: Vec}
    (hE: Zz19 E (Icc 0 T ×ˢ (univ: Set Vec))) (hB: Zz19 B (Icc 0 T ×ˢ (univ: Set Vec)))
    (χ: ContDiffBump x₀) :
    ∃ L: ℝ,0 ≤ L ∧ ∀ t ∈ Icc 0 T,∀ z,‖j176 E B χ (t,z)‖ ≤ L := by
  have hsub: Icc 0 T ×ˢ closedBall x₀ χ.rOut ⊆ (Icc 0 T ×ˢ (univ: Set Vec)) := fun _ hp => ⟨hp.1,mem_univ _⟩
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod (isCompact_closedBall x₀ χ.rOut)).bddAbove_image
    ((hE.norm.add hB.norm).mono hsub)
  refine ⟨max 1 M,(zero_le_one.trans (le_max_left _ _)),?_⟩
  intro t ht z
  rw [Prod.norm_def]
  apply max_le
  · exact (q359 z.2).le.trans (le_max_left _ _)
  change ‖χ z.1 • (E (t,z.1)+cross (velocity z.2) (B (t,z.1)))‖ ≤ max 1 M
  by_cases hχ: χ z.1 = 0
  · simp only [hχ,zero_smul,norm_zero]
    exact zero_le_one.trans (le_max_left _ _)
  have hz: z.1 ∈ closedBall x₀ χ.rOut := ball_subset_closedBall (by
    rw [← χ.support_eq]
    exact hχ)
  calc
    _ = χ z.1 * ‖E (t,z.1)+cross (velocity z.2) (B (t,z.1))‖ := by
      rw [norm_smul,Real.norm_of_nonneg χ.nonneg]
    _ ≤ ‖E (t,z.1)+cross (velocity z.2) (B (t,z.1))‖ :=
      mul_le_of_le_one_left (Zz17 _) χ.le_one
    _ ≤ ‖E (t,z.1)‖+‖B (t,z.1)‖ := by
      have hc: ‖cross (velocity z.2) (B (t,z.1))‖ ≤ ‖B (t,z.1)‖ :=
        (q341 (velocity z.2) (B (t,z.1))).trans
          (mul_le_of_le_one_left (Zz17 (B (t,z.1))) (q359 z.2).le)
      exact (norm_add_le (E (t,z.1)) (cross (velocity z.2) (B (t,z.1)))).trans
        (add_le_add le_rfl hc)
    _ ≤ M := hM ⟨(t,z.1),⟨ht,hz⟩,rfl⟩
    _ ≤ _ := Zz22 _ _
lemma q126 (a b: Vec) (c: ℝ): cross a (c • b) = c • cross a b := by
  ext i
  fin_cases i <;> simp [cross] <;> ring
lemma q132 (E B: Field) (χ: Vec → ℝ) (t: ℝ) :
    (fun z => j176 E B χ (t,z)) =
      j406 (fun x => χ x • E (t,x)) (fun x => χ x • B (t,x)) := by
  ext z: 1
  simp only [j176,j406,q126,smul_add]
lemma q463 {E B: Field} {χ: Vec → ℝ} {T: ℝ}
    (hE: Zz10 ℝ 1 E (Icc 0 T ×ˢ (univ: Set Vec)))
    (hB: Zz10 ℝ 1 B (Icc 0 T ×ˢ (univ: Set Vec)))
    (hχ: Zz0 ℝ 1 χ) {t: ℝ} (ht: t ∈ Icc 0 T) (z: Phase) :
    LinearMap.trace ℝ Phase (j562 (j176 E B χ) (t,z)).toLinearMap = 0 := by
  rw [j562,q132]
  exact q465
    ((hχ.differentiable (by norm_num)).smul (fun x => (q267 hE ht x).differentiableAt))
    ((hχ.differentiable (by norm_num)).smul (fun x => (q267 hB ht x).differentiableAt)) z
lemma q215 {E B: Field} {T: ℝ} (hT: 0 < T)
    (hE: Zz10 ℝ 2 E (Icc 0 T ×ˢ (univ: Set Vec)))
    (hB: Zz10 ℝ 2 B (Icc 0 T ×ˢ (univ: Set Vec))) (z₀: Phase) :
    ∃ α: Phase → ℝ → Phase,∃ A: Phase → ℝ → (Phase →L[ℝ] Phase),
      (∀ z ∈ ball z₀ (1/2: ℝ),α z 0 = z ∧
        (∀ t ∈ Icc 0 T,Zz15 (α z) (j400 E B (t,α z t)) (Icc 0 T) t) ∧
        (∀ t ∈ Icc 0 T,Zz24 (fun y => α y t) (A z t) z) ∧
        (∀ t ∈ Icc 0 T,(A z t).det = 1) ∧
        ∀ t ∈ Ioo 0 T,HasStrictFDerivAt (fun p: ℝ × Phase => α p.2 p.1)
          ((ContinuousLinearMap.toSpanSingleton ℝ (j400 E B (t,α z t))).coprod (A z t)) (t,z)) ∧
      ∀ t ∈ Icc 0 T,Set.InjOn (fun z => α z t) (ball z₀ (1/2: ℝ)) := by
  let χ: ContDiffBump z₀.1 := ⟨T+1,T+2,by linarith,by linarith⟩
  obtain ⟨L,hL,hbound⟩ := q131 hT.le hE.continuousOn hB.continuousOn χ
  obtain ⟨α,A,hsol,hinj⟩ := q214 hT hL
    (q133 hE hB χ.contDiff) hbound
    (fun _ ht z => q463 (hE.of_le (by norm_num)) (hB.of_le (by norm_num)) χ.contDiff ht z) z₀
  have hX {z: Phase} (hz: z ∈ ball z₀ (1/2: ℝ)) :
      LipschitzOnWith 1 (fun t => (α z t).1) (Icc 0 T) := by
    apply (convex_Icc 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t ht => ((hsol z hz).2.1 t ht).fst)
    intro t _
    exact_mod_cast (q359 (α z t).2).le
  have hone {z: Phase} (hz: z ∈ ball z₀ (1/2: ℝ)) {t: ℝ} (ht: t ∈ Icc 0 T) :
      χ (α z t).1 = 1 := by
    apply χ.one_of_mem_closedBall
    have hh := (hX hz).dist_le_mul t ht 0 (show 0 ∈ Icc 0 T from ⟨le_rfl,hT.le⟩)
    simp only [(hsol z hz).1,NNReal.coe_one,one_mul,Real.dist_eq,sub_zero,abs_of_nonneg ht.1] at hh
    have hz': dist z.1 z₀.1 < (1/2: ℝ) := (le_max_left _ _).trans_lt hz
    change dist (α z t).1 z₀.1 ≤ T+1
    exact (dist_triangle _ z.1 _).trans (add_le_add hh hz'.le) |>.trans (by linarith [ht.2])
  have heq {z: Phase} (hz: z ∈ ball z₀ (1/2: ℝ)) {t: ℝ} (ht: t ∈ Icc 0 T) :
      j176 E B χ (t,α z t) = j400 E B (t,α z t) := by
    simp only [j176,j400,j406,hone hz ht,one_smul]
  refine ⟨α,A,?_,hinj⟩
  intro z hz
  refine ⟨(hsol z hz).1,?_,(hsol z hz).2.2.1,(hsol z hz).2.2.2.1,?_⟩
  · intro t ht
    simpa only [heq hz ht] using (hsol z hz).2.1 t ht
  · intro t ht
    simpa only [heq hz (Ioo_subset_Icc_self ht)] using (hsol z hz).2.2.2.2 t ht
open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology ContDiff RealInnerProductSpace
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open scoped Topology ContDiff NNReal
open Set MeasureTheory
open Set MeasureTheory Filter
open scoped Topology ContDiff
open Set MeasureTheory Metric Filter ODE
open Set MeasureTheory Filter Metric ODE
open scoped Topology NNReal ContDiff
section SlabUniqueness
variable {E: Type*} [Zz1 E] [Zz6 ℝ E] [FiniteDimensional ℝ E]
lemma q208 {f: ℝ × E → E} {α β: ℝ → E} {T t₀: ℝ}
    (hf: Zz10 ℝ 1 f (Icc 0 T ×ˢ (univ: Set E)))
    (hα: ∀ t ∈ Icc 0 T,Zz15 α (f (t,α t)) (Icc 0 T) t)
    (hβ: ∀ t ∈ Icc 0 T,Zz15 β (f (t,β t)) (Icc 0 T) t)
    (ht₀: t₀ ∈ Icc 0 T) (hinit: α t₀ = β t₀): EqOn α β (Icc 0 T) := by
  have hαc := HasDerivWithinAt.continuousOn hα
  have hβc := HasDerivWithinAt.continuousOn hβ
  obtain ⟨R,hR⟩ := isCompact_Icc.bddAbove_image (hαc.norm.add hβc.norm)
  have hαR (t: ℝ) (ht: t ∈ Icc 0 T): α t ∈ closedBall (0: E) R := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using (le_add_of_nonneg_right (Zz17 (β t))).trans (hR ⟨t,ht,rfl⟩)
  have hβR (t: ℝ) (ht: t ∈ Icc 0 T): β t ∈ closedBall (0: E) R := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using (le_add_of_nonneg_left (Zz17 (α t))).trans (hR ⟨t,ht,rfl⟩)
  obtain ⟨K,hK⟩ := (hf.mono (prod_mono Subset.rfl (subset_univ (closedBall (0: E) R)))).exists_lipschitzOnWith
    (by norm_num) ((convex_Icc 0 T).prod (convex_closedBall (0: E) R))
    (isCompact_Icc.prod (isCompact_closedBall (0: E) R))
  have hKslice (t: ℝ) (ht: t ∈ Icc 0 T) :
      LipschitzOnWith K (fun x => f (t,x)) (closedBall (0: E) R) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [Prod.dist_eq,dist_self,max_eq_right (dist_nonneg: 0 ≤ dist x y)]
      using hK.dist_le_mul (t,x) ⟨ht,hx⟩ (t,y) ⟨ht,hy⟩
  have hl: Icc 0 t₀ ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht₀.2
  have hr: Icc t₀ T ⊆ Icc 0 T := Icc_subset_Icc ht₀.1 le_rfl
  have hleft: EqOn α β (Icc 0 t₀) :=
    ODE_solution_unique_of_mem_Icc_left (v := fun t x => f (t,x)) (s := fun _ => closedBall (0: E) R)
      (fun t ht => hKslice t (hl (Ioc_subset_Icc_self ht))) (hαc.mono hl)
      (fun t ht => ((hα t (hl (Ioc_subset_Icc_self ht))).mono hl).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem ht))
      (fun t ht => hαR t (hl (Ioc_subset_Icc_self ht))) (hβc.mono hl)
      (fun t ht => ((hβ t (hl (Ioc_subset_Icc_self ht))).mono hl).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem ht))
      (fun t ht => hβR t (hl (Ioc_subset_Icc_self ht))) hinit
  have hright: EqOn α β (Icc t₀ T) :=
    ODE_solution_unique_of_mem_Icc_right (v := fun t x => f (t,x)) (s := fun _ => closedBall (0: E) R)
      (fun t ht => hKslice t (hr (Ico_subset_Icc_self ht))) (hαc.mono hr)
      (fun t ht => ((hα t (hr (Ico_subset_Icc_self ht))).mono hr).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht => hαR t (hr (Ico_subset_Icc_self ht))) (hβc.mono hr)
      (fun t ht => ((hβ t (hr (Ico_subset_Icc_self ht))).mono hr).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht => hβR t (hr (Ico_subset_Icc_self ht))) hinit
  intro t ht
  rcases le_total t t₀ with h | h
  · exact hleft ⟨ht.1,h⟩
  · exact hright ⟨h,ht.2⟩
end SlabUniqueness
lemma q52 {E B: Field} {T: ℝ} {k: ℕ∞ω}
    (hE: Zz10 ℝ k E (Icc 0 T ×ˢ (univ: Set Vec)))
    (hB: Zz10 ℝ k B (Icc 0 T ×ˢ (univ: Set Vec))) :
    Zz10 ℝ k (j400 E B) (Icc 0 T ×ˢ (univ: Set Phase)) := by
  have hx: Zz0 ℝ k (fun z: ℝ × Phase => (z.1,z.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp Zz14)
  have hm: MapsTo (fun z: ℝ × Phase => (z.1,z.2.1))
      (Icc 0 T ×ˢ (univ: Set Phase)) (Icc 0 T ×ˢ (univ: Set Vec)) := fun _ h => ⟨h.1,mem_univ _⟩
  have hu: Zz0 ℝ k (fun z: ℝ × Phase => velocity z.2.2) :=
    q96.comp (contDiff_snd.comp Zz14)
  exact hu.contDiffOn.prodMk ((hE.comp hx.contDiffOn hm).add
    (q63.contDiffOn.comp (hu.contDiffOn.prodMk (hB.comp hx.contDiffOn hm)) (mapsTo_univ _ _)))
lemma q217 {E B: Field} {T t₀: ℝ} (hT: 0 ≤ T)
    (ht₀: t₀ ∈ Icc 0 T) (hE: Zz10 ℝ 2 E (Icc 0 T ×ˢ (univ: Set Vec)))
    (hB: Zz10 ℝ 2 B (Icc 0 T ×ˢ (univ: Set Vec))) (z₀: Phase) :
    ∃ α: ℝ → Phase,α t₀=z₀ ∧
      ∀ t ∈ Icc 0 T,Zz15 α (j400 E B (t,α t)) (Icc 0 T) t := by
  let χ: ContDiffBump z₀.1 := ⟨T+1,T+2,by linarith,by linarith⟩
  obtain ⟨L,hL,hbound⟩ := q131 hT hE.continuousOn hB.continuousOn χ
  obtain ⟨α,hα₀,hα⟩ := q211 hT ht₀ hL
    ((q133 hE hB χ.contDiff).of_le (by norm_num)) hbound z₀
  have hX: ∀ t ∈ Icc 0 T,Zz15 (fun r => (α r).1)
      (velocity (α t).2) (Icc 0 T) t := fun t ht => (hα t ht).fst
  have hLip: LipschitzOnWith 1 (fun r => (α r).1) (Icc 0 T) :=
    (convex_Icc 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hX
      (fun t _ => by exact_mod_cast (q359 (α t).2).le)
  have hone: ∀ t ∈ Icc 0 T,χ (α t).1=1 := by
    intro t ht
    apply χ.one_of_mem_closedBall
    have hdist := hLip.dist_le_mul t ht t₀ ht₀
    simp only [hα₀,NNReal.coe_one,one_mul] at hdist
    change dist (α t).1 z₀.1 ≤ T+1
    have hd: dist t t₀ ≤ T := by
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith [ht.1,ht.2,ht₀.1,ht₀.2]
    linarith
  refine ⟨α,hα₀,?_⟩
  intro t ht
  simpa only [j176,j400,j406,hone t ht,one_smul] using hα t ht
lemma q216 {E B: Field} {T: ℝ} (hT: 0 < T)
    (hE: Zz10 ℝ 2 E (Icc 0 T ×ˢ (univ: Set Vec)))
    (hB: Zz10 ℝ 2 B (Icc 0 T ×ˢ (univ: Set Vec))) :
    ∃ α: Phase → ℝ → Phase,∃ A: Phase → ℝ → (Phase →L[ℝ] Phase),
      (∀ z,α z 0 = z ∧
        (∀ t ∈ Icc 0 T,Zz15 (α z) (j400 E B (t,α z t)) (Icc 0 T) t) ∧
        (∀ t ∈ Icc 0 T,Zz24 (α · t) (A z t) z) ∧
        (∀ t ∈ Icc 0 T,(A z t).det = 1) ∧
        ∀ t ∈ Ioo 0 T,HasStrictFDerivAt (fun p: ℝ × Phase => α p.2 p.1)
          ((ContinuousLinearMap.toSpanSingleton ℝ (j400 E B (t,α z t))).coprod (A z t)) (t,z)) ∧
      ∀ t ∈ Icc 0 T,Function.Bijective (α · t) := by
  choose β D hβ _ using fun z₀ => q215 hT hE hB z₀
  let α: Phase → ℝ → Phase := fun z => β z z
  let A: Phase → ℝ → (Phase →L[ℝ] Phase) := fun z => D z z
  have hmem (z: Phase): z ∈ ball z (1/2: ℝ) := mem_ball_self (by norm_num)
  have hinit (z: Phase): α z 0 = z := (hβ z z (hmem z)).1
  have hder (z: Phase): ∀ t ∈ Icc 0 T,
      Zz15 (α z) (j400 E B (t,α z t)) (Icc 0 T) t := (hβ z z (hmem z)).2.1
  have hf: Zz10 ℝ 1 (j400 E B) (Icc 0 T ×ˢ (univ: Set Phase)) :=
    q52 (hE.of_le (by norm_num)) (hB.of_le (by norm_num))
  have heq (x y: Phase) (hy: y ∈ ball x (1/2: ℝ)): EqOn (α y) (β x y) (Icc 0 T) :=
    q208 hf (hder y) (hβ x y hy).2.1 ⟨le_rfl,hT.le⟩
      ((hinit y).trans (hβ x y hy).1.symm)
  refine ⟨α,A,?_,?_⟩
  · intro z
    refine ⟨hinit z,hder z,?_,(hβ z z (hmem z)).2.2.2.1,?_⟩
    · intro t ht
      apply ((hβ z z (hmem z)).2.2.1 t ht).congr_of_eventuallyEq
      filter_upwards [isOpen_ball.mem_nhds (hmem z)] with y hy
      exact heq z y hy ht
    · intro t ht
      have hh := (hβ z z (hmem z)).2.2.2.2 t ht
      change HasStrictFDerivAt (fun p: ℝ × Phase => α p.2 p.1) _ (t,z)
      apply hh.congr_of_eventuallyEq
      filter_upwards [(isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨ht,hmem z⟩] with p hp
      exact (heq z p.2 hp.2 (Ioo_subset_Icc_self hp.1)).symm
  · intro t ht
    constructor
    · intro x y he
      have hh := q208 hf (hder x) (hder y) ht he ⟨le_rfl,hT.le⟩
      simpa only [hinit] using hh
    · intro y
      obtain ⟨γ,hγ₀,hγ⟩ := q217 hT.le ht hE hB y
      refine ⟨γ 0,?_⟩
      exact (q208 hf (hder (γ 0)) hγ ⟨le_rfl,hT.le⟩ (hinit (γ 0)) ht).trans hγ₀
open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology ContDiff RealInnerProductSpace
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open scoped Topology ContDiff NNReal
open Set MeasureTheory
open Set MeasureTheory Filter
open scoped Topology ContDiff
open Set MeasureTheory Metric Filter ODE
open Set MeasureTheory Filter Metric ODE
open Set MeasureTheory Filter Metric
open scoped Topology NNReal ContDiff
section
variable {E: Type*} [Zz1 E] [Zz6 ℝ E] [FiniteDimensional ℝ E]
def j596 (v: E) (A: E →L[ℝ] E): (ℝ × E) →L[ℝ] (ℝ × E) :=
  (ContinuousLinearMap.fst ℝ ℝ E).prod
    ((ContinuousLinearMap.toSpanSingleton ℝ v).coprod A)
lemma q460 (v: E) (A: E →L[ℝ] E) :
    (j596 v A).det = A.det := by
  have hh := q152 (j596 v A).toLinearMap (by apply LinearMap.ext; intro p; rfl)
  have he: (LinearMap.snd ℝ ℝ E).comp ((j596 v A).toLinearMap.comp (LinearMap.inr ℝ ℝ E)) = A.toLinearMap := by
    ext x
    simp [j596]
  rwa [he] at hh
lemma q307 {v: E} {A: E →L[ℝ] E} (hA: A.det = 1) :
    ∃ e: (ℝ × E) ≃L[ℝ] (ℝ × E),∃ D: E →L[ℝ] E,
      (e: (ℝ × E) →L[ℝ] (ℝ × E)) = j596 v A ∧ D.det = 1 ∧
      (ContinuousLinearMap.snd ℝ ℝ E).comp (e.symm: (ℝ × E) →L[ℝ] (ℝ × E)) =
        (ContinuousLinearMap.toSpanSingleton ℝ (-D v)).coprod D := by
  have hdet: (j596 v A).toLinearMap.det = 1 := (q460 v A).trans hA
  have hunit: IsUnit (j596 v A).toLinearMap.det := hdet.symm ▸ isUnit_one
  let e: (ℝ × E) ≃L[ℝ] (ℝ × E) := (LinearMap.equivOfIsUnitDet hunit).toContinuousLinearEquiv
  have he: (e: (ℝ × E) →L[ℝ] (ℝ × E)) = j596 v A := by
    apply ContinuousLinearMap.ext
    intro z
    exact LinearMap.congr_fun (LinearMap.coe_equivOfIsUnitDet hunit) z
  have happ (z: ℝ × E): e z = (z.1,z.1 • v+A z.2) := by
    rw [← ContinuousLinearEquiv.coe_coe,he]
    rfl
  have hfst (z: ℝ × E): (e.symm z).1 = z.1 := by
    have hh := congrArg Prod.fst (e.apply_symm_apply z)
    simpa only [happ] using hh
  let D: E →L[ℝ] E := (ContinuousLinearMap.snd ℝ ℝ E).comp
    ((e.symm: (ℝ × E) →L[ℝ] (ℝ × E)).comp (ContinuousLinearMap.inr ℝ ℝ E))
  have hD: D.det = 1 := by
    have hh := q152 (e.symm: (ℝ × E) →L[ℝ] (ℝ × E)).toLinearMap (by apply LinearMap.ext; intro z; exact hfst z)
    change (e.symm: (ℝ × E) →L[ℝ] (ℝ × E)).det = D.det at hh
    rw [ContinuousLinearEquiv.det_coe_symm,he,q460,hA,inv_one] at hh
    exact hh.symm
  have hi: e.symm (1,v) = (1,0) := by
    apply e.injective
    simp only [e.apply_symm_apply,happ,one_smul,map_zero,add_zero]
  refine ⟨e,D,he,hD,?_⟩
  apply ContinuousLinearMap.ext
  intro p
  change (e.symm p).2 = p.1 • (-D v)+D p.2
  have hp: p = p.1 • (1,v)+(0,p.2-p.1 • v) := by
    ext <;> simp
  calc
    (e.symm p).2 = (e.symm (p.1 • (1,v)+(0,p.2-p.1 • v))).2 := congrArg (fun z => (e.symm z).2) hp
    _ = D (p.2-p.1 • v) := by
      rw [map_add,map_smul,hi]
      change p.1 • (0: E)+(e.symm (0,p.2-p.1 • v)).2 = D (p.2-p.1 • v)
      rw [smul_zero,zero_add]
      rfl
    _ = p.1 • (-D v)+D p.2 := by simp only [map_sub,map_smul,smul_neg]; abel
omit [FiniteDimensional ℝ E] in
def j384 (α: E → ℝ → E) (z: ℝ × E): E := Function.invFun (α · z.1) z.2
end
open Set MeasureTheory Filter
open scoped Topology ContDiff
open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology ContDiff RealInnerProductSpace
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open scoped Topology ContDiff NNReal
open Set MeasureTheory
open Set MeasureTheory Metric Filter ODE
open Set MeasureTheory Filter Metric ODE
open Set MeasureTheory Filter Metric
open scoped Topology NNReal ContDiff
open Set MeasureTheory Filter
open scoped Topology ContDiff
section HaarFlow
variable {E: Type*} [Zz1 E] [Zz6 ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
end HaarFlow
structure j15 (E B: Field) (T: ℝ) where
  flow: Phase → ℝ → Phase
  differential: Phase → ℝ → (Phase →L[ℝ] Phase)
  initial: ∀ z,flow z 0 = z
  ode: ∀ z t,t ∈ Icc 0 T →
    Zz15 (flow z) (j400 E B (t,flow z t)) (Icc 0 T) t
  label: ∀ z t,t ∈ Icc 0 T → Zz24 (flow · t) (differential z t) z
  det_one: ∀ z t,t ∈ Icc 0 T → (differential z t).det=1
  joint: ∀ z t,t ∈ Ioo 0 T → HasStrictFDerivAt (fun p: ℝ × Phase => flow p.2 p.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ (j400 E B (t,flow z t))).coprod
        (differential z t)) (t,z)
  bijective: ∀ t,t ∈ Icc 0 T → Function.Bijective (flow · t)
lemma q218 {E B: Field} {T: ℝ} (hT: 0 < T)
    (hE: Zz10 ℝ 2 E (Icc 0 T ×ˢ (univ: Set Vec)))
    (hB: Zz10 ℝ 2 B (Icc 0 T ×ˢ (univ: Set Vec))) :
    Nonempty (j15 E B T) := by
  obtain ⟨α,A,hα,hbij⟩ := q216 hT hE hB
  exact ⟨⟨α,A,fun z => (hα z).1,fun z => (hα z).2.1,fun z => (hα z).2.2.1,
    fun z => (hα z).2.2.2.1,fun z => (hα z).2.2.2.2,hbij⟩⟩
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal
lemma j15.inversePhase_flow {E B: Field} {T s: ℝ} (F: j15 E B T)
    (hs: s ∈ Icc 0 T) (z: Phase): j384 F.flow (s,F.flow z s) = z :=
  Function.leftInverse_invFun (F.bijective s hs).1 z
lemma j15.flow_inversePhase {E B: Field} {T s: ℝ} (F: j15 E B T)
    (hs: s ∈ Icc 0 T) (z: Phase): F.flow (j384 F.flow (s,z)) s = z :=
  Function.invFun_eq ((F.bijective s hs).2 z)
open Set MeasureTheory Filter
open scoped Topology ContDiff
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
section
open MeasureTheory Set
open scoped ContDiff
namespace RVM
open scoped Topology
lemma q148 {W: Type*} [Zz1 W] [Zz6 ℝ W]
    {G: ℝ × Vec → W} {t: ℝ} {x: Vec} (hG: Zz8 ℝ G (t,x)) :
    deriv (fun r => G (r,x)) t = fderiv ℝ G (t,x) (1,0) :=
  (hG.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).deriv
lemma q441 {G: ℝ × Vec → ℝ} {t: ℝ} {x: Vec}
    (hG: Zz8 ℝ G (t,x)) (i: Fin 3) :
    j565 (fun y => G (t,y)) x i = fderiv ℝ G (t,x) (0,basis i) := by
  exact congrArg (fun L: Vec →L[ℝ] ℝ => L (basis i))
    (hG.hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))).fderiv
lemma q108
    {H W: Type*} [TopologicalSpace H]
    [Zz1 W] [Zz6 ℝ W] [CompleteSpace W]
    {U: Set H} {K: Set Vec} {F: H × Vec → W}
    (hK: IsCompact K) (hF: Zz19 F (U ×ˢ univ))
    (hzero: ∀ x ∈ U,∀ v ∉ K,F (x,v) = 0) :
    Zz19 (fun x => ∫ v: Vec,F (x,v)) U := by
  have h := continuousOn_convolution_right_with_param_comp
    (μ := (volume: Measure Vec)) (ContinuousLinearMap.lsmul ℝ ℝ: ℝ →L[ℝ] W →L[ℝ] W)
    (v := fun _: H => (0: Vec)) continuousOn_const (g := fun x v => F (x,v))
    hK (fun x v hx hv => hzero x hx v hv) (locallyIntegrable_const (1: ℝ)) hF
  have hn (x: H): convolution (fun _: Vec => (1: ℝ)) (fun v => F (x,v))
      (ContinuousLinearMap.lsmul ℝ ℝ) volume 0 = ∫ v: Vec,F (x,v) := by
    simp only [convolution_def,zero_sub,ContinuousLinearMap.lsmul_apply,one_smul]
    exact integral_neg_eq_self (fun v: Vec => F (x,v)) volume
  simpa only [hn] using h
lemma q299 {F: Vec → Vec} {g: Vec → ℝ}
    (hF: Zz0 ℝ 1 F) (hg: Zz0 ℝ 1 g) (hc: Zz16 g) :
    (∫ x,g x * divergence F x) = -(∫ x,fderiv ℝ g x (F x)) := by
  have hFi (i: Fin 3): Zz0 ℝ 1 (fun x => F x i) :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _: Fin 3 => ℝ) i).contDiff.comp hF
  have hI (i: Fin 3): Integrable (fun x => g x * j565 (fun y => F y i) x i) :=
    (hg.continuous.mul (((hFi i).continuous_fderiv (by simp)).clm_apply Zz4)).integrable_of_hasCompactSupport hc.mul_right
  have hJ (i: Fin 3): Integrable (fun x => F x i * j565 g x i) :=
    ((hFi i).continuous.mul ((hg.continuous_fderiv (by simp)).clm_apply Zz4)).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ (basis i)).mul_left
  simp only [divergence,Finset.mul_sum]
  conv_rhs => enter [1,2,x]; rw [q18]
  change (∫ x,∑ i: Fin 3,g x * j565 (fun y => F y i) x i) =
    -(∫ x,∑ i: Fin 3,F x i * j565 g x i)
  rw [integral_finsetSum _ (fun i _ => hI i),integral_finsetSum _ (fun i _ => hJ i)]
  simp_rw [mul_comm (g _) (j565 _ _ _)]
  have he (i: Fin 3): (∫ x,j565 (fun y => F y i) x i * g x) =
      -(∫ x,F x i * j565 g x i) := by
    have hh := q300 (hFi i) hg hc i
    linarith
  simp only [he,Finset.sum_neg_distrib]
end RVM
end
open MeasureTheory Set
open scoped ContDiff
open Filter Set
open scoped Topology
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace RVM
lemma q114 {F: Vec → Vec} (hF: Zz0 ℝ 1 F) :
    Zz9 (divergence F) := by
  unfold divergence j565
  apply continuous_finsetSum
  intro i _
  have hi: Zz0 ℝ 1 (fun x => F x i) :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _: Fin 3 => ℝ) i).contDiff.comp hF
  exact (hi.continuous_fderiv (by simp)).clm_apply Zz4
def j17 (f: Particle): Prop :=
  Zz10 ℝ 1 f j466 ∧
    CompactOnFiniteHorizons ⟨f,0,0⟩
lemma j17.local_data {f: Particle} (hf: j17 f)
    {t: ℝ} (ht: 0 < t) (x: Vec) :
    ∃ (U: Set (ℝ × Vec)) (K: Set Vec),
      IsOpen U ∧ IsCompact K ∧ (t,x) ∈ U ∧
      Zz10 ℝ 1 (j463 f) (U ×ˢ univ) ∧
      ∀ p ∈ U,∀ v ∉ K,j463 f (p,v) = 0 :=
  q368 (s := ⟨f,0,0⟩) x hf.1 hf.2 ht
lemma j17.slice {f: Particle} (hf: j17 f)
    {t: ℝ} (ht: 0 ≤ t) (x: Vec) :
    Zz0 ℝ 1 (fun v: Vec => f (t,x,v)) ∧ Zz16 (fun v: Vec => f (t,x,v)) := by
  constructor
  · apply contDiffOn_univ.mp
    exact hf.1.comp (contDiff_const.prodMk (contDiff_const.prodMk Zz23)).contDiffOn
      (fun _ _ => ht)
  · obtain ⟨K,hK,hz⟩ := hf.2 t ht
    apply q22 (hK.image Zz18)
    intro v hv
    by_contra hn
    exact hv ⟨(x,v),hz t ⟨ht,le_rfl⟩ (subset_tsupport _ hn),rfl⟩
lemma j17.moment_integrable {W: Type*} [Zz1 W] [Zz6 ℝ W]
    {f: Particle} (hf: j17 f) {w: Vec → W} (hw: Zz9 w)
    {t: ℝ} (ht: 0 ≤ t) (x: Vec) :
    Integrable (fun v: Vec => f (t,x,v) • w v) := by
  obtain ⟨hs,hc⟩ := hf.slice ht x
  exact (hs.continuous.smul hw).integrable_of_hasCompactSupport hc.smul_right
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
open MeasureTheory Set
open scoped ContDiff
open Filter Set
open scoped Topology
open Set MeasureTheory Filter
open scoped Topology ContDiff
open Set MeasureTheory Metric
open scoped Topology NNReal
namespace RVM
abbrev Sphere := sphere (0: Vec) 1
abbrev j575: Measure Sphere := (volume: Measure Vec).toSphere
lemma q302 {W: Type*} [Zz1 W] [Zz6 ℝ W]
    (f: ℝ → W) :
    (∫ r: Ioi (0: ℝ),f r ∂Measure.volumeIoiPow 2) = ∫ r in Ioi (0: ℝ),r^2 • f r := by
  simp only [Measure.volumeIoiPow,ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi (fun r => Real.toNNReal (r^2) • f r)]
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    change (r^2).toNNReal • f r = r^2 • f r
    rw [NNReal.smul_def,Real.coe_toNNReal _ (sq_nonneg r)]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal
lemma q286 {W: Type*} [Zz1 W] [Zz6 ℝ W]
    {f: Vec → W} (hf: Integrable f) :
    Integrable (fun p: Sphere × Ioi (0: ℝ) => f (p.2.1 • p.1.1))
      (j575.prod (Measure.volumeIoiPow 2)) := by
  have h := (volume: Measure Vec).measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb
    (Homeomorph.measurableEmbedding _)
    (g := fun p => f (((homeomorphUnitSphereProd Vec).symm p).1))
  simp only [Function.comp_def,Homeomorph.symm_apply_apply] at h
  have hi: Integrable (fun z: ({0}ᶜ: Set Vec) => f z.1) (volume.comap Subtype.val) := by
    exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hf.integrableOn
  have := h.mp hi
  simpa only [homeomorphUnitSphereProd_symm_apply_coe,finrank_euclideanSpace_fin,
    Nat.reduceSub] using this
lemma q301 {W: Type*} [Zz1 W] [Zz6 ℝ W]
    {f: Vec → W} (hf: Integrable f) :
    (∫ y: Vec,f y) = ∫ n: Sphere,∫ r in Ioi (0: ℝ),r^2 • f (r • n.1) ∂volume ∂j575 := by
  calc
    _ = ∫ z: ({0}ᶜ: Set Vec),f z.1 ∂volume.comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl f,restrict_compl_singleton]
    _ = ∫ p: Sphere × Ioi (0: ℝ),f (p.2.1 • p.1.1)
        ∂j575.prod (Measure.volumeIoiPow 2) := by
      have h := (volume: Measure Vec).measurePreserving_homeomorphUnitSphereProd.integral_comp
        (Homeomorph.measurableEmbedding _)
        (fun p => f (((homeomorphUnitSphereProd Vec).symm p).1))
      simpa only [Homeomorph.symm_apply_apply,homeomorphUnitSphereProd_symm_apply_coe,
        finrank_euclideanSpace_fin,Nat.reduceSub] using h
    _ = ∫ n: Sphere,∫ r: Ioi (0: ℝ),f (r.1 • n.1) ∂Measure.volumeIoiPow 2
        ∂j575 := integral_prod _ (q286 hf)
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun n => q302 (fun r => f (r • n.1)))
end RVM
open Set MeasureTheory Metric
open scoped Topology ContDiff
namespace RVM
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
open MeasureTheory Set
open scoped ContDiff
open Filter Set
open scoped Topology
open Set MeasureTheory Filter
open scoped Topology NNReal
open scoped Topology ContDiff
open Set MeasureTheory Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace RVM
def j56 (T ε: ℝ) (x₀: Vec) (p: ℝ × Vec): ℝ :=
  ((T-p.1)^2 - ‖p.2-x₀‖^2)/ε
def j61 (T ε: ℝ) (x₀: Vec) (p: ℝ × Vec): ℝ :=
  Real.smoothTransition (j56 T ε x₀ p)
lemma q61 (T ε: ℝ) (x₀: Vec) {k: ℕ∞} :
    Zz0 ℝ k (j56 T ε x₀) :=
  ((contDiff_const.sub Zz12).pow 2 |>.sub
    ((contDiff_snd.sub Zz5).norm_sq ℝ)).div_const ε
lemma q62 (T ε: ℝ) (x₀: Vec) {k: ℕ∞} :
    Zz0 ℝ k (j61 T ε x₀) :=
  Real.smoothTransition.contDiff.comp (q61 T ε x₀)
lemma q149 (u: ℝ): 0 ≤ deriv Real.smoothTransition u :=
  Real.smoothTransition.monotone.deriv_nonneg
lemma q151 {u: ℝ} (hu: u < 0) :
    deriv Real.smoothTransition u = 0 := by
  have he: Real.smoothTransition =ᶠ[𝓝 u] fun _ => (0: ℝ) := by
    filter_upwards [gt_mem_nhds hu] with v hv
    exact Real.smoothTransition.zero_of_nonpos hv.le
  rw [he.deriv_eq,deriv_const]
lemma q25 (T ε: ℝ) (x₀: Vec) (p v: ℝ × Vec) :
    fderiv ℝ (j56 T ε x₀) p v =
      (-2*(T-p.1)*v.1 - 2*⟪p.2-x₀,v.2⟫)/ε := by
  have hd := (((hasFDerivAt_const T p).sub (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).pow 2).sub
    (((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).sub (hasFDerivAt_const x₀ p)).norm_sq)
  have hh := hd.const_smul ε⁻¹
  have he: (fun y => ε⁻¹ • (((T-y.1)^2)-‖y.2-x₀‖^2)) = j56 T ε x₀ := by
    ext y
    simp [j56,div_eq_mul_inv,mul_comm]
  change Zz24 (fun y => ε⁻¹ • ((T-y.1)^2-‖y.2-x₀‖^2)) _ p at hh
  rw [he] at hh
  rw [hh.fderiv]
  simp [Zz25,div_eq_mul_inv,inner_sub_left]
  ring
lemma q29 (T ε: ℝ) (x₀: Vec) (p v: ℝ × Vec) :
    fderiv ℝ (j61 T ε x₀) p v =
      deriv Real.smoothTransition (j56 T ε x₀ p) *
        ((-2*(T-p.1)*v.1-2*⟪p.2-x₀,v.2⟫)/ε) := by
  have hθ := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
  have hg := (q61 T ε x₀ (k := 1)).differentiable (by simp)
  have hh := (hθ (j56 T ε x₀ p)).hasDerivAt.comp_hasFDerivAt p (hg p).hasFDerivAt
  change Zz24 (j61 T ε x₀) _ p at hh
  rw [hh.fderiv]
  simpa [Zz25] using congrArg
    (fun c: ℝ => deriv Real.smoothTransition (j56 T ε x₀ p) * c)
    (q25 T ε x₀ p v)
lemma q26 {T ε t: ℝ} (hε: 0 < ε) (ht: t ∈ Icc 0 T)
    {x x₀: Vec} (hx: x ∉ closedBall x₀ T): j56 T ε x₀ (t,x) < 0 := by
  have hr: T < ‖x-x₀‖ := by simpa [mem_closedBall,dist_eq_norm] using hx
  dsimp [j56]
  apply div_neg_of_neg_of_pos _ hε
  have hR: 0 ≤ T-t := sub_nonneg.mpr ht.2
  have he: T-t < ‖x-x₀‖ := lt_of_le_of_lt (sub_le_self _ ht.1) hr
  nlinarith [sq_lt_sq₀ hR (Zz17 (x-x₀)) |>.mpr he]
lemma q30 {T ε t: ℝ} (hε: 0 < ε) (ht: t ∈ Icc 0 T)
    {x x₀: Vec} (hx: x ∉ closedBall x₀ T): j61 T ε x₀ (t,x) = 0 :=
  Real.smoothTransition.zero_of_nonpos (q26 hε ht hx).le
def j74 (s: Solution) (T ε: ℝ) (x₀: Vec) (p: ℝ × Vec): ℝ :=
  (2/ε)*deriv Real.smoothTransition (j56 T ε x₀ p) *
    ((T-p.1)*j600 s p + ⟪p.2-x₀,j601 s p⟫)
lemma q150 {u: ℝ} (hu: 1 < u) :
    deriv Real.smoothTransition u = 0 := by
  have he: Real.smoothTransition =ᶠ[𝓝 u] fun _ => (1: ℝ) := by
    filter_upwards [lt_mem_nhds hu] with v hv
    exact Real.smoothTransition.one_of_one_le hv.le
  rw [he.deriv_eq,deriv_const]
def j480 (R ε r: ℝ): ℝ :=
  (2*r/ε)*deriv Real.smoothTransition ((R^2-r^2)/ε)
lemma q119 (R ε: ℝ): Zz9 (j480 R ε) := by
  have hθ := (Real.smoothTransition.contDiff (n := 2)).continuous_deriv (by simp)
  exact ((continuous_const.mul Zz20).div_const ε).mul
    (hθ.comp ((continuous_const.sub (continuous_id.pow 2)).div_const ε))
lemma q376 {ε r: ℝ} (hε: 0 < ε) (hr: 0 ≤ r) (R: ℝ) :
    0 ≤ j480 R ε r :=
  Zz27 (by positivity) (q149 _)
lemma q146 (R ε r: ℝ) :
    Zz21 (fun z => Real.smoothTransition ((R^2-z^2)/ε))
      (-j480 R ε r) r := by
  have hθ := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
  have hh := (hθ _).hasDerivAt.comp r
    (((hasDerivAt_const r (R^2)).sub ((hasDerivAt_id r).pow 2)).div_const ε)
  convert! hh using 1
  simp only [j480,Pi.sub_apply,id_eq,Pi.pow_apply,
    Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,zero_sub]
  ring
lemma q375 {R: ℝ} (hR: 0 ≤ R) (ε: ℝ) :
    (∫ r in 0..R,j480 R ε r) = Real.smoothTransition (R^2/ε) := by
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR
    (Real.smoothTransition.continuous.comp ((continuous_const.sub (continuous_id.pow 2)).div_const ε)).continuousOn
    (fun r _ => q146 R ε r)
    ((q119 R ε).neg.intervalIntegrable 0 R)
  rw [intervalIntegral.integral_neg] at hf
  simp only [Function.comp_def,Pi.sub_apply,Pi.pow_apply,id_eq,sub_self,zero_div,Real.smoothTransition.zero,zero_sub,zero_pow (by norm_num: 2 ≠ 0),sub_zero] at hf
  linarith
lemma q374 {R ε δ r: ℝ} (hR: 0 < R) (hε: 0 < ε)
    (hεδ: ε < R*δ) (hr: r ∈ Icc 0 R) (hfar: δ ≤ R-r) :
    j480 R ε r = 0 := by
  have ha: 1 < (R^2-r^2)/ε := by
    apply (lt_div_iff₀ hε).mpr
    have hh: ε < R*(R-r) := hεδ.trans_le (Zz7 hfar hR.le)
    nlinarith [Zz27 hr.1 (sub_nonneg.mpr hr.2)]
  simp [j480,q150 ha]
lemma q377 {R: ℝ} (hR: 0 < R) {F: ℝ → ℝ}
    (hF: Zz19 F (Icc 0 R)) :
    Filter.Tendsto (fun ε => ∫ r in 0..R,j480 R ε r * F r)
      (𝓝[>] (0: ℝ)) (𝓝 (F R)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨δ,hδ,hclose⟩ := (Metric.continuousWithinAt_iff.mp (hF R ⟨hR.le,le_rfl⟩))
    (η/2) (by positivity)
  have hev: ∀ᶠ ε: ℝ in 𝓝[>] (0: ℝ),0 < ε ∧ ε < min (R^2) (R*δ) := by
    apply Filter.eventually_of_mem (Ioo_mem_nhdsGT (by positivity: 0 < min (R^2) (R*δ)))
    intro ε hε
    exact hε
  filter_upwards [hev] with ε hε
  have hw: Zz19 (j480 R ε) (Icc 0 R) := (q119 R ε).continuousOn
  have hwI := (q119 R ε).intervalIntegrable (μ := volume) 0 R
  have hFI: IntervalIntegrable (fun r => j480 R ε r * F r) volume 0 R :=
    (hw.mul hF).intervalIntegrable_of_Icc (μ := volume) hR.le
  have hm: (∫ r in 0..R,j480 R ε r) = 1 := by
    rw [q375 hR.le]
    apply Real.smoothTransition.one_of_one_le
    exact (le_div_iff₀ hε.1).mpr (by simpa using (lt_of_lt_of_le hε.2 (min_le_left _ _)).le)
  have heq: (∫ r in 0..R,j480 R ε r * F r) - F R =
      ∫ r in 0..R,j480 R ε r * (F r-F R) := by
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub hFI (hwI.mul_const _),intervalIntegral.integral_mul_const,hm,one_mul]
  have hb: ‖∫ r in 0..R,j480 R ε r * (F r-F R)‖ ≤ η/2 := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le hR.le
      (g := fun r => j480 R ε r * (η/2)) (μ := volume)
      (ae_of_all _ (fun r hr => show ‖j480 R ε r * (F r-F R)‖ ≤
          j480 R ε r * (η/2) from by
        have hr': r ∈ Icc 0 R := ⟨hr.1.le,hr.2⟩
        have hp := q376 hε.1 hr'.1 R
        by_cases hd: δ ≤ R-r
        · rw [q374 hR hε.1 (lt_of_lt_of_le hε.2 (min_le_right _ _)) hr' hd]
          simp
        · have hd': dist r R < δ := by
            rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hr.2)]
            linarith
          have hc := hclose hr' hd'
          rw [Real.dist_eq] at hc
          simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg hp]
          exact Zz7 hc.le hp)) (hwI.mul_const _)
    simpa only [intervalIntegral.integral_mul_const,hm,one_mul] using hh
  rw [dist_eq_norm,heq]
  exact hb.trans_lt (by linarith)
lemma sphere_norm (n: Sphere): ‖n.1‖ = 1 := by
  simpa only [mem_sphere,dist_zero_right] using n.2
lemma q378 {R ε r: ℝ} (hR: 0 ≤ R) (hε: 0 < ε) (hr: R < r) :
    j480 R ε r = 0 := by
  have ha: (R^2-r^2)/ε < 0 := by
    apply div_neg_of_neg_of_pos _ hε
    nlinarith [sq_lt_sq₀ hR (hR.trans hr.le) |>.mpr hr]
  simp [j480,q151 ha]
lemma q373 {R ε: ℝ} (hR: 0 ≤ R) (hε: 0 < ε)
    (F: ℝ → ℝ) :
    (∫ r in Ioi 0,j480 R ε r * F r) =
      ∫ r in 0..R,j480 R ε r * F r := by
  rw [intervalIntegral.integral_of_le hR]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
  intro r hr
  have hrr: R < r := by
    by_contra hn
    exact hr.2 ⟨hr.1,not_lt.mp hn⟩
  rw [q378 hR hε hrr,zero_mul]
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
section
open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology ContDiff RealInnerProductSpace
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open Set MeasureTheory
open Set MeasureTheory Metric Filter ODE
open Set MeasureTheory Filter Metric ODE
open Set MeasureTheory Filter Metric
open scoped Topology NNReal ContDiff
open Set MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace NNReal
open scoped Topology ContDiff NNReal
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
lemma q115: Zz9 (fun p: Vec × Vec => dot p.1 p.2) := by
  simp only [dot_eq_inner]
  exact continuous_fst.inner Zz18
def j28 (R ε: ℝ) (x: Vec): ℝ :=
  Real.smoothTransition ((R^2-‖x‖^2)/ε)
lemma q59 (R ε: ℝ) {k: ℕ∞} :
    Zz0 ℝ k (j28 R ε) := by
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.norm_sq ℝ)).div_const ε)
lemma q3 (R ε: ℝ) (x h: Vec) :
    fderiv ℝ (j28 R ε) x h =
      -(2/ε)*deriv Real.smoothTransition ((R^2-‖x‖^2)/ε)*dot x h := by
  have hθ := (Real.smoothTransition.contDiff (n:=1)).differentiable (by simp)
  have hi := ((hasFDerivAt_const (R^2) x).sub ((hasFDerivAt_id x).norm_sq)).const_smul ε⁻¹
  have harg: (fun y: Vec => ε⁻¹ • (R^2-‖y‖^2)) =
      (fun y: Vec => (R^2-‖y‖^2)/ε) := by
    ext y
    simp [Zz25,div_eq_mul_inv,mul_comm]
  change Zz24 (fun y: Vec => ε⁻¹ • (R^2-‖y‖^2)) _ x at hi
  rw [harg] at hi
  have hh := (hθ _).hasDerivAt.comp_hasFDerivAt x hi
  change Zz24 (j28 R ε) _ x at hh
  rw [hh.fderiv]
  simp [Zz25,div_eq_mul_inv,← dot_eq_inner]
  ring
lemma q7 {R ε: ℝ} (hR: 0≤R) (hε: 0<ε) {x: Vec}
    (hx: x ∉ closedBall (0:Vec) R): j28 R ε x=0 := by
  have hh := q30 hε (show (0:ℝ) ∈ Icc 0 R from ⟨le_rfl,hR⟩) hx
  simpa only [j61,j56,j28,sub_zero] using hh
lemma q0 {R ε: ℝ} (hR: 0≤R) (hε: 0<ε) :
    Zz16 (j28 R ε) :=
  q22 (isCompact_closedBall (0:Vec) R) (fun _ hx => q7 hR hε hx)
lemma q6 {R: ℝ} {x: Vec} (hR: 0<R) :
    Tendsto (fun ε => j28 R ε x) (𝓝[>] (0:ℝ))
      (𝓝 ((ball (0:Vec) R).indicator (fun _ => (1:ℝ)) x)) := by
  by_cases hxr: ‖x‖<R
  · rw [indicator_of_mem (by simpa only [mem_ball_zero_iff] using hxr)]
    have hsq: 0<R^2-‖x‖^2 := by nlinarith [Zz17 x]
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT hsq] with ε hε
    symm
    apply Real.smoothTransition.one_of_one_le
    exact (le_div_iff₀ hε.1).mpr (by simpa using hε.2.le)
  · have hrx: R≤‖x‖ := le_of_not_gt hxr
    rw [indicator_of_notMem (by simpa only [mem_ball_zero_iff] using hxr)]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    symm
    apply Real.smoothTransition.zero_of_nonpos
    apply div_nonpos_of_nonpos_of_nonneg _ hε.le
    nlinarith [Zz17 x]
lemma q4 {R: ℝ} (hR: 0<R) {F: Vec → ℝ}
    (hF: Zz9 F) :
    Tendsto (fun ε => ∫ x,j28 R ε x * F x) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x in ball (0:Vec) R,F x)) := by
  have hh: Tendsto (fun ε => ∫ x,j28 R ε x * F x)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ x,(ball (0:Vec) R).indicator F x)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      ((closedBall (0:Vec) R).indicator (fun x => ‖F x‖))
    · exact Eventually.of_forall (fun ε => ((q59 R ε (k:=1)).continuous.mul hF).aestronglyMeasurable)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [] with x
      by_cases hx: x ∈ closedBall (0:Vec) R
      · rw [indicator_of_mem hx,norm_mul,j28,Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
        exact mul_le_of_le_one_left (Zz17 _) (Real.smoothTransition.le_one _)
      · rw [indicator_of_notMem hx,q7 hR.le hε hx,zero_mul,norm_zero]
    · exact (integrable_indicator_iff measurableSet_closedBall).mpr
        (hF.norm.continuousOn.integrableOn_compact (isCompact_closedBall (0:Vec) R))
    · filter_upwards [] with x
      have ht := (q6 (x:=x) hR).mul_const (F x)
      convert ht using 1
      by_cases hx: x ∈ ball (0:Vec) R <;> simp [hx]
  simpa only [integral_indicator measurableSet_ball] using hh
lemma q1 {R ε: ℝ} (hR: 0≤R) (hε: 0<ε)
    {F: Vec → Vec} (hF: Zz0 ℝ 1 F) :
    (∫ x,j28 R ε x * divergence F x) =
      ∫ x,(2/ε)*deriv Real.smoothTransition ((R^2-‖x‖^2)/ε)*dot x (F x) := by
  rw [q299 hF (q59 R ε) (q0 hR hε),← integral_neg]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [q3]
  ring
lemma q8 {R ε: ℝ} (hR: 0≤R) (hε: 0<ε)
    {F: Vec → Vec} (hF: Zz0 ℝ 1 F) :
    (∫ x: Vec,(2/ε)*deriv Real.smoothTransition ((R^2-‖x‖^2)/ε)*dot x (F x)) =
      ∫ r in 0..R,j480 R ε r *
        (∫ n: Sphere,r^2*dot n.1 (F (r • n.1)) ∂j575) := by
  let G: Vec → ℝ := fun x => (2/ε)*deriv Real.smoothTransition ((R^2-‖x‖^2)/ε)*dot x (F x)
  have hG: Zz9 G := by
    exact (continuous_const.mul (((Real.smoothTransition.contDiff (n:=2)).continuous_deriv
      (by simp)).comp ((continuous_const.sub (continuous_id.norm.pow 2)).div_const ε))).mul
      (q115.comp (continuous_id.prodMk hF.continuous))
  have hK: Zz16 G := by
    apply q22 (isCompact_closedBall (0:Vec) R)
    intro x hx
    have hr: R<‖x‖ := by simpa only [mem_closedBall_zero_iff,not_le] using hx
    have harg: (R^2-‖x‖^2)/ε<0 := by
      apply div_neg_of_neg_of_pos _ hε
      nlinarith [Zz17 x]
    simp [G,q151 harg]
  have he (r: ℝ) (n: Sphere): r^2 • G (r • n.1) =
      j480 R ε r * (r^2*dot n.1 (F (r • n.1))) := by
    have hn: ‖r • n.1‖^2=r^2 := by simp [norm_smul,Real.norm_eq_abs,sq_abs]
    simp only [G,hn,j480,q193,Zz25]
    ring
  change (∫ x: Vec,G x) = _
  rw [q301 (hG.integrable_of_hasCompactSupport hK)]
  simp_rw [he,q373 hR hε]
  have hc: Zz9 (fun p: ℝ × Sphere => j480 R ε p.1 *
      (p.1^2*dot p.2.1 (F (p.1 • p.2.1)))) :=
    ((q119 R ε).comp Zz13).mul
      ((continuous_fst.pow 2).mul (q115.comp
        ((continuous_subtype_val.comp Zz18).prodMk
          (hF.continuous.comp (continuous_fst.smul (continuous_subtype_val.comp Zz18))))))
  have hi: Integrable (fun p: ℝ × Sphere => j480 R ε p.1 *
      (p.1^2*dot p.2.1 (F (p.1 • p.2.1))))
      ((volume.restrict (uIoc 0 R)).prod j575) := by
    let: IsFiniteMeasure j575 := inferInstance
    let: IsFiniteMeasureOnCompacts ((volume: Measure ℝ).prod j575) :=
      Measure.prod.instIsFiniteMeasureOnCompacts _ _
    rw [uIoc_of_le hR,Measure.restrict_prod_eq_prod_univ]
    exact (hc.continuousOn.integrableOn_compact
      (μ := (volume: Measure ℝ).prod j575)
      (isCompact_Icc.prod isCompact_univ)).mono_set
      (prod_mono_left Ioc_subset_Icc_self)
  rw [← intervalIntegral_integral_swap hi]
  apply intervalIntegral.integral_congr
  intro r _
  exact integral_const_mul _ _
lemma q180 {R: ℝ} (hR: 0<R) {F: Vec → Vec} (hF: Zz0 ℝ 1 F) :
    (∫ x in ball (0:Vec) R,divergence F x) =
      ∫ n: Sphere,R^2*dot n.1 (F (R • n.1)) ∂j575 := by
  have hc: Zz9 (fun p: ℝ × Sphere => p.1^2*dot p.2.1 (F (p.1 • p.2.1))) :=
    (continuous_fst.pow 2).mul (q115.comp
      ((continuous_subtype_val.comp Zz18).prodMk
        (hF.continuous.comp (continuous_fst.smul (continuous_subtype_val.comp Zz18)))))
  have hh: Zz9 (fun r => ∫ n: Sphere,r^2*dot n.1 (F (r • n.1)) ∂j575) := by
    apply continuousOn_univ.mp
    apply continuousOn_integral_of_compact_support (k:=univ) isCompact_univ hc.continuousOn
    intro r n _ hn
    exact (hn (mem_univ n)).elim
  have hleft := q4 hR (q114 hF)
  have hright := q377 hR hh.continuousOn
  apply tendsto_nhds_unique hleft
  apply hright.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [q1 hR.le hε hF,q8 hR.le hε hF]
end RVM
end
open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology ContDiff RealInnerProductSpace
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open Set MeasureTheory
open Set MeasureTheory Metric Filter ODE
open Set MeasureTheory Filter Metric ODE
open Set MeasureTheory Filter Metric
open scoped Topology NNReal ContDiff
open Set MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace NNReal
open scoped Topology ContDiff NNReal
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
lemma q263
    {H W: Type*} [Zz1 H] [Zz6 ℝ H] [ProperSpace H]
    [Zz1 W] [Zz6 ℝ W] [CompleteSpace W]
    {F: H × Vec → W} (hF: Zz0 ℝ 1 F) (p: H) :
    Zz24 (fun x => ∫ n: Sphere,F (x,n.1) ∂j575)
      (∫ n: Sphere,(fderiv ℝ F (p,n.1)).comp (ContinuousLinearMap.inl ℝ H Vec)
        ∂j575) p := by
  let D: H × Sphere → H →L[ℝ] W := fun z =>
    (fderiv ℝ F (z.1,z.2.1)).comp (ContinuousLinearMap.inl ℝ H Vec)
  have hD: Zz9 D := by
    exact ((hF.continuous_fderiv (by simp)).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp Zz18))).clm_comp Zz4
  obtain ⟨C,hC⟩ := ((isCompact_closedBall p 1).prod isCompact_univ).image hD |>.isBounded |>.exists_norm_le
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s:=closedBall p 1) (bound:=fun _ => C) (F':=fun x n => D (x,n))
    (closedBall_mem_nhds p (by norm_num))
  · exact Eventually.of_forall (fun x => (hF.continuous.comp
      (continuous_const.prodMk Zz11)).aestronglyMeasurable)
  · exact (hF.continuous.comp (continuous_const.prodMk Zz11)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (hD.comp (continuous_const.prodMk Zz20)).aestronglyMeasurable
  · exact ae_of_all _ (fun n x hx => hC _ ⟨(x,n),⟨hx,mem_univ n⟩,rfl⟩)
  · exact integrable_const _
  · exact ae_of_all _ (fun n x _ => (hF.differentiable (by simp) (x,n.1)).hasFDerivAt.comp x
      (by convert (hasFDerivAt_id x).prodMk (hasFDerivAt_const n.1 x) using 1 <;> rfl))
lemma q116
    {H W: Type*} [TopologicalSpace H] [Zz1 W] [Zz6 ℝ W]
    {F: H × Vec → W} (hF: Zz9 F) :
    Zz9 (fun x => ∫ n: Sphere,F (x,n.1) ∂j575) := by
  have hc: Zz9 (fun p: H × Sphere => F (p.1,p.2.1)) :=
    hF.comp (continuous_fst.prodMk (continuous_subtype_val.comp Zz18))
  apply continuousOn_univ.mp
  apply continuousOn_integral_of_compact_support (k:=univ) isCompact_univ hc.continuousOn
  intro x n _ hn
  exact (hn (mem_univ n)).elim
lemma q77
    {H: Type} [Zz1 H] [Zz6 ℝ H] [ProperSpace H]
    (k: ℕ): ∀ {W: Type*} [Zz1 W] [Zz6 ℝ W] [CompleteSpace W]
    {F: H × Vec → W},Zz0 ℝ k F →
      Zz0 ℝ k (fun x => ∫ n: Sphere,F (x,n.1) ∂j575) := by
  induction k with
  | zero =>
    intro W _ _ _ F hF
    exact contDiff_zero.mpr (q116 hF.continuous)
  | succ k ih =>
    intro W _ _ _ F hF
    have hF1: Zz0 ℝ 1 F := hF.of_le (by exact_mod_cast Nat.succ_pos k)
    let D: H × Vec → H →L[ℝ] W := fun z =>
      (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ H Vec)
    have hD: Zz0 ℝ k D :=
      ((contDiff_succ_iff_fderiv.mp hF).2.2).clm_comp Zz5
    have he: fderiv ℝ (fun x => ∫ n: Sphere,F (x,n.1) ∂j575) =
        (fun x => ∫ n: Sphere,D (x,n.1) ∂j575) := by
      funext x
      exact (q263 hF1 x).fderiv
    rw [show (↑(k+1): ℕ∞ω) = ↑k+1 by simp,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (q263 hF1 x).differentiableAt,?_,?_⟩
    · simp
    · rw [he]
      exact ih hD
lemma q76
    {H: Type} {W: Type*} [Zz1 H] [Zz6 ℝ H] [ProperSpace H]
    [Zz1 W] [Zz6 ℝ W] [CompleteSpace W]
    {F: H × Vec → W} (hF: Zz0 ℝ ∞ F) :
    Zz0 ℝ ∞ (fun x => ∫ n: Sphere,F (x,n.1) ∂j575) := by
  rw [contDiff_infty]
  intro k
  exact q77 k (contDiff_infty.mp hF k)
def j576 (g: Vec → ℝ) (p: ℝ × Vec): ℝ :=
  ∫ n: Sphere,g (p.2+p.1 • n.1) ∂j575
lemma q95 {g: Vec → ℝ} (hg: Zz0 ℝ ∞ g) :
    Zz0 ℝ ∞ (j576 g) := by
  apply q76 (F:=fun p: (ℝ × Vec) × Vec => g (p.1.2+p.1.1 • p.2))
  exact hg.comp ((contDiff_snd.comp Zz12).add
    ((contDiff_fst.comp Zz12).smul Zz14))
lemma q446 {g: Vec → ℝ} (hg: Zz0 ℝ 1 g) (x: Vec) (r: ℝ) :
    Zz21 (fun t => j576 g (t,x))
      (∫ n: Sphere,fderiv ℝ g (x+r • n.1) n.1 ∂j575) r := by
  let F: ℝ × Vec → ℝ := fun p => g (x+p.1 • p.2)
  have hF: Zz0 ℝ 1 F := hg.comp (contDiff_const.add (contDiff_fst.smul Zz14))
  have hd := (q263 hF r).hasDerivAt
  have hDa (n: Sphere): ((fderiv ℝ F (r,n.1)).comp
      (ContinuousLinearMap.inl ℝ ℝ Vec)) 1 = fderiv ℝ g (x+r • n.1) n.1 := by
    have hfst: Zz24 (fun p: ℝ × Vec => p.1)
        (ContinuousLinearMap.fst ℝ ℝ Vec) (r,n.1) := hasFDerivAt_fst
    have hsnd: Zz24 (fun p: ℝ × Vec => p.2)
        (ContinuousLinearMap.snd ℝ ℝ Vec) (r,n.1) := hasFDerivAt_snd
    have hi := (hasFDerivAt_const x (r,n.1)).add (hfst.smul hsnd)
    have he := ((hg.differentiable (by simp)) (x+r • n.1)).hasFDerivAt.comp (r,n.1) hi
    change Zz24 F _ (r,n.1) at he
    rw [he.fderiv]
    simp
  have hc: Zz9 (fun n: Sphere => (fderiv ℝ F (r,n.1)).comp
      (ContinuousLinearMap.inl ℝ ℝ Vec)) :=
    ((hF.continuous_fderiv (by simp)).comp (continuous_const.prodMk Zz11)).clm_comp Zz4
  rw [ContinuousLinearMap.integral_apply (hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) 1] at hd
  simp_rw [hDa] at hd
  exact hd
lemma q292 {g: Vec → ℝ} (hg: Zz9 g) {R: ℝ} (hR: 0≤R) :
    (∫ x in ball (0:Vec) R,g x) =
      ∫ r in 0..R,r^2*j576 g (r,0) := by
  have hi: Integrable ((ball (0:Vec) R).indicator g) :=
    (integrable_indicator_iff measurableSet_ball).mpr
      ((hg.continuousOn.integrableOn_compact (isCompact_closedBall (0:Vec) R)).mono_set ball_subset_closedBall)
  rw [← integral_indicator measurableSet_ball,q301 hi]
  have he (n: Sphere): (∫ r in Ioi (0:ℝ),r^2 • (ball (0:Vec) R).indicator g (r • n.1)) =
      ∫ r in 0..R,r^2*g (r • n.1) := by
    have hf: ∀ r ∈ Ioi (0:ℝ),r^2 • (ball (0:Vec) R).indicator g (r • n.1) =
        (Ioo (0:ℝ) R).indicator (fun r => r^2*g (r • n.1)) r := by
      intro r hr
      change 0 < r at hr
      have hn: ‖r • n.1‖=r := by simp [norm_smul,abs_of_pos hr]
      by_cases hh: r<R
      · rw [indicator_of_mem (show r • n.1 ∈ ball (0:Vec) R by simpa [mem_ball_zero_iff,hn] using hh),
          indicator_of_mem (show r ∈ Ioo (0:ℝ) R from ⟨hr,hh⟩),Zz25]
      · rw [indicator_of_notMem (show r • n.1 ∉ ball (0:Vec) R by simpa [mem_ball_zero_iff,hn] using hh),
          indicator_of_notMem (show r ∉ Ioo (0:ℝ) R from fun h => hh h.2),smul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hf,setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr Ioo_subset_Ioi_self,← integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hR]
  simp_rw [he]
  have hc: Zz9 (fun p: ℝ × Sphere => p.1^2*g (p.1 • p.2.1)) :=
    (continuous_fst.pow 2).mul (hg.comp (continuous_fst.smul
      (continuous_subtype_val.comp Zz18)))
  have hi2: Integrable (fun p: ℝ × Sphere => p.1^2*g (p.1 • p.2.1))
      ((volume.restrict (uIoc 0 R)).prod j575) := by
    let: IsFiniteMeasure j575 := inferInstance
    let: IsFiniteMeasureOnCompacts ((volume: Measure ℝ).prod j575) :=
      Measure.prod.instIsFiniteMeasureOnCompacts _ _
    rw [uIoc_of_le hR,Measure.restrict_prod_eq_prod_univ]
    exact (hc.continuousOn.integrableOn_compact
      (μ := (volume: Measure ℝ).prod j575)
      (isCompact_Icc.prod isCompact_univ)).mono_set
      (prod_mono_left Ioc_subset_Icc_self)
  rw [← intervalIntegral_integral_swap hi2]
  apply intervalIntegral.integral_congr
  intro r _
  simp only [j576,zero_add]
  exact integral_const_mul _ _
def laplace (g: Vec → ℝ): Vec → ℝ := divergence (gradient g)
lemma q71 {g: Vec → ℝ} (hg: Zz0 ℝ ∞ g) :
    Zz0 ℝ ∞ (gradient g) := by
  exact (InnerProductSpace.toDual ℝ Vec).symm.contDiff.comp
    (contDiff_infty_iff_fderiv.mp hg).2
lemma q117 {g: Vec → ℝ} (hg: Zz0 ℝ ∞ g): Zz9 (laplace g) :=
  q114 ((q71 hg).of_le (by simp))
lemma q444 {g: Vec → ℝ} (hg: Zz0 ℝ ∞ g) {R: ℝ} (hR: 0<R) :
    R^2 * deriv (fun r => j576 g (r,0)) R =
      ∫ r in 0..R,r^2*j576 (laplace g) (r,0) := by
  rw [(q446 (hg.of_le (by simp)) 0 R).deriv]
  have hdiv := q180 hR ((q71 hg).of_le (by simp))
  change (∫ x in ball (0:Vec) R,laplace g x) = _ at hdiv
  rw [q292 (q117 hg) hR.le] at hdiv
  rw [hdiv,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with n
  simp only [zero_add,dot_eq_inner,inner_gradient_right,conj_trivial]
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology ContDiff RealInnerProductSpace
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open Set MeasureTheory
open Set MeasureTheory Metric Filter ODE
open Set MeasureTheory Filter Metric ODE
open Set MeasureTheory Filter Metric
open scoped Topology NNReal ContDiff
open Set MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace NNReal
open scoped Topology ContDiff NNReal
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
lemma q120 {g: Vec → ℝ} (hg: Zz9 g): Zz9 (j576 g) := by
  apply q116 (F:=fun p: (ℝ × Vec) × Vec => g (p.1.2+p.1.1 • p.2))
  exact hg.comp ((continuous_snd.comp Zz13).add
    ((continuous_fst.comp Zz13).smul Zz18))
lemma q445 {g: Vec → ℝ} (hg: Zz0 ℝ ∞ g)
    {R: ℝ} (hR: 0<R) :
    2*deriv (fun r => j576 g (r,0)) R +
      R*deriv (deriv (fun r => j576 g (r,0))) R =
      R*j576 (laplace g) (R,0) := by
  let F: ℝ → ℝ := fun r => j576 g (r,0)
  have hF: Zz0 ℝ ∞ F := (q95 hg).comp (contDiff_id.prodMk Zz5)
  have hFd: Zz0 ℝ ∞ (deriv F) := (contDiff_infty_iff_deriv.mp hF).2
  let H: ℝ → ℝ := fun r => r^2*j576 (laplace g) (r,0)
  have hh: Zz9 H := (continuous_id.pow 2).mul
    ((q120 (q117 hg)).comp (continuous_id.prodMk Zz4))
  have he: (fun r => r^2*deriv F r) =ᶠ[𝓝 R] (fun r => ∫ s in 0..r,H s) := by
    filter_upwards [Ioi_mem_nhds hR] with r hr
    exact q444 hg hr
  have hl := ((hasDerivAt_id R).pow 2).mul
    (hFd.differentiable (by simp) R).hasDerivAt
  have hr := intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable 0 R)
    hh.stronglyMeasurable.stronglyMeasurableAtFilter hh.continuousAt
  have h := hl.unique (hr.congr_of_eventuallyEq he)
  dsimp only [H] at h
  norm_num at h
  change 2*deriv F R+R*deriv (deriv F) R=R*j576 (laplace g) (R,0)
  nlinarith
lemma q448 {g: Vec → ℝ} (hg: Zz0 ℝ ∞ g)
    {R: ℝ} (hR: 0<R) :
    deriv (deriv (fun r => r*j576 g (r,0))) R =
      R*j576 (laplace g) (R,0) := by
  let F: ℝ → ℝ := fun r => j576 g (r,0)
  have hF: Zz0 ℝ ∞ F := (q95 hg).comp (contDiff_id.prodMk Zz5)
  have hFd: Zz0 ℝ ∞ (deriv F) := (contDiff_infty_iff_deriv.mp hF).2
  have hd: deriv (fun r => r*F r) = fun r => F r+r*deriv F r := by
    funext r
    change deriv (id * F) r = _
    convert ((hasDerivAt_id r).mul (hF.differentiable (by simp) r).hasDerivAt).deriv using 1; simp
  change deriv (deriv (fun r => r*F r)) R = _
  rw [hd]
  change deriv (F + id * deriv F) R = _
  rw [((hF.differentiable (by simp) R).hasDerivAt.add
    ((hasDerivAt_id R).mul (hFd.differentiable (by simp) R).hasDerivAt)).deriv]
  have h := q445 hg hR
  change 2*deriv F R+R*deriv (deriv F) R = _ at h
  dsimp only [id]
  nlinarith
lemma q449 {g: Vec → ℝ} (hg: Zz0 ℝ 1 g)
    (r: ℝ) (x: Vec) (i: Fin 3) :
    j565 (fun y => j576 g (r,y)) x i =
      j576 (fun y => j565 g y i) (r,x) := by
  let F: Vec × Vec → ℝ := fun p => g (p.1+r • p.2)
  have hF: Zz0 ℝ 1 F := hg.comp (contDiff_fst.add (contDiff_snd.const_smul r))
  have hd := (q263 hF x).fderiv
  have hDa (n: Sphere): ((fderiv ℝ F (x,n.1)).comp
      (ContinuousLinearMap.inl ℝ Vec Vec)) (basis i) =
      fderiv ℝ g (x+r • n.1) (basis i) := by
    have hi: Zz24 (fun p: Vec × Vec => p.1+r • p.2)
        ((ContinuousLinearMap.fst ℝ Vec Vec)+r • ContinuousLinearMap.snd ℝ Vec Vec) (x,n.1) :=
      (hasFDerivAt_fst).add ((hasFDerivAt_snd).const_smul r)
    have he := ((hg.differentiable (by simp)) (x+r • n.1)).hasFDerivAt.comp (x,n.1) hi
    change Zz24 F _ (x,n.1) at he
    rw [he.fderiv]
    simp
  have hc: Zz9 (fun n: Sphere => (fderiv ℝ F (x,n.1)).comp
      (ContinuousLinearMap.inl ℝ Vec Vec)) :=
    ((hF.continuous_fderiv (by simp)).comp (continuous_const.prodMk Zz11)).clm_comp Zz4
  unfold j565 j576
  change (fderiv ℝ (fun y => ∫ n: Sphere,F (y,n.1) ∂j575) x) (basis i) = _
  rw [hd,ContinuousLinearMap.integral_apply (hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (basis i)]
  apply integral_congr_ae
  exact ae_of_all _ hDa
lemma q93 {g: Vec → ℝ} (hg: Zz0 ℝ ∞ g) (i: Fin 3) :
    Zz0 ℝ ∞ (fun x => j565 g x i) :=
  ((contDiff_infty_iff_fderiv.mp hg).2).clm_apply Zz5
lemma q250 (g: Vec → ℝ) (x: Vec) (i: Fin 3) :
    gradient g x i = j565 g x i := by
  have h := inner_gradient_left (𝕜:=ℝ) (f:=g) (x:=x) (y:=basis i)
  rw [← dot_eq_inner] at h
  simpa [dot,basis,j565] using h
lemma q311 (g: Vec → ℝ) (x: Vec) :
    laplace g x = ∑ i: Fin 3,j565 (fun y => j565 g y i) x i := by
  simp only [laplace,divergence,q250]
lemma q451 {ι: Type*} (s: Finset ι) {G: ι → Vec → ℝ}
    (hG: ∀ i ∈ s,Zz9 (G i)) (p: ℝ × Vec) :
    j576 (fun x => ∑ i ∈ s,G i x) p = ∑ i ∈ s,j576 (G i) p := by
  unfold j576
  apply integral_finsetSum
  intro i hi
  have h: Zz9 (fun n: Sphere => G i (p.2+p.1 • n.1)) :=
    (hG i hi).comp (continuous_const.add (continuous_subtype_val.const_smul p.1))
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
lemma q450 {g: Vec → ℝ} (hg: Zz0 ℝ ∞ g) (r: ℝ) (x: Vec) :
    laplace (fun y => j576 g (r,y)) x = j576 (laplace g) (r,x) := by
  rw [q311]
  have he: ∀ i,(fun y => j565 (fun z => j576 g (r,z)) y i) =
      (fun y => j576 (fun z => j565 g z i) (r,y)) := by
    intro i
    funext y
    exact q449 (hg.of_le (by simp)) r y i
  calc
    _ = ∑ i: Fin 3,j565 (fun y => j576 (fun z => j565 g z i) (r,y)) x i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [he i]
    _ = ∑ i: Fin 3,j576 (fun y => j565 (fun z => j565 g z i) y i) (r,x) := by
      apply Finset.sum_congr rfl
      intro i _
      exact q449 ((q93 hg i).of_le (by simp)) r x i
    _ = j576 (laplace g) (r,x) := by
      rw [← q451 Finset.univ (fun i _ =>
        (q93 (q93 hg i) i).continuous)]
      congr 1
      funext y
      exact (q311 g y).symm
lemma q442 {g: Vec → ℝ} (hg: Differentiable ℝ g)
    (c x: Vec) (i: Fin 3) :
    j565 (fun y => g (c+y)) x i = j565 g (c+x) i := by
  have h := (hg (c+x)).hasFDerivAt.comp x
    ((hasFDerivAt_const c x).add (hasFDerivAt_id x))
  change Zz24 (fun y => g (c+y)) _ x at h
  unfold j565
  rw [h.fderiv]
  simp
lemma q313 {g: Vec → ℝ} (hg: Zz0 ℝ ∞ g) (c x: Vec) :
    laplace (fun y => g (c+y)) x = laplace g (c+x) := by
  rw [q311,q311]
  apply Finset.sum_congr rfl
  intro i _
  have he: (fun y => j565 (fun z => g (c+z)) y i) =
      fun y => j565 g (c+y) i := by
    funext y
    exact q442 (hg.differentiable (by simp)) c y i
  rw [he]
  exact q442 ((q93 hg i).differentiable (by simp)) c x i
lemma q447 {g: Vec → ℝ} (hg: Zz0 ℝ ∞ g)
    (x: Vec) {R: ℝ} (hR: 0<R) :
    deriv (deriv (fun r => r*j576 g (r,x))) R =
      R*j576 (laplace g) (R,x) := by
  have hs (r: ℝ): j576 (fun y => g (x+y)) (r,0) = j576 g (r,x) := by
    simp only [j576,zero_add]
  have hl (r: ℝ): j576 (laplace (fun y => g (x+y))) (r,0) =
      j576 (laplace g) (r,x) := by
    simp only [j576,q313 hg,zero_add]
  have hx: Zz0 ℝ ∞ (fun y => g (x+y)) := hg.comp (contDiff_const.add Zz23)
  convert q448 hx hR using 1
  · congr 2
    funext r
    rw [hs]
  · rw [hl]
lemma q437 {g: Vec → ℝ} (hg: Differentiable ℝ g)
    (c: ℝ) (x: Vec) (i: Fin 3) :
    j565 (fun y => c*g y) x i = c*j565 g x i := by
  unfold j565
  rw [((hg x).hasFDerivAt.const_mul c).fderiv]
  simp
lemma q310 {g: Vec → ℝ} (hg: Zz0 ℝ ∞ g) (c: ℝ) (x: Vec) :
    laplace (fun y => c*g y) x = c*laplace g x := by
  simp only [q311,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he: (fun y => j565 (fun z => c*g z) y i) =
      fun y => c*j565 g y i := by
    funext y
    exact q437 (hg.differentiable (by simp)) c y i
  rw [he,q437 ((q93 hg i).differentiable (by simp))]
lemma sphere_area: j575.real univ = 4*Real.pi := by
  rw [j575,Measure.toSphere_real_apply_univ]
  simp only [Vec,finrank_euclideanSpace,Measure.real,EuclideanSpace.volume_ball_fin_three,
    ENNReal.ofReal_one,one_pow,one_mul,ENNReal.toReal_ofReal (by positivity: 0≤Real.pi*4/3)]
  norm_num
  ring
def waveK (g: Vec → ℝ) (p: ℝ × Vec): ℝ :=
  (4*Real.pi)⁻¹ * (p.1*j576 g p)
lemma q102 {g: Vec → ℝ} (hg: Zz0 ℝ ∞ g): Zz0 ℝ ∞ (waveK g) :=
  contDiff_const.mul (contDiff_fst.mul (q95 hg))
lemma waveK_zero (g: Vec → ℝ) (x: Vec): waveK g (0,x)=0 := by simp [waveK]
lemma q503 {g: Vec → ℝ} (hg: Zz0 ℝ ∞ g) (x: Vec) :
    deriv (fun t => waveK g (t,x)) 0 = g x := by
  have hd := ((hasDerivAt_id (0:ℝ)).mul
    (q446 (hg.of_le (by simp)) x 0)).const_mul ((4*Real.pi)⁻¹)
  change Zz21 (fun t => waveK g (t,x)) _ 0 at hd
  rw [hd.deriv]
  simp only [id_eq,one_mul,zero_mul,add_zero,j576,zero_smul,add_zero,integral_const,
    Zz25,sphere_area]
  field_simp
lemma q502 {g: Vec → ℝ} (hg: Zz0 ℝ ∞ g) (x: Vec)
    {t: ℝ} (ht: 0<t) :
    deriv (deriv (fun r => waveK g (r,x))) t = laplace (fun y => waveK g (t,y)) x := by
  have hF: Zz0 ℝ ∞ (fun r => r*j576 g (r,x)) :=
    contDiff_id.mul ((q95 hg).comp (contDiff_id.prodMk Zz5))
  have he: deriv (fun r => waveK g (r,x)) =
      fun r => (4*Real.pi)⁻¹ * deriv (fun r => r*j576 g (r,x)) r := by
    funext r
    exact ((hF.differentiable (by simp) r).hasDerivAt.const_mul _).deriv
  rw [he]
  rw [(((contDiff_infty_iff_deriv.mp hF).2.differentiable (by simp) t).hasDerivAt.const_mul _).deriv]
  rw [q447 hg x ht]
  have hS: Zz0 ℝ ∞ (fun y => j576 g (t,y)) :=
    (q95 hg).comp (contDiff_const.prodMk Zz23)
  change _ = laplace (fun y => (4*Real.pi)⁻¹ * (t*j576 g (t,y))) x
  rw [q310 (contDiff_const.mul hS),q310 hS,q450 hg]
lemma q501 {g: Vec → ℝ} (hg: Zz0 ℝ ∞ g) (x: Vec)
    {t: ℝ} (ht: 0≤t) :
    deriv (deriv (fun r => waveK g (r,x))) t = laplace (fun y => waveK g (t,y)) x := by
  have hF: Zz0 ℝ ∞ (fun r => waveK g (r,x)) :=
    (q102 hg).comp (contDiff_id.prodMk Zz5)
  have hc: Zz9 (deriv (deriv (fun r => waveK g (r,x)))) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hF).2).2.continuous
  have hr: Zz9 (fun t => laplace (fun y => waveK g (t,y)) x) := by
    have he: (fun t => laplace (fun y => waveK g (t,y)) x) =
        fun t => (4*Real.pi)⁻¹ * (t*j576 (laplace g) (t,x)) := by
      funext t
      have hS: Zz0 ℝ ∞ (fun y => j576 g (t,y)) :=
        (q95 hg).comp (contDiff_const.prodMk Zz23)
      change laplace (fun y => (4*Real.pi)⁻¹ * (t*j576 g (t,y))) x = _
      rw [q310 (contDiff_const.mul hS),q310 hS,q450 hg]
    rw [he]
    exact (continuous_id.mul ((q120 (q117 hg)).comp
      (continuous_id.prodMk Zz4))).const_mul _
  have he: EqOn (deriv (deriv (fun r => waveK g (r,x))))
      (fun t => laplace (fun y => waveK g (t,y)) x) (Ioi 0) :=
    fun _ ht => q502 hg x ht
  exact he.closure hc hr (by simpa only [closure_Ioi,mem_Ici] using ht)
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
namespace RVM
open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology ContDiff RealInnerProductSpace
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open Set MeasureTheory
open Set MeasureTheory Metric Filter ODE
open Set MeasureTheory Filter Metric ODE
open Set MeasureTheory Filter Metric
open scoped Topology NNReal ContDiff
open Set MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace NNReal
open scoped Topology ContDiff NNReal
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
lemma q265
    {H W: Type*} [Zz1 H] [Zz6 ℝ H] [ProperSpace H]
    [Zz1 W] [Zz6 ℝ W] [CompleteSpace W]
    {F: H × ℝ → W} (hF: Zz0 ℝ 1 F) (a b: ℝ) (p: H) :
    Zz24 (fun x => ∫ s in a..b,F (x,s))
      (∫ s in a..b,(fderiv ℝ F (p,s)).comp (ContinuousLinearMap.inl ℝ H ℝ)) p := by
  let D: H × ℝ → H →L[ℝ] W := fun z =>
    (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ H ℝ)
  have hD: Zz9 D := (hF.continuous_fderiv (by simp)).clm_comp Zz4
  obtain ⟨C,hC⟩ := ((isCompact_closedBall p 1).prod isCompact_uIcc).image hD |>.isBounded |>.exists_norm_le
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (s:=closedBall p 1) (bound:=fun _ => C) (F':=fun x s => D (x,s))
    (closedBall_mem_nhds p (by norm_num))
  · exact Eventually.of_forall (fun x => (hF.continuous.comp
      (continuous_const.prodMk Zz20)).aestronglyMeasurable)
  · exact (hF.continuous.comp (continuous_const.prodMk Zz20)).intervalIntegrable a b
  · exact (hD.comp (continuous_const.prodMk Zz20)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    intro x hx
    exact hC _ ⟨(x,s),⟨hx,uIoc_subset_uIcc hs⟩,rfl⟩
  · exact intervalIntegrable_const
  · exact ae_of_all _ (fun s x _ => (hF.differentiable (by simp) (x,s)).hasFDerivAt.comp x
      (by convert (hasFDerivAt_id x).prodMk (hasFDerivAt_const s x) using 1 <;> rfl))
lemma q79
    {H: Type} [Zz1 H] [Zz6 ℝ H] [ProperSpace H]
    (k: ℕ): ∀ {W: Type*} [Zz1 W] [Zz6 ℝ W] [CompleteSpace W]
    {F: H × ℝ → W},Zz0 ℝ ∞ F → ∀ a b,
      Zz0 ℝ k (fun x => ∫ s in a..b,F (x,s)) := by
  induction k with
  | zero =>
    intro W _ _ _ F hF a b
    have hd: Differentiable ℝ (fun x => ∫ s in a..b,F (x,s)) :=
      fun x => (q265 (hF.of_le (by simp)) a b x).differentiableAt
    exact contDiff_zero.mpr hd.continuous
  | succ k ih =>
    intro W _ _ _ F hF a b
    let D: H × ℝ → H →L[ℝ] W := fun z =>
      (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ H ℝ)
    have hD: Zz0 ℝ ∞ D :=
      (contDiff_infty_iff_fderiv.mp hF).2.clm_comp Zz5
    have he: fderiv ℝ (fun x => ∫ s in a..b,F (x,s)) =
        (fun x => ∫ s in a..b,D (x,s)) := by
      funext x
      exact (q265 (hF.of_le (by simp)) a b x).fderiv
    rw [show (↑(k+1): ℕ∞ω) = ↑k+1 by simp,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (q265 (hF.of_le (by simp)) a b x).differentiableAt,?_,?_⟩
    · simp
    · rw [he]
      exact ih hD a b
lemma q78
    {H: Type} {W: Type*} [Zz1 H] [Zz6 ℝ H] [ProperSpace H]
    [Zz1 W] [Zz6 ℝ W] [CompleteSpace W]
    {F: H × ℝ → W} (hF: Zz0 ℝ ∞ F) (a b: ℝ) :
    Zz0 ℝ ∞ (fun x => ∫ s in a..b,F (x,s)) := by
  rw [contDiff_infty]
  intro k
  exact q79 k hF a b
def j460 {H W: Type*} [Zz1 W] [Zz6 ℝ W]
    (F: H × ℝ → W) (p: ℝ × H): W := ∫ s in 0..p.1,F (p.2,s)
lemma q364 {H W: Type*} [Zz1 W] [Zz6 ℝ W]
    (F: H × ℝ → W) (p: ℝ × H) :
    j460 F p = p.1 • ∫ u in (0:ℝ)..1,F (p.2,p.1*u) := by
  simpa [j460] using (intervalIntegral.smul_integral_comp_mul_left (fun s => F (p.2,s)) p.1
    (a:=0) (b:=1)).symm
lemma q84
    {H: Type} {W: Type*} [Zz1 H] [Zz6 ℝ H] [ProperSpace H]
    [Zz1 W] [Zz6 ℝ W] [CompleteSpace W]
    {F: H × ℝ → W} (hF: Zz0 ℝ ∞ F): Zz0 ℝ ∞ (j460 F) := by
  have he: j460 F = fun p => p.1 • ∫ u in (0:ℝ)..1,F (p.2,p.1*u) :=
    funext (q364 F)
  rw [he]
  apply contDiff_fst.smul
  apply q78 (F:=fun z: (ℝ × H) × ℝ => F (z.1.2,z.1.1*z.2))
  exact hF.comp ((contDiff_snd.comp Zz12).prodMk
    ((contDiff_fst.comp Zz12).mul Zz14))
lemma q363
    {H: Type} {W: Type*} [Zz1 H] [Zz6 ℝ H] [ProperSpace H]
    [Zz1 W] [Zz6 ℝ W] [CompleteSpace W]
    {F: H × ℝ → W} (hF: Zz0 ℝ ∞ F) (t: ℝ) (p: H) (dt: ℝ) (dp: H) :
    fderiv ℝ (j460 F) (t,p) (dt,dp) =
      dt • F (p,t) + (∫ s in 0..t,(fderiv ℝ F (p,s)).comp
        (ContinuousLinearMap.inl ℝ H ℝ)) dp := by
  have hJ: Differentiable ℝ (j460 F) := (q84 hF).differentiable (by simp)
  have htime := (hJ (t,p)).hasFDerivAt.comp t
    ((hasFDerivAt_id (𝕜:=ℝ) t).prodMk (hasFDerivAt_const (𝕜:=ℝ) p t))
  have hc: Zz9 (fun s => F (p,s)) := hF.continuous.comp (continuous_const.prodMk Zz20)
  have hFTC := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have ht: fderiv ℝ (j460 F) (t,p) (1,0) = F (p,t) := by
    exact htime.hasDerivAt.unique hFTC
  have hparam := (hJ (t,p)).hasFDerivAt.comp p
    ((hasFDerivAt_const (𝕜:=ℝ) t p).prodMk (hasFDerivAt_id (𝕜:=ℝ) p))
  have hp := hparam.unique (q265 (hF.of_le (by simp)) 0 t p)
  have hp' := congrArg (fun L: H →L[ℝ] W => L dp) hp
  change fderiv ℝ (j460 F) (t,p) (0,dp) = _ at hp'
  rw [show (dt,dp) = dt • (1,0) + (0,dp) by simp,map_add,map_smul,ht,hp']
def dirD {H W: Type*} [Zz1 H] [Zz6 ℝ H]
    [Zz1 W] [Zz6 ℝ W] (F: H → W) (e x: H): W :=
  fderiv ℝ F x e
lemma q65 {H W: Type*} [Zz1 H] [Zz6 ℝ H]
    [Zz1 W] [Zz6 ℝ W] {F: H → W}
    (hF: Zz0 ℝ ∞ F) (e: H): Zz0 ℝ ∞ (dirD F e) :=
  (contDiff_infty_iff_fderiv.mp hF).2.clm_apply Zz5
lemma dirD_dirD {H W: Type*} [Zz1 H] [Zz6 ℝ H]
    [Zz1 W] [Zz6 ℝ W] {F: H → W}
    (hF: Zz0 ℝ ∞ F) (e v x: H) :
    dirD (dirD F e) v x = fderiv ℝ (fderiv ℝ F) x v e := by
  unfold dirD
  rw [fderiv_clm_apply ((contDiff_infty_iff_fderiv.mp hF).2.differentiable (by simp) x)
    (differentiableAt_const e)]
  simp
lemma dirD_comm {H W: Type*} [Zz1 H] [Zz6 ℝ H]
    [Zz1 W] [Zz6 ℝ W] {F: H → W}
    (hF: Zz0 ℝ ∞ F) (e v x: H) :
    dirD (dirD F e) v x = dirD (dirD F v) e x := by
  rw [dirD_dirD hF,dirD_dirD hF]
  exact (hF.contDiffAt.isSymmSndFDerivAt (by first | exact ENat.LEInfty.out | (simp only [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out) | simp)).eq v e
lemma q147 {H W: Type*} [Zz1 H] [Zz6 ℝ H]
    [Zz1 W] [Zz6 ℝ W] {F: ℝ × H → W}
    (hF: Differentiable ℝ F) (t: ℝ) (x: H) :
    deriv (fun r => F (r,x)) t = dirD F (1,0) (t,x) := by
  exact ((hF (t,x)).hasFDerivAt.comp t
    ((hasFDerivAt_id (𝕜:=ℝ) t).prodMk (hasFDerivAt_const (𝕜:=ℝ) x t))).hasDerivAt.deriv
lemma q144 {H W: Type*} [Zz1 H] [Zz6 ℝ H]
    [Zz1 W] [Zz6 ℝ W] {F: ℝ × H → W}
    (hF: Zz0 ℝ ∞ F) (t: ℝ) (x: H) :
    deriv (deriv (fun r => F (r,x))) t = dirD (dirD F (1,0)) (1,0) (t,x) := by
  have he: deriv (fun r => F (r,x)) = fun r => dirD F (1,0) (r,x) := by
    funext r
    exact q147 (hF.differentiable (by simp)) r x
  rw [he]
  exact q147 ((q65 hF (1,0)).differentiable (by simp)) t x
lemma q169 {H G W: Type*} [Zz1 H] [Zz6 ℝ H]
    [Zz1 G] [Zz6 ℝ G] [Zz1 W] [Zz6 ℝ W]
    {F: H × G → W} (hF: Differentiable ℝ F) (e x: H) (y: G) :
    dirD (fun z => F (z,y)) e x = dirD F (e,0) (x,y) := by
  have h := (hF (x,y)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜:=ℝ) x).prodMk (hasFDerivAt_const (𝕜:=ℝ) y x))
  change Zz24 (fun z => F (z,y)) _ x at h
  unfold dirD
  rw [h.fderiv]
  simp
def volterra {H: Type*} (F: (ℝ × H) × ℝ → ℝ) (p: ℝ × H): ℝ :=
  ∫ s in 0..p.1,F (p,s)
lemma q97 {H: Type} [Zz1 H] [Zz6 ℝ H] [ProperSpace H]
    {F: (ℝ × H) × ℝ → ℝ} (hF: Zz0 ℝ ∞ F): Zz0 ℝ ∞ (volterra F) :=
  (q84 hF).comp (contDiff_fst.prodMk Zz23)
lemma q176 {H: Type} [Zz1 H] [Zz6 ℝ H] [ProperSpace H]
    {F: (ℝ × H) × ℝ → ℝ} (hF: Zz0 ℝ ∞ F) (e p: ℝ × H) :
    dirD (volterra F) e p = e.1*F (p,p.1) + volterra (dirD F (e,0)) p := by
  have h := ((q84 hF).differentiable (by simp) (p.1,p)).hasFDerivAt.comp (f:=fun z: ℝ × H => (z.1,z)) p
    (((hasFDerivAt_id (𝕜:=ℝ) p).fst).prodMk (hasFDerivAt_id (𝕜:=ℝ) p))
  change Zz24 (volterra F) _ p at h
  unfold dirD
  rw [h.fderiv]
  change fderiv ℝ (j460 F) (p.1,p) (e.1,e) = _
  rw [q363 hF]
  congr 1
  have hc: Zz9 (fun s => (fderiv ℝ F (p,s)).comp
      (ContinuousLinearMap.inl ℝ (ℝ × H) ℝ)) :=
    ((hF.continuous_fderiv (by simp)).comp (continuous_const.prodMk Zz20)).clm_comp Zz4
  rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable 0 p.1)]
  rfl
lemma q312 {F: ℝ × Vec → ℝ} (hF: Zz0 ℝ ∞ F) (t: ℝ) (x: Vec) :
    laplace (fun y => F (t,y)) x =
      ∑ i: Fin 3,dirD (dirD F (0,basis i)) (0,basis i) (t,x) := by
  rw [q311]
  apply Finset.sum_congr rfl
  intro i _
  have he: (fun y => j565 (fun z => F (t,z)) y i) =
      fun y => dirD F (0,basis i) (t,y) := by
    funext y
    exact q441 (hF.differentiable (by simp) (t,y)) i
  rw [he]
  exact q441 ((q65 hF (0,basis i)).differentiable (by simp) (t,x)) i
lemma q314 {F: (ℝ × Vec) × ℝ → ℝ} (hF: Zz0 ℝ ∞ F) (t: ℝ) (x: Vec) :
    laplace (fun y => volterra F (t,y)) x =
      ∫ s in 0..t,laplace (fun y => F ((t,y),s)) x := by
  rw [q312 (q97 hF)]
  have he (i: Fin 3): dirD (volterra F) (0,basis i) =
      volterra (dirD F ((0,basis i),0)) := by
    funext p
    simpa only [zero_mul,zero_add] using q176 hF (0,basis i) p
  simp_rw [he]
  have he' (i: Fin 3): dirD (volterra (dirD F ((0,basis i),0))) (0,basis i) (t,x) =
      volterra (dirD (dirD F ((0,basis i),0)) ((0,basis i),0)) (t,x) := by
    simpa only [zero_mul,zero_add] using
      q176 (q65 hF ((0,basis i),0)) (0,basis i) (t,x)
  simp_rw [he']
  have hc (i: Fin 3): Zz9 (fun s => dirD (dirD F ((0,basis i),0))
      ((0,basis i),0) ((t,x),s)) :=
    (q65 (q65 hF _) _).continuous.comp (continuous_const.prodMk Zz20)
  rw [show (∑ i: Fin 3,volterra (dirD (dirD F ((0,basis i),0)) ((0,basis i),0)) (t,x)) =
      ∫ s in 0..t,∑ i: Fin 3,dirD (dirD F ((0,basis i),0)) ((0,basis i),0) ((t,x),s) by
        exact (intervalIntegral.integral_finsetSum (fun i _ => (hc i).intervalIntegrable 0 t)).symm]
  apply intervalIntegral.integral_congr
  intro s _
  have hFs: Zz0 ℝ ∞ (fun p => F (p,s)) := hF.comp (contDiff_id.prodMk Zz5)
  change _ = laplace (fun y => F ((t,y),s)) x
  rw [q312 hFs]
  apply Finset.sum_congr rfl
  intro i _
  have hf := hF.differentiable (by simp)
  have hdir: dirD (fun z => F (z,s)) (0,basis i) =
      fun p => dirD F ((0,basis i),0) (p,s) := by
    funext p
    exact q169 hf _ p s
  rw [hdir,q169 ((q65 hF _).differentiable (by simp))]
def j539 (ρ: ℝ × Vec → ℝ) (z: (ℝ × Vec) × ℝ): ℝ :=
  waveK (fun y => ρ (z.2,y)) (z.1.1-z.2,z.1.2)
def j538 (ρ: ℝ × Vec → ℝ): ℝ × Vec → ℝ := volterra (j539 ρ)
lemma q90 {ρ: ℝ × Vec → ℝ} (hρ: Zz0 ℝ ∞ ρ) :
    Zz0 ℝ ∞ (j539 ρ) := by
  have hF: Zz0 ℝ ∞ (fun z: ((ℝ × Vec) × ℝ) × Vec =>
      ρ (z.1.2,z.1.1.2+(z.1.1.1-z.1.2) • z.2)) := by
    apply hρ.comp
    apply (contDiff_snd.comp Zz12).prodMk
    apply (contDiff_snd.comp (contDiff_fst.comp Zz12)).add
    exact ((contDiff_fst.comp (contDiff_fst.comp Zz12)).sub
      (contDiff_snd.comp Zz12)).smul Zz14
  exact contDiff_const.mul (((contDiff_fst.comp Zz12).sub Zz14).mul
    (q76 hF))
lemma q89 {ρ: ℝ × Vec → ℝ} (hρ: Zz0 ℝ ∞ ρ) :
    Zz0 ℝ ∞ (j538 ρ) := q97 (q90 hρ)
lemma q414 (ρ: ℝ × Vec → ℝ) (p: ℝ × Vec) :
    j539 ρ (p,p.1) = 0 := by
  simp [j539,waveK]
lemma q426 {ρ: ℝ × Vec → ℝ} (hρ: Zz0 ℝ ∞ ρ) :
    dirD (j538 ρ) (1,0) = volterra (dirD (j539 ρ) ((1,0),0)) := by
  funext p
  simpa only [j538,one_mul,q414,zero_add] using
    q176 (q90 hρ) (1,0) p
lemma q416 {ρ: ℝ × Vec → ℝ} (hρ: Zz0 ℝ ∞ ρ)
    (t s: ℝ) (x: Vec) :
    dirD (j539 ρ) ((1,0),0) ((t,x),s) =
      deriv (fun r => waveK (fun y => ρ (s,y)) (r,x)) (t-s) := by
  have hK := q90 hρ
  rw [← q169 (hK.differentiable (by simp)) (1,0) (t,x) s]
  have hs: Zz0 ℝ ∞ (fun p => j539 ρ (p,s)) :=
    hK.comp (contDiff_id.prodMk Zz5)
  rw [← q147 (hs.differentiable (by simp))]
  change deriv (fun r => waveK (fun y => ρ (s,y)) (r-s,x)) t = _
  exact deriv_comp_sub_const (fun r => waveK (fun y => ρ (s,y)) (r,x)) s t
lemma q415 {ρ: ℝ × Vec → ℝ} (hρ: Zz0 ℝ ∞ ρ)
    (t s: ℝ) (x: Vec) :
    dirD (dirD (j539 ρ) ((1,0),0)) ((1,0),0) ((t,x),s) =
      deriv (deriv (fun r => waveK (fun y => ρ (s,y)) (r,x))) (t-s) := by
  have hK := q65 (q90 hρ) ((1,0),0)
  rw [← q169 (hK.differentiable (by simp)) (1,0) (t,x) s]
  have hs: Zz0 ℝ ∞ (fun p => dirD (j539 ρ) ((1,0),0) (p,s)) :=
    hK.comp (contDiff_id.prodMk Zz5)
  rw [← q147 (hs.differentiable (by simp))]
  have he: (fun r => dirD (j539 ρ) ((1,0),0) ((r,x),s)) =
      fun r => deriv (fun u => waveK (fun y => ρ (s,y)) (u,x)) (r-s) := by
    funext r
    exact q416 hρ r s x
  rw [he,deriv_comp_sub_const]
lemma q421 (ρ: ℝ × Vec → ℝ) (x: Vec) :
    j538 ρ (0,x) = 0 := by simp [j538,volterra]
lemma q422 {ρ: ℝ × Vec → ℝ} (hρ: Zz0 ℝ ∞ ρ) (x: Vec) :
    deriv (fun t => j538 ρ (t,x)) 0 = 0 := by
  rw [q147 ((q89 hρ).differentiable (by simp)),q426 hρ]
  simp [volterra]
lemma q420 {ρ: ℝ × Vec → ℝ} (hρ: Zz0 ℝ ∞ ρ) (x: Vec)
    {t: ℝ} (ht: 0≤t) :
    deriv (deriv (fun r => j538 ρ (r,x))) t =
      laplace (fun y => j538 ρ (t,y)) x + ρ (t,x) := by
  rw [q144 (q89 hρ),q426 hρ,
    q176 (q65 (q90 hρ) ((1,0),0)),one_mul,
    q416 hρ t t x,sub_self]
  have hρt: Zz0 ℝ ∞ (fun y => ρ (t,y)) := hρ.comp (contDiff_const.prodMk Zz23)
  rw [q503 hρt]
  change _ = laplace (fun y => volterra (j539 ρ) (t,y)) x + _
  rw [q314 (q90 hρ),add_comm]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  have hst: s≤t := (by simpa only [uIcc_of_le ht] using hs: s ∈ Icc 0 t).2
  dsimp only
  rw [q415 hρ]
  have hρs: Zz0 ℝ ∞ (fun y => ρ (s,y)) := hρ.comp (contDiff_const.prodMk Zz23)
  exact q501 hρs x (sub_nonneg.mpr hst)
open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open Set MeasureTheory
open Set MeasureTheory Metric Filter ODE
open Set MeasureTheory Filter Metric ODE
open Set MeasureTheory Filter Metric
open scoped Topology NNReal ContDiff
open Set MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace NNReal
open scoped Topology ContDiff NNReal
open scoped Topology ContDiff
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace
lemma q60 {H: Type*} [Zz1 H] [Zz6 ℝ H]
    {F: H → Vec} (hF: Zz0 ℝ ∞ F) (i: Fin 3): Zz0 ℝ ∞ (fun x => F x i) :=
  (PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) i).contDiff.comp hF
lemma q64 {F: Vec → Vec} (hF: Zz0 ℝ ∞ F): Zz0 ℝ ∞ (curl F) := by
  apply contDiff_euclidean.mpr
  intro i
  fin_cases i <;> exact (q93 (q60 hF _) _).sub
    (q93 (q60 hF _) _)
lemma q440 {ι: Type*} (s: Finset ι) {f: ι → Vec → ℝ}
    (hf: ∀ i ∈ s,Differentiable ℝ (f i)) (x: Vec) (j: Fin 3) :
    j565 (fun y => ∑ i ∈ s,f i y) x j = ∑ i ∈ s,j565 (f i) x j := by
  unfold j565
  rw [fderiv_fun_sum (fun i hi => hf i hi x)]
  simp
lemma q436 {g: Vec → ℝ} (hg: Zz0 ℝ ∞ g) (x: Vec) (i j: Fin 3) :
    j565 (fun y => j565 g y i) x j =
      j565 (fun y => j565 g y j) x i :=
  dirD_comm hg (basis i) (basis j) x
lemma q129 {F: Vec → Vec} (hF: Zz0 ℝ ∞ F) (x: Vec) (i: Fin 3) :
    curl (curl F) x i = j565 (divergence F) x i-laplace (fun y => F y i) x := by
  have hc (i j: Fin 3): Zz8 ℝ (fun y => j565 (fun z => F z i) y j) x :=
    (q93 (q60 hF i) j).differentiable (by simp) x
  have hsum: j565 (divergence F) x i =
      ∑ j: Fin 3,j565 (fun y => j565 (fun z => F z j) y j) x i := by
    apply q440
    intro j _
    exact (q93 (q60 hF j) j).differentiable (by simp)
  rw [hsum,q311]
  fin_cases i <;> simp [curl,Fin.sum_univ_succ]
  all_goals simp only [q439 (hc _ _) (hc _ _)]
  · rw [q436 (q60 hF 1) x 0 1,
      q436 (q60 hF 2) x 0 2]
    ring
  · rw [q436 (q60 hF 2) x 1 2,
      q436 (q60 hF 0) x 1 0]
    ring
  · rw [q436 (q60 hF 0) x 2 0,
      q436 (q60 hF 1) x 2 1]
    ring
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff RealInnerProductSpace
lemma q145 {e: ℝ × Vec → ℝ} {S: ℝ × Vec → Vec}
    {U: Set ℝ} (hU: IsOpen U)
    (he: Zz10 ℝ 1 e (U ×ˢ (univ: Set Vec)))
    (hSg: Zz10 ℝ 1 S (U ×ˢ (univ: Set Vec)))
    (hcons: ∀ t ∈ U,∀ x,deriv (fun r => e (r,x)) t + divergence (fun y => S (t,y)) x = 0)
    {g: ℝ × Vec → ℝ} {K: Set Vec} (hK: IsCompact K)
    (hg: Zz10 ℝ 1 g (U ×ˢ (univ: Set Vec)))
    (hz: ∀ r ∈ U,∀ x ∉ K,g (r,x)=0)
    {t: ℝ} (ht: t ∈ U) :
    Zz21 (fun r => ∫ x: Vec,g (r,x) * e (r,x))
      (∫ x: Vec,fderiv ℝ g (t,x) (1,0) * e (t,x) +
        fderiv ℝ g (t,x) (0,S (t,x))) t := by
  have hE := he
  have hF: Zz10 ℝ 1 (fun p => g p * e p)
      (U ×ˢ (univ: Set Vec)) := hg.mul hE
  have hzF: ∀ r ∈ U,∀ x ∉ K,g (r,x)*e (r,x)=0 := by
    intro r hr x hx
    rw [hz r hr x hx,zero_mul]
  have hd := q264 hU hK ht hF hzF
  have hi := q228 hU hK ht hF hzF (1:ℝ)
  have hgg: Zz0 ℝ 1 (fun x => g (t,x)) := by
    apply ContDiffOn.comp_contDiff hg (contDiff_const.prodMk Zz23)
    intro x
    exact ⟨ht,mem_univ x⟩
  have hS: Zz0 ℝ 1 (fun x => S (t,x)) := by
    apply ContDiffOn.comp_contDiff hSg
      (contDiff_const.prodMk Zz23)
    intro x
    exact ⟨ht,mem_univ x⟩
  have hEc: Zz9 (fun x => e (t,x)) := by
    apply hE.continuousOn.comp_continuous (continuous_const.prodMk Zz20)
    intro x
    exact ⟨ht,mem_univ x⟩
  have hgD: Zz9 (fun x => fderiv ℝ g (t,x)) := by
    apply (hg.continuousOn_fderiv_of_isOpen (hU.prod isOpen_univ) (by simp)).comp_continuous
      (continuous_const.prodMk Zz20)
    intro x
    exact ⟨ht,mem_univ x⟩
  have hDc: Zz16 (fun x => fderiv ℝ g (t,x)) :=
    q23 hU hK ht hz
  have hgC: Zz16 (fun x => g (t,x)) :=
    q22 hK (hz t ht)
  have hgDapply (v: ℝ × Vec): Zz16 (fun x => fderiv ℝ g (t,x) v) := by
    apply q22 hDc
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport hx,zero_apply]
  have hIt: Integrable (fun x => fderiv ℝ g (t,x) (1,0) * e (t,x)) :=
    ((hgD.clm_apply Zz4).mul hEc).integrable_of_hasCompactSupport
      (hgDapply (1,0)).mul_right
  have hIa: Integrable (fun x => g (t,x) * divergence (fun y => S (t,y)) x) :=
    (hgg.continuous.mul (q114 hS)).integrable_of_hasCompactSupport hgC.mul_right
  have hIs: Integrable (fun x => fderiv ℝ (fun y => g (t,y)) x (S (t,x))) :=
    ((hgg.continuous_fderiv (by simp)).clm_apply hS.continuous).integrable_of_hasCompactSupport
      (q22 (hgC.fderiv ℝ) (by
        intro x hx
        rw [image_eq_zero_of_notMem_tsupport hx,zero_apply]))
  have heq: ∀ x: Vec,
      fderiv ℝ (fun p => g p * e p) (t,x) (1,0) =
        fderiv ℝ g (t,x) (1,0) * e (t,x) -
          g (t,x) * divergence (fun y => S (t,y)) x := by
    intro x
    have hn: U ×ˢ (univ: Set Vec) ∈ 𝓝 (t,x) :=
      (hU.prod isOpen_univ).mem_nhds ⟨ht,mem_univ x⟩
    have hg' := (hg.contDiffAt hn).differentiableAt (by simp)
    have hE' := (hE.contDiffAt hn).differentiableAt (by simp)
    change fderiv ℝ (g * e) (t,x) (1,0) = _
    rw [fderiv_mul hg' hE',add_apply,
      smul_apply,smul_apply,
      Zz25,Zz25,← q148 hE']
    have hl := hcons t ht x
    rw [show deriv (fun r => e (r,x)) t =
      -divergence (fun y => S (t,y)) x by linarith]
    ring
  have hxder (x v: Vec): fderiv ℝ (fun y => g (t,y)) x v = fderiv ℝ g (t,x) (0,v) := by
    have hn: U ×ˢ (univ: Set Vec) ∈ 𝓝 (t,x) :=
      (hU.prod isOpen_univ).mem_nhds ⟨ht,mem_univ x⟩
    have hh := ((hg.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt.comp x
      ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
    change Zz24 (fun y => g (t,y)) _ x at hh
    rw [hh.fderiv]
    simp
  have hh: deriv (fun r => ∫ x: Vec,g (r,x) * e (r,x)) t =
      ∫ x: Vec,fderiv ℝ g (t,x) (1,0) * e (t,x) +
        fderiv ℝ g (t,x) (0,S (t,x)) := by
    change fderiv ℝ (fun r => ∫ x: Vec,g (r,x) * e (r,x)) t 1 = _
    rw [hi]
    simp only [heq]
    rw [integral_sub hIt hIa,q299 hS hgg hgC,sub_neg_eq_add]
    simp_rw [← hxder]
    exact (integral_add hIt hIs).symm
  exact hh ▸ hd.differentiableAt.hasDerivAt
lemma q39 {R ε t: ℝ} {e: ℝ} {S: Vec}
    (hε: 0 < ε) (ht: t ≤ R) (he: 0 ≤ e) (hS: ‖S‖ ≤ e) (x x₀: Vec) :
    fderiv ℝ (j61 R ε x₀) (t,x) (1,0) * e +
      fderiv ℝ (j61 R ε x₀) (t,x) (0,S) ≤ 0 := by
  rw [q29,q29]
  simp only [inner_zero_right,mul_zero,mul_one,sub_zero,zero_sub]
  have heq: deriv Real.smoothTransition (j56 R ε x₀ (t,x)) *
      ((-2*(R-t))/ε) * e + deriv Real.smoothTransition (j56 R ε x₀ (t,x)) *
      (-(2*⟪x-x₀,S⟫)/ε) =
      -((2/ε)*deriv Real.smoothTransition (j56 R ε x₀ (t,x)) *
      ((R-t)*e+⟪x-x₀,S⟫)) := by ring
  rw [heq]
  apply neg_nonpos.mpr
  by_cases hr: ‖x-x₀‖ ≤ R-t
  · apply Zz27 (Zz27 (by positivity) (q149 _))
    have hc := real_inner_le_norm (-(x-x₀)) S
    simp only [inner_neg_left,norm_neg] at hc
    nlinarith [Zz7 hS (Zz17 (x-x₀)),
      Zz26 hr he]
  · have hn: j56 R ε x₀ (t,x) < 0 := by
      dsimp [j56]
      apply div_neg_of_neg_of_pos _ hε
      have hR: 0 ≤ R-t := sub_nonneg.mpr ht
      push Not at hr
      nlinarith [sq_lt_sq₀ hR (Zz17 (x-x₀)) |>.mpr hr]
    simp [q151 hn]
lemma q15 {e: ℝ × Vec → ℝ} {S: ℝ × Vec → Vec} {T: ℝ}
    (hT: 0 ≤ T)
    (he: Zz10 ℝ 1 e (Ioi 0 ×ˢ (univ: Set Vec)))
    (hS: Zz10 ℝ 1 S (Ioi 0 ×ˢ (univ: Set Vec)))
    (hec: Zz19 e (Icc 0 T ×ˢ (univ: Set Vec)))
    (he0: ∀ t ∈ Icc 0 T,∀ x,0 ≤ e (t,x))
    (hflux: ∀ t ∈ Ioo 0 T,∀ x,‖S (t,x)‖ ≤ e (t,x))
    (hcons: ∀ t ∈ Ioo 0 T,∀ x,
      deriv (fun r => e (r,x)) t + divergence (fun y => S (t,y)) x = 0)
    (hinit: ∀ x,e (0,x)=0) (x₀: Vec): e (T,x₀)=0 := by
  let R := T+1
  let g := j61 R 1 x₀
  let G: ℝ → ℝ := fun t => ∫ x: Vec,g (t,x)*e (t,x)
  have hsub: Icc (0:ℝ) T ⊆ Icc 0 R := by intro t ht; exact ⟨ht.1,by dsimp [R]; linarith [ht.2]⟩
  have hgc: Zz0 ℝ 1 g := q62 R 1 x₀
  have hgz: ∀ t ∈ Icc 0 T,∀ x ∉ closedBall x₀ R,g (t,x)=0 := by
    intro t ht x hx
    exact q30 (by norm_num) (hsub ht) hx
  have hGc: Zz19 G (Icc 0 T) := by
    apply q108 (isCompact_closedBall x₀ R)
      (hgc.continuous.continuousOn.mul hec)
    intro t ht x hx
    change g (t,x)*e (t,x)=0
    rw [hgz t ht x hx,zero_mul]
  have hder (t: ℝ) (ht: t ∈ Ioo 0 T) :=
    q145 isOpen_Ioo
      (he.mono (by intro p hp; exact ⟨hp.1.1,hp.2⟩))
      (hS.mono (by intro p hp; exact ⟨hp.1.1,hp.2⟩)) hcons
      (isCompact_closedBall x₀ R) hgc.contDiffOn
      (fun r hr x hx => hgz r ⟨hr.1.le,hr.2.le⟩ x hx) ht
  have hanti: AntitoneOn G (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hGc
    · intro t ht
      rw [interior_Icc] at ht
      exact (hder t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hder t ht).deriv]
      apply integral_nonpos
      intro x
      exact q39 (by norm_num) (hsub ⟨ht.1.le,ht.2.le⟩).2
        (he0 t ⟨ht.1.le,ht.2.le⟩ x) (hflux t ht x) x x₀
  have hG0: G 0 = 0 := by simp [G,hinit]
  have hGn: ∀ x,0 ≤ g (T,x)*e (T,x) := fun x =>
    Zz27 (Real.smoothTransition.nonneg _) (he0 T ⟨hT,le_rfl⟩ x)
  have hGT: G T = 0 := le_antisymm
    (by simpa only [hG0] using hanti ⟨le_rfl,hT⟩ ⟨hT,le_rfl⟩ hT)
    (integral_nonneg hGn)
  have hTc: Zz9 (fun x => g (T,x)*e (T,x)) :=
    (hgc.continuous.comp (continuous_const.prodMk Zz20)).mul
      (hec.comp_continuous (continuous_const.prodMk Zz20)
        (fun x => ⟨⟨hT,le_rfl⟩,mem_univ x⟩))
  have hI: Integrable (fun x => g (T,x)*e (T,x)) :=
    hTc.integrable_of_hasCompactSupport ((q22 (isCompact_closedBall x₀ R)
      (hgz T ⟨hT,le_rfl⟩)).mul_right)
  have hae := (integral_eq_zero_iff_of_nonneg hGn hI).mp hGT
  have hpoint := congrFun (Measure.eq_of_ae_eq (μ:=volume) hae hTc Zz4) x₀
  have hval: g (T,x₀)=1 := by simp [g,j61,j56,R]
  simpa only [hval,one_mul,Pi.zero_apply] using hpoint
open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open Set MeasureTheory
open Set MeasureTheory Metric Filter ODE
open Set MeasureTheory Filter Metric ODE
open Set MeasureTheory Filter Metric
open scoped Topology NNReal ContDiff
open Set MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace NNReal
open scoped Topology ContDiff NNReal
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff RealInnerProductSpace
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
section CompactParameter
variable {α: Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
  [CompactSpace α] [SecondCountableTopology α] (μ: Measure α) [IsFiniteMeasure μ]
  {ι: α → Vec} (hι: Zz9 ι)
include hι
end CompactParameter
lemma q281 {ρ: ℝ × Vec → ℝ} (hρ: Zz9 ρ)
    {t: ℝ} (_ht: 0≤t) (x: Vec) :
    IntegrableOn (fun z: Vec => ρ (t-‖z‖,x+z)/‖z‖) (ball 0 t) := by
  have hc: Zz9 (fun z: Vec => ρ (t-‖z‖,x+z)) :=
    hρ.comp ((continuous_const.sub continuous_norm).prodMk (continuous_const.add Zz20))
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0:Vec) t).image hc).isBounded.exists_norm_le
  apply integrableOn_ball_of_norm_le_rpow (by simp)
    (α:=1) (C:=C) (by simp)
  · apply ae_restrict_of_forall_mem measurableSet_ball
    intro z hz
    have hh := hC _ ⟨z,ball_subset_closedBall hz,rfl⟩
    rw [norm_div,norm_norm,Real.rpow_neg_one,div_eq_mul_inv]
    exact Zz26 hh (inv_nonneg.mpr (Zz17 z))
  · exact (hc.measurable.div continuous_norm.measurable).aestronglyMeasurable
lemma q417 {ρ: ℝ × Vec → ℝ} (hρ: Zz9 ρ)
    {t: ℝ} (ht: 0≤t) (x: Vec) :
    j538 ρ (t,x) = (4*Real.pi)⁻¹ *
      ∫ z in ball (0:Vec) t,ρ (t-‖z‖,x+z)/‖z‖ := by
  have hi := (q281 hρ ht x).integrable_indicator measurableSet_ball
  rw [← integral_indicator measurableSet_ball,q301 hi]
  have he (n: Sphere) :
      (∫ r in Ioi (0:ℝ),r^2 • (ball (0:Vec) t).indicator
        (fun z => ρ (t-‖z‖,x+z)/‖z‖) (r • n.1)) =
      ∫ r in 0..t,r*ρ (t-r,x+r • n.1) := by
    have hf: ∀ r ∈ Ioi (0:ℝ),r^2 • (ball (0:Vec) t).indicator
        (fun z => ρ (t-‖z‖,x+z)/‖z‖) (r • n.1) =
        (Ioo (0:ℝ) t).indicator (fun r => r*ρ (t-r,x+r • n.1)) r := by
      intro r hr
      change 0<r at hr
      have hn: ‖r • n.1‖=r := by simp [norm_smul,abs_of_pos hr]
      by_cases hh: r<t
      · rw [indicator_of_mem (show r • n.1 ∈ ball (0:Vec) t by simpa [mem_ball_zero_iff,hn] using hh),
          indicator_of_mem (show r ∈ Ioo (0:ℝ) t from ⟨hr,hh⟩),Zz25,hn]
        field_simp
      · rw [indicator_of_notMem (show r • n.1 ∉ ball (0:Vec) t by simpa [mem_ball_zero_iff,hn] using hh),
          indicator_of_notMem (show r ∉ Ioo (0:ℝ) t from fun h => hh h.2),smul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hf,setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr Ioo_subset_Ioi_self,← integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le ht]
  simp_rw [he]
  have hc: Zz9 (fun p: ℝ × Sphere => p.1*ρ (t-p.1,x+p.1 • p.2.1)) :=
    continuous_fst.mul (hρ.comp ((continuous_const.sub Zz13).prodMk
      (continuous_const.add (continuous_fst.smul (continuous_subtype_val.comp Zz18)))))
  have hi2: Integrable (fun p: ℝ × Sphere => p.1*ρ (t-p.1,x+p.1 • p.2.1))
      ((volume.restrict (uIoc 0 t)).prod j575) := by
    let: IsFiniteMeasure j575 := inferInstance
    let: IsFiniteMeasureOnCompacts ((volume: Measure ℝ).prod j575) :=
      Measure.prod.instIsFiniteMeasureOnCompacts _ _
    rw [uIoc_of_le ht,Measure.restrict_prod_eq_prod_univ]
    exact (hc.continuousOn.integrableOn_compact
      (μ := (volume: Measure ℝ).prod j575)
      (isCompact_Icc.prod isCompact_univ)).mono_set
      (prod_mono_left Ioc_subset_Icc_self)
  rw [← intervalIntegral_integral_swap hi2]
  have hs: j538 ρ (t,x) = (4*Real.pi)⁻¹ *
      ∫ s in 0..t,(t-s)*(∫ n: Sphere,ρ (s,x+(t-s) • n.1) ∂j575) := by
    simp only [j538,volterra,j539,waveK,j576]
    exact intervalIntegral.integral_const_mul _ _
  rw [hs]
  congr 1
  calc
    _ = ∫ r in 0..t,r*(∫ n: Sphere,ρ (t-r,x+r • n.1) ∂j575) := by
      have hh := intervalIntegral.integral_comp_sub_left
        (fun r => r*(∫ n: Sphere,ρ (t-r,x+r • n.1) ∂j575)) (a:=0) (b:=t) t
      simpa only [sub_self,sub_zero,sub_sub_cancel] using hh
    _ = _ := intervalIntegral.integral_congr (fun r _ => (integral_const_mul _ _).symm)
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
section
open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open Set MeasureTheory
open Set MeasureTheory Metric Filter ODE
open Set MeasureTheory Filter Metric ODE
open Set MeasureTheory Filter Metric
open scoped Topology NNReal ContDiff
open Set MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace NNReal
open scoped Topology ContDiff NNReal
open scoped Topology ContDiff
open Set Filter MeasureTheory Metric
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace
namespace RVM
lemma q164 {H: Type*} [Zz1 H] [Zz6 ℝ H]
    {F: H → Vec} (hF: Differentiable ℝ F) (p e: H) (i: Fin 3) :
    dirD (fun z => F z i) e p = dirD F e p i := by
  have h := (PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) i).hasFDerivAt.comp p (hF p).hasFDerivAt
  change Zz24 (fun z => F z i) _ p at h
  unfold dirD
  rw [h.fderiv]
  rfl
lemma q190 {g: Vec → ℝ} {F: Vec → Vec} {x: Vec}
    (hg: Zz8 ℝ g x) (hF: Zz8 ℝ F x) :
    divergence (fun y => g y • F y) x =
      dot (gradient g x) (F x) + g x * divergence F x := by
  have hc (i: Fin 3): Zz8 ℝ (fun y => F y i) x :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) i).differentiableAt.comp x hF
  have hm (i: Fin 3): j565 (fun y => g y * F y i) x i =
      g x * j565 (fun y => F y i) x i + F x i * j565 g x i :=
    q438 hg (hc i) i
  simp only [divergence,PiLp.smul_apply,Zz25,hm,dot,
    q250,Finset.sum_add_distrib,Finset.mul_sum]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring
def j650 (u: ℝ × Vec → ℝ) (p: ℝ × Vec): Vec :=
  WithLp.toLp 2 (fun i => dirD u (0,basis i) p)
lemma q497 (u: ℝ × Vec → ℝ) (p: ℝ × Vec) (i: Fin 3) :
    j650 u p i = dirD u (0,basis i) p := rfl
lemma q101 {u: ℝ × Vec → ℝ} (hu: Zz0 ℝ ∞ u) :
    Zz0 ℝ ∞ (j650 u) := by
  apply contDiff_euclidean.mpr
  intro i
  exact q65 hu (0,basis i)
lemma q499 {u: ℝ × Vec → ℝ} (hu: Differentiable ℝ u) (t: ℝ) (x: Vec) :
    j650 u (t,x) = gradient (fun y => u (t,y)) x := by
  ext i
  rw [q497,q250,q441 (hu (t,x))]
  rfl
lemma q191 {u: ℝ × Vec → ℝ} (hu: Zz0 ℝ ∞ u) (t: ℝ) (x: Vec) :
    divergence (fun y => j650 u (t,y)) x = laplace (fun y => u (t,y)) x := by
  have he: (fun y => j650 u (t,y)) = gradient (fun y => u (t,y)) :=
    funext (q499 (hu.differentiable (by simp)) t)
  rw [he]
  rfl
lemma q500 {u: ℝ × Vec → ℝ} (hu: Zz0 ℝ ∞ u) (t: ℝ) (x: Vec) :
    deriv (fun r => j650 u (r,x)) t = j650 (dirD u (1,0)) (t,x) := by
  rw [q147 ((q101 hu).differentiable (by simp))]
  ext i
  rw [← q164 ((q101 hu).differentiable (by simp)),q497]
  exact dirD_comm hu (0,basis i) (1,0) (t,x)
def j643 (u: ℝ × Vec → ℝ) (p: ℝ × Vec): ℝ :=
  ((dirD u (1,0) p)^2+‖j650 u p‖^2)/2
def waveFlux (u: ℝ × Vec → ℝ) (p: ℝ × Vec): Vec :=
  -(dirD u (1,0) p) • j650 u p
lemma q99 {u: ℝ × Vec → ℝ} (hu: Zz0 ℝ ∞ u) :
    Zz0 ℝ ∞ (j643 u) :=
  (((q65 hu (1,0)).pow 2).add ((q101 hu).norm_sq ℝ)).div_const 2
lemma q100 {u: ℝ × Vec → ℝ} (hu: Zz0 ℝ ∞ u) :
    Zz0 ℝ ∞ (waveFlux u) := (q65 hu (1,0)).neg.smul (q101 hu)
lemma q494 (u: ℝ × Vec → ℝ) (p: ℝ × Vec): 0 ≤ j643 u p := by
  dsimp [j643]
  positivity
lemma q495 (u: ℝ × Vec → ℝ) (p: ℝ × Vec): ‖waveFlux u p‖ ≤ j643 u p := by
  rw [waveFlux,norm_smul,Real.norm_eq_abs,abs_neg]
  have h := sq_nonneg (|dirD u (1,0) p|-‖j650 u p‖)
  have hh := sq_abs (dirD u (1,0) p)
  dsimp [j643]
  nlinarith
lemma q492 {u: ℝ × Vec → ℝ} (hu: Zz0 ℝ ∞ u) (t: ℝ) (x: Vec) :
    deriv (fun r => j643 u (r,x)) t =
      dirD u (1,0) (t,x)*dirD (dirD u (1,0)) (1,0) (t,x) +
      dot (j650 u (t,x)) (j650 (dirD u (1,0)) (t,x)) := by
  have ht: Zz8 ℝ (fun r: ℝ => dirD u (1,0) (r,x)) t := by
    exact DifferentiableAt.comp (f:=fun r: ℝ => (r,x)) (g:=dirD u (1,0)) t
      ((q65 hu (1,0)).differentiable (by simp) (t,x))
      (differentiableAt_id.prodMk (differentiableAt_const x))
  have hx: Zz8 ℝ (fun r: ℝ => j650 u (r,x)) t := by
    exact DifferentiableAt.comp (f:=fun r: ℝ => (r,x)) (g:=j650 u) t
      ((q101 hu).differentiable (by simp) (t,x))
      (differentiableAt_id.prodMk (differentiableAt_const x))
  have hd := ((ht.hasDerivAt.pow 2).add hx.hasDerivAt.norm_sq).div_const 2
  change Zz21 (fun r => j643 u (r,x)) _ t at hd
  rw [hd.deriv,q147 ((q65 hu (1,0)).differentiable (by simp)),
    q500 hu,← dot_eq_inner]
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring
lemma q496 {u: ℝ × Vec → ℝ} (hu: Zz0 ℝ ∞ u) (t: ℝ) (x: Vec) :
    divergence (fun y => waveFlux u (t,y)) x =
      -dirD u (1,0) (t,x)*laplace (fun y => u (t,y)) x -
      dot (j650 u (t,x)) (j650 (dirD u (1,0)) (t,x)) := by
  have ht: Zz8 ℝ (fun y: Vec => dirD u (1,0) (t,y)) x :=
    ((q65 hu (1,0)).differentiable (by simp) (t,x)).comp x
    ((differentiableAt_const t).prodMk differentiableAt_id)
  have hx: Zz8 ℝ (fun y: Vec => j650 u (t,y)) x :=
    ((q101 hu).differentiable (by simp) (t,x)).comp x
    ((differentiableAt_const t).prodMk differentiableAt_id)
  unfold waveFlux
  rw [q190 (g:=fun y => -(dirD u (1,0) (t,y))) ht.neg hx,
    q191 hu]
  have hg: gradient (fun y => -dirD u (1,0) (t,y)) x = -j650 (dirD u (1,0)) (t,x) := by
    ext i
    rw [q250,PiLp.neg_apply,q497]
    unfold j565
    rw [fderiv_fun_neg,neg_apply]
    congr 1
    exact q441 ((q65 hu (1,0)).differentiable (by simp) (t,x)) i
  rw [hg]
  simp only [dot,PiLp.neg_apply,neg_mul,Finset.sum_neg_distrib]
  have hc: (∑ i: Fin 3,j650 (dirD u (1,0)) (t,x) i * j650 u (t,x) i) =
      ∑ i: Fin 3,j650 u (t,x) i * j650 (dirD u (1,0)) (t,x) i := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hc]
  ring
lemma q504 {u: ℝ × Vec → ℝ} (hu: Zz0 ℝ ∞ u) (t: ℝ) (x: Vec)
    (hw: deriv (deriv (fun r => u (r,x))) t = laplace (fun y => u (t,y)) x) :
    deriv (fun r => j643 u (r,x)) t + divergence (fun y => waveFlux u (t,y)) x = 0 := by
  rw [q492 hu,q496 hu,← q144 hu,hw]
  ring
lemma dirD_add {H W: Type*} [Zz1 H] [Zz6 ℝ H]
    [Zz1 W] [Zz6 ℝ W] {F G: H → W}
    (hF: Differentiable ℝ F) (hG: Differentiable ℝ G) (e: H) :
    dirD (fun p => F p+G p) e = fun p => dirD F e p+dirD G e p := by
  funext p
  simp only [dirD,fderiv_fun_add (hF p) (hG p),add_apply]
lemma dirD_sub {H W: Type*} [Zz1 H] [Zz6 ℝ H]
    [Zz1 W] [Zz6 ℝ W] {F G: H → W}
    (hF: Differentiable ℝ F) (hG: Differentiable ℝ G) (e: H) :
    dirD (fun p => F p-G p) e = fun p => dirD F e p-dirD G e p := by
  funext p
  simp only [dirD,fderiv_fun_sub (hF p) (hG p),sub_apply]
lemma dirD_sum {H W ι: Type*} [Zz1 H] [Zz6 ℝ H]
    [Zz1 W] [Zz6 ℝ W] (S: Finset ι) {F: ι → H → W}
    (hF: ∀ i ∈ S,Differentiable ℝ (F i)) (e: H) :
    dirD (fun p => ∑ i ∈ S,F i p) e = fun p => ∑ i ∈ S,dirD (F i) e p := by
  funext p
  simp only [dirD,fderiv_fun_sum (fun i hi => hF i hi p),sum_apply]
lemma q175 {H W: Type*} [Zz1 H] [Zz6 ℝ H]
    [Zz1 W] [Zz6 ℝ W] {F: H → W}
    (hF: Zz0 ℝ ∞ F) (e a p: H) :
    dirD (dirD (dirD F a) a) e p = dirD (dirD (dirD F e) a) a p := by
  rw [dirD_comm (q65 hF a) a e]
  have hh: dirD (dirD F a) e = dirD (dirD F e) a :=
    funext (dirD_comm hF a e)
  rw [hh]
def waveBox (u: ℝ × Vec → ℝ) (p: ℝ × Vec): ℝ :=
  dirD (dirD u (1,0)) (1,0) p -
    ∑ i: Fin 3,dirD (dirD u (0,basis i)) (0,basis i) p
lemma waveBox_eq {u: ℝ × Vec → ℝ} (hu: Zz0 ℝ ∞ u) (t: ℝ) (x: Vec) :
    waveBox u (t,x) = deriv (deriv (fun r => u (r,x))) t -laplace (fun y => u (t,y)) x := by
  rw [q144 hu,q312 hu]
  rfl
lemma q98 {u: ℝ × Vec → ℝ} (hu: Zz0 ℝ ∞ u): Zz0 ℝ ∞ (waveBox u) :=
  (q65 (q65 hu (1,0)) (1,0)).sub
    (ContDiff.sum (fun i _ => q65 (q65 hu (0,basis i)) (0,basis i)))
lemma waveBox_sub {u v: ℝ × Vec → ℝ} (hu: Zz0 ℝ ∞ u) (hv: Zz0 ℝ ∞ v) :
    waveBox (fun p => u p-v p) = fun p => waveBox u p-waveBox v p := by
  have hdd (e a p: ℝ × Vec) :
      dirD (dirD (fun p => u p-v p) e) a p =
      dirD (dirD u e) a p-dirD (dirD v e) a p := by
    rw [dirD_sub (hu.differentiable (by simp)) (hv.differentiable (by simp)),
      dirD_sub ((q65 hu e).differentiable (by simp))
        ((q65 hv e).differentiable (by simp))]
  funext p
  simp only [waveBox,hdd,Finset.sum_sub_distrib]
  ring
lemma waveBox_add {u v: ℝ × Vec → ℝ} (hu: Zz0 ℝ ∞ u) (hv: Zz0 ℝ ∞ v) :
    waveBox (fun p => u p+v p) = fun p => waveBox u p+waveBox v p := by
  have hdd (e a p: ℝ × Vec) :
      dirD (dirD (fun p => u p+v p) e) a p =
      dirD (dirD u e) a p+dirD (dirD v e) a p := by
    rw [dirD_add (hu.differentiable (by simp)) (hv.differentiable (by simp)),
      dirD_add ((q65 hu e).differentiable (by simp))
        ((q65 hv e).differentiable (by simp))]
  funext p
  simp only [waveBox,hdd,Finset.sum_add_distrib]
  ring
lemma waveBox_dirD {u: ℝ × Vec → ℝ} (hu: Zz0 ℝ ∞ u) (e: ℝ × Vec) (p: ℝ × Vec) :
    waveBox (dirD u e) p = dirD (waveBox u) e p := by
  have hf := (q65 (q65 hu (1,0)) (1,0)).differentiable (by simp)
  have hi (i: Fin 3) :=
    (q65 (q65 hu (0,basis i)) (0,basis i)).differentiable (by simp)
  have hs: Differentiable ℝ (fun p => ∑ i: Fin 3,dirD (dirD u (0,basis i)) (0,basis i) p) :=
    Differentiable.fun_sum (fun i _ => hi i)
  unfold waveBox
  rw [dirD_sub hf hs]
  dsimp only
  rw [dirD_sum Finset.univ (fun i _ => hi i)]
  simp only [q175 hu]
lemma q491 {u: ℝ × Vec → ℝ} (hu: Zz0 ℝ ∞ u)
    (hw: ∀ t,0<t → ∀ x,waveBox u (t,x)=0) {t: ℝ} (ht: 0<t) (x: Vec) :
    waveBox (dirD u (1,0)) (t,x)=0 := by
  rw [waveBox_dirD hu,← q147 ((q98 hu).differentiable (by simp))]
  have he: (fun r => waveBox u (r,x)) =ᶠ[𝓝 t] fun _ => (0:ℝ) := by
    filter_upwards [lt_mem_nhds ht] with r hr
    exact hw r hr x
  rw [he.deriv_eq,deriv_const]
lemma waveK_box {g: Vec → ℝ} (hg: Zz0 ℝ ∞ g) {t: ℝ} (ht: 0≤t) (x: Vec) :
    waveBox (waveK g) (t,x)=0 := by
  rw [waveBox_eq (q102 hg),q501 hg x ht,sub_self]
def freeWave (g h: Vec → ℝ) (p: ℝ × Vec): ℝ :=
  dirD (waveK g) (1,0) p + waveK h p
lemma q70 {g h: Vec → ℝ} (hg: Zz0 ℝ ∞ g) (hh: Zz0 ℝ ∞ h) :
    Zz0 ℝ ∞ (freeWave g h) :=
  (q65 (q102 hg) (1,0)).add (q102 hh)
lemma q246 {g h: Vec → ℝ} (hg: Zz0 ℝ ∞ g) (x: Vec) :
    freeWave g h (0,x)=g x := by
  rw [freeWave,← q147 ((q102 hg).differentiable (by simp)),
    q503 hg,waveK_zero,add_zero]
lemma q247 {g h: Vec → ℝ} (hg: Zz0 ℝ ∞ g)
    (hh: Zz0 ℝ ∞ h) (x: Vec) :
    deriv (fun t => freeWave g h (t,x)) 0 = h x := by
  rw [q147 ((q70 hg hh).differentiable (by simp))]
  change dirD (fun p => dirD (waveK g) (1,0) p+waveK h p) (1,0) (0,x)=_
  rw [dirD_add ((q65 (q102 hg) (1,0)).differentiable (by simp))
    ((q102 hh).differentiable (by simp))]
  dsimp only
  rw [← q144 (q102 hg),q501 hg x (by norm_num),
    ← q147 ((q102 hh).differentiable (by simp)),q503 hh]
  simp only [waveK_zero]
  simp [laplace,divergence,gradient,j565]
lemma freeWave_box {g h: Vec → ℝ} (hg: Zz0 ℝ ∞ g) (hh: Zz0 ℝ ∞ h)
    {t: ℝ} (ht: 0<t) (x: Vec): waveBox (freeWave g h) (t,x)=0 := by
  unfold freeWave
  rw [waveBox_add (q65 (q102 hg) (1,0)) (q102 hh)]
  dsimp only
  rw [q491 (q102 hg) (fun _ hr y => waveK_box hg hr.le y) ht x,
    waveK_box hh ht.le,zero_add]
lemma q418 {ρ: ℝ × Vec → ℝ} (hρ: Zz0 ℝ ∞ ρ) {t: ℝ} (ht: 0≤t) (x: Vec) :
    waveBox (j538 ρ) (t,x)=ρ (t,x) := by
  rw [waveBox_eq (q89 hρ),q420 hρ x ht]
  ring
lemma q498 {u: ℝ × Vec → ℝ} (hu: Zz0 ℝ ∞ u)
    (h0: ∀ x,u (0,x)=0) (x: Vec): j650 u (0,x)=0 := by
  rw [q499 (hu.differentiable (by simp))]
  have hh: (fun y => u (0,y)) = fun _ => (0:ℝ) := funext h0
  rw [hh]
  ext i
  simp
lemma q493 {u: ℝ × Vec → ℝ} (hu: Zz0 ℝ ∞ u)
    (h0: ∀ x,u (0,x)=0) (h1: ∀ x,deriv (fun t => u (t,x)) 0=0) (x: Vec) :
    j643 u (0,x)=0 := by
  rw [j643,q498 hu h0,
    ← q147 (hu.differentiable (by simp)),h1]
  norm_num
lemma wave_zero_on {u: ℝ × Vec → ℝ} (hu: Zz0 ℝ ∞ u)
    {T: ℝ} (hT: 0≤T)
    (hw: ∀ t ∈ Ioo 0 T,∀ x,waveBox u (t,x)=0)
    (h0: ∀ x,u (0,x)=0) (h1: ∀ x,deriv (fun t => u (t,x)) 0=0)
    (x: Vec): u (T,x)=0 := by
  have hezero (t: ℝ) (ht: t ∈ Icc 0 T) (y: Vec): j643 u (t,y)=0 := by
    apply q15 ht.1
      ((q99 hu).of_le (by simp)).contDiffOn
      ((q100 hu).of_le (by simp)).contDiffOn
      (q99 hu).continuous.continuousOn
      (fun _ _ z => q494 u (_,z))
      (fun _ _ z => q495 u (_,z))
      _ (q493 hu h0 h1)
    intro r hr z
    apply q504 hu
    have hh := hw r ⟨hr.1,hr.2.trans_le ht.2⟩ z
    rw [waveBox_eq hu] at hh
    linarith
  have htzero (t: ℝ) (ht: t ∈ Icc 0 T): deriv (fun r => u (r,x)) t=0 := by
    rw [q147 (hu.differentiable (by simp))]
    have he := hezero t ht x
    unfold j643 at he
    nlinarith [sq_nonneg (dirD u (1,0) (t,x)),sq_nonneg ‖j650 u (t,x)‖]
  have hdiff (t: ℝ): Zz8 ℝ (fun r => u (r,x)) t :=
    DifferentiableAt.comp (f:=fun r: ℝ => (r,x)) (g:=u) t
      (hu.differentiable (by simp) (t,x))
      (differentiableAt_id.prodMk (differentiableAt_const x))
  have hn := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_deriv_le
    (fun t (_ht: t ∈ Icc 0 T) => hdiff t)
    (C:=0) (fun t ht => by rw [htzero t ht]; simp) ⟨le_rfl,hT⟩ ⟨hT,le_rfl⟩
  simp only [zero_mul,h0,sub_zero] at hn
  exact norm_eq_zero.mp (le_antisymm hn (Zz17 _))
lemma q505 {u v: ℝ × Vec → ℝ} (hu: Zz0 ℝ ∞ u) (hv: Zz0 ℝ ∞ v)
    {T: ℝ} (hT: 0≤T)
    (hw: ∀ t ∈ Ioo 0 T,∀ x,waveBox u (t,x)=waveBox v (t,x))
    (h0: ∀ x,u (0,x)=v (0,x))
    (h1: ∀ x,deriv (fun t => u (t,x)) 0=deriv (fun t => v (t,x)) 0)
    (x: Vec): u (T,x)=v (T,x) := by
  apply sub_eq_zero.mp
  apply wave_zero_on (hu.sub hv) hT _ _ _ x
  · intro t ht y
    rw [waveBox_sub hu hv]
    exact sub_eq_zero.mpr (hw t ht y)
  · intro y
    exact sub_eq_zero.mpr (h0 y)
  · intro y
    rw [q147 ((hu.sub hv).differentiable (by simp)),
      dirD_sub (hu.differentiable (by simp)) (hv.differentiable (by simp))]
    dsimp only
    rw [← q147 (hu.differentiable (by simp)),
      ← q147 (hv.differentiable (by simp)),h1,sub_self]
def curlA: Fin 3 → Fin 3 := ![1,2,0]
def curlB: Fin 3 → Fin 3 := ![2,0,1]
def j555 (F: Field) (p: ℝ × Vec): Vec :=
  WithLp.toLp 2 (fun i => dirD F (0,basis (curlA i)) p (curlB i) -
    dirD F (0,basis (curlB i)) p (curlA i))
lemma q429 (F: Field) (p: ℝ × Vec) (i: Fin 3) :
    j555 F p i = dirD F (0,basis (curlA i)) p (curlB i) -
      dirD F (0,basis (curlB i)) p (curlA i) := rfl
lemma q91 {F: Field} (hF: Zz0 ℝ ∞ F): Zz0 ℝ ∞ (j555 F) := by
  apply contDiff_euclidean.mpr
  intro i
  exact (q60 (q65 hF _) _).sub
    (q60 (q65 hF _) _)
lemma q432 {F: Field} (hF: Differentiable ℝ F) (t: ℝ) (x: Vec) :
    j555 F (t,x) = curl (fun y => F (t,y)) x := by
  have hc (i: Fin 3): Differentiable ℝ (fun p => F p i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) i).differentiable.comp hF
  have hh (i j: Fin 3): j565 (fun y => F (t,y) i) x j =
      dirD F (0,basis j) (t,x) i := by
    rw [q441 (hc i (t,x))]
    exact q164 hF (t,x) (0,basis j) i
  ext i
  fin_cases i <;> simp [q429,curl,curlA,curlB,hh]
lemma q173 {F: Field} (hF: Zz0 ℝ ∞ F) (e p: ℝ × Vec) :
    dirD (j555 F) e p = j555 (dirD F e) p := by
  ext i
  rw [← q164 ((q91 hF).differentiable (by simp))]
  change dirD (fun q => dirD F (0,basis (curlA i)) q (curlB i) -
    dirD F (0,basis (curlB i)) q (curlA i)) e p = _
  rw [dirD_sub ((q60 (q65 hF _) _).differentiable (by simp))
    ((q60 (q65 hF _) _).differentiable (by simp))]
  dsimp only
  rw [q164 ((q65 hF _).differentiable (by simp)),
    q164 ((q65 hF _).differentiable (by simp)),
    dirD_comm hF (0,basis (curlA i)) e,dirD_comm hF (0,basis (curlB i)) e]
  rfl
lemma q434 {F G: Field} (hF: Differentiable ℝ F) (hG: Differentiable ℝ G) :
    j555 (fun p => F p-G p) = fun p => j555 F p-j555 G p := by
  funext p
  ext i
  simp only [q429,dirD_sub hF hG,PiLp.sub_apply]
  ring
lemma q431 (F: Field): j555 (fun p => -F p) = fun p => -j555 F p := by
  funext p
  ext i
  simp [q429,dirD,fderiv_fun_neg,PiLp.neg_apply]
  ring
lemma q69 {F: Field} (hF: Zz0 ℝ ∞ F) (t: ℝ) :
    Zz0 ℝ ∞ (fun x => F (t,x)) := hF.comp (contDiff_const.prodMk Zz23)
lemma q433 {F: Field} (hF: Zz0 ℝ ∞ F)
    (t: ℝ) (x: Vec) (i: Fin 3) :
    j555 (j555 F) (t,x) i =
      j565 (divergence (fun y => F (t,y))) x i-laplace (fun y => F (t,y) i) x := by
  rw [q432 ((q91 hF).differentiable (by simp))]
  have he: (fun y => j555 F (t,y)) = curl (fun y => F (t,y)) :=
    funext (q432 (hF.differentiable (by simp)) t)
  rw [he,q129 (q69 hF t)]
lemma q167 {H W: Type*} [Zz1 H] [Zz6 ℝ H]
    [Zz1 W] [Zz6 ℝ W] {F G: H → W} {p: H}
    (h: F =ᶠ[𝓝 p] G) (e: H): dirD F e p = dirD G e p := by
  unfold dirD
  rw [h.fderiv_eq]
lemma q372 {W: Type*} {F G: ℝ × Vec → W}
    (h: ∀ t,0<t → ∀ x,F (t,x)=G (t,x)) {t: ℝ} (ht: 0<t) (x: Vec) :
    F =ᶠ[𝓝 (t,x)] G := by
  filter_upwards [(isOpen_lt Zz4 Zz13).mem_nhds ht] with p hp
  exact h p.1 hp p.2
lemma q430 {F G: Field} {p: ℝ × Vec}
    (h: F =ᶠ[𝓝 p] G): j555 F p=j555 G p := by
  ext i
  simp only [q429,q167 h]
lemma q306 {W: Type*} {F G: ℝ × Vec → W} {a b t: ℝ}
    (h: ∀ r ∈ Ioo a b,∀ x,F (r,x)=G (r,x)) (ht: t ∈ Ioo a b) (x: Vec) :
    F =ᶠ[𝓝 (t,x)] G := by
  filter_upwards [(isOpen_Ioo.preimage Zz13).mem_nhds ht] with p hp
  exact h p.1 hp p.2
lemma q166 {H: Type*} [Zz1 H] [Zz6 ℝ H]
    {F: H → Vec} (hF: Zz0 ℝ ∞ F) (e v p: H) (i: Fin 3) :
    dirD (dirD (fun q => F q i) e) v p = dirD (dirD F e) v p i := by
  have hh: dirD (fun q => F q i) e = fun q => dirD F e q i :=
    funext (fun q => q164 (hF.differentiable (by simp)) q e i)
  rw [hh,q164 ((q65 hF e).differentiable (by simp))]
lemma q489 {F: Field} (hF: Zz0 ℝ ∞ F) (t: ℝ) (x: Vec) (i: Fin 3) :
    waveBox (fun p => F p i) (t,x) = dirD (dirD F (1,0)) (1,0) (t,x) i -
      laplace (fun y => F (t,y) i) x := by
  rw [waveBox_eq (q60 hF i),
    q144 (q60 hF i),q166 hF]
lemma q332 {E B j: Field} {ρ: ℝ × Vec → ℝ} {a b t: ℝ}
    (hE: Zz0 ℝ ∞ E) (hB: Zz0 ℝ ∞ B) (hj: Zz0 ℝ ∞ j)
    (hEt: ∀ r ∈ Ioo a b,∀ x,dirD E (1,0) (r,x)=j555 B (r,x)-j (r,x))
    (hBt: ∀ r ∈ Ioo a b,∀ x,dirD B (1,0) (r,x) = -j555 E (r,x))
    (hDiv: ∀ r ∈ Ioo a b,∀ x,divergence (fun y => E (r,y)) x=ρ (r,x))
    (ht: t ∈ Ioo a b) (x: Vec) (i: Fin 3) :
    waveBox (fun p => E p i) (t,x) = -j565 (fun y => ρ (t,y)) x i-
      dirD j (1,0) (t,x) i := by
  have hdd := q167 (q306 (F:=dirD E (1,0)) (G:=fun p => j555 B p-j p) hEt ht x) (1,0)
  rw [dirD_sub ((q91 hB).differentiable (by simp))
    (hj.differentiable (by simp))] at hdd
  dsimp only at hdd
  rw [q173 hB] at hdd
  have hc := q430 (q306 (F:=dirD B (1,0)) (G:=fun p => -j555 E p) hBt ht x)
  rw [q431] at hc
  rw [hc] at hdd
  rw [q489 hE,hdd,PiLp.sub_apply,PiLp.neg_apply,
    q433 hE]
  have hd: divergence (fun y => E (t,y)) = fun y => ρ (t,y) := funext (hDiv t ht)
  rw [hd]
  ring
lemma q334 {E B j: Field} {a b t: ℝ}
    (hE: Zz0 ℝ ∞ E) (hB: Zz0 ℝ ∞ B) (hj: Zz0 ℝ ∞ j)
    (hEt: ∀ r ∈ Ioo a b,∀ x,dirD E (1,0) (r,x)=j555 B (r,x)-j (r,x))
    (hBt: ∀ r ∈ Ioo a b,∀ x,dirD B (1,0) (r,x) = -j555 E (r,x))
    (hDiv: ∀ r ∈ Ioo a b,∀ x,divergence (fun y => B (r,y)) x=0)
    (ht: t ∈ Ioo a b) (x: Vec) (i: Fin 3) :
    waveBox (fun p => B p i) (t,x) = j555 j (t,x) i := by
  have hdd := q167 (q306 (F:=dirD B (1,0)) (G:=fun p => -j555 E p) hBt ht x) (1,0)
  have hn: dirD (fun p => -j555 E p) (1,0) (t,x) = -dirD (j555 E) (1,0) (t,x) := by
    simp [dirD,fderiv_fun_neg]
  rw [hn,q173 hE] at hdd
  have hc := q430 (q306 (F:=dirD E (1,0)) (G:=fun p => j555 B p-j p) hEt ht x)
  rw [q434 ((q91 hB).differentiable (by simp))
    (hj.differentiable (by simp))] at hc
  dsimp only at hc
  rw [hc] at hdd
  rw [q489 hB,hdd,PiLp.neg_apply,PiLp.sub_apply,
    q433 hB]
  have hd: divergence (fun y => B (t,y)) = fun _ => (0:ℝ) := funext (hDiv t ht)
  rw [hd]
  simp [j565]
end RVM
end
open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open Set MeasureTheory
open Set MeasureTheory Metric Filter ODE
open Set MeasureTheory Filter Metric ODE
open Set MeasureTheory Filter Metric
open scoped Topology NNReal ContDiff
open Set MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace NNReal
open scoped Topology ContDiff NNReal
open scoped Topology ContDiff
open Set Filter MeasureTheory Metric
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace
namespace RVM
lemma q174 {F: ℝ × Vec → ℝ} (hF: Differentiable ℝ F)
    (t: ℝ) (x: Vec) (i: Fin 3) :
    dirD F (0,basis i) (t,x)=j565 (fun y => F (t,y)) x i :=
  (q441 (hF (t,x)) i).symm
lemma q490 {ρ: ℝ × Vec → ℝ} (hρ: Zz0 ℝ ∞ ρ)
    {t: ℝ} (ht: 0<t) (x: Vec) (e: ℝ × Vec) :
    waveBox (dirD (j538 ρ) e) (t,x)=dirD ρ e (t,x) := by
  rw [waveBox_dirD (q89 hρ)]
  apply q167
  exact q372 (fun r hr y => q418 hρ hr.le y) ht x
lemma q423 {ρ: ℝ × Vec → ℝ} (hρ: Zz0 ℝ ∞ ρ)
    (x: Vec) (i: Fin 3): dirD (j538 ρ) (0,basis i) (0,x)=0 := by
  rw [q174 ((q89 hρ).differentiable (by simp))]
  have hh: (fun y => j538 ρ (0,y)) = fun _ => (0:ℝ) :=
    funext (q421 ρ)
  rw [hh]
  simp [j565]
lemma q427 {ρ: ℝ × Vec → ℝ} (hρ: Zz0 ℝ ∞ ρ)
    (x: Vec): dirD (j538 ρ) (1,0) (0,x)=0 := by
  rw [← q147 ((q89 hρ).differentiable (by simp)),
    q422 hρ]
lemma q428 {ρ: ℝ × Vec → ℝ} (hρ: Zz0 ℝ ∞ ρ)
    (x: Vec): dirD (dirD (j538 ρ) (1,0)) (1,0) (0,x)=ρ (0,x) := by
  rw [← q144 (q89 hρ),
    q420 hρ x (le_refl 0)]
  have hh: (fun y => j538 ρ (0,y)) = fun _ => (0:ℝ) :=
    funext (q421 ρ)
  rw [hh]
  simp [laplace,divergence,j565]
lemma q424 {ρ: ℝ × Vec → ℝ} (hρ: Zz0 ℝ ∞ ρ)
    (x: Vec) (i: Fin 3) :
    dirD (dirD (j538 ρ) (0,basis i)) (1,0) (0,x)=0 := by
  rw [dirD_comm (q89 hρ),
    q174 ((q65 (q89 hρ) _).differentiable (by simp))]
  have hh: (fun y => dirD (j538 ρ) (1,0) (0,y)) = fun _ => (0:ℝ) :=
    funext (q427 hρ)
  rw [hh]
  simp [j565]
def j267 (ρ: ℝ × Vec → ℝ) (j: Field) (i: Fin 3): ℝ × Vec → ℝ :=
  fun p => -dirD (j538 ρ) (0,basis i) p - dirD (j538 (fun q => j q i)) (1,0) p
lemma q67 {ρ: ℝ × Vec → ℝ} {j: Field}
    (hρ: Zz0 ℝ ∞ ρ) (hj: Zz0 ℝ ∞ j) (i: Fin 3) :
    Zz0 ℝ ∞ (j267 ρ j i) :=
  (q65 (q89 hρ) _).neg.sub
    (q65 (q89 (q60 hj i)) _)
lemma q202 {ρ: ℝ × Vec → ℝ} {j: Field}
    (hρ: Zz0 ℝ ∞ ρ) (hj: Zz0 ℝ ∞ j) (x: Vec) (i: Fin 3) :
    j267 ρ j i (0,x)=0 := by
  simp only [j267,q423 hρ,
    q427 (q60 hj i),neg_zero,sub_zero]
lemma q203 {ρ: ℝ × Vec → ℝ} {j: Field}
    (hρ: Zz0 ℝ ∞ ρ) (hj: Zz0 ℝ ∞ j) (x: Vec) (i: Fin 3) :
    deriv (fun t => j267 ρ j i (t,x)) 0 = -j (0,x) i := by
  rw [q147 ((q67 hρ hj i).differentiable (by simp))]
  unfold j267
  rw [dirD_sub ((q65 (q89 hρ) _).neg.differentiable (by simp))
    ((q65 (q89 (q60 hj i)) _).differentiable (by simp))]
  dsimp only
  simp only [dirD,fderiv_fun_neg,neg_apply]
  change -dirD (dirD (j538 ρ) (0,basis i)) (1,0) (0,x) -
    dirD (dirD (j538 (fun p => j p i)) (1,0)) (1,0) (0,x) = _
  rw [q424 hρ,q428 (q60 hj i)]
  ring
lemma waveBox_neg (u: ℝ × Vec → ℝ) :
    waveBox (fun p => -u p)=fun p => -waveBox u p := by
  have hd (F: ℝ × Vec → ℝ) (e: ℝ × Vec) :
      dirD (fun p => -F p) e=fun p => -dirD F e p := by
    funext p
    simp [dirD,fderiv_fun_neg]
  funext p
  simp only [waveBox,hd,Finset.sum_neg_distrib]
  ring
lemma q201 {ρ: ℝ × Vec → ℝ} {j: Field}
    (hρ: Zz0 ℝ ∞ ρ) (hj: Zz0 ℝ ∞ j) {t: ℝ} (ht: 0<t)
    (x: Vec) (i: Fin 3) :
    waveBox (j267 ρ j i) (t,x)=
      -j565 (fun y => ρ (t,y)) x i - dirD j (1,0) (t,x) i := by
  unfold j267
  rw [waveBox_sub (q65 (q89 hρ) _).neg
    (q65 (q89 (q60 hj i)) _),
    waveBox_neg]
  dsimp only
  rw [q490 hρ ht,q490 (q60 hj i) ht,
    q174 (hρ.differentiable (by simp)),q164 (hj.differentiable (by simp))]
lemma q331 {E B j: Field} {ρ: ℝ × Vec → ℝ} {T: ℝ}
    (hE: Zz0 ℝ ∞ E) (hB: Zz0 ℝ ∞ B) (hj: Zz0 ℝ ∞ j)
    (hρ: Zz0 ℝ ∞ ρ) (hT: 0≤T)
    (hEt: ∀ r ∈ Icc 0 T,∀ x,dirD E (1,0) (r,x)=j555 B (r,x)-j (r,x))
    (hBt: ∀ r ∈ Ioo 0 T,∀ x,dirD B (1,0) (r,x) = -j555 E (r,x))
    (hDiv: ∀ r ∈ Ioo 0 T,∀ x,divergence (fun y => E (r,y)) x=ρ (r,x))
    (x: Vec) (i: Fin 3) :
    E (T,x) i = freeWave (fun y => E (0,y) i) (fun y => j555 B (0,y) i) (T,x) +
      j267 ρ j i (T,x) := by
  have hg := q60 (q69 hE 0) i
  have hh := q60 (q69 (q91 hB) 0) i
  have hfree := q70 hg hh
  have hpot := q67 hρ hj i
  apply q505 (q60 hE i) (hfree.add hpot) hT
  · intro r hr y
    rw [waveBox_add hfree hpot]
    dsimp only
    rw [freeWave_box hg hh hr.1,q201 hρ hj hr.1,zero_add]
    exact q332 hE hB hj
      (fun r hr => hEt r ⟨hr.1.le,hr.2.le⟩) hBt hDiv hr y i
  · intro y
    rw [q246 hg,q202 hρ hj,add_zero]
  · intro y
    have hfdy: Zz8 ℝ (fun t => freeWave (fun z => E (0,z) i)
        (fun z => j555 B (0,z) i) (t,y)) 0 := by
      exact (((hfree.differentiable (by simp)).comp
        (differentiable_id.prodMk (differentiable_const y))) 0)
    have hpdy: Zz8 ℝ (fun t => j267 ρ j i (t,y)) 0 := by
      exact (((hpot.differentiable (by simp)).comp
        (differentiable_id.prodMk (differentiable_const y))) 0)
    rw [deriv_fun_add hfdy hpdy,
      q247 hg hh,q203 hρ hj,
      q147 ((q60 hE i).differentiable (by simp)),
      q164 (hE.differentiable (by simp)),hEt 0 ⟨le_rfl,hT⟩]
    rfl
def j411 (j: Field) (i: Fin 3): ℝ × Vec → ℝ :=
  fun p => dirD (j538 (fun q => j q (curlB i))) (0,basis (curlA i)) p -
    dirD (j538 (fun q => j q (curlA i))) (0,basis (curlB i)) p
lemma q83 {j: Field} (hj: Zz0 ℝ ∞ j) (i: Fin 3) :
    Zz0 ℝ ∞ (j411 j i) :=
  (q65 (q89 (q60 hj _)) _).sub
    (q65 (q89 (q60 hj _)) _)
lemma q327 {j: Field} (hj: Zz0 ℝ ∞ j) (x: Vec) (i: Fin 3) :
    j411 j i (0,x)=0 := by
  simp only [j411,q423 (q60 hj _),sub_self]
lemma q328 {j: Field} (hj: Zz0 ℝ ∞ j)
    (x: Vec) (i: Fin 3): deriv (fun t => j411 j i (t,x)) 0 = 0 := by
  rw [q147 ((q83 hj i).differentiable (by simp))]
  unfold j411
  rw [dirD_sub ((q65 (q89 (q60 hj _)) _).differentiable (by simp))
    ((q65 (q89 (q60 hj _)) _).differentiable (by simp))]
  dsimp only
  rw [q424 (q60 hj _),
    q424 (q60 hj _),sub_self]
lemma q326 {j: Field} (hj: Zz0 ℝ ∞ j)
    {t: ℝ} (ht: 0<t) (x: Vec) (i: Fin 3) :
    waveBox (j411 j i) (t,x)=j555 j (t,x) i := by
  unfold j411
  rw [waveBox_sub (q65 (q89 (q60 hj _)) _)
    (q65 (q89 (q60 hj _)) _)]
  dsimp only
  rw [q490 (q60 hj _) ht,
    q490 (q60 hj _) ht,
    q164 (hj.differentiable (by simp)),q164 (hj.differentiable (by simp))]
  rfl
lemma q333 {E B j: Field} {T: ℝ}
    (hE: Zz0 ℝ ∞ E) (hB: Zz0 ℝ ∞ B) (hj: Zz0 ℝ ∞ j) (hT: 0≤T)
    (hEt: ∀ r ∈ Ioo 0 T,∀ x,dirD E (1,0) (r,x)=j555 B (r,x)-j (r,x))
    (hBt: ∀ r ∈ Icc 0 T,∀ x,dirD B (1,0) (r,x) = -j555 E (r,x))
    (hDiv: ∀ r ∈ Ioo 0 T,∀ x,divergence (fun y => B (r,y)) x=0)
    (x: Vec) (i: Fin 3) :
    B (T,x) i = freeWave (fun y => B (0,y) i) (fun y => -j555 E (0,y) i) (T,x) +
      j411 j i (T,x) := by
  have hg := q60 (q69 hB 0) i
  have hh := (q60 (q69 (q91 hE) 0) i).neg
  have hfree := q70 hg hh
  have hpot := q83 hj i
  apply q505 (q60 hB i) (hfree.add hpot) hT
  · intro r hr y
    rw [waveBox_add hfree hpot]
    dsimp only
    rw [freeWave_box hg hh hr.1,q326 hj hr.1,zero_add]
    exact q334 hE hB hj hEt
      (fun r hr => hBt r ⟨hr.1.le,hr.2.le⟩) hDiv hr y i
  · intro y
    rw [q246 hg,q327 hj,add_zero]
  · intro y
    have hfdy: Zz8 ℝ (fun t => freeWave (fun z => B (0,z) i)
        (fun z => -j555 E (0,z) i) (t,y)) 0 := by
      exact (((hfree.differentiable (by simp)).comp
        (differentiable_id.prodMk (differentiable_const y))) 0)
    have hpdy: Zz8 ℝ (fun t => j411 j i (t,y)) 0 := by
      exact (((hpot.differentiable (by simp)).comp
        (differentiable_id.prodMk (differentiable_const y))) 0)
    rw [deriv_fun_add hfdy hpdy,
      q247 hg hh,q328 hj,
      q147 ((q60 hB i).differentiable (by simp)),
      q164 (hB.differentiable (by simp)),hBt 0 ⟨le_rfl,hT⟩]
    simp
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace
namespace RVM
def spaceDiv (F: Field) (p: ℝ × Vec): ℝ :=
  ∑ i: Fin 3,dirD F (0,basis i) p i
lemma q435 {F: Field} (hF: Differentiable ℝ F) (t: ℝ) (x: Vec) :
    spaceDiv F (t,x) = divergence (fun y => F (t,y)) x := by
  unfold spaceDiv divergence
  apply Finset.sum_congr rfl
  intro i _
  have hc: Differentiable ℝ (fun p => F p i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) i).differentiable.comp hF
  rw [q441 (hc (t,x))]
  exact (q164 hF (t,x) (0,basis i) i).symm
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open Set MeasureTheory
open Set MeasureTheory Metric Filter ODE
open Set MeasureTheory Filter Metric ODE
open Set MeasureTheory Filter Metric
open scoped Topology NNReal ContDiff
open Set MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace NNReal
open scoped Topology ContDiff NNReal
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff RealInnerProductSpace
open scoped Topology ContDiff
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal RealInnerProductSpace
namespace RVM
end RVM
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal
namespace RVM
lemma j15.position_lipschitz {E B: Field} {T: ℝ}
    (F: j15 E B T) (z: Phase) :
    LipschitzOnWith 1 (fun t => (F.flow z t).1) (Icc 0 T) := by
  apply (convex_Icc 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun t ht => (F.ode z t ht).fst)
  intro t _
  exact_mod_cast (q359 (F.flow z t).2).le
lemma j15.continuousOn_joint {E B: Field} {T: ℝ}
    (F: j15 E B T) (hT: 0≤T)
    (hE: Zz19 E (Icc 0 T ×ˢ (univ: Set Vec)))
    (hB: Zz19 B (Icc 0 T ×ˢ (univ: Set Vec))) :
    Zz19 (fun p: ℝ × Phase => F.flow p.2 p.1)
      (Icc 0 T ×ˢ (univ: Set Phase)) := by
  intro p hp
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod (isCompact_closedBall p.2.1 (T+1))).bddAbove_image
    ((hE.norm.add hB.norm).mono (prod_mono Subset.rfl (subset_univ _)))
  let L: ℝ≥0 := ⟨max 1 M,zero_le_one.trans (le_max_left _ _)⟩
  have hpos (z: Phase) (hz: z ∈ ball p.2 (1/2:ℝ)) (t: ℝ) (ht: t ∈ Icc 0 T) :
      (F.flow z t).1 ∈ closedBall p.2.1 (T+1) := by
    have hh := (F.position_lipschitz z).dist_le_mul t ht 0 ⟨le_rfl,hT⟩
    simp only [F.initial,NNReal.coe_one,one_mul,Real.dist_eq,sub_zero,abs_of_nonneg ht.1] at hh
    have hz': dist z.1 p.2.1 < (1/2:ℝ) := (le_max_left _ _).trans_lt hz
    exact (dist_triangle _ z.1 _).trans (add_le_add hh hz'.le) |>.trans (by linarith [ht.2])
  have hLip (z: Phase) (hz: z ∈ ball p.2 (1/2:ℝ)) :
      LipschitzOnWith L (F.flow z) (Icc 0 T) := by
    apply (convex_Icc 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (F.ode z)
    intro t ht
    apply NNReal.coe_le_coe.mp
    change ‖j400 E B (t,F.flow z t)‖ ≤ max 1 M
    rw [j400,j406,Prod.norm_def]
    apply max_le
    · exact (q359 _).le.trans (le_max_left _ _)
    · calc
        _ ≤ ‖E (t,(F.flow z t).1)‖+‖B (t,(F.flow z t).1)‖ := by
          exact (norm_add_le _ _).trans (add_le_add le_rfl
            ((q341 _ _).trans
              (mul_le_of_le_one_left (Zz17 _) (q359 _).le)))
        _ ≤ M := hM ⟨(t,(F.flow z t).1),⟨ht,hpos z hz t ht⟩,rfl⟩
        _ ≤ _ := Zz22 _ _
  have hc: ContinuousAt (fun z => F.flow z p.1) p.2 := (F.label p.2 p.1 hp.1).continuousAt
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ,hδ,hlabel⟩ := Metric.continuousAt_iff.mp hc (ε/2) (by positivity)
  refine ⟨min (1/2:ℝ) (min δ (ε/(2*((L:ℝ)+1)))),by positivity,?_⟩
  intro q hq hdist
  have hd₁: dist q.1 p.1 < ε/(2*((L:ℝ)+1)) :=
    (le_max_left _ _).trans_lt (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hd₂: dist q.2 p.2 < δ :=
    (Zz22 _ _).trans_lt (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hqball: q.2 ∈ ball p.2 (1/2:ℝ) :=
    (Zz22 _ _).trans_lt (hdist.trans_le (min_le_left _ _))
  have hh: (L:ℝ)*dist q.1 p.1 < ε/2 := by
    have hh := (lt_div_iff₀ (show 0<2*((L:ℝ)+1) by positivity)).mp hd₁
    nlinarith [dist_nonneg (x := q.1) (y := p.1)]
  exact (dist_triangle _ (F.flow q.2 p.1) _).trans_lt
    (add_lt_add_of_le_of_lt ((hLip q.2 hqball).dist_le_mul q.1 hq.1 p.1 hp.1)
      (hlabel hd₂) |>.trans_le (by linarith))
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
section
open Set MeasureTheory Metric Filter ODE
open scoped Topology NNReal ContDiff
namespace RVM
universe u
lemma q92 {E: Type u} [Zz1 E] [Zz6 ℝ E]
    {f: ℝ × E → E} (hf: Zz0 ℝ ∞ f) :
    Zz0 ℝ ∞ (j562 f) := by
  have h := (hf.fderiv_right (by simp: (∞: WithTop ℕ∞) + 1 ≤ ∞)).clm_comp
    (Zz5 (c := ContinuousLinearMap.inr ℝ ℝ E))
  convert h using 1
  funext z
  exact ((hf.differentiable (by simp) z).hasFDerivAt.comp z.2
    ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))).fderiv
lemma q411 {E: Type u} [Zz1 E] [Zz6 ℝ E]
    [FiniteDimensional ℝ E] {f: ℝ × E → E} {T: ℝ}
    (hf: Zz0 ℝ 1 f) {α β: ℝ → E}
    (hα: ∀ t ∈ Icc 0 T,Zz15 α (f (t,α t)) (Icc 0 T) t)
    (hβ: ∀ t ∈ Icc 0 T,Zz15 β (f (t,β t)) (Icc 0 T) t)
    (h0: α 0 = β 0): EqOn α β (Icc 0 T) := by
  have hαc := HasDerivWithinAt.continuousOn hα
  have hβc := HasDerivWithinAt.continuousOn hβ
  obtain ⟨R,hR⟩ := ((isCompact_Icc.image_of_continuousOn hαc).union
    (isCompact_Icc.image_of_continuousOn hβc)).isBounded.subset_closedBall (0: E)
  obtain ⟨K,hK⟩ := hf.contDiffOn.exists_lipschitzOnWith (by norm_num)
    ((convex_Icc 0 T).prod (convex_closedBall (0: E) R))
    (isCompact_Icc.prod (isCompact_closedBall (0: E) R))
  apply ODE_solution_unique_of_mem_Icc_right (v := fun t x => f (t,x))
    (s := fun _ => closedBall (0: E) R) (K := K) _ hαc _ _ hβc _ _ h0
  · intro t ht
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [Prod.dist_eq,dist_self,max_eq_right (dist_nonneg: 0 ≤ dist x y)]
      using hK.dist_le_mul (t,x) ⟨Ico_subset_Icc_self ht,hx⟩
        (t,y) ⟨Ico_subset_Icc_self ht,hy⟩
  · intro t ht
    exact (hα t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)
  · intro t ht
    exact hR (Or.inl ⟨t,Ico_subset_Icc_self ht,rfl⟩)
  · intro t ht
    exact (hβ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)
  · intro t ht
    exact hR (Or.inr ⟨t,Ico_subset_Icc_self ht,rfl⟩)
def j1 (n: ℕ): Prop :=
  ∀ (E Z: Type u) [Zz1 E] [Zz6 ℝ E] [FiniteDimensional ℝ E]
    [Zz1 Z] [Zz6 ℝ Z]
    (f: ℝ × E → E) (T L: ℝ) (U: Set Z) (g: Z → E) (α: Z → ℝ → E),
    0 < T → 0 ≤ L → Zz0 ℝ ∞ f →
    (∀ t ∈ Icc 0 T,∀ x,‖f (t,x)‖ ≤ L) →
    IsOpen U → Zz10 ℝ ∞ g U →
    (∀ x ∈ U,α x 0 = g x) →
    (∀ x ∈ U,∀ t ∈ Icc 0 T,
      Zz15 (α x) (f (t,α x t)) (Icc 0 T) t) →
    Zz10 ℝ n (fun z: ℝ × Z => α z.2 z.1) (Ioo 0 T ×ˢ U)
lemma q12 {E: Type u} [Zz1 E] [Zz6 ℝ E]
    [FiniteDimensional ℝ E] {f: ℝ × E → E} (hf: Zz0 ℝ ∞ f) (T R: ℝ) :
    ∃ g: ℝ × E → E,∃ L: ℝ,0 ≤ L ∧ Zz0 ℝ ∞ g ∧
      (∀ t ∈ Icc 0 T,∀ x,‖g (t,x)‖ ≤ L) ∧
      ∀ t x,x ∈ closedBall (0: E) R → g (t,x) = f (t,x) := by
  let χ: ContDiffBump (0: E) := ⟨max 0 R + 1,max 0 R + 2,by positivity,by linarith⟩
  let g: ℝ × E → E := fun z => χ z.2 • f z
  have hg: Zz0 ℝ ∞ g := (χ.contDiff.comp Zz14).smul hf
  obtain ⟨L,hL⟩ := (isCompact_Icc.prod (isCompact_closedBall (0: E) χ.rOut)).bddAbove_image
    hg.continuous.norm.continuousOn
  refine ⟨g,max 0 L,le_max_left _ _,hg,?_,?_⟩
  · intro t ht x
    by_cases hx: x ∈ closedBall (0: E) χ.rOut
    · exact (hL ⟨(t,x),⟨ht,hx⟩,rfl⟩).trans (Zz22 _ _)
    have hz: χ x = 0 := by
      apply Function.notMem_support.mp
      rw [χ.support_eq]
      exact fun hm => hx (ball_subset_closedBall hm)
    simp only [g,hz,zero_smul,norm_zero]
    exact le_max_left _ _
  · intro t x hx
    have hm: x ∈ closedBall (0: E) χ.rIn := by
      exact closedBall_subset_closedBall (by dsimp [χ]; linarith [Zz22 (0: ℝ) R]) hx
    change χ x • f (t,x) = f (t,x)
    rw [χ.one_of_mem_closedBall hm,one_smul]
lemma q43 {E Z: Type u}
    [Zz1 E] [Zz6 ℝ E] [FiniteDimensional ℝ E]
    [Zz1 Z] [Zz6 ℝ Z]
    {f: ℝ × E → E} {T: ℝ} {U: Set Z} {V: Set E} {g: Z → E}
    {α: Z → ℝ → E} {β: E → ℝ → E} {n: ℕ} {t: ℝ} {x: Z}
    (hf: Zz0 ℝ 1 f) (hU: IsOpen U) (hV: IsOpen V)
    (hg: Zz10 ℝ n g U)
    (hα0: ∀ x ∈ U,α x 0 = g x)
    (hαd: ∀ x ∈ U,∀ t ∈ Icc 0 T,
      Zz15 (α x) (f (t,α x t)) (Icc 0 T) t)
    (hβ0: ∀ y ∈ V,β y 0 = y)
    (hβd: ∀ y ∈ V,∀ t ∈ Icc 0 T,
      Zz15 (β y) (f (t,β y t)) (Icc 0 T) t)
    (hβ: Zz10 ℝ n (fun z: ℝ × E => β z.2 z.1) (Ioo 0 T ×ˢ V))
    (ht: t ∈ Ioo 0 T) (hx: x ∈ U) (hmem: g x ∈ V) :
    Zz28 ℝ n (fun z: ℝ × Z => α z.2 z.1) (t,x) := by
  have hgc := (hg.contDiffAt (hU.mem_nhds hx)).comp (t,x) contDiffAt_snd
  have hh := (hβ.contDiffAt ((isOpen_Ioo.prod hV).mem_nhds ⟨ht,hmem⟩)).comp
    (t,x) (contDiffAt_fst.prodMk hgc)
  apply hh.congr_of_eventuallyEq
  have heU: ∀ᶠ z: ℝ × Z in 𝓝 (t,x),z.2 ∈ U :=
    continuousAt_snd.eventually (hU.mem_nhds hx)
  have heV: ∀ᶠ z: ℝ × Z in 𝓝 (t,x),g z.2 ∈ V :=
    hgc.continuousAt.eventually (hV.mem_nhds hmem)
  have heT: ∀ᶠ z: ℝ × Z in 𝓝 (t,x),z.1 ∈ Ioo 0 T :=
    continuousAt_fst.eventually (isOpen_Ioo.mem_nhds ht)
  filter_upwards [heU,heV,heT] with z hzU hzV hzT
  exact q411 hf (hαd z.2 hzU) (hβd (g z.2) hzV)
    ((hα0 z.2 hzU).trans (hβ0 (g z.2) hzV).symm) (Ioo_subset_Icc_self hzT)
lemma q11: j1.{u} 0 := by
  intro E Z _ _ _ _ _ f T L U g α hT hL hf hb hU hg hα0 hαd z hz
  obtain ⟨β,A,K,hsol,hLip⟩ := q213 hT hL
    (contDiff_infty.mp hf 2).contDiffOn hb (g z.2)
  have hβc: Zz19 (fun w: ℝ × E => β w.2 w.1)
      (Icc 0 T ×ˢ closedBall (g z.2) (1/2: ℝ)) :=
    q111
      (fun y hy => HasDerivWithinAt.continuousOn (hsol y hy).2.2.1)
      (fun t ht => (hLip t ht).1)
  have hreg: Zz10 ℝ 0 (fun w: ℝ × E => β w.2 w.1)
      (Ioo 0 T ×ˢ ball (g z.2) (1/2: ℝ)) :=
    contDiffOn_zero.mpr (hβc.mono (prod_mono Ioo_subset_Icc_self ball_subset_closedBall))
  exact (q43 (hf.of_le (by simp)) hU isOpen_ball (hg.of_le (by simp))
    hα0 hαd (fun y hy => (hsol y (ball_subset_closedBall hy)).1)
    (fun y hy => (hsol y (ball_subset_closedBall hy)).2.2.1)
    hreg hz.1 hz.2 (by simp)).contDiffWithinAt
lemma q10 {n: ℕ} (hn: j1.{u} n) :
    j1.{u} (n+1) := by
  intro E Z _ _ _ _ _ f T L U g α hT hL hf hb hU hg hα0 hαd z hz
  obtain ⟨β,A,K,hsol,hLip⟩ := q213 hT hL
    (contDiff_infty.mp hf 2).contDiffOn hb (g z.2)
  have hβc: Zz19 (fun w: ℝ × E => β w.2 w.1)
      (Icc 0 T ×ˢ closedBall (g z.2) (1/2: ℝ)) :=
    q111
      (fun y hy => HasDerivWithinAt.continuousOn (hsol y hy).2.2.1)
      (fun t ht => (hLip t ht).1)
  have hAc: Zz19 (fun w: ℝ × E => A w.2 w.1)
      (Icc 0 T ×ˢ closedBall (g z.2) (1/2: ℝ)) :=
    q111
      (fun y hy => HasDerivWithinAt.continuousOn (hsol y hy).2.2.2.1)
      (fun t ht => (hLip t ht).2)
  obtain ⟨R,hR⟩ := (isCompact_Icc.prod (isCompact_closedBall (g z.2) (1/2: ℝ))).bddAbove_image
    (hβc.prodMk hAc).norm
  let F: ℝ × (E × (E →L[ℝ] E)) → E × (E →L[ℝ] E) :=
    fun w => (f (w.1,w.2.1),(j562 f (w.1,w.2.1)).comp w.2.2)
  have hp: Zz0 ℝ ∞ (fun w: ℝ × (E × (E →L[ℝ] E)) => (w.1,w.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp Zz14)
  have hF: Zz0 ℝ ∞ F := (hf.comp hp).prodMk
    (((q92 hf).comp hp).clm_comp (contDiff_snd.comp Zz14))
  obtain ⟨Fc,Lc,hLc,hFc,hFcb,hFceq⟩ := q12 hF T R
  have heq (x: E) (hx: x ∈ closedBall (g z.2) (1/2: ℝ)) (t: ℝ) (ht: t ∈ Icc 0 T) :
      Fc (t,(β x t,A x t)) = F (t,(β x t,A x t)) := by
    apply hFceq
    simpa only [mem_closedBall,dist_zero_right] using hR ⟨(t,x),⟨ht,hx⟩,rfl⟩
  have hlift: Zz10 ℝ n (fun w: ℝ × E => (β w.2 w.1,A w.2 w.1))
      (Ioo 0 T ×ˢ ball (g z.2) (1/2: ℝ)) := by
    apply hn (E × (E →L[ℝ] E)) E Fc T Lc (ball (g z.2) (1/2: ℝ))
      (fun x => (x,ContinuousLinearMap.id ℝ E)) (fun x t => (β x t,A x t))
      hT hLc hFc hFcb isOpen_ball (contDiff_id.prodMk Zz5).contDiffOn
    · intro x hx
      exact Prod.ext (hsol x (ball_subset_closedBall hx)).1
        (hsol x (ball_subset_closedBall hx)).2.1
    · intro x hx t ht
      rw [heq x (ball_subset_closedBall hx) t ht]
      exact ((hsol x (ball_subset_closedBall hx)).2.2.1 t ht).prodMk
        ((hsol x (ball_subset_closedBall hx)).2.2.2.1 t ht)
  have hβn: Zz10 ℝ n (fun w: ℝ × E => β w.2 w.1)
      (Ioo 0 T ×ˢ ball (g z.2) (1/2: ℝ)) := contDiff_fst.comp_contDiffOn hlift
  have hAn: Zz10 ℝ n (fun w: ℝ × E => A w.2 w.1)
      (Ioo 0 T ×ˢ ball (g z.2) (1/2: ℝ)) := contDiff_snd.comp_contDiffOn hlift
  let D: ℝ × E → (ℝ × E →L[ℝ] E) := fun w =>
    (ContinuousLinearMap.toSpanSingleton ℝ (f (w.1,β w.2 w.1))).coprod (A w.2 w.1)
  have hDn: Zz10 ℝ n D (Ioo 0 T ×ˢ ball (g z.2) (1/2: ℝ)) := by
    have hfn := (contDiff_infty.mp hf n).comp_contDiffOn
      (contDiffOn_fst.prodMk hβn)
    have hcol := (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := E)).contDiff.comp_contDiffOn hfn
    exact (hcol.clm_comp (contDiffOn_const (c := ContinuousLinearMap.fst ℝ ℝ E))).add
      (hAn.clm_comp (contDiffOn_const (c := ContinuousLinearMap.snd ℝ ℝ E)))
  have hβd (w: ℝ × E) (hw: w ∈ Ioo 0 T ×ˢ ball (g z.2) (1/2: ℝ)) :
      Zz24 (fun v: ℝ × E => β v.2 v.1) (D w) w := by
    exact (q269 hf.continuous.continuousOn
      (hβc.mono (prod_mono Subset.rfl ball_subset_closedBall))
      (hAc.mono (prod_mono Subset.rfl ball_subset_closedBall))
      (fun x hx => (hsol x (ball_subset_closedBall hx)).2.2.1)
      (fun t ht x hx => q268 hT
        (contDiff_infty.mp hf 2).contDiffOn hsol (fun t ht => (hLip t ht).1) hx ht)
      hw.1 hw.2).hasFDerivAt
  have hreg: Zz10 ℝ (n+1) (fun w: ℝ × E => β w.2 w.1)
      (Ioo 0 T ×ˢ ball (g z.2) (1/2: ℝ)) := by
    intro w hw
    have hnh := (isOpen_Ioo.prod isOpen_ball).mem_nhds hw
    exact (contDiffAt_succ_iff_hasFDerivAt.mpr
      ⟨D,⟨Ioo 0 T ×ˢ ball (g z.2) (1/2: ℝ),hnh,hβd⟩,hDn.contDiffAt hnh⟩).contDiffWithinAt
  exact (q43 (contDiff_infty.mp hf 1) hU isOpen_ball (contDiffOn_infty.mp hg (n+1))
    hα0 hαd (fun y hy => (hsol y (ball_subset_closedBall hy)).1)
    (fun y hy => (hsol y (ball_subset_closedBall hy)).2.2.1)
    hreg hz.1 hz.2 (by simp)).contDiffWithinAt
lemma q9 (n: ℕ): j1.{u} n := by
  induction n with
  | zero => exact q11
  | succ n hn => exact q10 hn
lemma q50 {E Z: Type u}
    [Zz1 E] [Zz6 ℝ E] [FiniteDimensional ℝ E]
    [Zz1 Z] [Zz6 ℝ Z]
    {f: ℝ × E → E} {T L: ℝ} {U: Set Z} {g: Z → E} {α: Z → ℝ → E}
    (hT: 0 < T) (hL: 0 ≤ L) (hf: Zz0 ℝ ∞ f)
    (hb: ∀ t ∈ Icc 0 T,∀ x,‖f (t,x)‖ ≤ L)
    (hU: IsOpen U) (hg: Zz10 ℝ ∞ g U)
    (hα0: ∀ x ∈ U,α x 0 = g x)
    (hαd: ∀ x ∈ U,∀ t ∈ Icc 0 T,
      Zz15 (α x) (f (t,α x t)) (Icc 0 T) t) :
    Zz10 ℝ ∞ (fun z: ℝ × Z => α z.2 z.1) (Ioo 0 T ×ˢ U) := by
  rw [contDiffOn_infty]
  intro n
  exact q9 n E Z f T L U g α hT hL hf hb hU hg hα0 hαd
lemma j15.contDiffOn_joint {E B: Field} {T: ℝ}
    (F: j15 E B T) (hT: 0 < T)
    (hE: Zz0 ℝ ∞ E) (hB: Zz0 ℝ ∞ B) :
    Zz10 ℝ ∞ (fun w: ℝ × Phase => F.flow w.2 w.1)
      (Ioo 0 T ×ˢ (univ: Set Phase)) := by
  have hc := F.continuousOn_joint hT.le hE.continuous.continuousOn hB.continuous.continuousOn
  have hf := q82 hE hB
  intro z hz
  obtain ⟨R,hR⟩ := (isCompact_Icc.prod (isCompact_closedBall z.2 (1: ℝ))).bddAbove_image
    (hc.mono (prod_mono Subset.rfl (subset_univ _))).norm
  obtain ⟨f,L,hL,hf,hb,heq⟩ := q12 hf T R
  have hreg: Zz10 ℝ ∞ (fun w: ℝ × Phase => F.flow w.2 w.1)
      (Ioo 0 T ×ˢ ball z.2 1) := by
    apply q50 hT hL hf hb isOpen_ball contDiffOn_id
      (fun x _ => F.initial x)
    intro x hx t ht
    rw [heq t (F.flow x t) (by
      simpa only [mem_closedBall,dist_zero_right] using
        hR ⟨(t,x),⟨ht,ball_subset_closedBall hx⟩,rfl⟩)]
    exact F.ode x t ht
  exact (hreg.contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds
    ⟨hz.1,mem_ball_self zero_lt_one⟩)).contDiffWithinAt
lemma q44 {Q: Type u}
    [Zz1 Q] [Zz6 ℝ Q] [FiniteDimensional ℝ Q]
    {α: Q → ℝ → Q} {v x: Q} {A: Q →L[ℝ] Q} {T t: ℝ}
    (hbij: ∀ s ∈ Ioo 0 T,Function.Bijective (α · s)) (ht: t ∈ Ioo 0 T)
    (hA: A.det = 1)
    (hα: Zz24 (fun z: ℝ × Q => α z.2 z.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ v).coprod A) (t,x))
    (hreg: Zz28 ℝ ∞ (fun z: ℝ × Q => α z.2 z.1) (t,x)) :
    Zz28 ℝ ∞ (j384 α) (t,α x t) := by
  obtain ⟨e,D,he,hD,hder⟩ := q307 hA
  let Φ: ℝ × Q → ℝ × Q := fun z => (z.1,α z.2 z.1)
  have hΦd: Zz24 Φ (e: (ℝ × Q) →L[ℝ] (ℝ × Q)) (t,x) := by
    rw [he]
    exact hasFDerivAt_fst.prodMk hα
  have hΦc: Zz28 ℝ ∞ Φ (t,x) := contDiffAt_fst.prodMk hreg
  have hn: (∞: WithTop ℕ∞) ≠ 0 := by simp
  let Z := hΦc.localInverse hΦd hn
  have hZ: Zz28 ℝ ∞ Z (t,α x t) := hΦc.to_localInverse hΦd hn
  have hr := (hΦc.hasStrictFDerivAt' hΦd hn).eventually_right_inverse
  have heq: j384 α =ᶠ[𝓝 (t,α x t)] (fun z => (Z z).2) := by
    have htime: ∀ᶠ z: ℝ × Q in 𝓝 (t,α x t),z.1 ∈ Ioo 0 T :=
      continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds ht)
    filter_upwards [hr,htime] with z hz hzt
    have hx: (Z z).1 = z.1 := by
      have hh := congrArg Prod.fst hz
      exact hh
    have hy: α (Z z).2 z.1 = z.2 := by
      have hh := congrArg Prod.snd hz
      change α (Z z).2 (Z z).1 = z.2 at hh
      rwa [hx] at hh
    apply (hbij z.1 hzt).1
    exact (Function.invFun_eq ((hbij z.1 hzt).2 z.2)).trans hy.symm
  exact hZ.snd.congr_of_eventuallyEq heq
lemma j15.contDiffOn_inverse {E B: Field} {T: ℝ}
    (F: j15 E B T) (hT: 0 < T)
    (hE: Zz0 ℝ ∞ E) (hB: Zz0 ℝ ∞ B) :
    Zz10 ℝ ∞ (j384 F.flow) (Ioo 0 T ×ˢ (univ: Set Phase)) := by
  intro z hz
  let y := j384 F.flow z
  have hy: F.flow y z.1 = z.2 := F.flow_inversePhase (Ioo_subset_Icc_self hz.1) z.2
  have hh := q44
    (fun s hs => F.bijective s (Ioo_subset_Icc_self hs)) hz.1
    (F.det_one y z.1 (Ioo_subset_Icc_self hz.1))
    (F.joint y z.1 hz.1).hasFDerivAt
    ((F.contDiffOn_joint hT hE hB).contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      ⟨hz.1,mem_univ y⟩))
  simpa only [hy] using hh.contDiffWithinAt
structure j23 (E B: Field) (R: ℝ) where
  forward: Phase → ℝ → Phase
  backward: ℝ × Phase → Phase
  initial: ∀ z,forward z 0 = z
  ode: ∀ z t,t ∈ Ioo (-R) R →
    Zz21 (forward z) (j400 E B (t,forward z t)) t
  smooth_forward: Zz10 ℝ ∞ (fun w: ℝ × Phase => forward w.2 w.1)
    (Ioo (-R) R ×ˢ (univ: Set Phase))
  smooth_backward: Zz10 ℝ ∞ backward (Ioo (-R) R ×ˢ (univ: Set Phase))
  left_inverse: ∀ t ∈ Ioo (-R) R,∀ z,backward (t,forward z t) = z
  right_inverse: ∀ t ∈ Ioo (-R) R,∀ z,forward (backward (t,z)) t = z
lemma q220 {E B: Field} {R: ℝ} (hR: 0 < R)
    (hE: Zz0 ℝ ∞ E) (hB: Zz0 ℝ ∞ B) :
    Nonempty (j23 E B R) := by
  let E': Field := fun z => E (z.1-R,z.2)
  let B': Field := fun z => B (z.1-R,z.2)
  have hs: Zz0 ℝ ∞ (fun z: ℝ × Vec => (z.1-R,z.2)) :=
    (contDiff_fst.sub Zz5).prodMk Zz14
  have hE': Zz0 ℝ ∞ E' := hE.comp hs
  have hB': Zz0 ℝ ∞ B' := hB.comp hs
  obtain ⟨F⟩ := q218 (show 0 < 2*R by positivity)
    (contDiff_infty.mp hE' 2).contDiffOn (contDiff_infty.mp hB' 2).contDiffOn
  have hmid: R ∈ Ioo 0 (2*R) := ⟨hR,by linarith⟩
  have htime {t: ℝ} (ht: t ∈ Ioo (-R) R): t+R ∈ Ioo 0 (2*R) :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hfc := F.contDiffOn_joint (by positivity) hE' hB'
  have hic := F.contDiffOn_inverse (by positivity) hE' hB'
  have hfmid: Zz0 ℝ ∞ (fun z => F.flow z R) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    exact (hfc.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      ⟨hmid,mem_univ z⟩)).comp z (contDiffAt_const.prodMk contDiffAt_id)
  have himid: Zz0 ℝ ∞ (fun z => j384 F.flow (R,z)) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    exact (hic.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      ⟨hmid,mem_univ z⟩)).comp z (contDiffAt_const.prodMk contDiffAt_id)
  let fw: Phase → ℝ → Phase := fun z t => F.flow (j384 F.flow (R,z)) (t+R)
  let bw: ℝ × Phase → Phase := fun w => F.flow (j384 F.flow (w.1+R,w.2)) R
  refine ⟨⟨fw,bw,?_,?_,?_,?_,?_,?_⟩⟩
  · intro z
    simpa only [fw,zero_add] using F.flow_inversePhase (Ioo_subset_Icc_self hmid) z
  · intro z t ht
    have hd := (F.ode (j384 F.flow (R,z)) (t+R) (Ioo_subset_Icc_self (htime ht))).hasDerivAt
      (Icc_mem_nhds (htime ht).1 (htime ht).2)
    simpa [fw,E',B',j400,j406,Function.comp_def] using
      hd.scomp t ((hasDerivAt_id t).add_const R)
  · exact hfc.comp ((contDiff_fst.add Zz5).prodMk
        (himid.comp Zz14)).contDiffOn (fun _ hw => ⟨htime hw.1,mem_univ _⟩)
  · exact hfmid.comp_contDiffOn
      (hic.comp ((contDiff_fst.add Zz5).prodMk Zz14).contDiffOn
        (fun _ hw => ⟨htime hw.1,mem_univ _⟩))
  · intro t ht z
    change F.flow (j384 F.flow
      (t+R,F.flow (j384 F.flow (R,z)) (t+R))) R = z
    rw [F.inversePhase_flow (Ioo_subset_Icc_self (htime ht))]
    exact F.flow_inversePhase (Ioo_subset_Icc_self hmid) z
  · intro t ht z
    change F.flow (j384 F.flow
      (R,F.flow (j384 F.flow (t+R,z)) R)) (t+R) = z
    rw [F.inversePhase_flow (Ioo_subset_Icc_self hmid)]
    exact F.flow_inversePhase (Ioo_subset_Icc_self (htime ht)) z
lemma q412 {Q: Type u}
    [Zz1 Q] [Zz6 ℝ Q] [FiniteDimensional ℝ Q]
    {f: ℝ × Q → Q} {a b t₀: ℝ} (hf: Zz0 ℝ 1 f) {α β: ℝ → Q}
    (hα: ∀ t ∈ Icc a b,Zz21 α (f (t,α t)) t)
    (hβ: ∀ t ∈ Icc a b,Zz21 β (f (t,β t)) t)
    (ht₀: t₀ ∈ Ioo a b) (h0: α t₀ = β t₀): EqOn α β (Icc a b) := by
  have hαc: Zz19 α (Icc a b) := fun _ ht => (hα _ ht).continuousAt.continuousWithinAt
  have hβc: Zz19 β (Icc a b) := fun _ ht => (hβ _ ht).continuousAt.continuousWithinAt
  obtain ⟨R,hR⟩ := ((isCompact_Icc.image_of_continuousOn hαc).union
    (isCompact_Icc.image_of_continuousOn hβc)).isBounded.subset_closedBall (0: Q)
  obtain ⟨K,hK⟩ := hf.contDiffOn.exists_lipschitzOnWith (by norm_num)
    ((convex_Icc a b).prod (convex_closedBall (0: Q) R))
    (isCompact_Icc.prod (isCompact_closedBall (0: Q) R))
  apply ODE_solution_unique_of_mem_Icc (v := fun t x => f (t,x))
    (s := fun _ => closedBall (0: Q) R) (K := K) _ ht₀ hαc _ _ hβc _ _ h0
  · intro t ht
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [Prod.dist_eq,dist_self,max_eq_right (dist_nonneg: 0 ≤ dist x y)]
      using hK.dist_le_mul (t,x) ⟨Ioo_subset_Icc_self ht,hx⟩
        (t,y) ⟨Ioo_subset_Icc_self ht,hy⟩
  · intro t ht
    exact hα t (Ioo_subset_Icc_self ht)
  · intro t ht
    exact hR (Or.inl ⟨t,Ioo_subset_Icc_self ht,rfl⟩)
  · intro t ht
    exact hβ t (Ioo_subset_Icc_self ht)
  · intro t ht
    exact hR (Or.inr ⟨t,Ioo_subset_Icc_self ht,rfl⟩)
lemma j23.agree {E B: Field} {R S t: ℝ}
    (F: j23 E B R) (G: j23 E B S)
    (hE: Zz0 ℝ ∞ E) (hB: Zz0 ℝ ∞ B)
    (htR: |t| < R) (htS: |t| < S) (z: Phase): F.forward z t = G.forward z t := by
  let r := (|t|+min R S)/2
  have hr: |t| < r := by dsimp [r]; have := lt_min htR htS; linarith
  have hrR: r < R := by dsimp [r]; linarith [min_le_left R S]
  have hrS: r < S := by dsimp [r]; linarith [min_le_right R S]
  have hr0: 0 < r := (abs_nonneg t).trans_lt hr
  have hsubR: Icc (-r) r ⊆ Ioo (-R) R := by
    intro u hu; exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hsubS: Icc (-r) r ⊆ Ioo (-S) S := by
    intro u hu; exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
  exact q412 (contDiff_infty.mp (q82 hE hB) 1)
    (fun u hu => F.ode z u (hsubR hu)) (fun u hu => G.ode z u (hsubS hu))
    ⟨by linarith,hr0⟩ ((F.initial z).trans (G.initial z).symm)
    ⟨by linarith [(neg_le_abs t)],by linarith [le_abs_self t]⟩
lemma j23.backward_agree {E B: Field} {R S t: ℝ}
    (F: j23 E B R) (G: j23 E B S)
    (hE: Zz0 ℝ ∞ E) (hB: Zz0 ℝ ∞ B)
    (htR: |t| < R) (htS: |t| < S) (z: Phase): F.backward (t,z) = G.backward (t,z) := by
  have hR: t ∈ Ioo (-R) R := abs_lt.mp htR
  have hS: t ∈ Ioo (-S) S := abs_lt.mp htS
  calc
    F.backward (t,z) = F.backward (t,G.forward (G.backward (t,z)) t) := by
      rw [G.right_inverse t hS z]
    _ = F.backward (t,F.forward (G.backward (t,z)) t) := by
      rw [F.agree G hE hB htR htS]
    _ = G.backward (t,z) := F.left_inverse t hR _
structure j19 (E B: Field) where
  forward: Phase → ℝ → Phase
  backward: ℝ × Phase → Phase
  initial: ∀ z,forward z 0 = z
  ode: ∀ z t,Zz21 (forward z) (j400 E B (t,forward z t)) t
  smooth_forward: Zz0 ℝ ∞ (fun w: ℝ × Phase => forward w.2 w.1)
  smooth_backward: Zz0 ℝ ∞ backward
  left_inverse: ∀ t z,backward (t,forward z t) = z
  right_inverse: ∀ t z,forward (backward (t,z)) t = z
lemma q219 {E B: Field}
    (hE: Zz0 ℝ ∞ E) (hB: Zz0 ℝ ∞ B): Nonempty (j19 E B) := by
  let F: (R: ℝ) → 0 < R → j23 E B R :=
    fun R hR => Classical.choice (q220 hR hE hB)
  let rad: ℝ → ℝ := fun t => |t|+1
  have hrad0: ∀ t,|t| < rad t := fun t => by dsimp [rad]; linarith
  have hrad: ∀ t,|t| < rad t := hrad0
  have hpos: ∀ t,0 < rad t := fun t => (abs_nonneg t).trans_lt (hrad t)
  let fw: Phase → ℝ → Phase := fun z t => (F (rad t) (hpos t)).forward z t
  let bw: ℝ × Phase → Phase := fun w => (F (rad w.1) (hpos w.1)).backward w
  have hfw {R: ℝ} (hR: 0 < R) {t: ℝ} (ht: |t| < R) (z: Phase) :
      fw z t = (F R hR).forward z t :=
    (F (rad t) (hpos t)).agree (F R hR) hE hB (hrad t) ht z
  have hbw {R: ℝ} (hR: 0 < R) {t: ℝ} (ht: |t| < R) (z: Phase) :
      bw (t,z) = (F R hR).backward (t,z) :=
    (F (rad t) (hpos t)).backward_agree (F R hR) hE hB (hrad t) ht z
  have hlocal (t: ℝ): ∀ᶠ u: ℝ in 𝓝 t,|u| < rad t :=
    continuous_abs.continuousAt.eventually_lt_const (hrad t)
  refine ⟨⟨fw,bw,?_,?_,?_,?_,?_,?_⟩⟩
  · intro z
    exact (F (rad 0) (hpos 0)).initial z
  · intro z t
    have heq: fw z =ᶠ[𝓝 t] (F (rad t) (hpos t)).forward z := by
      filter_upwards [hlocal t] with u hu
      exact hfw (hpos t) hu z
    exact ((F (rad t) (hpos t)).ode z t (abs_lt.mp (hrad t))).congr_of_eventuallyEq heq
  · rw [contDiff_iff_contDiffAt]
    intro w
    have heq: (fun w: ℝ × Phase => fw w.2 w.1) =ᶠ[𝓝 w]
        (fun v: ℝ × Phase => (F (rad w.1) (hpos w.1)).forward v.2 v.1) := by
      filter_upwards [continuous_fst.continuousAt.tendsto.eventually (hlocal w.1)] with v hv
      exact hfw (hpos w.1) hv v.2
    exact ((F (rad w.1) (hpos w.1)).smooth_forward.contDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨abs_lt.mp (hrad w.1),mem_univ w.2⟩)).congr_of_eventuallyEq heq
  · rw [contDiff_iff_contDiffAt]
    intro w
    have heq: bw =ᶠ[𝓝 w] (F (rad w.1) (hpos w.1)).backward := by
      filter_upwards [continuous_fst.continuousAt.tendsto.eventually (hlocal w.1)] with v hv
      exact hbw (hpos w.1) hv v.2
    exact ((F (rad w.1) (hpos w.1)).smooth_backward.contDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨abs_lt.mp (hrad w.1),mem_univ w.2⟩)).congr_of_eventuallyEq heq
  · intro t z
    exact (F (rad t) (hpos t)).left_inverse t (abs_lt.mp (hrad t)) z
  · intro t z
    exact (F (rad t) (hpos t)).right_inverse t (abs_lt.mp (hrad t)) z
namespace j19
variable {E B: Field} (F: j19 E B)
end j19
end RVM
end
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace
namespace RVM
namespace j19
end j19
def j25 (s: Solution) (E B: Field): Prop := ∀ t (z: Phase),
  fderiv ℝ s.f (t,z) (1,j400 E B (t,z))=0
end RVM
end
end OAI
end
section
namespace OAI.RVMS
noncomputable section
open Set MeasureTheory
open scoped ContDiff
variable {ι: Type} [Fintype ι]
def j10 (σ: Species ι) (s: Solution ι): Prop := ∀ t,0 ≤ t → ∀ x,
  RVM.dirD s.E (1,0) (t,x)=RVM.j555 s.B (t,x)-current σ (fun b z => s.f b (t,z)) x ∧
  RVM.dirD s.B (1,0) (t,x)= -RVM.j555 s.E (t,x) ∧
  RVM.spaceDiv s.E (t,x)=rho σ (fun b z => s.f b (t,z)) x ∧ RVM.spaceDiv s.B (t,x)=0
def j25 (σ: Species ι) (s: Solution ι) (E B: Field): Prop := ∀ b t (z: Phase),
  fderiv ℝ (s.f b) (t,z) (1,velocity z.2,σ.kappa b • (E (t,z.1)+cross (velocity z.2) (B (t,z.1))))=0
end
end OAI.RVMS
end
section
namespace OAI
noncomputable section
open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology ContDiff RealInnerProductSpace
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open Set MeasureTheory
open Set MeasureTheory Metric Filter ODE
open Set MeasureTheory Filter Metric ODE
open Set MeasureTheory Filter Metric
open scoped Topology NNReal ContDiff
open Set MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace NNReal
open scoped Topology ContDiff NNReal
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
lemma q358 (u h: Vec) (hu: ‖u‖ ≤ 1) :
    ‖h-dot u h • u‖ ≤ ‖h‖ := by
  have hsq: ‖h-dot u h • u‖^2 = ‖h‖^2-2*(dot u h)^2+(dot u h)^2*‖u‖^2 := by
    rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← dot_eq_inner,
      q194,dot_comm h u]
    ring
  have hu2: ‖u‖^2 ≤ 1 := by nlinarith [Zz17 u]
  have hh := Zz7 hu2 (sq_nonneg (dot u h))
  nlinarith [Zz17 (h-dot u h • u),Zz17 h,sq_nonneg (dot u h)]
lemma q343 (v: Vec): ‖fderiv ℝ velocity v‖ ≤ (q v)⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (q_pos v).le)
  intro h
  rw [q237,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (q_pos v))]
  exact Zz7
    (q358 _ _ (q359 v).le)
    (inv_nonneg.mpr (q_pos v).le)
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open Set MeasureTheory
open Set MeasureTheory Metric Filter ODE
open Set MeasureTheory Filter Metric ODE
open Set MeasureTheory Filter Metric
open scoped Topology NNReal ContDiff
open Set MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace NNReal
open scoped Topology ContDiff NNReal
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff RealInnerProductSpace
open scoped Topology ContDiff
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal RealInnerProductSpace
namespace RVM
def j472 (r: ℝ) (n u b: Vec): Vec :=
  ((1-dot u u)/(r^2*(1-dot n u)^3)) • (n-u) +
    (r*(1-dot n u)^3)⁻¹ • ((dot n b) • (n-u)-(1-dot n u) • b)
end RVM
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
namespace RVM
open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open Set MeasureTheory
open Set MeasureTheory Metric Filter ODE
open Set MeasureTheory Filter Metric ODE
open Set MeasureTheory Filter Metric
open scoped Topology NNReal ContDiff
open Set MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace NNReal
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff RealInnerProductSpace
open scoped Topology ContDiff NNReal RealInnerProductSpace
open scoped Topology ContDiff NNReal
open scoped Topology ContDiff ENNReal
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
open Set
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
lemma q278 {α R: ℝ} (hα: α<3) :
    IntegrableOn (fun z: Vec => ‖z‖ ^ (-α)) (ball (0:Vec) R) := by
  apply integrableOn_ball_of_norm_le_rpow (by simp) (C:=1) (α:=α) (by simpa using hα)
  · exact ae_of_all _ (fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Zz17 z) _)]; simp)
  · exact (continuous_norm.measurable.pow measurable_const).aestronglyMeasurable
lemma q196 (a: Vec): dot a 0=0 := by simp [dot]
lemma q195 (a: Vec): dot 0 a=0 := by simp [dot]
lemma q259 {Y: ℝ → Vec} {u: Vec} {s: ℝ}
    (hY: Zz21 Y u s) (h0: Y s≠0) :
    Zz21 (fun t => ‖Y t‖) (dot (Y s) u / ‖Y s‖) s := by
  have hn := (hY.differentiableAt.norm ℝ h0).hasDerivAt
  have he := (hn.pow 2).unique hY.norm_sq
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,← dot_eq_inner] at he
  have hr: ‖Y s‖≠0 := norm_ne_zero_iff.mpr h0
  have he': deriv (fun t => ‖Y t‖) s = dot (Y s) u / ‖Y s‖ := by
    apply (eq_div_iff hr).mpr
    linarith
  rwa [he'] at hn
def j71 (x y: Vec): ℝ := ‖x-y‖
def j64 (x y: Vec): Vec := (j71 x y)⁻¹ • (x-y)
lemma q32 {x y: Vec} (h: x≠y): ‖j64 x y‖=1 := by
  have hr: 0<‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  simp [j64,j71,norm_smul,hr.ne']
lemma q252 {Y: ℝ → Vec} {u x: Vec} {s: ℝ}
    (hY: Zz21 Y u s) (h: x≠Y s) :
    Zz21 (j71 x ∘ Y) (-dot (j64 x (Y s)) u) s := by
  have hh := q259 ((hasDerivAt_const s x).sub hY)
    (sub_ne_zero.mpr h)
  convert hh using 1
  · rfl
  · simp only [j64,j71,q193,zero_sub,Pi.sub_apply]
    simp only [dot,PiLp.neg_apply,mul_neg,Finset.sum_neg_distrib]
    ring
lemma q257 {Y: ℝ → Vec} {u x: Vec} {s: ℝ}
    (hY: Zz21 Y u s) (h: x≠Y s) :
    Zz21 (j64 x ∘ Y)
      ((j71 x (Y s))⁻¹ •
        (dot (j64 x (Y s)) u • j64 x (Y s)-u)) s := by
  have hr := q252 hY h
  have hr0: j71 x (Y s)≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hh := (hr.inv hr0).smul ((hasDerivAt_const s x).sub hY)
  convert hh using 1 <;> try rfl
  ext i
  simp only [j64,j71,Function.comp_apply,Pi.inv_apply,Pi.sub_apply,PiLp.neg_apply,PiLp.add_apply,
      PiLp.sub_apply,PiLp.smul_apply,Zz25,zero_sub,q193]
  ring
def j278 (r: ℝ) (n u: Vec): Vec := (r*(1-dot n u))⁻¹ • (n-u)
lemma q255 {r: ℝ → ℝ} {n: ℝ → Vec} {u: Vec} {s: ℝ}
    (hr: Zz21 r (-dot (n s) u) s)
    (hn: Zz21 n ((r s)⁻¹ • (dot (n s) u • n s-u)) s)
    (hr0: r s≠0) (hd: 1-dot (n s) u≠0) :
    Zz21 (fun t => j278 (r t) (n t) u)
      (((1-dot u u)/((r s)^2*(1-dot (n s) u)^2)) • (n s-u) -
        ((r s)^2)⁻¹ • n s) s := by
  have hd' := (hasDerivAt_const s (1:ℝ)).sub (q253 hn (hasDerivAt_const s u))
  have hh := ((hr.mul hd').inv (mul_ne_zero hr0 hd)).smul
    (hn.sub (hasDerivAt_const s u))
  convert hh using 1 <;> try rfl
  ext i
  simp only [Pi.inv_apply,Pi.mul_apply,Pi.sub_apply,PiLp.add_apply,PiLp.sub_apply,
      PiLp.smul_apply,Zz25,q193,dot_sub_left,
      q196,zero_add,sub_zero,zero_sub]
  field_simp
  ring
lemma q256 {u: ℝ → Vec} {b n: Vec} {r s: ℝ}
    (hu: Zz21 u b s) (hr: r≠0) (hd: 1-dot n (u s)≠0) :
    Zz21 (fun t => j278 r n (u t))
      ((r*(1-dot n (u s))^2)⁻¹ •
        ((dot n b) • (n-u s)-(1-dot n (u s)) • b)) s := by
  have hd' := (hasDerivAt_const s (1:ℝ)).sub (q253 (hasDerivAt_const s n) hu)
  have hh := (((hasDerivAt_const s r).mul hd').inv (mul_ne_zero hr hd)).smul
    ((hasDerivAt_const s n).sub hu)
  convert hh using 1 <;> try rfl
  ext i
  simp only [Pi.inv_apply,Pi.mul_apply,Pi.sub_apply,PiLp.neg_apply,PiLp.add_apply,PiLp.sub_apply,
      PiLp.smul_apply,Zz25,q195,zero_add,zero_mul,zero_sub]
  field_simp
  ring
lemma q210 (r: ℝ) (n u b: Vec)
    (hr: r≠0) (hd: 1-dot n u≠0) :
    (r^2)⁻¹ • n +
      (((1-dot u u)/(r^2*(1-dot n u)^2)) • (n-u)-(r^2)⁻¹ • n) +
      (r*(1-dot n u)^2)⁻¹ • ((dot n b) • (n-u)-(1-dot n u) • b) =
      (1-dot n u) • j472 r n u b := by
  ext i
  simp only [j472,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,Zz25]
  field_simp
  ring
lemma q396 {f: Particle} {x y v u K: Vec} {t: ℝ}
    (hf: Zz8 ℝ f (t-j71 x y,y,v)) (hxy: x≠y) :
    fderiv ℝ (fun z: Phase => f (t-j71 x z.1,z)) (y,v) (u,K) =
      fderiv ℝ f (t-j71 x y,y,v) (dot (j64 x y) u,u,K) := by
  let Y: ℝ → Vec := fun s => y+s • u
  let V: ℝ → Vec := fun s => v+s • K
  have hY: Zz21 Y u 0 := by
    have hh := (hasDerivAt_const (0:ℝ) y).add ((hasDerivAt_id (0:ℝ)).smul_const u)
    change Zz21 Y (0+(1:ℝ) • u) 0 at hh
    simpa only [zero_add,one_smul] using hh
  have hV: Zz21 V K 0 := by
    have hh := (hasDerivAt_const (0:ℝ) v).add ((hasDerivAt_id (0:ℝ)).smul_const K)
    change Zz21 V (0+(1:ℝ) • K) 0 at hh
    simpa only [zero_add,one_smul] using hh
  have hr := q252 hY (by simpa [Y] using hxy)
  have hc := ((hasDerivAt_const (0:ℝ) t).sub hr).prodMk (hY.prodMk hV)
  have hf': Zz24 f (fderiv ℝ f (t-j71 x y,y,v))
      (t-j71 x (Y 0),Y 0,V 0) := by simpa only [Y,V,zero_smul,add_zero] using hf.hasFDerivAt
  have hh := hf'.comp_hasDerivAt (0:ℝ) hc
  have hinner: Zz8 ℝ (fun z: Phase => (t-j71 x z.1,z)) (y,v) := by
    refine ((differentiableAt_const t).sub ?_).prodMk differentiableAt_id
    exact ((differentiableAt_const x).sub differentiableAt_fst).norm ℝ (sub_ne_zero.mpr hxy)
  have houter := hf.comp (f := fun z: Phase => (t-j71 x z.1,z)) (y,v) hinner
  have ho': Zz24 (fun z: Phase => f (t-j71 x z.1,z))
      (fderiv ℝ (fun z: Phase => f (t-j71 x z.1,z)) (y,v)) (Y 0,V 0) := by
    convert houter.hasFDerivAt using 1 <;> try rfl
    simp only [Y,V,zero_smul,add_zero]
  have hh' := ho'.comp_hasDerivAt (0:ℝ) (hY.prodMk hV)
  have he := hh'.unique hh
  simpa only [Y,V,zero_smul,add_zero,zero_sub,neg_neg] using he
lemma q397 {f: Particle} {x y v u K: Vec} {t: ℝ}
    (hf: Zz8 ℝ f (t-j71 x y,y,v)) (hxy: x≠y)
    (heq: fderiv ℝ f (t-j71 x y,y,v) (1,u,K)=0) :
    fderiv ℝ (fun z: Phase => f (t-j71 x z.1,z)) (y,v) (u,K) =
      -(1-dot (j64 x y) u)*fderiv ℝ f (t-j71 x y,y,v) (1,0,0) := by
  rw [q396 hf hxy]
  have hv: (dot (j64 x y) u,u,K) =
      (1,u,K)-(1-dot (j64 x y) u) • ((1:ℝ),(0:Vec),(0:Vec)) := by
    ext <;> simp
  rw [hv,map_sub,map_smul,heq]
  simp only [Zz25,zero_sub,neg_mul]
lemma q192 (g: Vec → ℝ) (y w: Vec) :
    dot (gradient g y) w=fderiv ℝ g y w := by
  rw [dot_comm,q18]
  simp only [dot,q250,j565]
lemma q185 (w y: Vec): divergence (fun _: Vec => w) y=0 := by
  simp [divergence,j565]
lemma q232 {H: Type*} [Zz1 H] [Zz6 ℝ H]
    {g: Phase → H} {y v u K: Vec} (hg: Zz8 ℝ g (y,v)) :
    fderiv ℝ (fun z => g (z,v)) y u+fderiv ℝ (fun w => g (y,w)) v K =
      fderiv ℝ g (y,v) (u,K) := by
  have hiy: Zz24 (fun z: Vec => (z,v))
      ((ContinuousLinearMap.id ℝ Vec).prod (0: Vec →L[ℝ] Vec)) y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const v y)
  have hiv: Zz24 (fun w: Vec => (y,w))
      ((0: Vec →L[ℝ] Vec).prod (ContinuousLinearMap.id ℝ Vec)) v :=
    (hasFDerivAt_const y v).prodMk (hasFDerivAt_id v)
  have hy := hg.hasFDerivAt.comp y hiy
  have hv := hg.hasFDerivAt.comp v hiv
  have hy': fderiv ℝ (fun z => g (z,v)) y u=fderiv ℝ g (y,v) (u,0) := by
    convert congrArg (fun L: Vec →L[ℝ] H => L u) hy.fderiv using 1 <;> rfl
  have hv': fderiv ℝ (fun w => g (y,w)) v K=fderiv ℝ g (y,v) (0,K) := by
    convert congrArg (fun L: Vec →L[ℝ] H => L K) hv.fderiv using 1 <;> rfl
  rw [hy',hv']
  rw [← map_add]
  congr 1
  ext <;> simp
lemma q369 {g: Phase → ℝ} {K: Vec → Vec} {y v u: Vec}
    (hg: Zz8 ℝ g (y,v)) (hK: Zz8 ℝ K v) :
    divergence (fun z => g (z,v) • u) y+divergence (fun w => g (y,w) • K w) v =
      fderiv ℝ g (y,v) (u,K v)+g (y,v)*divergence K v := by
  have hy: Zz8 ℝ (fun z => g (z,v)) y :=
    hg.comp (f := fun z => (z,v)) y (differentiableAt_id.prodMk (differentiableAt_const v))
  have hv: Zz8 ℝ (fun w => g (y,w)) v :=
    hg.comp (f := fun w => (y,w)) v ((differentiableAt_const y).prodMk differentiableAt_id)
  rw [q190 hy (differentiableAt_const u),q190 hv hK,
    q185,mul_zero,add_zero,q192,q192,
    ← add_assoc,q232 hg]
lemma q258 (y u: Vec) :
    Zz21 (fun s: ℝ => y+s • u) u 0 := by
  have hh := (hasDerivAt_const (0:ℝ) y).add ((hasDerivAt_id (0:ℝ)).smul_const u)
  change Zz21 (fun s: ℝ => y+s • u) (0+(1:ℝ) • u) 0 at hh
  simpa only [zero_add,one_smul] using hh
lemma q230 {H: Type*} [Zz1 H] [Zz6 ℝ H]
    {g: Vec → H} {y u: Vec} {w: H} (hg: Zz8 ℝ g y)
    (hc: Zz21 (fun s: ℝ => g (y+s • u)) w 0): fderiv ℝ g y u=w := by
  have h: Zz24 g (fderiv ℝ g y) (y+(0:ℝ) • u) := by
    simpa only [zero_smul,add_zero] using hg.hasFDerivAt
  exact (h.comp_hasDerivAt 0 (q258 y u)).unique hc
lemma q159 {x y: Vec} (h: x≠y) :
    Zz8 ℝ (j71 x) y :=
  ((differentiableAt_const x).sub differentiableAt_id).norm ℝ (sub_ne_zero.mpr h)
lemma q158 {x y: Vec} (h: x≠y) :
    Zz8 ℝ (j64 x) y :=
  ((q159 h).inv (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))).smul
    ((differentiableAt_const x).sub differentiableAt_id)
lemma q160 {H: Type*} [Zz1 H] [Zz6 ℝ H]
    {r: H → ℝ} {n u: H → Vec} {s: H}
    (hr: Zz8 ℝ r s) (hn: Zz8 ℝ n s)
    (hu: Zz8 ℝ u s) (hr0: r s≠0) (hd: 1-dot (n s) (u s)≠0) :
    Zz8 ℝ (fun z => j278 (r z) (n z) (u z)) s := by
  have hdot: Zz8 ℝ (fun z => dot (n z) (u z)) s := by
    simpa only [dot_eq_inner] using hn.inner ℝ hu
  exact ((hr.mul ((differentiableAt_const (1:ℝ)).sub hdot)).inv
    (mul_ne_zero hr0 hd)).smul (hn.sub hu)
lemma q226 {x y u: Vec} (hxy: x≠y)
    (hd: 1-dot (j64 x y) u≠0) :
    fderiv ℝ (fun z => j278 (j71 x z) (j64 x z) u) y u =
      ((1-dot u u)/((j71 x y)^2*(1-dot (j64 x y) u)^2)) •
        (j64 x y-u) - ((j71 x y)^2)⁻¹ • j64 x y := by
  have hr0: j71 x y≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  have hg := q160 (q159 hxy)
    (q158 hxy) (differentiableAt_const u) hr0 hd
  apply q230 hg
  have hc := q258 y u
  have hxy': x≠y+(0:ℝ) • u := by simpa only [zero_smul,add_zero] using hxy
  have hh := q255
    (r := fun s => j71 x (y+s • u)) (n := fun s => j64 x (y+s • u))
    (u := u) (s := 0) (q252 hc hxy')
    (q257 hc hxy')
    (by simpa only [zero_smul,add_zero] using hr0)
    (by simpa only [zero_smul,add_zero] using hd)
  simpa only [Function.comp_apply,zero_smul,add_zero] using hh
lemma q227 {r: ℝ} {n v K: Vec} (hr: r≠0)
    (hd: 1-dot n (velocity v)≠0) :
    fderiv ℝ (fun w => j278 r n (velocity w)) v K =
      (r*(1-dot n (velocity v))^2)⁻¹ •
        ((dot n (fderiv ℝ velocity v K)) • (n-velocity v)-
          (1-dot n (velocity v)) • (fderiv ℝ velocity v K)) := by
  have hv := (q96.differentiable (by simp: (1: ℕ∞ω)≠0)) v
  apply q230 (q160
    (differentiableAt_const r) (differentiableAt_const n) hv hr hd)
  have hvel := q261 (q258 v K)
  have hh := q256 hvel hr
    (by simpa only [zero_smul,add_zero] using hd)
  simpa only [zero_smul,add_zero,q237] using hh
def j496 (x: Vec) (z: Phase): Vec :=
  j278 (j71 x z.1) (j64 x z.1) (velocity z.2)
lemma q162 {x y v: Vec} (hxy: x≠y) :
    Zz8 ℝ (j496 x) (y,v) := by
  apply q160 (r := fun z: Phase => j71 x z.1)
    (n := fun z: Phase => j64 x z.1) (u := fun z: Phase => velocity z.2)
  · exact (q159 hxy).comp (f:=Prod.fst) (y,v) differentiableAt_fst
  · exact (q158 hxy).comp (f:=Prod.fst) (y,v) differentiableAt_fst
  · exact ((q96.differentiable (by simp: (1: ℕ∞ω)≠0)) v).comp
      (f:=Prod.snd) (y,v) differentiableAt_snd
  · exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  · exact (q38 v (j64 x y) (q32 hxy)).ne'
lemma q234 {x y v K: Vec} (hxy: x≠y) :
    fderiv ℝ (j496 x) (y,v) (velocity v,K) =
      (1-dot (j64 x y) (velocity v)) •
        j472 (j71 x y) (j64 x y) (velocity v)
          (fderiv ℝ velocity v K) - ((j71 x y)^2)⁻¹ • j64 x y := by
  have hd := (q38 v (j64 x y) (q32 hxy)).ne'
  have hr: j71 x y≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  rw [← q232 (q162 hxy)]
  change fderiv ℝ (fun z => j278 (j71 x z) (j64 x z) (velocity v)) y
    (velocity v)+fderiv ℝ (fun w => j278 (j71 x y) (j64 x y) (velocity w)) v K = _
  rw [q226 hxy hd,q227 hr hd]
  have he := q210 (j71 x y) (j64 x y)
    (velocity v) (fderiv ℝ velocity v K) hr hd
  exact eq_sub_of_add_eq (by simpa only [add_assoc,add_left_comm,add_comm] using he)
def j490 (f: Particle) (t: ℝ) (x: Vec) (z: Phase): ℝ :=
  f (t-j71 x z.1,z)
lemma q161 {f: Particle} {x y v: Vec} {t: ℝ}
    (hf: Zz8 ℝ f (t-j71 x y,y,v)) (hxy: x≠y) :
    Zz8 ℝ (j490 f t x) (y,v) := by
  have hi: Zz8 ℝ (fun z: Phase => (t-j71 x z.1,z)) (y,v) :=
    ((differentiableAt_const t).sub ((q159 hxy).comp
      (f:=Prod.fst) (y,v) differentiableAt_fst)).prodMk differentiableAt_id
  exact hf.comp (f := fun z: Phase => (t-j71 x z.1,z)) (y,v) hi
lemma q236 {H: Type*} [Zz1 H] [Zz6 ℝ H]
    {g: H → Vec} {z e: H} (hg: Zz8 ℝ g z) (i: Fin 3) :
    fderiv ℝ (fun w => g w i) z e=(fderiv ℝ g z e) i := by
  have h := (PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) i).hasFDerivAt.comp z hg.hasFDerivAt
  convert congrArg (fun L: H →L[ℝ] ℝ => L e) h.fderiv using 1 <;> rfl
lemma q382 {x y v: Vec} (hxy: x≠y) (i: Fin 3) :
    (1-dot (j64 x y) (velocity v))*j496 x (y,v) i =
      (j64 x y i-velocity v i)/j71 x y := by
  have hr: j71 x y≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  have hd := (q38 v (j64 x y) (q32 hxy)).ne'
  simp only [j496,j278,PiLp.smul_apply,PiLp.sub_apply,Zz25]
  field_simp
lemma q388 {f: Particle} {x y v E B: Vec} {t: ℝ}
    (hf: Zz8 ℝ f (t-j71 x y,y,v)) (hxy: x≠y)
    (heq: fderiv ℝ f (t-j71 x y,y,v)
      (1,velocity v,E+cross (velocity v) B)=0) (i: Fin 3) :
    ((j71 x y)^2)⁻¹*j64 x y i*f (t-j71 x y,y,v) +
      (j64 x y i-velocity v i)/j71 x y *
        fderiv ℝ f (t-j71 x y,y,v) (1,0,0) =
      f (t-j71 x y,y,v)*(1-dot (j64 x y) (velocity v))*
        j472 (j71 x y) (j64 x y) (velocity v)
          (fderiv ℝ velocity v (E+cross (velocity v) B)) i -
      divergence (fun z => (j490 f t x (z,v)*j496 x (z,v) i) • velocity v) y -
      divergence (fun w => (j490 f t x (y,w)*j496 x (y,w) i) •
        (E+cross (velocity w) B)) v := by
  have hR := q161 hf hxy
  have hG := q162 (v:=v) hxy
  have hGi: Zz8 ℝ (fun z: Phase => j496 x z i) (y,v) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) i).differentiableAt.comp (y,v) hG
  have hK := (q81 (k:=1) E B).differentiable (by simp) v
  have hdiv := q369 (u:=velocity v) (hR.mul hGi) hK
  rw [q188,mul_zero,add_zero,fderiv_mul hR hGi] at hdiv
  simp only [add_apply,smul_apply,Zz25] at hdiv
  rw [q236 hG i,q234 hxy] at hdiv
  have htr: fderiv ℝ (j490 f t x) (y,v) (velocity v,E+cross (velocity v) B) =
      -(1-dot (j64 x y) (velocity v))*fderiv ℝ f (t-j71 x y,y,v) (1,0,0) :=
    q397 hf hxy heq
  rw [htr] at hdiv
  simp only [j490,PiLp.sub_apply,PiLp.smul_apply,Zz25] at hdiv
  have hgd := q382 (v:=v) hxy i
  linear_combination hdiv - (fderiv ℝ f (t-j71 x y,y,v) (1,0,0))*hgd
lemma q225 {H: Type*} [Zz1 H] [Zz6 ℝ H]
    {F G: H → Vec} {z e: H} (hF: Zz8 ℝ F z)
    (hG: Zz8 ℝ G z) :
    fderiv ℝ (fun w => cross (F w) (G w)) z e =
      cross (fderiv ℝ F z e) (G z)+cross (F z) (fderiv ℝ G z e) := by
  have hi (A: H → Vec) (hA: Zz8 ℝ A z) (i: Fin 3) :
      Zz8 ℝ (fun w => A w i) z :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) i).differentiableAt.comp z hA
  have hcross: Zz8 ℝ (fun w => cross (F w) (G w)) z :=
    (q63 (k:=1)).differentiable (by simp) _ |>.comp z (hF.prodMk hG)
  have hmul (i j: Fin 3): Zz8 ℝ (fun w => F w i*G w j) z :=
    (hi F hF i).mul (hi G hG j)
  have hp (i j: Fin 3): fderiv ℝ (fun w => F w i*G w j-F w j*G w i) z e =
      (fderiv ℝ F z e) i*G z j-(fderiv ℝ F z e) j*G z i +
      (F z i*(fderiv ℝ G z e) j-F z j*(fderiv ℝ G z e) i) := by
    rw [fderiv_fun_sub (hmul i j) (hmul j i),
      fderiv_fun_mul (hi F hF i) (hi G hG j),fderiv_fun_mul (hi F hF j) (hi G hG i)]
    simp only [sub_apply,add_apply,smul_apply,Zz25,q236 hF,
      q236 hG]
    ring
  ext i
  rw [← q236 hcross i]
  fin_cases i
  · exact hp 1 2
  · exact hp 2 0
  · exact hp 0 1
lemma q223 {x y u: Vec} (hxy: x≠y) :
    fderiv ℝ (j64 x) y u = (j71 x y)⁻¹ •
      (dot (j64 x y) u • j64 x y-u) := by
  apply q230 (q158 hxy)
  have hh := q257 (q258 y u)
    (by simpa only [zero_smul,add_zero] using hxy)
  convert hh using 1 <;> first | rfl | simp only [zero_smul,add_zero]
lemma q209 {r: ℝ} {n u: Vec} (hr: r≠0)
    (hd: 1-dot n u≠0) :
    cross (r⁻¹ • (dot n u • n-u)) (j278 r n u) = (r^2)⁻¹ • cross n u := by
  ext i
  fin_cases i <;> dsimp [cross,j278] <;> field_simp <;> ring
def j498 (x: Vec) (z: Phase): Vec := cross (j64 x z.1) (j496 x z)
lemma q163 {x y v: Vec} (hxy: x≠y) :
    Zz8 ℝ (j498 x) (y,v) := by
  exact (q63 (k:=1)).differentiable (by simp) _ |>.comp
    (f:=fun z: Phase => (j64 x z.1,j496 x z)) (y,v)
    (((q158 hxy).comp (f:=Prod.fst) (y,v)
      differentiableAt_fst).prodMk (q162 hxy))
lemma q235 {x y v K: Vec} (hxy: x≠y) :
    fderiv ℝ (j498 x) (y,v) (velocity v,K) =
      (1-dot (j64 x y) (velocity v)) • cross (j64 x y)
        (j472 (j71 x y) (j64 x y) (velocity v)
          (fderiv ℝ velocity v K)) +
      ((j71 x y)^2)⁻¹ • cross (j64 x y) (velocity v) := by
  have hn: Zz8 ℝ (fun z: Phase => j64 x z.1) (y,v) :=
    (q158 hxy).comp (f:=Prod.fst) (y,v) differentiableAt_fst
  have he: fderiv ℝ (fun z: Phase => j64 x z.1) (y,v) (velocity v,K) =
      (j71 x y)⁻¹ • (dot (j64 x y) (velocity v) • j64 x y-velocity v) := by
    have hfst: Zz24 (Prod.fst: Phase → Vec) (ContinuousLinearMap.fst ℝ Vec Vec) (y,v) :=
      hasFDerivAt_fst
    have hd := (q158 hxy).hasFDerivAt.comp (y,v) hfst
    have hh: fderiv ℝ (fun z: Phase => j64 x z.1) (y,v) (velocity v,K) =
        fderiv ℝ (j64 x) y (velocity v) := by
      convert congrArg (fun L: Phase →L[ℝ] Vec => L (velocity v,K)) hd.fderiv using 1 <;> rfl
    rw [hh,q223 hxy]
  change fderiv ℝ (fun z: Phase => cross (j64 x z.1) (j496 x z)) (y,v) _ = _
  rw [q225 hn (q162 hxy),he,
    q234 hxy]
  have hc := q209
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))
    (q38 v (j64 x y) (q32 hxy)).ne'
  change cross _ (j278 _ _ _)+_=_
  change cross _ (j278 (j71 x y) (j64 x y) (velocity v))+_=_
  change cross ((j71 x y)⁻¹ • _) (j278 (j71 x y) _ _) = _ at hc
  rw [hc]
  ext i
  fin_cases i <;> dsimp [cross,j71] <;> ring
lemma q383 {x y v: Vec} (hxy: x≠y) (i: Fin 3) :
    (1-dot (j64 x y) (velocity v))*j498 x (y,v) i =
      -(cross (j64 x y) (velocity v)) i/j71 x y := by
  have hr: j71 x y≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  have hd := (q38 v (j64 x y) (q32 hxy)).ne'
  fin_cases i <;> dsimp [j498,j496,j278,cross] <;> field_simp <;> ring
lemma q393 {f: Particle} {x y v E B: Vec} {t: ℝ}
    (hf: Zz8 ℝ f (t-j71 x y,y,v)) (hxy: x≠y)
    (heq: fderiv ℝ f (t-j71 x y,y,v)
      (1,velocity v,E+cross (velocity v) B)=0) (i: Fin 3) :
    -((j71 x y)^2)⁻¹*cross (j64 x y) (velocity v) i*f (t-j71 x y,y,v) -
      cross (j64 x y) (velocity v) i/j71 x y *
        fderiv ℝ f (t-j71 x y,y,v) (1,0,0) =
      f (t-j71 x y,y,v)*(1-dot (j64 x y) (velocity v))*
        cross (j64 x y)
          (j472 (j71 x y) (j64 x y) (velocity v)
            (fderiv ℝ velocity v (E+cross (velocity v) B))) i -
      divergence (fun z => (j490 f t x (z,v)*j498 x (z,v) i) • velocity v) y -
      divergence (fun w => (j490 f t x (y,w)*j498 x (y,w) i) •
        (E+cross (velocity w) B)) v := by
  have hR := q161 hf hxy
  have hH := q163 (v:=v) hxy
  have hHi: Zz8 ℝ (fun z: Phase => j498 x z i) (y,v) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) i).differentiableAt.comp (y,v) hH
  have hK := (q81 (k:=1) E B).differentiable (by simp) v
  have hdiv := q369 (u:=velocity v) (hR.mul hHi) hK
  rw [q188,mul_zero,add_zero,fderiv_mul hR hHi] at hdiv
  simp only [add_apply,smul_apply,Zz25] at hdiv
  rw [q236 hH i,q235 hxy] at hdiv
  have htr: fderiv ℝ (j490 f t x) (y,v) (velocity v,E+cross (velocity v) B) =
      -(1-dot (j64 x y) (velocity v))*fderiv ℝ f (t-j71 x y,y,v) (1,0,0) :=
    q397 hf hxy heq
  rw [htr] at hdiv
  simp only [j490,PiLp.add_apply,PiLp.smul_apply,Zz25] at hdiv
  have hhd := q383 (v:=v) hxy i
  linear_combination hdiv - (fderiv ℝ f (t-j71 x y,y,v) (1,0,0))*hhd
def j346 (ε: ℝ) (x: Vec): ℝ := 1-j28 (ε/2) (ε^2/8) x
lemma q72 (ε: ℝ) {k: ℕ∞}: Zz0 ℝ k (j346 ε) :=
  contDiff_const.sub (q59 _ _)
lemma q272 {ε: ℝ} (hε: 0<ε) {x: Vec} (hx: ‖x‖<ε/4) :
    j346 ε x=0 := by
  rw [j346,j28,Real.smoothTransition.one_of_one_le,sub_self]
  apply (le_div_iff₀ (by positivity: 0<ε^2/8)).mpr
  nlinarith [sq_nonneg (ε/4-‖x‖),Zz17 x]
lemma q271 {ε: ℝ} (hε: 0<ε) {x: Vec} (hx: ε/2≤‖x‖) :
    j346 ε x=1 := by
  rw [j346,j28,Real.smoothTransition.zero_of_nonpos,sub_zero]
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  nlinarith [sq_nonneg (‖x‖-ε/2)]
lemma q270 {ε: ℝ} (hε: 0<ε) {x: Vec} (hx: ε/2<‖x‖) :
    j346 ε =ᶠ[𝓝 x] (fun _ => 1) := by
  have hn: {y: Vec | ε/2<‖y‖} ∈ 𝓝 x :=
    (isOpen_lt Zz4 continuous_norm).mem_nhds hx
  filter_upwards [hn] with y hy
  exact q271 hε hy.le
lemma q73 {ε: ℝ} {F: Vec → Vec} (hε: 0<ε)
    (hF: ∀ x≠0,Zz28 ℝ 1 F x) :
    Zz0 ℝ 1 (fun x => j346 ε x • F x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx: x=0
  · subst x
    have he: (fun x => j346 ε x • F x) =ᶠ[𝓝 (0:Vec)] (fun _ => 0) := by
      filter_upwards [ball_mem_nhds (0:Vec) (by positivity: 0<ε/4)] with y hy
      rw [q272 hε (by simpa only [mem_ball_zero_iff] using hy),zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact (q72 ε).contDiffAt.smul (hF x hx)
lemma q184 {F G: Vec → Vec} {x: Vec} (h: F =ᶠ[𝓝 x] G) :
    divergence F x=divergence G x := by
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun L: Vec →L[ℝ] ℝ => L (basis i))
    ((h.fun_comp (fun w: Vec => w i)).fderiv_eq (𝕜:=ℝ))
lemma q186 {ε: ℝ} {F: Vec → Vec} {x: Vec} (hε: 0<ε)
    (hx: ε/2<‖x‖) :
    divergence (fun z => j346 ε z • F z) x = divergence F x := by
  apply q184
  filter_upwards [q270 hε hx] with y hy
  rw [hy,one_smul]
lemma q178 {ε R: ℝ} (hε: 0<ε) (hεR: ε≤R) {F: Vec → Vec}
    (hF: ∀ x≠0,Zz28 ℝ 1 F x) :
    (∫ x in ball (0:Vec) R \ ball (0:Vec) ε,divergence F x) =
      (∫ n: Sphere,R^2*dot n.1 (F (R • n.1)) ∂j575) -
      (∫ n: Sphere,ε^2*dot n.1 (F (ε • n.1)) ∂j575) := by
  let G: Vec → Vec := fun x => j346 ε x • F x
  have hG := q73 hε hF
  have hD: Zz9 (divergence G) := q114 hG
  have hi: IntegrableOn (divergence G) (ball (0:Vec) R) :=
    (hD.continuousOn.integrableOn_compact (isCompact_closedBall (0:Vec) R)).mono_set ball_subset_closedBall
  have hd: (∫ x in ball (0:Vec) R \ ball (0:Vec) ε,divergence F x) =
      (∫ x in ball (0:Vec) R,divergence G x) - (∫ x in ball (0:Vec) ε,divergence G x) := by
    rw [← setIntegral_sdiff measurableSet_ball hi (ball_subset_ball hεR)]
    apply setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball)
    intro x hx
    apply (q186 hε _).symm
    have hh: ε≤‖x‖ := by simpa only [mem_ball_zero_iff,not_lt] using hx.2
    linarith
  rw [hd,q180 (hε.trans_le hεR) hG,q180 hε hG]
  have hval (c: ℝ) (hc: ε≤c) (n: Sphere): G (c • n.1)=F (c • n.1) := by
    dsimp [G]
    rw [q271 hε,one_smul]
    have hn: ‖n.1‖=1 := sphere_norm n
    rw [norm_smul,Real.norm_of_nonneg (hε.le.trans hc),hn,mul_one]
    linarith
  congr 1 <;> apply integral_congr_ae <;> filter_upwards [] with n
  · change R^2*dot n.1 (G (R • n.1)) = _
    rw [hval R hεR]
  · change ε^2*dot n.1 (G (ε • n.1)) = _
    rw [hval ε le_rfl]
section
open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open Set MeasureTheory
open Set MeasureTheory Metric Filter ODE
open Set MeasureTheory Filter Metric ODE
open Set MeasureTheory Filter Metric
open scoped Topology NNReal ContDiff
open Set MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace NNReal
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff RealInnerProductSpace
open scoped Topology ContDiff NNReal RealInnerProductSpace
open scoped Topology ContDiff NNReal
open scoped Topology ContDiff ENNReal
open Set
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
lemma q66 {k: ℕ∞ω} :
    Zz0 ℝ k (fun z: Vec × Vec => dot z.1 z.2) := by
  unfold dot
  fun_prop
lemma q68 {k: ℕ∞ω} {r: ℝ} {n: Vec}
    (hr: r≠0) (hn: ‖n‖=1) :
    Zz0 ℝ k (fun v => j278 r n (velocity v)) := by
  have hd: Zz0 ℝ k (fun v => 1-dot n (velocity v)) :=
    contDiff_const.sub (q66.comp (contDiff_const.prodMk q96))
  exact ((contDiff_const.mul hd).inv (fun v => mul_ne_zero hr (q38 v n hn).ne')).smul
    (contDiff_const.sub q96)
lemma q88 {k: ℕ∞ω} {x y: Vec} (hxy: x≠y) :
    Zz0 ℝ k (fun v => j496 x (y,v)) := by
  change Zz0 ℝ k (fun v => j278 (j71 x y) (j64 x y) (velocity v))
  have hr: j71 x y≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  exact q68 hr (q32 hxy)
lemma q85 {s: Solution} {t: ℝ} (ht: 0≤t) (x: Vec)
    (hf: Zz10 ℝ 1 s.f j466) :
    Zz0 ℝ 1 (fun v => s.f (t,x,v)) := by
  apply contDiffOn_univ.mp
  exact hf.comp (contDiff_const.prodMk (contDiff_const.prodMk Zz23)).contDiffOn
    (fun _ _ => ht)
lemma q24 {s: Solution} {t: ℝ} (ht: 0≤t) (x: Vec)
    (hc: CompactOnFiniteHorizons s) :
    Zz16 (fun v => s.f (t,x,v)) := by
  obtain ⟨K,hK,hz⟩ := hc t ht
  apply q22 (hK.image Zz18)
  intro v hv
  by_contra hne
  exact hv ⟨(x,v),hz t ⟨ht,le_rfl⟩ (subset_tsupport _ hne),rfl⟩
lemma q283 {F: Vec → Vec}
    (hF: Zz0 ℝ 1 F) (hc: Zz16 F): Integrable (divergence F) := by
  apply (q114 hF).integrable_of_hasCompactSupport
  change Zz16 (∑ i: Fin 3,fun x => j565 (fun y => F y i) x i)
  apply HasCompactSupport.finset_sum
  intro i _
  exact (hc.comp_left (g:=fun v: Vec => v i) (by simp)).fderiv_apply ℝ (basis i)
lemma q187
    {U: Set Vec} {K: Set Vec} {F: Phase → Vec} {y: Vec}
    (hU: IsOpen U) (hK: IsCompact K) (hy: y ∈ U)
    (hF: Zz10 ℝ 1 F (U ×ˢ univ))
    (hz: ∀ x ∈ U,∀ v ∉ K,F (x,v)=0) :
    divergence (fun z => ∫ v: Vec,F (z,v)) y =
      ∫ v: Vec,divergence (fun z => F (z,v)) y := by
  have hdiff (v: Vec): Zz8 ℝ F (y,v) :=
    (hF.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hy,mem_univ _⟩)).differentiableAt (by simp)
  have hi := (q264 hU hK hy hF hz).differentiableAt
  have hc: Zz9 (fun v: Vec => fderiv ℝ F (y,v)) :=
    (hF.continuousOn_fderiv_of_isOpen (hU.prod isOpen_univ) le_rfl).comp_continuous
      (continuous_const.prodMk Zz20) (fun _ => ⟨hy,mem_univ _⟩)
  have hcs := q23 hU hK hy hz
  have hint (i: Fin 3): Integrable (fun v: Vec => fderiv ℝ F (y,v) (basis i,0)) :=
    (hc.clm_apply Zz4).integrable_of_hasCompactSupport
      (hcs.comp_left (g:=fun L: Phase →L[ℝ] Vec => L (basis i,0)) (by simp))
  have hinti (i: Fin 3): Integrable (fun v: Vec => (fderiv ℝ F (y,v) (basis i,0)) i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) i).integrable_comp (hint i)
  have hslice (v e: Vec): fderiv ℝ (fun z => F (z,v)) y e = fderiv ℝ F (y,v) (e,0) := by
    have hm: Zz24 (fun z: Vec => (z,v))
        ((ContinuousLinearMap.id ℝ Vec).prod 0) y :=
      (hasFDerivAt_id y).prodMk (hasFDerivAt_const v y)
    have hh := (hdiff v).hasFDerivAt.comp (f:=fun z: Vec => (z,v)) y hm
    convert congrArg (fun L: Vec →L[ℝ] Vec => L e) hh.fderiv using 1 <;> rfl
  unfold divergence j565
  simp_rw [q236 hi]
  simp_rw [q228 hU hK hy hF hz,
    q303 (hint _)]
  rw [← integral_finsetSum _ (fun i _ => hinti i)]
  apply integral_congr_ae
  filter_upwards [] with v
  apply Finset.sum_congr rfl
  intro i _
  have hsliceD: Zz8 ℝ (fun z => F (z,v)) y :=
    (hdiff v).comp y (differentiableAt_id.prodMk (differentiableAt_const v))
  rw [q236 hsliceD,hslice]
lemma q42 {k: ℕ∞ω} {x y: Vec} (hxy: x≠y) :
    Zz28 ℝ k (j71 x) y :=
  (contDiffAt_const.sub contDiffAt_id).norm ℝ (sub_ne_zero.mpr hxy)
lemma q40 {k: ℕ∞ω} {x y: Vec} (hxy: x≠y) :
    Zz28 ℝ k (j64 x) y :=
  ((q42 hxy).inv (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))).smul
    (contDiffAt_const.sub contDiffAt_id)
lemma q48 {k: ℕ∞ω} {x y v: Vec} (hxy: x≠y) :
    Zz28 ℝ k (j496 x) (y,v) := by
  have hr: Zz28 ℝ k (fun z: Phase => j71 x z.1) (y,v) :=
    (q42 (k:=k) hxy).comp (f:=Prod.fst) (y,v) contDiffAt_fst
  have hn: Zz28 ℝ k (fun z: Phase => j64 x z.1) (y,v) :=
    (q40 (k:=k) hxy).comp (f:=Prod.fst) (y,v) contDiffAt_fst
  have hu: Zz28 ℝ k (fun z: Phase => velocity z.2) (y,v) :=
    q96.contDiffAt.comp (y,v) contDiffAt_snd
  have hd: Zz28 ℝ k (fun z: Phase => 1-dot (j64 x z.1) (velocity z.2)) (y,v) :=
    contDiffAt_const.sub (q66.contDiffAt.comp (y,v) (hn.prodMk hu))
  exact ((hr.mul hd).inv (mul_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))
    (q38 v (j64 x y) (q32 hxy)).ne')).smul (hn.sub hu)
lemma q49 {k: ℕ∞ω} {x y v: Vec} (hxy: x≠y) :
    Zz28 ℝ k (j498 x) (y,v) :=
  q63.contDiffAt.comp (y,v)
    (((q40 (k:=k) hxy).comp (f:=Prod.fst) (y,v) contDiffAt_fst).prodMk
      (q48 hxy))
lemma q46 {k: ℕ∞ω} {f: Particle} {x y v: Vec} {t: ℝ}
    (hf: Zz28 ℝ k f (t-j71 x y,y,v)) (hxy: x≠y) :
    Zz28 ℝ k (j490 f t x) (y,v) := by
  have hr: Zz28 ℝ k (fun z: Phase => j71 x z.1) (y,v) :=
    (q42 (k:=k) hxy).comp (f:=Prod.fst) (y,v) contDiffAt_fst
  have hm: Zz28 ℝ k (fun z: Phase => (t-j71 x z.1,z)) (y,v) :=
    ((contDiffAt_const (c:=t)).sub hr).prodMk contDiffAt_id
  exact hf.comp (f:=fun z: Phase => (t-j71 x z.1,z)) (y,v) hm
lemma q366 {k: ℕ∞ω} {f: Particle}
    (hf: Zz10 ℝ k f j466) {t: ℝ} (ht: 0<t) (x v: Vec) :
    Zz28 ℝ k f (t,x,v) := by
  have hn: j466 ∈ 𝓝 (t,x,v) :=
    mem_of_superset ((isOpen_lt Zz4
      (Zz13: Zz9 (Prod.fst: ℝ × Phase → ℝ))).mem_nhds ht)
      (fun z hz => show 0≤z.1 from hz.le)
  exact (hf _ ht.le).contDiffAt hn
def j505 (t: ℝ) (x: Vec): Set Vec :=
  {y | x≠y ∧ 0<t-j71 x y}
lemma q308 (t: ℝ) (x: Vec): IsOpen (j505 t x) := by
  have h₁: IsOpen {y: Vec | y≠x} := isOpen_ne
  have h₂: IsOpen {y: Vec | 0<t-j71 x y} :=
    isOpen_lt Zz4 (continuous_const.sub ((continuous_const.sub Zz20).norm))
  convert h₁.inter h₂ using 1
  ext y
  simp only [j505,mem_ofPred_eq,mem_inter_iff,ne_comm]
lemma q392 {s: Solution} (hf: Zz10 ℝ 1 s.f j466)
    (hc: CompactOnFiniteHorizons s) {t: ℝ} (ht: 0≤t) (x: Vec) :
    ∃ K: Set Vec,IsCompact K ∧
      Zz10 ℝ 1 (j490 s.f t x) (j505 t x ×ˢ univ) ∧
      ∀ y ∈ j505 t x,∀ v ∉ K,j490 s.f t x (y,v)=0 := by
  obtain ⟨K,hK,hz⟩ := hc t ht
  refine ⟨Prod.snd '' K,hK.image Zz18,?_,?_⟩
  · intro z hz
    exact (q46
      (q366 hf hz.1.2 z.1 z.2) hz.1.1).contDiffWithinAt
  · intro y hy v hv
    by_contra hne
    have htime: t-j71 x y ∈ Icc 0 t :=
      ⟨hy.2.le,sub_le_self _ (Zz17 _)⟩
    exact hv ⟨(y,v),hz _ htime (subset_tsupport _ hne),rfl⟩
lemma q289
    {U: Set Vec} {K: Set Vec} {F: Phase → Vec} {y: Vec}
    (hU: IsOpen U) (hK: IsCompact K) (hy: y ∈ U)
    (hF: Zz10 ℝ 1 F (U ×ˢ univ))
    (hz: ∀ x ∈ U,∀ v ∉ K,F (x,v)=0) :
    Integrable (fun v: Vec => divergence (fun z => F (z,v)) y) := by
  have hc: Zz9 (fun v: Vec => fderiv ℝ F (y,v)) :=
    (hF.continuousOn_fderiv_of_isOpen (hU.prod isOpen_univ) le_rfl).comp_continuous
      (continuous_const.prodMk Zz20) (fun _ => ⟨hy,mem_univ _⟩)
  have hcs := q23 hU hK hy hz
  have hint (i: Fin 3): Integrable (fun v: Vec => (fderiv ℝ F (y,v) (basis i,0)) i) := by
    apply (PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) i).integrable_comp
    exact (hc.clm_apply Zz4).integrable_of_hasCompactSupport
      (hcs.comp_left (g:=fun L: Phase →L[ℝ] Vec => L (basis i,0)) (by simp))
  apply (integrable_finsetSum Finset.univ (fun i _ => hint i)).congr
  filter_upwards [] with v
  unfold divergence j565
  apply Finset.sum_congr rfl
  intro i _
  have hd: Zz8 ℝ F (y,v) :=
    (hF.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hy,mem_univ _⟩)).differentiableAt (by simp)
  have hm: Zz24 (fun z: Vec => (z,v)) ((ContinuousLinearMap.id ℝ Vec).prod 0) y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const v y)
  have hh := hd.hasFDerivAt.comp (f:=fun z: Vec => (z,v)) y hm
  have hslice: Zz8 ℝ (fun z => F (z,v)) y := hh.differentiableAt
  rw [q236 hslice i]
  change (fderiv ℝ F (y,v) (basis i,0)) i = _
  rw [show fderiv ℝ (fun z => F (z,v)) y =
      (fderiv ℝ F (y,v)).comp ((ContinuousLinearMap.id ℝ Vec).prod 0) from hh.fderiv]
  rfl
lemma q16 {s: Solution}
    (hf: Zz10 ℝ 1 s.f j466) (hc: CompactOnFiniteHorizons s)
    {x y: Vec} {t: ℝ} (hxy: x≠y) (ht: 0<t-j71 x y)
    {G: Phase → ℝ}
    (hG: ∀ z ∈ j505 t x,∀ v,Zz28 ℝ 1 G (z,v)) :
    Integrable (fun v: Vec => divergence
      (fun z => (j490 s.f t x (z,v)*G (z,v)) • velocity v) y) ∧
    divergence (fun z => ∫ v: Vec,(j490 s.f t x (z,v)*G (z,v)) • velocity v) y =
      ∫ v: Vec,divergence (fun z => (j490 s.f t x (z,v)*G (z,v)) • velocity v) y := by
  have ht0: 0≤t := by have hr := Zz17 (x-y); change 0<t-‖x-y‖ at ht; linarith
  obtain ⟨K,hK,hF,hz⟩ := q392 hf hc ht0 x
  have hG': Zz10 ℝ 1 G (j505 t x ×ˢ univ) :=
    fun z hz => (hG z.1 hz.1 z.2).contDiffWithinAt
  have hcF: Zz10 ℝ 1
      (fun z: Phase => (j490 s.f t x z*G z) • velocity z.2)
      (j505 t x ×ˢ univ) :=
    (hF.mul hG').smul ((q96.comp Zz14).contDiffOn)
  have hzero: ∀ z ∈ j505 t x,∀ v ∉ K,
      (j490 s.f t x (z,v)*G (z,v)) • velocity v=0 := by
    intro z hz' v hv
    rw [hz z hz' v hv,zero_mul,zero_smul]
  have hU := q308 t x
  have hy: y ∈ j505 t x := ⟨hxy,ht⟩
  have hi := q289
    (F := fun z: Phase => (j490 s.f t x z*G z) • velocity z.2)
    hU hK hy hcF hzero
  have he := q187
    (F := fun z: Phase => (j490 s.f t x z*G z) • velocity z.2)
    hU hK hy hcF hzero
  exact ⟨hi,he⟩
lemma q118 {r: ℝ} {n: Vec}
    (hr: r≠0) (hn: ‖n‖=1) (E B: Vec) :
    Zz9 (fun v => j472 r n (velocity v)
      (fderiv ℝ velocity v (E+cross (velocity v) B))) := by
  have hu: Zz9 velocity := (q96 (k:=1)).continuous
  have hb: Zz9 (fun v => fderiv ℝ velocity v (E+cross (velocity v) B)) :=
    ((q96 (k:=1)).continuous_fderiv (by simp)).clm_apply
      (q81 (k:=1) E B).continuous
  have hd: Zz9 (fun v => 1-dot n (velocity v)) :=
    continuous_const.sub ((q66 (k:=1)).continuous.comp (continuous_const.prodMk hu))
  have hd0 (v: Vec): 1-dot n (velocity v)≠0 := (q38 v n hn).ne'
  have hnum: Zz9 (fun v => 1-dot (velocity v) (velocity v)) :=
    continuous_const.sub ((q66 (k:=1)).continuous.comp (hu.prodMk hu))
  have hnb: Zz9 (fun v => dot n (fderiv ℝ velocity v (E+cross (velocity v) B))) :=
    (q66 (k:=1)).continuous.comp (continuous_const.prodMk hb)
  exact ((hnum.div (continuous_const.mul (hd.pow 3)) (fun v => mul_ne_zero (pow_ne_zero 2 hr)
      (pow_ne_zero 3 (hd0 v)))).smul (continuous_const.sub hu)).add
    (((continuous_const.mul (hd.pow 3)).inv₀ (fun v => mul_ne_zero hr (pow_ne_zero 3 (hd0 v)))).smul
      ((hnb.smul (continuous_const.sub hu)).sub (hd.smul hb)))
lemma q17 {s: Solution}
    (hf: Zz10 ℝ 1 s.f j466) (hc: CompactOnFiniteHorizons s)
    {x y: Vec} {t: ℝ} (hxy: x≠y) (ht: 0<t-j71 x y)
    {G: Phase → ℝ} {C L: Vec → ℝ}
    (hG: ∀ z ∈ j505 t x,∀ v,Zz28 ℝ 1 G (z,v))
    (hC: Zz9 C)
    (heq: ∀ v,L v = j490 s.f t x (y,v)*C v -
      divergence (fun z => (j490 s.f t x (z,v)*G (z,v)) • velocity v) y -
      divergence (fun w => (j490 s.f t x (y,w)*G (y,w)) •
        (s.E (t-j71 x y,y)+cross (velocity w) (s.B (t-j71 x y,y)))) v) :
    (∫ v: Vec,L v) = (∫ v: Vec,j490 s.f t x (y,v)*C v) -
      divergence (fun z => ∫ v: Vec,(j490 s.f t x (z,v)*G (z,v)) • velocity v) y := by
  have hfp := q85 ht.le y hf
  have hfcp := q24 ht.le y hc
  have hGp: Zz0 ℝ 1 (fun v => G (y,v)) := by
    rw [contDiff_iff_contDiffAt]
    intro v
    exact (hG y ⟨hxy,ht⟩ v).comp (f:=fun w: Vec => (y,w)) v
      (contDiffAt_const.prodMk contDiffAt_id)
  have hcv: Integrable (fun v: Vec => j490 s.f t x (y,v)*C v) :=
    (hfp.continuous.mul hC).integrable_of_hasCompactSupport hfcp.mul_right
  obtain ⟨hsi,hse⟩ := q16 hf hc hxy ht hG
  have hvg: Zz0 ℝ 1 (fun w => (j490 s.f t x (y,w)*G (y,w)) •
      (s.E (t-j71 x y,y)+cross (velocity w) (s.B (t-j71 x y,y)))) :=
    (hfp.mul hGp).smul (q81 _ _)
  have hvcp: Zz16 (fun w => (j490 s.f t x (y,w)*G (y,w)) •
      (s.E (t-j71 x y,y)+cross (velocity w) (s.B (t-j71 x y,y)))) :=
    hfcp.mul_right.smul_right
  have hsub := integral_sub (hcv.sub hsi) (q283 hvg hvcp)
  have hsub' := integral_sub hcv hsi
  simp only [Pi.sub_apply] at hsub hsub'
  simp_rw [heq]
  rw [hsub,hsub',q297 hvg hvcp,sub_zero,hse]
lemma q168 {H W: Type*} [Zz1 H] [Zz6 ℝ H]
    [ProperSpace H] [Zz1 W] [Zz6 ℝ W] [CompleteSpace W]
    {F: H × Vec → W} (hF: Zz0 ℝ 1 F) (e p: H) :
    dirD (fun x => ∫ n: Sphere,F (x,n.1) ∂j575) e p =
      ∫ n: Sphere,dirD F (e,0) (p,n.1) ∂j575 := by
  have hc: Zz9 (fun n: Sphere => (fderiv ℝ F (p,n.1)).comp
      (ContinuousLinearMap.inl ℝ H Vec)) :=
    ((hF.continuous_fderiv (by simp)).comp
      (continuous_const.prodMk Zz11)).clm_comp Zz4
  unfold dirD
  rw [(q263 hF p).fderiv,
    ContinuousLinearMap.integral_apply (hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) e]
  rfl
def j487 (ρ: ℝ × Vec → ℝ) (z: (ℝ × Vec) × ℝ): ℝ :=
  (4*Real.pi)⁻¹*z.2*(∫ n: Sphere,ρ (z.1.1-z.2,z.1.2+z.2 • n.1) ∂j575)
lemma q419 (ρ: ℝ × Vec → ℝ): j538 ρ=volterra (j487 ρ) := by
  funext p
  have hh := intervalIntegral.integral_comp_sub_left (fun r => j487 ρ (p,r))
    (a:=0) (b:=p.1) p.1
  simpa only [j538,volterra,j539,waveK,j576,j487,
    sub_self,sub_zero,sub_sub_cancel,mul_assoc] using hh
lemma q86 {ρ: ℝ × Vec → ℝ} (hρ: Zz0 ℝ ∞ ρ) :
    Zz0 ℝ ∞ (j487 ρ) := by
  have hi: Zz0 ℝ ∞ (fun z: ((ℝ × Vec) × ℝ) × Vec =>
      ρ (z.1.1.1-z.1.2,z.1.1.2+z.1.2 • z.2)) := by
    apply hρ.comp
    exact ((contDiff_fst.comp (contDiff_fst.comp Zz12)).sub
      (contDiff_snd.comp Zz12)).prodMk
      ((contDiff_snd.comp (contDiff_fst.comp Zz12)).add
        ((contDiff_snd.comp Zz12).smul Zz14))
  exact (contDiff_const.mul Zz14).mul (q76 hi)
lemma q171 {ρ: ℝ × Vec → ℝ} (hρ: Zz0 ℝ ∞ ρ)
    (e p: ℝ × Vec) (r: ℝ) :
    dirD (fun z: ℝ × Vec => ∫ n: Sphere,ρ (z.1-r,z.2+r • n.1) ∂j575) e p =
      ∫ n: Sphere,dirD ρ e (p.1-r,p.2+r • n.1) ∂j575 := by
  let F: (ℝ × Vec) × Vec → ℝ := fun z => ρ (z.1.1-r,z.1.2+r • z.2)
  have hF: Zz0 ℝ 1 F := hρ.of_le (by simp) |>.comp
    (((contDiff_fst.comp Zz12).sub Zz5).prodMk
      ((contDiff_snd.comp Zz12).add (contDiff_snd.const_smul r)))
  rw [show (fun z: ℝ × Vec => ∫ n: Sphere,ρ (z.1-r,z.2+r • n.1) ∂j575)=
      (fun z => ∫ n: Sphere,F (z,n.1) ∂j575) from rfl,q168 hF]
  apply integral_congr_ae
  apply ae_of_all
  intro n
  have hi := ((hasFDerivAt_fst (𝕜:=ℝ) (p:=(p,n.1))).fst.sub_const r).prodMk
    (((hasFDerivAt_fst (𝕜:=ℝ) (p:=(p,n.1))).snd).add
      ((hasFDerivAt_snd (𝕜:=ℝ) (p:=(p,n.1))).const_smul r))
  have hd := (hρ.differentiable (by simp) (p.1-r,p.2+r • n.1)).hasFDerivAt.comp (p,n.1) hi
  change Zz24 F _ (p,n.1) at hd
  change (fderiv ℝ F (p,n.1)) (e,0) = (fderiv ℝ ρ (p.1-r,p.2+r • n.1)) e
  rw [hd.fderiv]
  simp
lemma q170 {ρ: ℝ × Vec → ℝ} (hρ: Zz0 ℝ ∞ ρ)
    (e p: ℝ × Vec) (r: ℝ) :
    dirD (j487 ρ) (e,0) (p,r)=j487 (dirD ρ e) (p,r) := by
  rw [← q169 ((q86 hρ).differentiable (by simp))]
  have hA: Zz0 ℝ ∞ (fun z: ℝ × Vec => ∫ n: Sphere,
      ρ (z.1-r,z.2+r • n.1) ∂j575) :=
    q76 (hρ.comp
      (((contDiff_fst.comp Zz12).sub Zz5).prodMk
        ((contDiff_snd.comp Zz12).add (contDiff_snd.const_smul r))))
  change dirD (fun z: ℝ × Vec => ((4*Real.pi)⁻¹*r)*
    (∫ n: Sphere,ρ (z.1-r,z.2+r • n.1) ∂j575)) e p = _
  unfold dirD
  rw [fderiv_const_mul (hA.differentiable (by simp) p)]
  change ((4*Real.pi)⁻¹*r)*dirD (fun z: ℝ × Vec =>
    ∫ n: Sphere,ρ (z.1-r,z.2+r • n.1) ∂j575) e p = _
  rw [q171 hρ]
  rfl
lemma q172 {ρ: ℝ × Vec → ℝ} (hρ: Zz0 ℝ ∞ ρ) (e p: ℝ × Vec) :
    dirD (j538 ρ) e p = e.1*waveK (fun y => ρ (0,y)) p + j538 (dirD ρ e) p := by
  rw [q419 ρ,q176 (q86 hρ)]
  have he: dirD (j487 ρ) (e,0)=j487 (dirD ρ e) := by
    funext z
    exact q170 hρ e z.1 z.2
  rw [he,← q419]
  simp only [j487,waveK,j576,sub_self,mul_assoc]
lemma q204 {ρ: ℝ × Vec → ℝ} {j: Field}
    (hρ: Zz0 ℝ ∞ ρ) (hj: Zz0 ℝ ∞ j) (i: Fin 3) (p: ℝ × Vec) :
    j267 ρ j i p =
      -j538 (dirD ρ (0,basis i)) p -
        (waveK (fun y => j (0,y) i) p + j538 (dirD (fun z => j z i) (1,0)) p) := by
  unfold j267
  rw [q172 hρ,q172 (q60 hj i)]
  simp
lemma q329 {j: Field} (hj: Zz0 ℝ ∞ j)
    (i: Fin 3) (p: ℝ × Vec) :
    j411 j i p =
      j538 (dirD (fun z => j z (curlB i)) (0,basis (curlA i))) p -
      j538 (dirD (fun z => j z (curlA i)) (0,basis (curlB i))) p := by
  unfold j411
  rw [q172 (q60 hj _),q172 (q60 hj _)]
  simp
lemma q5 {R ε: ℝ} (hε: 0<ε) {x: Vec}
    (hx: ε≤R^2-‖x‖^2): j28 R ε x=1 := by
  apply Real.smoothTransition.one_of_one_le
  exact (le_div_iff₀ hε).mpr (by simpa using hx)
lemma q2 {R ε: ℝ} (hε: 0<ε) {x: Vec}
    (hx: ε<R^2-‖x‖^2): j28 R ε =ᶠ[𝓝 x] (fun _ => 1) := by
  filter_upwards [(isOpen_lt Zz4 (continuous_const.sub (continuous_norm.pow 2))).mem_nhds hx]
    with y hy
  exact q5 hε hy.le
lemma q179 {ε R T: ℝ} (hε: 0<ε) (hεR: ε≤R) (hRT: R<T)
    {F: Vec → Vec} (hF: ∀ x,0<‖x‖ → ‖x‖<T → Zz28 ℝ 1 F x) :
    (∫ x in ball (0:Vec) R \ ball (0:Vec) ε,divergence F x) =
      (∫ n: Sphere,R^2*dot n.1 (F (R • n.1)) ∂j575) -
      (∫ n: Sphere,ε^2*dot n.1 (F (ε • n.1)) ∂j575) := by
  let C := (R+T)/2
  let δ := C^2-R^2
  have hR: 0<R := hε.trans_le hεR
  have hRC: R<C := by dsimp [C]; linarith
  have hCT: C<T := by dsimp [C]; linarith
  have hC: 0<C := hR.trans hRC
  have hδ: 0<δ := by dsimp [δ]; nlinarith
  let G: Vec → Vec := fun x => j28 C δ x • F x
  have hG: ∀ x≠0,Zz28 ℝ 1 G x := by
    intro x hx
    by_cases hxt: ‖x‖<T
    · exact (q59 C δ).contDiffAt.smul (hF x (norm_pos_iff.mpr hx) hxt)
    · have hcx: C<‖x‖ := hCT.trans_le (not_lt.mp hxt)
      have he: G =ᶠ[𝓝 x] (fun _ => 0) := by
        filter_upwards [(isOpen_lt Zz4 continuous_norm).mem_nhds hcx] with y hy
        dsimp [G]
        rw [q7 hC.le hδ (by simpa only [mem_closedBall_zero_iff,not_le] using hy),zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq he
  have hD: ∀ x ∈ ball (0:Vec) R,divergence G x=divergence F x := by
    intro x hx
    have hxR: ‖x‖<R := by simpa only [mem_ball_zero_iff] using hx
    apply q184
    filter_upwards [q2 hδ (show δ<C^2-‖x‖^2 by
      dsimp [δ]; nlinarith [Zz17 x])] with y hy
    dsimp [G]
    rw [hy,one_smul]
  have hV (c: ℝ) (hc: 0≤c) (hcR: c≤R) (n: Sphere): G (c • n.1)=F (c • n.1) := by
    have hn: ‖c • n.1‖=c := by rw [norm_smul,Real.norm_of_nonneg hc,sphere_norm,mul_one]
    dsimp [G]
    rw [q5 hδ (by rw [hn]; dsimp [δ]; nlinarith),one_smul]
  rw [setIntegral_congr_fun (g:=divergence G) (measurableSet_ball.diff measurableSet_ball)
    (fun x hx => (hD x hx.1).symm),q178 hε hεR hG]
  congr 1 <;> apply integral_congr_ae <;> filter_upwards [] with n
  · rw [hV R hR.le le_rfl]
  · rw [hV ε hε.le hεR]
lemma q291 {W: Type*} [Zz1 W] [Zz6 ℝ W]
    {F: Vec → W} {R: ℝ} (hF: IntegrableOn F (ball (0:Vec) R)) :
    Tendsto (fun ε: ℝ => ∫ x in ball (0:Vec) R \ ball (0:Vec) ε,F x)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ x in ball (0:Vec) R,F x)) := by
  have ht: Tendsto (fun ε: ℝ => ∫ x in ball (0:Vec) R,
      (ball (0:Vec) ε)ᶜ.indicator F x) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x in ball (0:Vec) R,F x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖F x‖)
    · exact Eventually.of_forall (fun ε => hF.aestronglyMeasurable.indicator measurableSet_ball.compl)
    · exact Eventually.of_forall (fun ε => ae_of_all _ (fun x => norm_indicator_le_norm_self _ _))
    · exact hF.norm
    · filter_upwards [ae_restrict_of_ae (volume.ae_ne (0:Vec))] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioo_mem_nhdsGT (norm_pos_iff.mpr hx)] with ε hε
      symm
      exact indicator_of_mem (show x ∈ (ball (0:Vec) ε)ᶜ by
        simp only [mem_compl_iff,mem_ball_zero_iff]; exact not_lt_of_ge hε.2.le) F
  simpa only [setIntegral_indicator measurableSet_ball.compl,sdiff_eq_compl_inter,inter_comm] using ht
lemma q181 {R T: ℝ} (hR: 0<R) (hRT: R<T)
    {F: Vec → Vec} (hF: ∀ x,0<‖x‖ → ‖x‖<T → Zz28 ℝ 1 F x)
    (hi: IntegrableOn (divergence F) (ball (0:Vec) R))
    (hzero: Tendsto (fun ε: ℝ => ∫ n: Sphere,
      ε^2*dot n.1 (F (ε • n.1)) ∂j575) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    (∫ x in ball (0:Vec) R,divergence F x) =
      ∫ n: Sphere,R^2*dot n.1 (F (R • n.1)) ∂j575 := by
  have he: (fun ε: ℝ => ∫ x in ball (0:Vec) R \ ball (0:Vec) ε,divergence F x) =ᶠ[𝓝[>] 0]
      (fun ε => (∫ n: Sphere,R^2*dot n.1 (F (R • n.1)) ∂j575) -
        (∫ n: Sphere,ε^2*dot n.1 (F (ε • n.1)) ∂j575)) := by
    filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
    exact q179 hε.1 hε.2.le hRT hF
  apply tendsto_nhds_unique (q291 hi)
  simpa only [sub_zero] using (tendsto_const_nhds.sub hzero).congr' he.symm
end
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open Set MeasureTheory
open Set MeasureTheory Metric Filter ODE
open Set MeasureTheory Filter Metric ODE
open Set MeasureTheory Filter Metric
open scoped Topology NNReal ContDiff
open Set MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace NNReal
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff RealInnerProductSpace
open scoped Topology ContDiff NNReal RealInnerProductSpace
open scoped Topology ContDiff NNReal
open scoped Topology ContDiff ENNReal
open Set
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
lemma q453 {F: Vec → Vec} {ε C: ℝ} (hε: 0<ε)
    (hF: ∀ z: Vec,‖z‖=ε → ‖F z‖≤C/ε) :
    ‖∫ n: Sphere,ε^2*dot n.1 (F (ε • n.1)) ∂j575‖ ≤ C*ε*(4*Real.pi) := by
  have hb (n: Sphere): ‖ε^2*dot n.1 (F (ε • n.1))‖≤C*ε := by
    have hn: ‖ε • n.1‖=ε := by rw [norm_smul,Real.norm_of_nonneg hε.le,sphere_norm,mul_one]
    have hd: ‖dot n.1 (F (ε • n.1))‖≤C/ε := by
      calc
        _ ≤ ‖n.1‖*‖F (ε • n.1)‖ := by
          simpa only [dot_eq_inner,Real.norm_eq_abs] using abs_real_inner_le_norm (n.1: Vec) (F (ε • n.1))
        _ ≤ C/ε := by rw [sphere_norm,one_mul]; exact hF _ hn
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg ε)]
    calc
      ε^2*‖dot n.1 (F (ε • n.1))‖≤ε^2*(C/ε) := Zz7 hd (sq_nonneg ε)
      _ = C*ε := by field_simp [hε.ne']
  simpa only [sphere_area] using (norm_integral_le_of_norm_le_const (μ := j575) (ae_of_all _ hb))
lemma q454 {F: Vec → Vec} {R C: ℝ} (hR: 0<R)
    (hF: ∀ z: Vec,0<‖z‖ → ‖z‖<R → ‖F z‖≤C/‖z‖) :
    Tendsto (fun ε: ℝ => ∫ n: Sphere,ε^2*dot n.1 (F (ε • n.1)) ∂j575)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply squeeze_zero_norm' (a:=fun ε => C*ε*(4*Real.pi))
  · filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
    apply q453 hε.1
    intro z hz
    simpa only [hz] using hF z (by rw [hz]; exact hε.1) (by rw [hz]; exact hε.2)
  · simpa using ((tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)).mul_const (4*Real.pi) :
      Tendsto (fun ε: ℝ => C*ε*(4*Real.pi)) (𝓝[>] (0:ℝ)) (𝓝 (C*0*(4*Real.pi))))
lemma q229 {z: Vec} (hz: z≠0) (w: Vec) :
    fderiv ℝ (fun y: Vec => ‖y‖) z w=dot z w/‖z‖ := by
  have hc: Zz21 (fun r: ℝ => z+r • w) w 0 := by
    have hh := (hasDerivAt_const (0:ℝ) z).add ((hasDerivAt_id (0:ℝ)).smul_const w)
    change Zz21 (fun r: ℝ => z+r • w) (0+(1:ℝ) • w) 0 at hh
    simpa only [zero_add,one_smul] using hh
  have hd: Zz24 (fun y: Vec => ‖y‖) (fderiv ℝ (fun y: Vec => ‖y‖) z) (z+(0:ℝ) • w) := by
    simpa using (differentiableAt_id.norm ℝ hz).hasFDerivAt
  have hn := hd.comp_hasDerivAt (0:ℝ) hc
  have hm := q259 hc (by simpa using hz)
  simpa using hn.unique hm
lemma q224 {ρ: ℝ × Vec → ℝ} {t: ℝ} {x z: Vec}
    (hρ: Zz8 ℝ ρ (t-‖z‖,x+z)) (hz: z≠0) (w: Vec) :
    fderiv ℝ (fun y: Vec => ρ (t-‖y‖,x+y)/‖y‖) z w =
      fderiv ℝ ρ (t-‖z‖,x+z) (0,w)/‖z‖ -
      dot z w/‖z‖^2 * dirD ρ (1,0) (t-‖z‖,x+z) -
      dot z w/‖z‖^3 * ρ (t-‖z‖,x+z) := by
  have hn: Zz8 ℝ (fun y: Vec => ‖y‖) z := differentiableAt_id.norm ℝ hz
  have hi := ((hasFDerivAt_const t z).sub hn.hasFDerivAt).prodMk
    ((hasFDerivAt_const x z).add (hasFDerivAt_id z))
  have hp := hρ.hasFDerivAt.comp z hi
  have hh := hp.mul ((hasFDerivAt_inv (norm_ne_zero_iff.mpr hz)).comp z hn.hasFDerivAt)
  change Zz24 (fun y: Vec => ρ (t-‖y‖,x+y)*‖y‖⁻¹) _ z at hh
  simp_rw [div_eq_mul_inv] at ⊢
  rw [hh.fderiv]
  simp only [smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    add_apply,ContinuousLinearMap.id_apply,
    Zz25,zero_sub,zero_add,neg_apply,q229 hz,ContinuousLinearMap.toSpanSingleton_apply]
  have he: (- (dot z w/‖z‖),w) = ((0:ℝ),w)-(dot z w/‖z‖) • ((1:ℝ),(0:Vec)) := by ext <;> simp
  rw [he,map_sub,map_smul]
  unfold dirD
  simp only [Zz25,Function.comp_apply,Pi.add_apply,Pi.sub_apply,id_eq]
  field_simp [norm_ne_zero_iff.mpr hz]
  ring
lemma q183 {ρ: ℝ × Vec → ℝ} {t: ℝ} {x z: Vec}
    (hρ: Zz8 ℝ ρ (t-‖z‖,x+z)) (hz: z≠0) (i: Fin 3) :
    divergence (fun y: Vec => (ρ (t-‖y‖,x+y)/‖y‖) • basis i) z =
      dirD ρ (0,basis i) (t-‖z‖,x+z)/‖z‖ -
      z i/‖z‖^2 * dirD ρ (1,0) (t-‖z‖,x+z) -
      z i/‖z‖^3 * ρ (t-‖z‖,x+z) := by
  have hn: Zz8 ℝ (fun y: Vec => ‖y‖) z := differentiableAt_id.norm ℝ hz
  have harg: Zz8 ℝ (fun y: Vec => (t-‖y‖,x+y)) z :=
    ((differentiableAt_const t).sub hn).prodMk ((differentiableAt_const x).add differentiableAt_id)
  have hg: Zz8 ℝ (fun y: Vec => ρ (t-‖y‖,x+y)/‖y‖) z :=
    by
      have hp: Zz8 ℝ (fun y: Vec => ρ (t-‖y‖,x+y)) z := hρ.comp z harg
      exact (hp.hasFDerivAt.mul ((hasFDerivAt_inv (norm_ne_zero_iff.mpr hz)).comp z hn.hasFDerivAt)).differentiableAt
  rw [q190 hg (differentiableAt_const _),q185,mul_zero,add_zero,
    q192,q224 hρ hz]
  simp [dot,basis,dirD]
lemma q274 {g: Vec → ℝ} (hg: Zz9 g)
    (k: ℕ) (hk: k<3) (R: ℝ) :
    IntegrableOn (fun z: Vec => g z/‖z‖^k) (ball (0:Vec) R) := by
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0:Vec) R).image hg).isBounded.exists_norm_le
  apply integrableOn_ball_of_norm_le_rpow (by simp) (α:=(k:ℝ)) (C:=C) (by simpa using hk)
  · apply ae_restrict_of_forall_mem measurableSet_ball
    intro z hz
    have hh := hC _ ⟨z,ball_subset_closedBall hz,rfl⟩
    rw [norm_div,norm_pow,norm_norm,Real.rpow_neg (Zz17 z),Real.rpow_natCast,div_eq_mul_inv]
    exact Zz26 hh (inv_nonneg.mpr (pow_nonneg (Zz17 z) k))
  · exact (hg.measurable.div (continuous_norm.pow k).measurable).aestronglyMeasurable
lemma q342 (z: Vec) (i: Fin 3): ‖z i/‖z‖‖≤1 := by
  by_cases hz: z=0
  · simp [hz]
  rw [norm_div,norm_norm,div_le_one (norm_pos_iff.mpr hz)]
  exact PiLp.norm_apply_le z i
lemma q273 {g: Vec → ℝ} (hg: Zz9 g)
    (k: ℕ) (hk: k<3) (R: ℝ) (i: Fin 3) :
    IntegrableOn (fun z: Vec => z i/‖z‖^(k+1)*g z) (ball (0:Vec) R) := by
  have hm: Measurable (fun z: Vec => z i/‖z‖) := (PiLp.continuous_apply 2 _ i).measurable.div continuous_norm.measurable
  have hi := (q274 hg k hk R).bdd_mul
    hm.aestronglyMeasurable (ae_of_all _ (fun z => q342 z i))
  apply hi.congr
  filter_upwards [] with z
  simp only [pow_succ,div_eq_mul_inv,mul_inv_rev]
  ring
lemma q41 {ρ: ℝ × Vec → ℝ} (hρ: Zz0 ℝ ∞ ρ)
    (t: ℝ) (x: Vec) {z: Vec} (hz: z≠0) :
    Zz28 ℝ ∞ (fun y: Vec => ρ (t-‖y‖,x+y)/‖y‖) z := by
  have hn: Zz28 ℝ ∞ (fun y: Vec => ‖y‖) z := contDiffAt_id.norm ℝ hz
  have hp: Zz28 ℝ ∞ (fun y: Vec => ρ (t-‖y‖,x+y)) z :=
    hρ.contDiffAt.comp z ((contDiffAt_const.sub hn).prodMk (contDiffAt_const.add contDiffAt_id))
  exact hp.div hn (norm_ne_zero_iff.mpr hz)
lemma q282 {ρ: ℝ × Vec → ℝ}
    (hρ: Zz0 ℝ ∞ ρ) (t: ℝ) (x: Vec) (i: Fin 3) :
    IntegrableOn (divergence (fun y: Vec => (ρ (t-‖y‖,x+y)/‖y‖) • basis i))
      (ball (0:Vec) t) := by
  have harg: Zz9 (fun z: Vec => (t-‖z‖,x+z)) :=
    (continuous_const.sub continuous_norm).prodMk (continuous_const.add Zz20)
  have hi₁ := q274 ((q65 hρ (0,basis i)).continuous.comp harg)
    1 (by norm_num) t
  have hi₂ := q273 ((q65 hρ (1,0)).continuous.comp harg)
    1 (by norm_num) t i
  have hi₃ := q273 (hρ.continuous.comp harg) 2 (by norm_num) t i
  apply ((hi₁.sub hi₂).sub hi₃).congr
  filter_upwards [ae_restrict_of_ae (volume.ae_ne (0:Vec))] with z hz
  simpa only [pow_one,Function.comp_apply,Pi.sub_apply] using
    (q183 (hρ.differentiable (by simp) _) hz i).symm
lemma q35 {ρ: ℝ × Vec → ℝ} (hρ: Zz9 ρ)
    {t: ℝ} (ht: 0<t) (x: Vec) (i: Fin 3) :
    Tendsto (fun ε: ℝ => ∫ n: Sphere,ε^2*dot n.1
      ((ρ (t-‖ε • n.1‖,x+ε • n.1)/‖ε • n.1‖) • basis i) ∂j575)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hc: Zz9 (fun z: Vec => ρ (t-‖z‖,x+z)) :=
    hρ.comp ((continuous_const.sub continuous_norm).prodMk (continuous_const.add Zz20))
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0:Vec) t).image hc).isBounded.exists_norm_le
  apply q454 (F:=fun z: Vec => (ρ (t-‖z‖,x+z)/‖z‖) • basis i)
    (C:=C*‖basis i‖) ht
  intro z hz hzt
  have hh := hC _ ⟨z,(by simpa only [mem_closedBall_zero_iff] using hzt.le),rfl⟩
  rw [norm_smul,norm_div,norm_norm]
  calc
    ‖ρ (t-‖z‖,x+z)‖/‖z‖*‖basis i‖ ≤ C/‖z‖*‖basis i‖ :=
      Zz26 (div_le_div_of_nonneg_right hh hz.le) (Zz17 _)
    _ = C*‖basis i‖/‖z‖ := by ring
lemma q34 {ρ: ℝ × Vec → ℝ} (hρ: Zz0 ℝ ∞ ρ)
    {t: ℝ} (ht: 0<t) (x: Vec) (i: Fin 3) :
    (∫ z in ball (0:Vec) t,dirD ρ (0,basis i) (t-‖z‖,x+z)/‖z‖) =
      (∫ z in ball (0:Vec) t,
        z i/‖z‖^2*dirD ρ (1,0) (t-‖z‖,x+z) + z i/‖z‖^3*ρ (t-‖z‖,x+z)) +
      ∫ n: Sphere,t*n.1 i*ρ (0,x+t • n.1) ∂j575 := by
  have hg := q181 ht (show t<t+1 by linarith)
    (F:=fun z: Vec => (ρ (t-‖z‖,x+z)/‖z‖) • basis i)
    (fun z hz _ => ((q41 hρ t x (norm_ne_zero_iff.mp hz.ne')).of_le (by simp)).smul contDiffAt_const)
    (q282 hρ t x i) (q35 hρ.continuous ht x i)
  have harg: Zz9 (fun z: Vec => (t-‖z‖,x+z)) :=
    (continuous_const.sub continuous_norm).prodMk (continuous_const.add Zz20)
  have hi₁ := q274 ((q65 hρ (0,basis i)).continuous.comp harg)
    1 (by norm_num) t
  have hi₂ := q273 ((q65 hρ (1,0)).continuous.comp harg)
    1 (by norm_num) t i
  have hi₃ := q273 (hρ.continuous.comp harg) 2 (by norm_num) t i
  have he: (∫ z in ball (0:Vec) t,divergence (fun y: Vec => (ρ (t-‖y‖,x+y)/‖y‖) • basis i) z) =
      (∫ z in ball (0:Vec) t,dirD ρ (0,basis i) (t-‖z‖,x+z)/‖z‖) -
      (∫ z in ball (0:Vec) t,z i/‖z‖^2*dirD ρ (1,0) (t-‖z‖,x+z)) -
      (∫ z in ball (0:Vec) t,z i/‖z‖^3*ρ (t-‖z‖,x+z)) := by
    rw [← integral_sub (by simpa [IntegrableOn] using hi₁) (by simpa [IntegrableOn] using hi₂),
      ← integral_sub (by simpa [IntegrableOn] using Integrable.sub' hi₁ hi₂) (by simpa [IntegrableOn] using hi₃)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (volume.ae_ne (0:Vec))] with z hz
    exact q183 (hρ.differentiable (by simp) _) hz i
  have hb: (∫ n: Sphere,t^2*dot n.1 ((ρ (t-‖t • n.1‖,x+t • n.1)/‖t • n.1‖) • basis i) ∂j575) =
      ∫ n: Sphere,t*n.1 i*ρ (0,x+t • n.1) ∂j575 := by
    apply integral_congr_ae
    filter_upwards [] with n
    have hn: ‖t • n.1‖=t := by rw [norm_smul,Real.norm_of_nonneg ht.le,sphere_norm,mul_one]
    rw [hn,sub_self,q194]
    have hd: dot n.1 (basis i)=n.1 i := by simp [dot,basis]
    rw [hd]
    field_simp
  rw [he,hb] at hg
  rw [integral_add (by simpa [IntegrableOn] using hi₂) (by simpa [IntegrableOn] using hi₃)]
  linarith
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
section
open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open Set MeasureTheory
open Set MeasureTheory Metric Filter ODE
open Set MeasureTheory Filter Metric ODE
open Set MeasureTheory Filter Metric
open scoped Topology NNReal ContDiff
open Set MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace NNReal
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff RealInnerProductSpace
open scoped Topology ContDiff NNReal RealInnerProductSpace
open scoped Topology ContDiff NNReal
open scoped Topology ContDiff ENNReal
open Set
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
lemma q425 {ρ: ℝ × Vec → ℝ} (hρ: Zz0 ℝ ∞ ρ)
    {t: ℝ} (ht: 0<t) (x: Vec) (i: Fin 3) :
    j538 (dirD ρ (0,basis i)) (t,x) = (4*Real.pi)⁻¹ *
      ((∫ z in ball (0:Vec) t,
        z i/‖z‖^2*dirD ρ (1,0) (t-‖z‖,x+z) + z i/‖z‖^3*ρ (t-‖z‖,x+z)) +
      ∫ n: Sphere,t*n.1 i*ρ (0,x+t • n.1) ∂j575) := by
  rw [q417 (q65 hρ _).continuous ht.le x,q34 hρ ht]
lemma q200 {ρ: ℝ × Vec → ℝ} {j: Field}
    (hρ: Zz0 ℝ ∞ ρ) (hj: Zz0 ℝ ∞ j)
    {t: ℝ} (ht: 0<t) (x: Vec) (i: Fin 3) :
    j267 ρ j i (t,x) =
      (4*Real.pi)⁻¹ * (∫ z in ball (0:Vec) t,
        -(z i/‖z‖^3*ρ (t-‖z‖,x+z)) - z i/‖z‖^2*dirD ρ (1,0) (t-‖z‖,x+z) -
          dirD (fun p => j p i) (1,0) (t-‖z‖,x+z)/‖z‖) -
      (4*Real.pi)⁻¹ * (∫ n: Sphere,t*n.1 i*ρ (0,x+t • n.1) ∂j575) -
      waveK (fun y => j (0,y) i) (t,x) := by
  rw [q204 hρ hj,q425 hρ ht,
    q417 (q65 (q60 hj i) _).continuous ht.le x]
  have harg: Zz9 (fun z: Vec => (t-‖z‖,x+z)) :=
    (continuous_const.sub continuous_norm).prodMk (continuous_const.add Zz20)
  have h₁: IntegrableOn (fun z: Vec => z i/‖z‖^3*ρ (t-‖z‖,x+z)) (ball (0:Vec) t) :=
    q273 (hρ.continuous.comp harg) 2 (by norm_num) t i
  have h₂: IntegrableOn (fun z: Vec => z i/‖z‖^2*dirD ρ (1,0) (t-‖z‖,x+z)) (ball (0:Vec) t) :=
    q273 ((q65 hρ _).continuous.comp harg) 1 (by norm_num) t i
  have h₃ := q281 (q65 (q60 hj i) (1,0)).continuous ht.le x
  have hneg: IntegrableOn (fun z: Vec => -(z i/‖z‖^3*ρ (t-‖z‖,x+z))) (ball (0:Vec) t) := h₁.neg
  rw [integral_add h₂ h₁,integral_sub (Integrable.sub' hneg h₂) h₃,
    integral_sub hneg h₂,integral_neg]
  ring
lemma q325 {j: Field} (hj: Zz0 ℝ ∞ j)
    {t: ℝ} (ht: 0<t) (x: Vec) (i: Fin 3) :
    j411 j i (t,x) =
      (4*Real.pi)⁻¹ * (∫ z in ball (0:Vec) t,
        z (curlA i)/‖z‖^2*dirD (fun p => j p (curlB i)) (1,0) (t-‖z‖,x+z) +
        z (curlA i)/‖z‖^3*j (t-‖z‖,x+z) (curlB i) -
        (z (curlB i)/‖z‖^2*dirD (fun p => j p (curlA i)) (1,0) (t-‖z‖,x+z) +
        z (curlB i)/‖z‖^3*j (t-‖z‖,x+z) (curlA i))) +
      (4*Real.pi)⁻¹ * (∫ n: Sphere,
        t*n.1 (curlA i)*j (0,x+t • n.1) (curlB i) -
        t*n.1 (curlB i)*j (0,x+t • n.1) (curlA i) ∂j575) := by
  rw [q329 hj,
    q425 (q60 hj _) ht,
    q425 (q60 hj _) ht]
  have harg: Zz9 (fun z: Vec => (t-‖z‖,x+z)) :=
    (continuous_const.sub continuous_norm).prodMk (continuous_const.add Zz20)
  have hi (a b: Fin 3): IntegrableOn (fun z: Vec =>
      z a/‖z‖^2*dirD (fun p => j p b) (1,0) (t-‖z‖,x+z) +
      z a/‖z‖^3*j (t-‖z‖,x+z) b) (ball (0:Vec) t) :=
    Integrable.add (q273
      ((q65 (q60 hj b) _).continuous.comp harg) 1 (by norm_num) t a)
      (q273
        ((q60 hj b).continuous.comp harg) 2 (by norm_num) t a)
  have hb (a b: Fin 3): Integrable (fun n: Sphere => t*n.1 a*j (0,x+t • n.1) b) j575 := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (continuous_const.mul ((PiLp.continuous_apply 2 _ a).comp Zz11)).mul
        ((q60 hj b).continuous.comp
          ((Zz4: Zz9 (fun _: Sphere => (0:ℝ))).prodMk
            (continuous_const.add ((Zz4: Zz9 (fun _: Sphere => t)).smul
              (Zz11: Zz9 (fun n: Sphere => (n.1: Vec)))))))
    · exact HasCompactSupport.of_compactSpace _
  rw [integral_sub (hi _ _) (hi _ _),integral_sub (hb _ _) (hb _ _)]
  ring
lemma q478 {H W: Type*}
    [TopologicalSpace H] [Zz1 W] [Zz6 ℝ W] [CompleteSpace W]
    {P: Set H} {K: Set Vec} {F: H × Vec → W}
    (hP: IsCompact P) (hK: IsCompact K)
    (hF: Zz19 F (P ×ˢ univ)) (hz: ∀ p ∈ P,∀ v ∉ K,F (p,v)=0) :
    ∃ C: ℝ,0≤C ∧ ∀ p ∈ P,‖∫ v: Vec,F (p,v)‖≤C := by
  obtain ⟨C,hC⟩ := ((hP.prod hK).image_of_continuousOn (hF.mono (by intro z hz; exact ⟨hz.1,mem_univ _⟩))).isBounded.exists_norm_le
  refine ⟨max C 0*volume.real K,Zz27 (Zz22 _ _) (measureReal_nonneg),?_⟩
  intro p hp
  have hc: Zz9 (fun v: Vec => F (p,v)) :=
    hF.comp_continuous (continuous_const.prodMk Zz20) (fun v => ⟨hp,mem_univ _⟩)
  have hi: Integrable (fun v: Vec => F (p,v)) :=
    hc.integrable_of_hasCompactSupport (q22 hK (hz p hp))
  have hfi: (∫ v: Vec,F (p,v))=∫ v in K,F (p,v) := by
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (hz p hp)
  rw [hfi]
  apply le_trans (norm_integral_le_integral_norm _)
  calc
    (∫ v in K,‖F (p,v)‖) ≤ ∫ v in K,max C 0 := by
      apply integral_mono_ae hi.norm.integrableOn
        (integrableOn_const (hK.measure_lt_top.ne))
      filter_upwards [ae_restrict_mem hK.measurableSet] with v hv
      exact le_trans (hC _ ⟨(p,v),⟨hp,hv⟩,rfl⟩) (le_max_left _ _)
    _ = max C 0*volume.real K := by simp [mul_comm]
lemma q56 {s: Solution}
    (hf: Zz10 ℝ 1 s.f j466) (hc: CompactOnFiniteHorizons s)
    {t: ℝ} (ht: 0≤t) (x: Vec) (i: Fin 3) :
    Zz10 ℝ 1 (fun y => ∫ v: Vec,
      (j490 s.f t x (y,v)*j496 x (y,v) i) • velocity v)
      (j505 t x) := by
  obtain ⟨K,hK,hF,hz⟩ := q392 hf hc ht x
  have hG: Zz10 ℝ 1 (fun z => j496 x z i) (j505 t x ×ˢ univ) := by
    intro z hz
    exact ((PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) i).contDiff.contDiffAt.comp z
      (q48 hz.1.1)).contDiffWithinAt
  apply q51 (q308 t x) hK
    ((hF.mul hG).smul (q96.comp Zz14).contDiffOn)
  intro y hy v hv
  change (j490 s.f t x (y,v)*j496 x (y,v) i) • velocity v=0
  rw [hz y hy v hv,zero_mul,zero_smul]
lemma q177 {F: Vec → Vec} (x z: Vec) :
    divergence (fun y => F (x+y)) z=divergence F (x+z) := by
  unfold divergence j565
  congr 1
  funext i
  exact congrArg (fun L: Vec →L[ℝ] ℝ => L (basis i)) (fderiv_comp_add_left (f:=fun y => F y i) (x:=z) x)
lemma q36 (x z: Vec): j71 x (x+z)=‖z‖ := by
  unfold j71
  rw [show x-(x+z) = -z by abel,norm_neg]
lemma q390 {s: Solution}
    (hf: Zz10 ℝ 1 s.f j466) (hc: CompactOnFiniteHorizons s)
    {t R: ℝ} (hR: 0≤R) (hRt: R<t) (x: Vec) (i: Fin 3) :
    ∃ C: ℝ,0≤C ∧ ∀ z: Vec,0<‖z‖ → ‖z‖≤R →
      ‖∫ v: Vec,(j490 s.f t x (x+z,v)*j496 x (x+z,v) i) • velocity v‖≤C/‖z‖ := by
  have ht: 0≤t := le_trans hR hRt.le
  obtain ⟨K,hK,hz⟩ := hc t ht
  let K': Set Vec := Prod.snd '' K
  have hK': IsCompact K' := hK.image Zz18
  let P: Set (Vec × Vec) := closedBall (0:Vec) R ×ˢ sphere (0:Vec) 1
  have hP: IsCompact P := (isCompact_closedBall (0:Vec) R).prod (isCompact_sphere (0:Vec) 1)
  let F: (Vec × Vec) × Vec → Vec := fun p =>
    (s.f (t-‖p.1.1‖,x+p.1.1,p.2)*(1-dot p.1.2 (velocity p.2))⁻¹*
      (p.1.2 i-velocity p.2 i)) • velocity p.2
  have harg: Zz9 (fun p: (Vec × Vec) × Vec => (t-‖p.1.1‖,x+p.1.1,p.2)) :=
    (continuous_const.sub (continuous_fst.fst.norm)).prodMk
      ((continuous_const.add continuous_fst.fst).prodMk Zz18)
  have htime (z: Vec) (hz': z ∈ closedBall (0:Vec) R): t-‖z‖ ∈ Icc 0 t := by
    have hn: ‖z‖≤R := by simpa only [mem_closedBall_zero_iff] using hz'
    exact ⟨by linarith,sub_le_self _ (Zz17 _)⟩
  have hcf: Zz19 (fun p: (Vec × Vec) × Vec => s.f (t-‖p.1.1‖,x+p.1.1,p.2)) (P ×ˢ univ) :=
    hf.continuousOn.comp harg.continuousOn (fun p hp => (htime p.1.1 hp.1.1).1)
  have hu: Zz9 (fun p: (Vec × Vec) × Vec => velocity p.2) :=
    (q96 (k:=1)).continuous.comp Zz18
  have hd: Zz9 (fun p: (Vec × Vec) × Vec => 1-dot p.1.2 (velocity p.2)) :=
    continuous_const.sub ((q66 (k:=1)).continuous.comp (continuous_fst.snd.prodMk hu))
  have hd0 (p: (Vec × Vec) × Vec) (hp: p ∈ P ×ˢ univ): 1-dot p.1.2 (velocity p.2)≠0 := by
    apply (q38 _ _ ?_).ne'
    simpa only [mem_sphere,dist_zero_right] using hp.1.2
  have hcn: Zz9 (fun p: (Vec × Vec) × Vec => p.1.2 i-velocity p.2 i) :=
    ((PiLp.continuous_apply 2 _ i).comp continuous_fst.snd).sub
      ((PiLp.continuous_apply 2 _ i).comp hu)
  have hF: Zz19 F (P ×ˢ univ) :=
    ((hcf.mul (hd.continuousOn.inv₀ hd0)).mul hcn.continuousOn).smul hu.continuousOn
  have hzero: ∀ p ∈ P,∀ v ∉ K',F (p,v)=0 := by
    intro p hp v hv
    have hsf: s.f (t-‖p.1‖,x+p.1,v)=0 := by
      by_contra hne
      exact hv ⟨(x+p.1,v),hz _ (htime p.1 hp.1) (subset_tsupport _ hne),rfl⟩
    simp only [F,hsf,zero_mul,zero_smul]
  obtain ⟨C,hC,hbound⟩ := q478 hP hK' hF hzero
  refine ⟨C,hC,?_⟩
  intro z hz0 hzR
  have hxy: x≠x+z := by
    intro h
    apply (norm_pos_iff.mp hz0)
    exact add_left_cancel (show x+z=x+0 by simpa using h.symm)
  let n := j64 x (x+z)
  have hn: ‖n‖=1 := q32 hxy
  have hp: (z,n) ∈ P := ⟨by simpa only [mem_closedBall_zero_iff] using hzR,
    by simpa only [mem_sphere,dist_zero_right] using hn⟩
  have he: (∫ v: Vec,(j490 s.f t x (x+z,v)*j496 x (x+z,v) i) • velocity v) =
      ‖z‖⁻¹ • ∫ v: Vec,F ((z,n),v) := by
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [] with v
    simp only [j490,j496,j278,q36,PiLp.smul_apply,Zz25,
      mul_inv_rev,PiLp.sub_apply,F,smul_smul]
    congr 1
    ring
  rw [he,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hz0.le)]
  calc
    ‖z‖⁻¹*‖∫ v: Vec,F ((z,n),v)‖ ≤ ‖z‖⁻¹*C :=
      Zz7 (hbound (z,n) hp) (inv_nonneg.mpr hz0.le)
    _ = C/‖z‖ := by ring
lemma q391 {s: Solution}
    (hf: Zz10 ℝ 1 s.f j466) (hc: CompactOnFiniteHorizons s)
    {t: ℝ} (ht: 0<t) (x: Vec) (i: Fin 3) :
    Tendsto (fun ε: ℝ => ∫ n: Sphere,ε^2*dot n.1
      (∫ v: Vec,(j490 s.f t x (x+ε • n.1,v)*
        j496 x (x+ε • n.1,v) i) • velocity v) ∂j575)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨C,_,hbound⟩ := q390 hf hc (show 0≤t/2 by linarith)
    (show t/2<t by linarith) x i
  apply q454 (C:=C) (R:=t/2)
    (F:=fun z => ∫ v: Vec,(j490 s.f t x (x+z,v)*j496 x (x+z,v) i) • velocity v)
    (show 0<t/2 by linarith)
  intro z hz hzR
  exact hbound z hz hzR.le
end RVM
end
open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open Set MeasureTheory
open Set MeasureTheory Metric Filter ODE
open Set MeasureTheory Filter Metric ODE
open Set MeasureTheory Filter Metric
open scoped Topology NNReal ContDiff
open Set MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace NNReal
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff RealInnerProductSpace
open scoped Topology ContDiff NNReal RealInnerProductSpace
open scoped Topology ContDiff NNReal
open scoped Topology ContDiff ENNReal
open Set
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
def j454 (r: ℝ) (n u b: Vec): Vec :=
  ((1-dot u u)/(1-dot n u)^3) • (n-u) +
    (r/(1-dot n u)^3) • ((dot n b) • (n-u)-(1-dot n u) • b)
lemma q360 {r: ℝ} (hr: r≠0) (n u b: Vec) :
    j454 r n u b=r^2 • j472 r n u b := by
  ext i
  simp only [j454,j472,PiLp.add_apply,PiLp.smul_apply,
    PiLp.sub_apply,Zz25]
  field_simp
lemma q110 {H: Type*} [TopologicalSpace H]
    {r: H → ℝ} {n u b: H → Vec} {S: Set H}
    (hr: Zz19 r S) (hn: Zz19 n S) (hu: Zz19 u S)
    (hb: Zz19 b S) (hd: ∀ z ∈ S,1-dot (n z) (u z)≠0) :
    Zz19 (fun z => j454 (r z) (n z) (u z) (b z)) S := by
  have hdot (f g: H → Vec) (hf: Zz19 f S) (hg: Zz19 g S) :
      Zz19 (fun z => dot (f z) (g z)) S :=
    (q66 (k:=1)).continuous.comp_continuousOn (hf.prodMk hg)
  have hD: Zz19 (fun z => 1-dot (n z) (u z)) S :=
    continuousOn_const.sub (hdot n u hn hu)
  have hp: ∀ z ∈ S,(1-dot (n z) (u z))^3≠0 := fun z hz => pow_ne_zero 3 (hd z hz)
  exact (((continuousOn_const.sub (hdot u u hu hu)).div (hD.pow 3) hp).smul (hn.sub hu)).add
    ((hr.div (hD.pow 3) hp).smul (((hdot n b hn hb).smul (hn.sub hu)).sub (hD.smul hb)))
def j491 (s: Solution) (t: ℝ) (x y: Vec): Vec :=
  ∫ v: Vec,(s.f (t-j71 x y,y,v)*(1-dot (j64 x y) (velocity v))) •
    j472 (j71 x y) (j64 x y) (velocity v)
      (fderiv ℝ velocity v (s.E (t-j71 x y,y)+cross (velocity v) (s.B (t-j71 x y,y))))
def j495 (s: Solution) (t: ℝ) (x: Vec) (i: Fin 3) (y: Vec): Vec :=
  ∫ v: Vec,(j490 s.f t x (y,v)*j496 x (y,v) i) • velocity v
lemma q240 {k: ℕ∞ω} {F: Field}
    (hF: Zz10 ℝ k F j310) {t: ℝ} (ht: 0<t) (x: Vec) :
    Zz28 ℝ k F (t,x) := by
  have hn: j310 ∈ 𝓝 (t,x) :=
    mem_of_superset ((isOpen_lt Zz4
      (Zz13: Zz9 (Prod.fst: ℝ × Vec → ℝ))).mem_nhds ht)
      (fun p hp => show 0≤p.1 from hp.le)
  exact (hF _ ht.le).contDiffAt hn
lemma q45 {H: Type*} [Zz1 H] [Zz6 ℝ H]
    {k: ℕ∞ω} {r: H → ℝ} {n u b: H → Vec} {z: H}
    (hr: Zz28 ℝ k r z) (hn: Zz28 ℝ k n z) (hu: Zz28 ℝ k u z)
    (hb: Zz28 ℝ k b z) (hr0: r z≠0) (hd0: 1-dot (n z) (u z)≠0) :
    Zz28 ℝ k (fun p => j472 (r p) (n p) (u p) (b p)) z := by
  have hdot (f g: H → Vec) (hf: Zz28 ℝ k f z) (hg: Zz28 ℝ k g z) :
      Zz28 ℝ k (fun p => dot (f p) (g p)) z :=
    q66.contDiffAt.comp z (hf.prodMk hg)
  have hD: Zz28 ℝ k (fun p => 1-dot (n p) (u p)) z :=
    contDiffAt_const.sub (hdot n u hn hu)
  exact (((contDiffAt_const.sub (hdot u u hu hu)).div ((hr.pow 2).mul (hD.pow 3))
      (mul_ne_zero (pow_ne_zero 2 hr0) (pow_ne_zero 3 hd0))).smul (hn.sub hu)).add
    (((hr.mul (hD.pow 3)).inv (mul_ne_zero hr0 (pow_ne_zero 3 hd0))).smul
      (((hdot n b hn hb).smul (hn.sub hu)).sub (hD.smul hb)))
lemma q47 {s: Solution}
    (hf: Zz10 ℝ 1 s.f j466)
    (hE: Zz10 ℝ 1 s.E j310) (hB: Zz10 ℝ 1 s.B j310)
    {t: ℝ} {x y v: Vec} (hxy: x≠y) (ht: 0<t-j71 x y) :
    Zz28 ℝ 1 (fun z: Phase =>
      (s.f (t-j71 x z.1,z.1,z.2)*(1-dot (j64 x z.1) (velocity z.2))) •
        j472 (j71 x z.1) (j64 x z.1) (velocity z.2)
          (fderiv ℝ velocity z.2 (s.E (t-j71 x z.1,z.1)+
            cross (velocity z.2) (s.B (t-j71 x z.1,z.1))))) (y,v) := by
  have hr: Zz28 ℝ 1 (fun z: Phase => j71 x z.1) (y,v) :=
    (q42 (k:=1) hxy).comp (f:=Prod.fst) (y,v) contDiffAt_fst
  have hn: Zz28 ℝ 1 (fun z: Phase => j64 x z.1) (y,v) :=
    (q40 (k:=1) hxy).comp (f:=Prod.fst) (y,v) contDiffAt_fst
  have hu: Zz28 ℝ 1 (fun z: Phase => velocity z.2) (y,v) :=
    q96.contDiffAt.comp (y,v) contDiffAt_snd
  have harg: Zz28 ℝ 1 (fun z: Phase => (t-j71 x z.1,z.1)) (y,v) :=
    (contDiffAt_const.sub hr).prodMk contDiffAt_fst
  have he := (q240 hE ht y).comp (y,v) harg
  have hm := (q240 hB ht y).comp (y,v) harg
  have hcross: Zz28 ℝ 1 (fun z: Phase =>
      cross (velocity z.2) (s.B (t-j71 x z.1,z.1))) (y,v) :=
    q63.contDiffAt.comp (y,v) (hu.prodMk hm)
  have hdf: Zz0 ℝ 1 (fderiv ℝ velocity) :=
    (q96 (k:=2)).fderiv_right (by norm_num)
  have hb: Zz28 ℝ 1 (fun z: Phase => fderiv ℝ velocity z.2
      (s.E (t-j71 x z.1,z.1)+cross (velocity z.2) (s.B (t-j71 x z.1,z.1)))) (y,v) :=
    (hdf.contDiffAt.comp (y,v) contDiffAt_snd).clm_apply (he.add hcross)
  have hd0: 1-dot (j64 x y) (velocity v)≠0 :=
    (q38 v _ (q32 hxy)).ne'
  have hk := q45 hr hn hu hb
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)) hd0
  exact ((q46 (q366 hf ht y v) hxy).mul
    (contDiffAt_const.sub (q66.contDiffAt.comp (y,v) (hn.prodMk hu)))).smul hk
lemma q53 {s: Solution}
    (hf: Zz10 ℝ 1 s.f j466)
    (hE: Zz10 ℝ 1 s.E j310) (hB: Zz10 ℝ 1 s.B j310)
    (hc: CompactOnFiniteHorizons s) {t: ℝ} (ht: 0≤t) (x: Vec) :
    Zz10 ℝ 1 (j491 s t x) (j505 t x) := by
  obtain ⟨K,hK,_,hz⟩ := q392 hf hc ht x
  unfold j491
  apply q51 (n:=1)
    (F:=fun z: Phase => (s.f (t-j71 x z.1,z.1,z.2)*(1-dot (j64 x z.1) (velocity z.2))) •
      j472 (j71 x z.1) (j64 x z.1) (velocity z.2)
        (fderiv ℝ velocity z.2 (s.E (t-j71 x z.1,z.1)+cross (velocity z.2) (s.B (t-j71 x z.1,z.1)))))
    (q308 t x) hK
  · intro z hz
    exact (q47 hf hE hB hz.1.1 hz.1.2).contDiffWithinAt
  · intro y hy v hv
    change (j490 s.f t x (y,v)*_) • _=0
    rw [hz y hy v hv,zero_mul,zero_smul]
lemma q275 {W: Type*} [Zz1 W] [Zz6 ℝ W]
    {F: Vec → W} {R C α: ℝ} (hα: α<3)
    (hF: Zz19 F (ball (0:Vec) R \ {0}))
    (hb: ∀ z: Vec,0<‖z‖ → ‖z‖<R → ‖F z‖≤C*‖z‖^(-α)) :
    IntegrableOn F (ball (0:Vec) R) := by
  have hae: (ball (0:Vec) R \ ({0}: Set Vec): Set Vec) =ᵐ[volume] (ball (0:Vec) R: Set Vec) := by
    filter_upwards [volume.ae_ne (0:Vec)] with z hz
    change (z ∈ ball (0:Vec) R ∧ z ∉ ({0}:Set Vec)) = (z ∈ ball (0:Vec) R)
    simp [hz]
  have hmeas: AEStronglyMeasurable F (volume.restrict (ball (0:Vec) R)) := by
    rw [← Measure.restrict_congr_set hae]
    exact hF.aestronglyMeasurable (measurableSet_ball.diff (measurableSet_singleton _))
  apply ((q278 hα).const_mul C).mono' hmeas
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (volume.ae_ne (0:Vec))] with z hz hz0
  exact hb z (norm_pos_iff.mpr hz0) (by simpa only [mem_ball_zero_iff] using hz)
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open Set MeasureTheory
open Set MeasureTheory Metric Filter ODE
open Set MeasureTheory Filter Metric ODE
open Set MeasureTheory Filter Metric
open scoped Topology NNReal ContDiff
open Set MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace NNReal
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff RealInnerProductSpace
open scoped Topology ContDiff NNReal RealInnerProductSpace
open scoped Topology ContDiff NNReal
open scoped Topology ContDiff ENNReal
open Set
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
lemma j17.time_moment_derivative {f: Particle} (hf: j17 f)
    {w: Vec → ℝ} (hw: Zz0 ℝ 1 w) {t: ℝ} (ht: 0<t) (x: Vec) :
    dirD (fun p: ℝ × Vec => ∫ v: Vec,w v*f (p.1,p.2,v)) (1,0) (t,x) =
      ∫ v: Vec,w v*fderiv ℝ f (t,x,v) (1,0,0) := by
  obtain ⟨U,K,hU,hK,hp,hF,hzero⟩ := hf.local_data ht x
  change fderiv ℝ (fun p => ∫ v: Vec,w v*j463 f (p,v)) (t,x) (1,0)=_
  rw [q238 hU hK hp hF hw hzero]
  apply integral_congr_ae
  filter_upwards [] with v
  rw [q231 (q367 (s:=⟨f,0,0⟩) hf.1 ht x v)]
lemma j17.time_moment_integrable {f: Particle} (hf: j17 f)
    {w: Vec → ℝ} (hw: Zz9 w) {t: ℝ} (ht: 0<t) (x: Vec) :
    Integrable (fun v: Vec => w v*fderiv ℝ f (t,x,v) (1,0,0)) := by
  obtain ⟨U,K,hU,hK,hp,hF,hzero⟩ := hf.local_data ht x
  have hi := q285 hU hK hp hF hw hzero (((1:ℝ),(0:Vec)),(0:Vec))
  simpa only [q231 (q367 (s:=⟨f,0,0⟩) hf.1 ht x _)] using hi
lemma j17.scalar_moment_integrable {f: Particle} (hf: j17 f)
    {w: Vec → ℝ} (hw: Zz9 w) {t: ℝ} (ht: 0≤t) (x: Vec) :
    Integrable (fun v: Vec => w v*f (t,x,v)) := by
  simpa only [Zz25,mul_comm] using hf.moment_integrable hw ht x
lemma q130 {f: Particle} (hf: j17 f)
    {t: ℝ} (ht: 0≤t) (x: Vec) (i: Fin 3) :
    current (fun z => f (t,z)) x i = ∫ v: Vec,velocity v i*f (t,x,v) := by
  have hi := hf.moment_integrable (q96 (k:=1)).continuous ht x
  have he := (PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) i).integral_comp_comm hi
  simpa only [current,PiLp.proj_apply,PiLp.smul_apply,Zz25,mul_comm] using he.symm
lemma dirD_rho {f: Particle} (hf: j17 f) {t: ℝ} (ht: 0<t) (x: Vec) :
    dirD (fun p: ℝ × Vec => rho (fun z => f (p.1,z)) p.2) (1,0) (t,x) =
      ∫ v: Vec,fderiv ℝ f (t,x,v) (1,0,0) := by
  simpa only [one_mul,rho] using hf.time_moment_derivative (Zz5 (c:=(1:ℝ))) ht x
lemma q165 {f: Particle} (hf: j17 f)
    {t: ℝ} (ht: 0<t) (x: Vec) (i: Fin 3) :
    dirD (fun p: ℝ × Vec => current (fun z => f (p.1,z)) p.2 i) (1,0) (t,x) =
      ∫ v: Vec,velocity v i*fderiv ℝ f (t,x,v) (1,0,0) := by
  have he: (fun p: ℝ × Vec => current (fun z => f (p.1,z)) p.2 i) =ᶠ[𝓝 (t,x)]
      (fun p: ℝ × Vec => ∫ v: Vec,velocity v i*f (p.1,p.2,v)) := by
    filter_upwards [((isOpen_lt Zz4 (Zz13: Zz9 (Prod.fst: ℝ × Vec → ℝ))).mem_nhds ht)] with p hp
    exact q130 hf hp.le p.2 i
  unfold dirD
  rw [he.fderiv_eq]
  exact hf.time_moment_derivative ((PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) i).contDiff.comp q96) ht x
def j264 (ρ: ℝ × Vec → ℝ) (j: Field)
    (t: ℝ) (x: Vec) (i: Fin 3) (z: Vec): ℝ :=
  -(z i/‖z‖^3*ρ (t-‖z‖,x+z)) - z i/‖z‖^2*dirD ρ (1,0) (t-‖z‖,x+z) -
    dirD (fun p => j p i) (1,0) (t-‖z‖,x+z)/‖z‖
lemma q276 {ρ: ℝ × Vec → ℝ} {j: Field}
    (hρ: Zz0 ℝ ∞ ρ) (hj: Zz0 ℝ ∞ j) {t: ℝ} (ht: 0≤t) (x: Vec) (i: Fin 3) :
    IntegrableOn (j264 ρ j t x i) (ball (0:Vec) t) := by
  have harg: Zz9 (fun z: Vec => (t-‖z‖,x+z)) :=
    (continuous_const.sub continuous_norm).prodMk (continuous_const.add Zz20)
  exact ((q273 (hρ.continuous.comp harg) 2 (by norm_num) t i).neg.sub
    (q273 ((q65 hρ _).continuous.comp harg) 1 (by norm_num) t i)).sub
    (q281 (q65 (q60 hj i) (1,0)).continuous ht x)
lemma q379 {s: Solution}
    (hf: Zz10 ℝ 1 s.f j466) (hc: CompactOnFiniteHorizons s)
    {x y: Vec} {t: ℝ} (hxy: x≠y) (ht: 0≤t-j71 x y) (i: Fin 3) :
    j491 s t x y i =
    ∫ v: Vec,s.f (t-j71 x y,y,v)*(1-dot (j64 x y) (velocity v))*
      j472 (j71 x y) (j64 x y) (velocity v)
        (fderiv ℝ velocity v (s.E (t-j71 x y,y)+cross (velocity v) (s.B (t-j71 x y,y)))) i := by
  have hr: j17 s.f := ⟨hf,hc⟩
  obtain ⟨hreg,hcomp⟩ := hr.slice ht y
  have hd: Zz9 (fun v => 1-dot (j64 x y) (velocity v)) :=
    continuous_const.sub ((q66 (k:=1)).continuous.comp
      (continuous_const.prodMk (q96 (k:=1)).continuous))
  have hk := q118
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)) (q32 hxy)
    (s.E (t-j71 x y,y)) (s.B (t-j71 x y,y))
  have hi: Integrable (fun v: Vec => (s.f (t-j71 x y,y,v)*(1-dot (j64 x y) (velocity v))) •
      j472 (j71 x y) (j64 x y) (velocity v)
        (fderiv ℝ velocity v (s.E (t-j71 x y,y)+cross (velocity v) (s.B (t-j71 x y,y))))) :=
    ((hreg.continuous.mul hd).smul hk).integrable_of_hasCompactSupport (hcomp.mul_right.smul_right)
  have he := (PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) i).integral_comp_comm hi
  simpa only [j491,PiLp.proj_apply,PiLp.smul_apply,Zz25] using he.symm
lemma q31 (x z: Vec): j64 x (x+z)=-(‖z‖⁻¹ • z) := by
  unfold j64
  rw [q36,show x-(x+z) = -z by abel,smul_neg]
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open Set MeasureTheory
open Set MeasureTheory Metric Filter ODE
open Set MeasureTheory Filter Metric ODE
open Set MeasureTheory Filter Metric
open scoped Topology NNReal ContDiff
open Set MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace NNReal
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff RealInnerProductSpace
open scoped Topology ContDiff NNReal RealInnerProductSpace
open scoped Topology ContDiff NNReal
open scoped Topology ContDiff ENNReal
open Set
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
lemma q124 (n v: Vec) (i: Fin 3) :
    cross n v i=n (curlA i)*v (curlB i)-n (curlB i)*v (curlA i) := by
  fin_cases i <;> simp [cross,curlA,curlB]
def crossCLM (n: Vec): Vec →L[ℝ] Vec :=
  LinearMap.mkContinuous
    { toFun := cross n
      map_add' := by intro a b; ext i; fin_cases i <;> simp [cross] <;> ring
      map_smul' := by intro a b; exact q126 n b a }
    ‖n‖ (fun v => q341 n v)
lemma q122 (n v: Vec): crossCLM n v=cross n v := rfl
lemma q295 {F: Vec → Vec} (hF: Integrable F) (n: Vec) :
    (∫ v: Vec,cross n (F v))=cross n (∫ v: Vec,F v) :=
  (crossCLM n).integral_comp_comm hF
def j500 (s: Solution) (t: ℝ) (x y: Vec): Vec :=
  cross (j64 x y) (j491 s t x y)
def j503 (s: Solution) (t: ℝ) (x: Vec) (i: Fin 3) (y: Vec): Vec :=
  ∫ v: Vec,(j490 s.f t x (y,v)*j498 x (y,v) i) • velocity v
lemma q287 {s: Solution}
    (hf: Zz10 ℝ 1 s.f j466) (hc: CompactOnFiniteHorizons s)
    {x y: Vec} {t: ℝ} (hxy: x≠y) (ht: 0≤t-j71 x y) :
    Integrable (fun v: Vec =>
      (s.f (t-j71 x y,y,v)*(1-dot (j64 x y) (velocity v))) •
        j472 (j71 x y) (j64 x y) (velocity v)
          (fderiv ℝ velocity v (s.E (t-j71 x y,y)+cross (velocity v) (s.B (t-j71 x y,y))))) := by
  obtain ⟨hreg,hcomp⟩ := (show j17 s.f from ⟨hf,hc⟩).slice ht y
  have hd: Zz9 (fun v => 1-dot (j64 x y) (velocity v)) :=
    continuous_const.sub ((q66 (k:=1)).continuous.comp
      (continuous_const.prodMk (q96 (k:=1)).continuous))
  have hk := q118
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)) (q32 hxy)
    (s.E (t-j71 x y,y)) (s.B (t-j71 x y,y))
  exact ((hreg.continuous.mul hd).smul hk).integrable_of_hasCompactSupport (hcomp.mul_right.smul_right)
lemma q384 {s: Solution}
    (hf: Zz10 ℝ 1 s.f j466) (hc: CompactOnFiniteHorizons s)
    {x y: Vec} {t: ℝ} (hxy: x≠y) (ht: 0≤t-j71 x y) (i: Fin 3) :
    j500 s t x y i =
    ∫ v: Vec,s.f (t-j71 x y,y,v)*(1-dot (j64 x y) (velocity v))*
      cross (j64 x y) (j472 (j71 x y) (j64 x y) (velocity v)
        (fderiv ℝ velocity v (s.E (t-j71 x y,y)+cross (velocity v) (s.B (t-j71 x y,y))))) i := by
  have hi := q287 hf hc hxy ht
  have hcross := (crossCLM (j64 x y)).integrable_comp hi
  unfold j500 j491
  rw [← q295 hi]
  have he := (PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) i).integral_comp_comm hcross
  simpa only [q122,PiLp.proj_apply,q126,PiLp.smul_apply,Zz25] using he.symm
lemma q288 {s: Solution}
    (hf: Zz10 ℝ 1 s.f j466) (hc: CompactOnFiniteHorizons s)
    {x y: Vec} {t: ℝ} (hxy: x≠y) (ht: 0≤t-j71 x y) (i: Fin 3) :
    Integrable (fun v: Vec => (j490 s.f t x (y,v)*j496 x (y,v) i) • velocity v) := by
  obtain ⟨hreg,hcomp⟩ := (show j17 s.f from ⟨hf,hc⟩).slice ht y
  have hG: Zz9 (fun v: Vec => j496 x (y,v) i) :=
    (PiLp.continuous_apply 2 _ i).comp (q88 (k:=1) hxy).continuous
  exact ((hreg.continuous.mul hG).smul (q96 (k:=1)).continuous).integrable_of_hasCompactSupport
    (hcomp.mul_right.smul_right)
lemma q386 {s: Solution}
    (hf: Zz10 ℝ 1 s.f j466) (hc: CompactOnFiniteHorizons s)
    {x y: Vec} {t: ℝ} (hxy: x≠y) (ht: 0≤t-j71 x y) (i: Fin 3) :
    j503 s t x i y =
      j64 x y (curlA i) • j495 s t x (curlB i) y -
      j64 x y (curlB i) • j495 s t x (curlA i) y := by
  have hA: Integrable (fun v: Vec => j64 x y (curlA i) •
      ((j490 s.f t x (y,v)*j496 x (y,v) (curlB i)) • velocity v)) :=
    (q288 hf hc hxy ht (curlB i)).fun_smul (j64 x y (curlA i))
  have hB: Integrable (fun v: Vec => j64 x y (curlB i) •
      ((j490 s.f t x (y,v)*j496 x (y,v) (curlA i)) • velocity v)) :=
    (q288 hf hc hxy ht (curlA i)).fun_smul (j64 x y (curlB i))
  unfold j503 j495
  rw [← integral_smul,← integral_smul,← integral_sub hA hB]
  apply integral_congr_ae
  filter_upwards [] with v
  rw [j498,q124]
  simp only [smul_smul,← sub_smul]
  congr 1
  ring
lemma q55 {s: Solution}
    (hf: Zz10 ℝ 1 s.f j466) (hc: CompactOnFiniteHorizons s)
    {t: ℝ} (ht: 0≤t) (x: Vec) (i: Fin 3) :
    Zz10 ℝ 1 (j503 s t x i) (j505 t x) := by
  obtain ⟨K,hK,hF,hz⟩ := q392 hf hc ht x
  have hG: Zz10 ℝ 1 (fun z => j498 x z i) (j505 t x ×ˢ univ) := by
    intro z hz
    exact ((PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) i).contDiff.contDiffAt.comp z
      (q49 hz.1.1)).contDiffWithinAt
  apply q51 (q308 t x) hK
    ((hF.mul hG).smul (q96.comp Zz14).contDiffOn)
  intro y hy v hv
  change (j490 s.f t x (y,v)*j498 x (y,v) i) • velocity v=0
  rw [hz y hy v hv,zero_mul,zero_smul]
lemma q394 {s: Solution}
    (hf: Zz10 ℝ 1 s.f j466) (hc: CompactOnFiniteHorizons s)
    {t R: ℝ} (hR: 0≤R) (hRt: R<t) (x: Vec) (i: Fin 3) :
    ∃ C: ℝ,0≤C ∧ ∀ z: Vec,0<‖z‖ → ‖z‖≤R →
      ‖j503 s t x i (x+z)‖≤C/‖z‖ := by
  obtain ⟨CA,hCA,hA⟩ := q390 hf hc hR hRt x (curlA i)
  obtain ⟨CB,hCB,hB⟩ := q390 hf hc hR hRt x (curlB i)
  refine ⟨CA+CB,add_nonneg hCA hCB,?_⟩
  intro z hz hzR
  have hxy: x≠x+z := by
    intro h
    apply (norm_pos_iff.mp hz)
    exact add_left_cancel (show x+z=x+0 by simpa using h.symm)
  have ht: 0≤t-j71 x (x+z) := by rw [q36]; linarith
  have hn (j: Fin 3): ‖j64 x (x+z) j‖≤1 :=
    (PiLp.norm_apply_le _ j).trans_eq (q32 hxy)
  rw [q386 hf hc hxy ht i]
  calc
    _ ≤ ‖j64 x (x+z) (curlA i) • j495 s t x (curlB i) (x+z)‖ +
        ‖j64 x (x+z) (curlB i) • j495 s t x (curlA i) (x+z)‖ := norm_sub_le _ _
    _ ≤ CB/‖z‖+CA/‖z‖ := by
      apply add_le_add
      · rw [norm_smul]
        exact (mul_le_of_le_one_left (Zz17 _) (hn _)).trans (hB z hz hzR)
      · rw [norm_smul]
        exact (mul_le_of_le_one_left (Zz17 _) (hn _)).trans (hA z hz hzR)
    _ = (CA+CB)/‖z‖ := by ring
lemma q395 {s: Solution}
    (hf: Zz10 ℝ 1 s.f j466) (hc: CompactOnFiniteHorizons s)
    {t: ℝ} (ht: 0<t) (x: Vec) (i: Fin 3) :
    Tendsto (fun ε: ℝ => ∫ n: Sphere,ε^2*dot n.1
      (j503 s t x i (x+ε • n.1)) ∂j575)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨C,_,hbound⟩ := q394 hf hc (show 0≤t/2 by linarith)
    (show t/2<t by linarith) x i
  apply q454 (C:=C) (R:=t/2)
    (F:=fun z => j503 s t x i (x+z)) (show 0<t/2 by linarith)
  intro z hz hzR
  exact hbound z hz hzR.le
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open Set MeasureTheory
open Set MeasureTheory Metric Filter ODE
open Set MeasureTheory Filter Metric ODE
open Set MeasureTheory Filter Metric
open scoped Topology NNReal ContDiff
open Set MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace NNReal
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff RealInnerProductSpace
open scoped Topology ContDiff NNReal RealInnerProductSpace
open scoped Topology ContDiff NNReal
open scoped Topology ContDiff ENNReal
open Set
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
lemma q54 {s: Solution}
    (hf: Zz10 ℝ 1 s.f j466)
    (hE: Zz10 ℝ 1 s.E j310) (hB: Zz10 ℝ 1 s.B j310)
    (hc: CompactOnFiniteHorizons s) {t: ℝ} (ht: 0≤t) (x: Vec) :
    Zz10 ℝ 1 (j500 s t x) (j505 t x) := by
  intro y hy
  have hn: Zz28 ℝ 1 (j64 x) y := q40 hy.1
  exact (q63.contDiffAt.comp y (hn.prodMk
    ((q53 hf hE hB hc ht x).contDiffAt
      ((q308 t x).mem_nhds hy)))).contDiffWithinAt
def j408 (j: Field) (t: ℝ) (x: Vec) (i: Fin 3) (z: Vec): ℝ :=
  z (curlA i)/‖z‖^2*dirD (fun p => j p (curlB i)) (1,0) (t-‖z‖,x+z) +
    z (curlA i)/‖z‖^3*j (t-‖z‖,x+z) (curlB i) -
    (z (curlB i)/‖z‖^2*dirD (fun p => j p (curlA i)) (1,0) (t-‖z‖,x+z) +
    z (curlB i)/‖z‖^3*j (t-‖z‖,x+z) (curlA i))
lemma q277 {j: Field} (hj: Zz0 ℝ ∞ j)
    (t: ℝ) (x: Vec) (i: Fin 3) :
    IntegrableOn (j408 j t x i) (ball (0:Vec) t) := by
  have harg: Zz9 (fun z: Vec => (t-‖z‖,x+z)) :=
    (continuous_const.sub continuous_norm).prodMk (continuous_const.add Zz20)
  have hi (a b: Fin 3): IntegrableOn (fun z: Vec =>
      z a/‖z‖^2*dirD (fun p => j p b) (1,0) (t-‖z‖,x+z) +
      z a/‖z‖^3*j (t-‖z‖,x+z) b) (ball (0:Vec) t) :=
    Integrable.add (q273
      ((q65 (q60 hj b) _).continuous.comp harg) 1 (by norm_num) t a)
      (q273
        ((q60 hj b).continuous.comp harg) 2 (by norm_num) t a)
  exact (hi _ _).sub (hi _ _)
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open Set MeasureTheory
open Set MeasureTheory Metric Filter ODE
open Set MeasureTheory Filter Metric ODE
open Set MeasureTheory Filter Metric
open scoped Topology NNReal ContDiff
open Set MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace NNReal
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff RealInnerProductSpace
open scoped Topology ContDiff NNReal RealInnerProductSpace
open scoped Topology ContDiff NNReal
open scoped Topology ContDiff ENNReal
open Set
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
lemma q398 {W: Type*}
    [Zz1 W] [Zz6 ℝ W] [CompleteSpace W]
    {s: Solution} (hf: Zz10 ℝ 1 s.f j466)
    (hc: CompactOnFiniteHorizons s) {t R: ℝ} (hR: 0≤R) (hRt: R≤t) (x: Vec)
    {A: (Vec × Vec) × Vec → W}
    (hA: Zz19 A ((closedBall (0:Vec) R ×ˢ sphere (0:Vec) 1) ×ˢ univ)) :
    ∃ C: ℝ,0≤C ∧ ∀ z: Vec,‖z‖≤R → ∀ n: Vec,‖n‖=1 →
      ‖∫ v: Vec,s.f (t-‖z‖,x+z,v) • A ((z,n),v)‖≤C := by
  have ht: 0≤t := le_trans hR hRt
  obtain ⟨K,hK,hz⟩ := hc t ht
  let P: Set (Vec × Vec) := closedBall (0:Vec) R ×ˢ sphere (0:Vec) 1
  have hP: IsCompact P := (isCompact_closedBall (0:Vec) R).prod (isCompact_sphere (0:Vec) 1)
  have harg: Zz9 (fun p: (Vec × Vec) × Vec => (t-‖p.1.1‖,x+p.1.1,p.2)) :=
    (continuous_const.sub (continuous_fst.fst.norm)).prodMk
      ((continuous_const.add continuous_fst.fst).prodMk Zz18)
  have htime (z: Vec) (hz': z ∈ closedBall (0:Vec) R): t-‖z‖ ∈ Icc 0 t := by
    have hn: ‖z‖≤R := by simpa only [mem_closedBall_zero_iff] using hz'
    exact ⟨by linarith,sub_le_self _ (Zz17 _)⟩
  have hcf: Zz19 (fun p: (Vec × Vec) × Vec => s.f (t-‖p.1.1‖,x+p.1.1,p.2)) (P ×ˢ univ) :=
    hf.continuousOn.comp harg.continuousOn (fun p hp => (htime p.1.1 hp.1.1).1)
  have hzero: ∀ p ∈ P,∀ v ∉ Prod.snd '' K,s.f (t-‖p.1‖,x+p.1,v) • A (p,v)=0 := by
    intro p hp v hv
    have hsf: s.f (t-‖p.1‖,x+p.1,v)=0 := by
      by_contra hne
      exact hv ⟨(x+p.1,v),hz _ (htime p.1 hp.1) (subset_tsupport _ hne),rfl⟩
    rw [hsf,zero_smul]
  obtain ⟨C,hC,hb⟩ := q478 hP (hK.image Zz18) (hcf.smul hA) hzero
  refine ⟨C,hC,?_⟩
  intro z hz n hn
  exact hb (z,n) ⟨by simpa only [mem_closedBall_zero_iff] using hz,
    by simpa only [mem_sphere,dist_zero_right] using hn⟩
lemma q389 {s: Solution}
    (hf: Zz10 ℝ 1 s.f j466)
    (hE: Zz19 s.E j310) (hB: Zz19 s.B j310)
    (hc: CompactOnFiniteHorizons s) {t R: ℝ} (hR: 0≤R) (hRt: R≤t) (x: Vec) :
    ∃ C: ℝ,0≤C ∧ ∀ z: Vec,0<‖z‖ → ‖z‖≤R →
      ‖∫ v: Vec,(s.f (t-j71 x (x+z),x+z,v)*
        (1-dot (j64 x (x+z)) (velocity v))) •
        j472 (j71 x (x+z)) (j64 x (x+z)) (velocity v)
          (fderiv ℝ velocity v (s.E (t-j71 x (x+z),x+z)+
            cross (velocity v) (s.B (t-j71 x (x+z),x+z))))‖≤C/‖z‖^2 := by
  let S: Set ((Vec × Vec) × Vec) := (closedBall (0:Vec) R ×ˢ sphere (0:Vec) 1) ×ˢ univ
  let u: (Vec × Vec) × Vec → Vec := fun p => velocity p.2
  let n: (Vec × Vec) × Vec → Vec := fun p => p.1.2
  let b: (Vec × Vec) × Vec → Vec := fun p => fderiv ℝ velocity p.2
    (s.E (t-‖p.1.1‖,x+p.1.1)+cross (velocity p.2) (s.B (t-‖p.1.1‖,x+p.1.1)))
  have hu: Zz9 u := (q96 (k:=1)).continuous.comp Zz18
  have hn: Zz9 n := continuous_fst.snd
  have harg: Zz9 (fun p: (Vec × Vec) × Vec => (t-‖p.1.1‖,x+p.1.1)) :=
    (continuous_const.sub (continuous_fst.fst.norm)).prodMk (continuous_const.add continuous_fst.fst)
  have hmap: MapsTo (fun p: (Vec × Vec) × Vec => (t-‖p.1.1‖,x+p.1.1)) S j310 := by
    intro p hp
    have hnz: ‖p.1.1‖≤R := by simpa only [mem_closedBall_zero_iff] using hp.1.1
    change 0≤t-‖p.1.1‖
    linarith
  have he := hE.comp harg.continuousOn hmap
  have hm := hB.comp harg.continuousOn hmap
  have hcross: Zz19 (fun p: (Vec × Vec) × Vec =>
      cross (velocity p.2) (s.B (t-‖p.1.1‖,x+p.1.1))) S :=
    (q63 (k:=1)).continuous.comp_continuousOn (hu.continuousOn.prodMk hm)
  have hb: Zz19 b S :=
    (((q96 (k:=1)).continuous_fderiv (by simp)).comp Zz18).continuousOn.clm_apply (he.add hcross)
  have hD: Zz9 (fun p: (Vec × Vec) × Vec => 1-dot (n p) (u p)) :=
    continuous_const.sub ((q66 (k:=1)).continuous.comp (hn.prodMk hu))
  have hD0 (p: (Vec × Vec) × Vec) (hp: p ∈ S): 1-dot (n p) (u p)≠0 := by
    apply (q38 _ _ ?_).ne'
    simpa only [n,mem_sphere,dist_zero_right] using hp.1.2
  have hN := q110 (S:=S)
    continuous_fst.fst.norm.continuousOn hn.continuousOn hu.continuousOn hb hD0
  obtain ⟨C,hC,hbound⟩ := q398 hf hc hR hRt x (hD.continuousOn.smul hN)
  refine ⟨C,hC,?_⟩
  intro z hz0 hzR
  have hxy: x≠x+z := by
    intro h
    apply (norm_pos_iff.mp hz0)
    exact add_left_cancel (show x+z=x+0 by simpa using h.symm)
  have hh := hbound z hzR (j64 x (x+z)) (q32 hxy)
  have heq: (∫ v: Vec,s.f (t-‖z‖,x+z,v) •
      ((1-dot (j64 x (x+z)) (velocity v)) •
        j454 ‖z‖ (j64 x (x+z)) (velocity v)
          (fderiv ℝ velocity v (s.E (t-‖z‖,x+z)+cross (velocity v) (s.B (t-‖z‖,x+z)))))) =
      ‖z‖^2 • ∫ v: Vec,(s.f (t-‖z‖,x+z,v)*(1-dot (j64 x (x+z)) (velocity v))) •
        j472 ‖z‖ (j64 x (x+z)) (velocity v)
          (fderiv ℝ velocity v (s.E (t-‖z‖,x+z)+cross (velocity v) (s.B (t-‖z‖,x+z)))) := by
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [] with v
    rw [q360 hz0.ne']
    simp only [smul_smul]
    congr 1
    ring
  change ‖∫ v: Vec,s.f (t-‖z‖,x+z,v) •
      ((1-dot (j64 x (x+z)) (velocity v)) •
        j454 ‖z‖ (j64 x (x+z)) (velocity v)
          (fderiv ℝ velocity v (s.E (t-‖z‖,x+z)+cross (velocity v) (s.B (t-‖z‖,x+z)))))‖≤C at hh
  rw [heq,norm_smul,Real.norm_of_nonneg (sq_nonneg _)] at hh
  simp only [q36]
  apply (le_div_iff₀ (sq_pos_of_pos hz0)).mpr
  simpa only [mul_comm] using hh
lemma q279 {s: Solution}
    (hf: Zz10 ℝ 1 s.f j466)
    (hE: Zz10 ℝ 1 s.E j310) (hB: Zz10 ℝ 1 s.B j310)
    (hc: CompactOnFiniteHorizons s) {t R: ℝ} (hR: 0≤R) (hRt: R≤t) (x: Vec) :
    IntegrableOn (fun z => j491 s t x (x+z)) (ball (0:Vec) R) := by
  have ht: 0≤t := le_trans hR hRt
  have hcont := (q53 hf hE hB hc ht x).continuousOn
  have hm: MapsTo (fun z: Vec => x+z) (ball (0:Vec) R \ {0}) (j505 t x) := by
    intro z hz
    have hn: ‖z‖<R := by simpa only [mem_ball_zero_iff] using hz.1
    have hzero: z≠0 := by simpa only [mem_singleton_iff] using hz.2
    refine ⟨?_,?_⟩
    · intro h
      apply hzero
      exact add_left_cancel (show x+z=x+0 by simpa using h.symm)
    · rw [q36]
      linarith
  have hcont' := hcont.comp (continuous_const.add Zz20).continuousOn hm
  obtain ⟨C,_,hbound⟩ := q389 hf hE.continuousOn hB.continuousOn hc hR hRt x
  apply q275 (C:=C) (α:=2) (by norm_num) hcont'
  intro z hz hzR
  have hh := hbound z hz hzR.le
  change ‖j491 s t x (x+z)‖≤C*‖z‖^(-(2:ℝ))
  rw [Real.rpow_neg (Zz17 z),Real.rpow_two]
  exact hh
lemma q280 {s: Solution}
    (hf: Zz10 ℝ 1 s.f j466)
    (hE: Zz10 ℝ 1 s.E j310) (hB: Zz10 ℝ 1 s.B j310)
    (hc: CompactOnFiniteHorizons s) {t R: ℝ} (hR: 0≤R) (hRt: R≤t) (x: Vec) :
    IntegrableOn (fun z => j500 s t x (x+z)) (ball (0:Vec) R) := by
  have ht: 0≤t := le_trans hR hRt
  have hm: MapsTo (fun z: Vec => x+z) (ball (0:Vec) R \ {0}) (j505 t x) := by
    intro z hz
    have hn: ‖z‖<R := by simpa only [mem_ball_zero_iff] using hz.1
    have hzero: z≠0 := by simpa only [mem_singleton_iff] using hz.2
    refine ⟨?_,?_⟩
    · intro h
      apply hzero
      exact add_left_cancel (show x+z=x+0 by simpa using h.symm)
    · rw [q36]
      linarith
  have hcont := (q54 hf hE hB hc ht x).continuousOn.comp
    (continuous_const.add Zz20).continuousOn hm
  obtain ⟨C,_,hbound⟩ := q389 hf hE.continuousOn hB.continuousOn hc hR hRt x
  apply q275 (α:=2) (C:=C) (by norm_num) hcont
  intro z hz hzR
  have hxy: x≠x+z := (hm ⟨by simpa only [mem_ball_zero_iff] using hzR,by simpa only [mem_singleton_iff] using norm_pos_iff.mp hz⟩).1
  calc
    ‖j500 s t x (x+z)‖ ≤ ‖j64 x (x+z)‖*‖j491 s t x (x+z)‖ := q341 _ _
    _ = ‖j491 s t x (x+z)‖ := by rw [q32 hxy,one_mul]
    _ ≤ C/‖z‖^2 := hbound z hz hzR.le
    _ = C*‖z‖^(-(2:ℝ)) := by rw [Real.rpow_neg (Zz17 z),Real.rpow_two]; rfl
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open Set MeasureTheory
open Set MeasureTheory Metric Filter ODE
open Set MeasureTheory Filter Metric ODE
open Set MeasureTheory Filter Metric
open scoped Topology NNReal ContDiff
open Set MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace NNReal
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff RealInnerProductSpace
open scoped Topology ContDiff NNReal RealInnerProductSpace
open scoped Topology ContDiff NNReal
open scoped Topology ContDiff ENNReal
open Set
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
lemma q107 {H W: Type*} [TopologicalSpace H]
    [Zz1 W] [Zz6 ℝ W] {S: Set H} {F: H × Vec → W}
    (hF: Zz19 F (S ×ˢ sphere (0:Vec) 1)) :
    Zz19 (fun p => ∫ n: Sphere,F (p,n.1) ∂j575) S := by
  have hc: Zz19 (fun p: H × Sphere => F (p.1,p.2.1)) (S ×ˢ univ) :=
    hF.comp (continuous_fst.prodMk (continuous_subtype_val.comp Zz18)).continuousOn
      (fun p hp => ⟨hp.1,p.2.2⟩)
  apply continuousOn_integral_of_compact_support (k:=univ) isCompact_univ hc
  intro p n _ hn
  exact (hn (mem_univ n)).elim
lemma q294 {W: Type*} [Zz1 W] [Zz6 ℝ W]
    {F: Vec → W} {t: ℝ} (ht: 0<t) (hF: IntegrableOn F (ball (0:Vec) t)) :
    Tendsto (fun a: ℝ => ∫ z in ball (0:Vec) (t-a),F z) (𝓝[>] (0:ℝ))
      (𝓝 (∫ z in ball (0:Vec) t,F z)) := by
  have hh: Tendsto (fun a: ℝ => ∫ z in ball (0:Vec) t,
      (ball (0:Vec) (t-a)).indicator F z) (𝓝[>] (0:ℝ))
      (𝓝 (∫ z in ball (0:Vec) t,F z)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖F z‖)
    · exact Eventually.of_forall (fun a => hF.aestronglyMeasurable.indicator measurableSet_ball)
    · exact Eventually.of_forall (fun a => ae_of_all _ (fun z => norm_indicator_le_norm_self _ _))
    · exact hF.norm
    · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      have hn: ‖z‖<t := by simpa only [mem_ball_zero_iff] using hz
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioo_mem_nhdsGT (show 0<t-‖z‖ by linarith)] with a ha
      symm
      apply indicator_of_mem
      simpa only [mem_ball_zero_iff] using (show ‖z‖<t-a by linarith [ha.2])
  apply hh.congr'
  filter_upwards [Ioo_mem_nhdsGT ht] with a ha
  rw [setIntegral_indicator measurableSet_ball,inter_eq_right.mpr (ball_subset_ball (by linarith [ha.1]))]
lemma q248 {g h: Vec → ℝ} (hg: Zz0 ℝ ∞ g) (r: ℝ) (x: Vec) :
    freeWave g h (r,x) = (4*Real.pi)⁻¹ *
      ((∫ n: Sphere,g (x+r • n.1) ∂j575) +
        r*(∫ n: Sphere,fderiv ℝ g (x+r • n.1) n.1 ∂j575)) +
      (4*Real.pi)⁻¹ * (r*∫ n: Sphere,h (x+r • n.1) ∂j575) := by
  rw [freeWave,← q147 ((q102 hg).differentiable (by simp))]
  have hd := ((hasDerivAt_id r).mul (q446 (hg.of_le (by simp)) x r)).const_mul ((4*Real.pi)⁻¹)
  change Zz21 (fun t => waveK g (t,x)) _ r at hd
  rw [hd.deriv]
  simp only [id_eq,one_mul,waveK,j576]
lemma q28 {T a: ℝ} (hT: 0<T) (ha: a ∈ Icc 0 (T/2)) {n: Vec}
    (hn: n ∈ sphere (0:Vec) 1) (x: Vec): j71 x (x+(T-a) • n)=T-a := by
  rw [q36,norm_smul,Real.norm_of_nonneg (by linarith [ha.2]),
    show ‖n‖=1 by simpa only [mem_sphere,dist_zero_right] using hn,mul_one]
lemma q27 {T a: ℝ} (hT: 0<T) (ha: a ∈ Icc 0 (T/2)) {n: Vec}
    (hn: n ∈ sphere (0:Vec) 1) (x: Vec): x≠x+(T-a) • n := by
  intro he
  have hh := q28 hT ha hn x
  rw [← he,j71,sub_self,norm_zero] at hh
  linarith [ha.2]
lemma q112 {W: Type*}
    [Zz1 W] [Zz6 ℝ W] [CompleteSpace W]
    {s: Solution} (hf: Zz10 ℝ 1 s.f j466) (hc: CompactOnFiniteHorizons s)
    {T: ℝ} (hT: 0<T) (x: Vec) {w: Phase → W}
    (hw: ∀ z: Phase,x≠z.1 → ContinuousAt w z) :
    Zz19 (fun p: ℝ × Vec => ∫ v: Vec,s.f (p.1,x+(T-p.1) • p.2,v) •
      w (x+(T-p.1) • p.2,v)) (Icc 0 (T/2) ×ˢ sphere (0:Vec) 1) := by
  obtain ⟨K,hK,hz⟩ := hc T hT.le
  let S: Set (ℝ × Vec) := Icc 0 (T/2) ×ˢ sphere (0:Vec) 1
  have harg: Zz9 (fun p: (ℝ × Vec) × Vec => (p.1.1,x+(T-p.1.1) • p.1.2,p.2)) :=
    continuous_fst.fst.prodMk ((continuous_const.add
      ((continuous_const.sub continuous_fst.fst).smul continuous_fst.snd)).prodMk Zz18)
  have hcf := hf.continuousOn.comp harg.continuousOn (show MapsTo _ (S ×ˢ univ) j466 from
    fun p hp => hp.1.1.1)
  have hwc: Zz19 (fun p: (ℝ × Vec) × Vec => w (x+(T-p.1.1) • p.1.2,p.2)) (S ×ˢ univ) := by
    intro p hp
    exact ((hw _ (q27 hT hp.1.1 hp.1.2 x)).comp
      (harg.snd.continuousAt)).continuousWithinAt
  apply q108 (hK.image Zz18) (hcf.smul hwc)
  intro p hp v hv
  have ht: p.1 ∈ Icc 0 T := ⟨hp.1.1,by linarith [hp.1.2]⟩
  have hfz: s.f (p.1,x+(T-p.1) • p.2,v)=0 := by
    by_contra hne
    exact hv ⟨(x+(T-p.1) • p.2,v),hz _ ht (subset_tsupport _ hne),rfl⟩
  change s.f (p.1,x+(T-p.1) • p.2,v) • w (x+(T-p.1) • p.2,v)=0
  rw [hfz,zero_smul]
lemma q105 {s: Solution}
    (hf: Zz10 ℝ 1 s.f j466) (hc: CompactOnFiniteHorizons s)
    {T: ℝ} (hT: 0<T) (x: Vec) (i: Fin 3) :
    Zz19 (fun p: ℝ × Vec => j495 s T x i (x+(T-p.1) • p.2))
      (Icc 0 (T/2) ×ˢ sphere (0:Vec) 1) := by
  have hw (z: Phase) (hz: x≠z.1): ContinuousAt (fun z: Phase => j496 x z i • velocity z.2) z :=
    ((PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) i).continuous.continuousAt.comp
      (q48 (k:=1) hz).continuousAt).smul
      ((q96 (k:=1)).continuous.comp Zz18).continuousAt
  apply (q112 hf hc hT x hw).congr
  intro p hp
  unfold j495 j490
  dsimp only
  rw [q28 hT hp.1 hp.2 x,sub_sub_cancel]
  congr 1
  funext v
  simp only [smul_smul]
lemma q109 {s: Solution}
    (hf: Zz10 ℝ 1 s.f j466) (hc: CompactOnFiniteHorizons s)
    {T: ℝ} (hT: 0<T) (x: Vec) (i: Fin 3) :
    Zz19 (fun p: ℝ × Vec => j503 s T x i (x+(T-p.1) • p.2))
      (Icc 0 (T/2) ×ˢ sphere (0:Vec) 1) := by
  have hw (z: Phase) (hz: x≠z.1): ContinuousAt (fun z: Phase => j498 x z i • velocity z.2) z :=
    ((PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) i).continuous.continuousAt.comp
      (q49 (k:=1) hz).continuousAt).smul
      ((q96 (k:=1)).continuous.comp Zz18).continuousAt
  apply (q112 hf hc hT x hw).congr
  intro p hp
  unfold j503 j490
  dsimp only
  rw [q28 hT hp.1 hp.2 x,sub_sub_cancel]
  congr 1
  funext v
  simp only [smul_smul]
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
section
open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open Set MeasureTheory
open Set MeasureTheory Metric Filter ODE
open Set MeasureTheory Filter Metric ODE
open Set MeasureTheory Filter Metric
open scoped Topology NNReal ContDiff
open Set MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace NNReal
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff RealInnerProductSpace
open scoped Topology ContDiff NNReal RealInnerProductSpace
open scoped Topology ContDiff NNReal
open scoped Topology ContDiff ENNReal
open Set
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
lemma q459 {W: Type*} [TopologicalSpace W]
    {F: ℝ → W} {R: ℝ} (hR: 0<R) (hF: Zz19 F (Icc 0 R)) :
    Tendsto F (𝓝[>] (0:ℝ)) (𝓝 (F 0)) := by
  apply (hF 0 ⟨le_rfl,hR.le⟩).mono_left
  apply le_inf nhdsWithin_le_nhds
  apply Filter.le_principal_iff.mpr
  filter_upwards [Ioo_mem_nhdsGT hR] with a ha
  exact ⟨ha.1.le,ha.2.le⟩
end RVM
end
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
lemma q469 {s: Solution}
    (hf: Zz10 ℝ 1 s.f j466) (hc: CompactOnFiniteHorizons s)
    (hV: j25 s s.E s.B) {x y: Vec} {t: ℝ}
    (hxy: x≠y) (ht: 0<t-j71 x y) (i: Fin 3) :
    (∫ v: Vec,((j71 x y)^2)⁻¹*j64 x y i*s.f (t-j71 x y,y,v) +
      (j64 x y i-velocity v i)/j71 x y *
        fderiv ℝ s.f (t-j71 x y,y,v) (1,0,0)) =
      (∫ v: Vec,s.f (t-j71 x y,y,v)*(1-dot (j64 x y) (velocity v))*
        j472 (j71 x y) (j64 x y) (velocity v)
          (fderiv ℝ velocity v (s.E (t-j71 x y,y)+
            cross (velocity v) (s.B (t-j71 x y,y)))) i) -
      divergence (fun z => ∫ v: Vec,
        (j490 s.f t x (z,v)*j496 x (z,v) i) • velocity v) y := by
  have hG: ∀ z ∈ j505 t x,∀ v,
      Zz28 ℝ 1 (fun z => j496 x z i) (z,v) := by
    intro z hz v
    exact (PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) i).contDiff.contDiffAt.comp (z,v)
      (q48 hz.1)
  have hu: Zz9 velocity := (q96 (k:=1)).continuous
  have hd: Zz9 (fun v => 1-dot (j64 x y) (velocity v)) :=
    continuous_const.sub ((q66 (k:=1)).continuous.comp (continuous_const.prodMk hu))
  have hk := q118
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)) (q32 hxy)
    (s.E (t-j71 x y,y)) (s.B (t-j71 x y,y))
  have hki: Zz9 (fun v => j472 (j71 x y) (j64 x y)
      (velocity v) (fderiv ℝ velocity v (s.E (t-j71 x y,y)+
        cross (velocity v) (s.B (t-j71 x y,y)))) i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) i).continuous.comp hk
  have hid := q17
    (L := fun v => ((j71 x y)^2)⁻¹*j64 x y i*s.f (t-j71 x y,y,v) +
      (j64 x y i-velocity v i)/j71 x y *
        fderiv ℝ s.f (t-j71 x y,y,v) (1,0,0)) hf hc hxy ht hG (hd.mul hki)
  simp only [j490,mul_assoc,Pi.mul_apply] at hid ⊢
  apply hid
  intro v
  have hf' := q367 hf ht y v
  have hv: fderiv ℝ s.f (t-j71 x y,y,v)
      (1,velocity v,s.E (t-j71 x y,y)+cross (velocity v) (s.B (t-j71 x y,y)))=0 := by
    exact hV (t-j71 x y) (y,v)
  simpa only [j490,mul_assoc] using q388 hf' hxy hv i
lemma q471 {s: Solution}
    (hf: Zz10 ℝ 1 s.f j466) (hc: CompactOnFiniteHorizons s)
    (hV: j25 s s.E s.B) {x y: Vec} {t: ℝ}
    (hxy: x≠y) (ht: 0<t-j71 x y) (i: Fin 3) :
    (∫ v: Vec,-((j71 x y)^2)⁻¹*cross (j64 x y) (velocity v) i*s.f (t-j71 x y,y,v) -
      cross (j64 x y) (velocity v) i/j71 x y *
        fderiv ℝ s.f (t-j71 x y,y,v) (1,0,0)) =
      (∫ v: Vec,s.f (t-j71 x y,y,v)*(1-dot (j64 x y) (velocity v))*
        cross (j64 x y) (j472 (j71 x y) (j64 x y) (velocity v)
          (fderiv ℝ velocity v (s.E (t-j71 x y,y)+
            cross (velocity v) (s.B (t-j71 x y,y))))) i) -
      divergence (fun z => ∫ v: Vec,
        (j490 s.f t x (z,v)*j498 x (z,v) i) • velocity v) y := by
  have hG: ∀ z ∈ j505 t x,∀ v,
      Zz28 ℝ 1 (fun z => j498 x z i) (z,v) := by
    intro z hz v
    exact (PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) i).contDiff.contDiffAt.comp (z,v)
      (q49 hz.1)
  have hu: Zz9 velocity := (q96 (k:=1)).continuous
  have hd: Zz9 (fun v => 1-dot (j64 x y) (velocity v)) :=
    continuous_const.sub ((q66 (k:=1)).continuous.comp (continuous_const.prodMk hu))
  have hk := q118
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)) (q32 hxy)
    (s.E (t-j71 x y,y)) (s.B (t-j71 x y,y))
  have hkc: Zz9 (fun v => cross (j64 x y)
      (j472 (j71 x y) (j64 x y) (velocity v)
        (fderiv ℝ velocity v (s.E (t-j71 x y,y)+
          cross (velocity v) (s.B (t-j71 x y,y)))))) :=
    (q63 (k:=1)).continuous.comp (continuous_const.prodMk hk)
  have hki: Zz9 (fun v => cross (j64 x y)
      (j472 (j71 x y) (j64 x y) (velocity v)
        (fderiv ℝ velocity v (s.E (t-j71 x y,y)+
          cross (velocity v) (s.B (t-j71 x y,y))))) i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) i).continuous.comp hkc
  have hid := q17
    (L := fun v => -((j71 x y)^2)⁻¹*cross (j64 x y) (velocity v) i*s.f (t-j71 x y,y,v) -
      cross (j64 x y) (velocity v) i/j71 x y *
        fderiv ℝ s.f (t-j71 x y,y,v) (1,0,0)) hf hc hxy ht hG (hd.mul hki)
  simp only [j490,mul_assoc,Pi.mul_apply] at hid ⊢
  apply hid
  intro v
  have hf' := q367 hf ht y v
  have hv: fderiv ℝ s.f (t-j71 x y,y,v)
      (1,velocity v,s.E (t-j71 x y,y)+cross (velocity v) (s.B (t-j71 x y,y)))=0 := by
    exact hV (t-j71 x y) (y,v)
  simpa only [j490,mul_assoc] using q393 hf' hxy hv i
lemma q470 {s: Solution}
    (hf: Zz10 ℝ 1 s.f j466) (hc: CompactOnFiniteHorizons s)
    (hV: j25 s s.E s.B) {x y: Vec} {t: ℝ}
    (hxy: x≠y) (ht: 0<t-j71 x y) (i: Fin 3) :
    ((j71 x y)^2)⁻¹*j64 x y i*rho (fun z => s.f (t-j71 x y,z)) y +
      (j64 x y i/j71 x y)*
        dirD (fun p: ℝ × Vec => rho (fun z => s.f (p.1,z)) p.2) (1,0) (t-j71 x y,y) -
      (j71 x y)⁻¹*
        dirD (fun p: ℝ × Vec => current (fun z => s.f (p.1,z)) p.2 i) (1,0) (t-j71 x y,y) =
    (∫ v: Vec,s.f (t-j71 x y,y,v)*(1-dot (j64 x y) (velocity v))*
      j472 (j71 x y) (j64 x y) (velocity v)
        (fderiv ℝ velocity v (s.E (t-j71 x y,y)+cross (velocity v) (s.B (t-j71 x y,y)))) i) -
    divergence (fun z => ∫ v: Vec,
      (j490 s.f t x (z,v)*j496 x (z,v) i) • velocity v) y := by
  have hr: j17 s.f := ⟨hf,hc⟩
  have hvel: Zz0 ℝ 1 (fun v => velocity v i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) i).contDiff.comp q96
  have hfI: Integrable (fun v: Vec => s.f (t-j71 x y,y,v)) := by
    simpa only [one_mul] using hr.scalar_moment_integrable (Zz4 (y:=(1:ℝ))) ht.le y
  have htI: Integrable (fun v: Vec => fderiv ℝ s.f (t-j71 x y,y,v) (1,0,0)) := by
    simpa only [one_mul] using hr.time_moment_integrable (Zz4 (y:=(1:ℝ))) ht y
  have hjI := hr.time_moment_integrable hvel.continuous ht y
  have hsum: Integrable (fun v: Vec =>
      ((j71 x y)^2)⁻¹*j64 x y i*s.f (t-j71 x y,y,v) +
      (j64 x y i/j71 x y)*fderiv ℝ s.f (t-j71 x y,y,v) (1,0,0)) :=
    (hfI.const_mul _).add (htI.const_mul _)
  rw [dirD_rho hr ht y,q165 hr ht y i,rho]
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add (hfI.const_mul _) (htI.const_mul _),
    ← integral_sub hsum (hjI.const_mul _)]
  convert q469 hf hc hV hxy ht i using 1
  congr 1
  funext v
  dsimp only
  ring
lemma q472 {s: Solution}
    (hf: Zz10 ℝ 1 s.f j466) (hc: CompactOnFiniteHorizons s)
    (hV: j25 s s.E s.B) {x y: Vec} {t: ℝ}
    (hxy: x≠y) (ht: 0<t-j71 x y) (i: Fin 3) :
    -((j71 x y)^2)⁻¹*cross (j64 x y) (current (fun z => s.f (t-j71 x y,z)) y) i -
      (j71 x y)⁻¹*(j64 x y (curlA i)*
        dirD (fun p: ℝ × Vec => current (fun z => s.f (p.1,z)) p.2 (curlB i)) (1,0) (t-j71 x y,y) -
        j64 x y (curlB i)*
        dirD (fun p: ℝ × Vec => current (fun z => s.f (p.1,z)) p.2 (curlA i)) (1,0) (t-j71 x y,y)) =
      j500 s t x y i - divergence (j503 s t x i) y := by
  have hr: j17 s.f := ⟨hf,hc⟩
  have hcv: Zz0 ℝ 1 (fun v: Vec => cross (j64 x y) (velocity v) i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) i).contDiff.comp
      (q63.comp (contDiff_const.prodMk q96))
  have hi := hr.moment_integrable (q96 (k:=1)).continuous ht.le y
  have hcross: cross (j64 x y) (current (fun z => s.f (t-j71 x y,z)) y) i =
      ∫ v: Vec,cross (j64 x y) (velocity v) i*s.f (t-j71 x y,y,v) := by
    have hi' := (crossCLM (j64 x y)).integrable_comp hi
    have he := (PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) i).integral_comp_comm hi'
    unfold current
    rw [← q295 hi]
    simpa only [q122,PiLp.proj_apply,q126,PiLp.smul_apply,Zz25,mul_comm] using he.symm
  have hdt: j64 x y (curlA i)*
        dirD (fun p: ℝ × Vec => current (fun z => s.f (p.1,z)) p.2 (curlB i)) (1,0) (t-j71 x y,y) -
        j64 x y (curlB i)*
        dirD (fun p: ℝ × Vec => current (fun z => s.f (p.1,z)) p.2 (curlA i)) (1,0) (t-j71 x y,y) =
      ∫ v: Vec,cross (j64 x y) (velocity v) i*fderiv ℝ s.f (t-j71 x y,y,v) (1,0,0) := by
    have hInt (k: Fin 3): Integrable (fun v: Vec => velocity v k*fderiv ℝ s.f (t-j71 x y,y,v) (1,0,0)) := hr.time_moment_integrable
      ((PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) k).continuous.comp (q96 (k:=1)).continuous) ht y
    rw [q165 hr ht y,q165 hr ht y,
      ← integral_const_mul,← integral_const_mul,← integral_sub ((hInt _).const_mul _) ((hInt _).const_mul _)]
    apply integral_congr_ae
    filter_upwards [] with v
    rw [q124]
    ring
  rw [hcross,hdt,q384 hf hc hxy ht.le i,
    ← integral_const_mul,← integral_const_mul,
    ← integral_sub ((hr.scalar_moment_integrable hcv.continuous ht.le y).const_mul _)
      ((hr.time_moment_integrable hcv.continuous ht y).const_mul _)]
  unfold j503
  convert q471 hf hc hV hxy ht i using 1
  congr 1
  funext v
  dsimp only
  ring
lemma q199 {s: Solution}
    (hf: Zz10 ℝ 1 s.f j466) (hc: CompactOnFiniteHorizons s)
    (hV: j25 s s.E s.B) {t: ℝ} (x: Vec) (i: Fin 3)
    {z: Vec} (hz: z≠0) (hzt: ‖z‖<t) :
    j264 (fun p => rho (fun q => s.f (p.1,q)) p.2)
      (fun p => current (fun q => s.f (p.1,q)) p.2) t x i z =
      j491 s t x (x+z) i -
        divergence (j495 s t x i) (x+z) := by
  have hxy: x≠x+z := by
    intro h
    apply hz
    exact add_left_cancel (show x+z=x+0 by simpa using h.symm)
  have ht: 0<t-j71 x (x+z) := by rw [q36]; linarith
  have he := q470 hf hc hV hxy ht i
  rw [← q379 hf hc hxy ht.le i] at he
  change _ = _ - divergence (j495 s t x i) (x+z) at he
  rw [← he]
  simp only [j264,q36,q31,PiLp.neg_apply,
    PiLp.smul_apply,Zz25]
  field_simp [norm_ne_zero_iff.mpr hz]
  ring
lemma q324 {s: Solution}
    (hf: Zz10 ℝ 1 s.f j466) (hc: CompactOnFiniteHorizons s)
    (hV: j25 s s.E s.B) {t: ℝ} (x: Vec) (i: Fin 3)
    {z: Vec} (hz: z≠0) (hzt: ‖z‖<t) :
    j408 (fun p => current (fun q => s.f (p.1,q)) p.2) t x i z =
      j500 s t x (x+z) i -
        divergence (j503 s t x i) (x+z) := by
  have hxy: x≠x+z := by
    intro h
    apply hz
    exact add_left_cancel (show x+z=x+0 by simpa using h.symm)
  have ht: 0<t-j71 x (x+z) := by rw [q36]; linarith
  have he := q472 hf hc hV hxy ht i
  rw [← he]
  simp only [j408,q36,q31,PiLp.neg_apply,
    PiLp.smul_apply,Zz25,q124]
  field_simp [norm_ne_zero_iff.mpr hz]
  ring
lemma q182 {t: ℝ} (ht: 0<t) {F: Vec → Vec}
    (hF: ∀ z,0<‖z‖ → ‖z‖<t → Zz28 ℝ 1 F z)
    (hi: IntegrableOn (divergence F) (ball (0:Vec) t))
    (hzero: Tendsto (fun ε: ℝ => ∫ n: Sphere,
      ε^2*dot n.1 (F (ε • n.1)) ∂j575) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hb: Zz19 (fun p: ℝ × Vec => F ((t-p.1) • p.2))
      (Icc 0 (t/2) ×ˢ sphere (0:Vec) 1)) :
    (∫ z in ball (0:Vec) t,divergence F z) =
      ∫ n: Sphere,t^2*dot n.1 (F (t • n.1)) ∂j575 := by
  have hG: Zz19 (fun a: ℝ => ∫ n: Sphere,
      (t-a)^2*dot n.1 (F ((t-a) • n.1)) ∂j575) (Icc 0 (t/2)) := by
    apply q107 (F:=fun p: ℝ × Vec =>
      (t-p.1)^2*dot p.2 (F ((t-p.1) • p.2)))
    exact ((continuous_const.sub Zz13).pow 2).continuousOn.mul
      ((q66 (k:=1)).continuous.comp_continuousOn
        (continuous_snd.continuousOn.prodMk hb))
  have hlim := q459 (show 0<t/2 by linarith) hG
  simp only [sub_zero] at hlim
  have he: (fun a: ℝ => ∫ z in ball (0:Vec) (t-a),divergence F z) =ᶠ[𝓝[>] (0:ℝ)]
      (fun a => ∫ n: Sphere,(t-a)^2*dot n.1 (F ((t-a) • n.1)) ∂j575) := by
    filter_upwards [Ioo_mem_nhdsGT ht] with a ha
    exact q181 (show 0<t-a by linarith [ha.2])
      (show t-a<t by linarith [ha.1]) hF (hi.mono_set (ball_subset_ball (by linarith [ha.1]))) hzero
  exact tendsto_nhds_unique (q294 ht hi) (hlim.congr' he.symm)
lemma q304 {s: Solution}
    (hf: Zz10 ℝ 1 s.f j466)
    (hE: Zz10 ℝ 1 s.E j310) (hB: Zz10 ℝ 1 s.B j310)
    (hc: CompactOnFiniteHorizons s) (hV: j25 s s.E s.B)
    (hρ: Zz0 ℝ ∞ (fun p: ℝ × Vec => rho (fun q => s.f (p.1,q)) p.2))
    (hj: Zz0 ℝ ∞ (fun p: ℝ × Vec => current (fun q => s.f (p.1,q)) p.2))
    {t: ℝ} (ht: 0<t) (x: Vec) (i: Fin 3) :
    (∫ z in ball (0:Vec) t,j264 (fun p => rho (fun q => s.f (p.1,q)) p.2)
      (fun p => current (fun q => s.f (p.1,q)) p.2) t x i z) =
      (∫ z in ball (0:Vec) t,j491 s t x (x+z) i) -
      ∫ n: Sphere,t^2*dot n.1 (j495 s t x i (x+t • n.1)) ∂j575 := by
  have hM := q276 hρ hj ht.le x i
  have hD := (PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) i).integrable_comp
    (q279 hf hE hB hc ht.le le_rfl x)
  change IntegrableOn (fun z: Vec => j491 s t x (x+z) i) (ball (0:Vec) t) at hD
  let F: Vec → Vec := fun z => j495 s t x i (x+z)
  have he: (fun z => divergence F z) =ᵐ[volume.restrict (ball (0:Vec) t)]
      (fun z => j491 s t x (x+z) i - j264 (fun p => rho (fun q => s.f (p.1,q)) p.2)
      (fun p => current (fun q => s.f (p.1,q)) p.2) t x i z) := by
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae (volume.ae_ne (0:Vec))] with z hz hz0
    have hh := q199 hf hc hV x i hz0
      (by simpa only [mem_ball_zero_iff] using hz)
    dsimp only [F]
    rw [q177]
    linarith
  have hF: ∀ z: Vec,0<‖z‖ → ‖z‖<t → Zz28 ℝ 1 F z := by
    intro z hz hzt
    have hxy: x≠x+z := by
      intro h
      apply (norm_pos_iff.mp hz)
      exact add_left_cancel (show x+z=x+0 by simpa using h.symm)
    have hp: x+z ∈ j505 t x := ⟨hxy,by rw [q36]; linarith⟩
    exact ((q56 hf hc ht.le x i).contDiffAt
      ((q308 t x).mem_nhds hp)).comp z
        (contDiffAt_const.add contDiffAt_id)
  have hi: IntegrableOn (divergence F) (ball (0:Vec) t) := (hD.sub hM).congr he.symm
  have hg := q182 ht hF hi
    (q391 hf hc ht x i)
    (q105 hf hc ht x i)
  have hh: (∫ z in ball (0:Vec) t,divergence F z) =
      (∫ z in ball (0:Vec) t,j491 s t x (x+z) i) -
      (∫ z in ball (0:Vec) t,j264 (fun p => rho (fun q => s.f (p.1,q)) p.2)
      (fun p => current (fun q => s.f (p.1,q)) p.2) t x i z) := by
    rw [integral_congr_ae he,integral_sub hD hM]
  change _ = ∫ n: Sphere,t^2*dot n.1 (j495 s t x i (x+t • n.1)) ∂j575 at hg
  linarith
lemma q305 {s: Solution}
    (hf: Zz10 ℝ 1 s.f j466)
    (hE: Zz10 ℝ 1 s.E j310) (hB: Zz10 ℝ 1 s.B j310)
    (hc: CompactOnFiniteHorizons s) (hV: j25 s s.E s.B)
    (hj: Zz0 ℝ ∞ (fun p: ℝ × Vec => current (fun q => s.f (p.1,q)) p.2))
    {t: ℝ} (ht: 0<t) (x: Vec) (i: Fin 3) :
    (∫ z in ball (0:Vec) t,j408 (fun p => current (fun q => s.f (p.1,q)) p.2) t x i z) =
      (∫ z in ball (0:Vec) t,j500 s t x (x+z) i) -
      ∫ n: Sphere,t^2*dot n.1 (j503 s t x i (x+t • n.1)) ∂j575 := by
  have hM := q277 hj t x i
  have hD := (PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) i).integrable_comp
    (q280 hf hE hB hc ht.le le_rfl x)
  change IntegrableOn (fun z: Vec => j500 s t x (x+z) i) (ball (0:Vec) t) at hD
  let F: Vec → Vec := fun z => j503 s t x i (x+z)
  have he: (fun z => divergence F z) =ᵐ[volume.restrict (ball (0:Vec) t)]
      (fun z => j500 s t x (x+z) i - j408 (fun p => current (fun q => s.f (p.1,q)) p.2) t x i z) := by
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae (volume.ae_ne (0:Vec))] with z hz hz0
    have hh := q324 hf hc hV x i hz0
      (by simpa only [mem_ball_zero_iff] using hz)
    dsimp only [F]
    rw [q177]
    linarith
  have hF: ∀ z: Vec,0<‖z‖ → ‖z‖<t → Zz28 ℝ 1 F z := by
    intro z hz hzt
    have hxy: x≠x+z := by
      intro h
      apply (norm_pos_iff.mp hz)
      exact add_left_cancel (show x+z=x+0 by simpa using h.symm)
    have hp: x+z ∈ j505 t x := ⟨hxy,by rw [q36]; linarith⟩
    exact ((q55 hf hc ht.le x i).contDiffAt
      ((q308 t x).mem_nhds hp)).comp z
        (contDiffAt_const.add contDiffAt_id)
  have hi: IntegrableOn (divergence F) (ball (0:Vec) t) := (hD.sub hM).congr he.symm
  have hg := q182 ht hF hi
    (q395 hf hc ht x i)
    (q109 hf hc ht x i)
  have hh: (∫ z in ball (0:Vec) t,divergence F z) =
      (∫ z in ball (0:Vec) t,j500 s t x (x+z) i) -
      (∫ z in ball (0:Vec) t,j408 (fun p => current (fun q => s.f (p.1,q)) p.2) t x i z) := by
    rw [integral_congr_ae he,integral_sub hD hM]
  change _ = ∫ n: Sphere,t^2*dot n.1 (j503 s t x i (x+t • n.1)) ∂j575 at hg
  linarith
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
open MeasureTheory Set
open scoped ContDiff
open Filter Set
open scoped Topology
open Set MeasureTheory Filter
open scoped Topology NNReal
open scoped Topology ContDiff
open scoped Topology ContDiff RealInnerProductSpace
open Set MeasureTheory Metric
open scoped Topology Pointwise
namespace RVM
lemma q127 (a b c: Vec): cross (a-b) c = cross a c-cross b c := by
  ext i
  fin_cases i <;> simp [cross] <;> ring
lemma q128 (a b c: Vec): cross a (b-c) = cross a b-cross a c := by
  ext i
  fin_cases i <;> simp [cross] <;> ring
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open Set MeasureTheory
open Set MeasureTheory Metric Filter ODE
open Set MeasureTheory Filter Metric ODE
open Set MeasureTheory Filter Metric
open scoped Topology NNReal ContDiff
open Set MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace NNReal
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal RealInnerProductSpace
open scoped Topology ContDiff NNReal
open scoped Topology ContDiff ENNReal
open Set
open scoped Topology ContDiff
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace
namespace RVM
def j180 (d: Datum): Solution :=
  ⟨fun p => d.f₀ p.2,fun p => d.E₀ p.2,fun p => d.B₀ p.2⟩
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open Set MeasureTheory
open Set MeasureTheory Metric Filter ODE
open Set MeasureTheory Filter Metric ODE
open Set MeasureTheory Filter Metric
open scoped Topology NNReal ContDiff
open Set MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace NNReal
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal RealInnerProductSpace
open scoped Topology ContDiff NNReal
open scoped Topology ContDiff ENNReal
open Set
open scoped Topology ContDiff
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace
namespace RVM
lemma q143 {f: Phase → ℝ} (hc: Zz16 f) :
    ∃ K: Set Vec,IsCompact K ∧ ∀ y v,v∉K → f (y,v)=0 := by
  refine ⟨Prod.snd '' tsupport f,hc.image Zz18,?_⟩
  intro y v hv
  by_contra h
  exact hv ⟨(y,v),subset_tsupport _ h,rfl⟩
def j181 (i: Fin 3) (p: Vec × Vec): Vec :=
  ((1-dot p.1 (velocity p.2))⁻¹*(p.1 i-velocity p.2 i)) • velocity p.2
def j183 (i: Fin 3) (p: Vec × Vec): Vec :=
  ((1-dot p.1 (velocity p.2))⁻¹*cross p.1 (p.1-velocity p.2) i) • velocity p.2
lemma q103 (i: Fin 3) :
    Zz19 (j181 i) (sphere (0:Vec) 1 ×ˢ univ) := by
  have hu: Zz9 (fun p: Vec × Vec => velocity p.2) :=
    (q96 (k:=1)).continuous.comp Zz18
  have hd: Zz9 (fun p: Vec × Vec => 1-dot p.1 (velocity p.2)) := continuous_const.sub ((q66 (k:=1)).continuous.comp
    (continuous_fst.prodMk hu))
  have hdi: Zz19 (fun p: Vec × Vec => (1-dot p.1 (velocity p.2))⁻¹)
      (sphere (0:Vec) 1 ×ˢ univ) := hd.continuousOn.inv₀ (by
    intro p hp
    exact (q38 p.2 p.1 (by simpa only [mem_sphere,dist_zero_right] using hp.1)).ne')
  exact (hdi.mul (((PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) i).continuous.comp Zz13).sub
    ((PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) i).continuous.comp hu)).continuousOn).smul hu.continuousOn
lemma q104 (i: Fin 3) :
    Zz19 (j183 i) (sphere (0:Vec) 1 ×ˢ univ) := by
  have hu: Zz9 (fun p: Vec × Vec => velocity p.2) :=
    (q96 (k:=1)).continuous.comp Zz18
  have hd: Zz9 (fun p: Vec × Vec => 1-dot p.1 (velocity p.2)) := continuous_const.sub ((q66 (k:=1)).continuous.comp
    (continuous_fst.prodMk hu))
  have hdi: Zz19 (fun p: Vec × Vec => (1-dot p.1 (velocity p.2))⁻¹)
      (sphere (0:Vec) 1 ×ˢ univ) := hd.continuousOn.inv₀ (by
    intro p hp
    exact (q38 p.2 p.1 (by simpa only [mem_sphere,dist_zero_right] using hp.1)).ne')
  have hc := (q63 (k:=1)).continuous.comp
    (continuous_fst.prodMk (continuous_fst.sub hu))
  exact (hdi.mul ((PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) i).continuous.comp hc).continuousOn).smul hu.continuousOn
lemma q134 (d: Datum) (t: ℝ) (x y: Vec) (i: Fin 3) :
    j495 (j180 d) t x i y =
      (j71 x y)⁻¹ • ∫ v: Vec,d.f₀ (y,v) • j181 i (j64 x y,v) := by
  unfold j495
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [] with v
  simp only [j490,j180,j496,j278,
    PiLp.smul_apply,PiLp.sub_apply,Zz25,j181,mul_inv_rev,smul_smul]
  congr 1
  ring
lemma q135 (d: Datum) (t: ℝ) (x y: Vec) (i: Fin 3) :
    j503 (j180 d) t x i y =
      (j71 x y)⁻¹ • ∫ v: Vec,d.f₀ (y,v) • j183 i (j64 x y,v) := by
  unfold j503
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [] with v
  simp only [j490,j180,j498,j496,j278,
    q126,PiLp.smul_apply,Zz25,j183,mul_inv_rev,smul_smul]
  congr 1
  ring
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open Set MeasureTheory
open Set MeasureTheory Metric Filter ODE
open Set MeasureTheory Filter Metric ODE
open Set MeasureTheory Filter Metric
open scoped Topology NNReal ContDiff
open Set MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace NNReal
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal RealInnerProductSpace
open scoped Topology ContDiff NNReal
open scoped Topology ContDiff ENNReal
open Set
open scoped Topology ContDiff RealInnerProductSpace
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
end RVM
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace
namespace RVM
lemma q340 (v: Vec) (i: Fin 3): |v i|≤‖v‖ := by
  exact (PiLp.norm_apply_le v i)
lemma q357 {v: Vec} {C: ℝ} (hC: 0≤C)
    (h: ∀ i: Fin 3,|v i|≤C): ‖v‖≤3*C := by
  have hsq (i: Fin 3): (v i)^2≤C^2 := sq_le_sq.mpr (by simpa only [abs_of_nonneg hC] using h i)
  have hnorm := dot_self v
  simp only [dot,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at hnorm
  change v 0*v 0+(v 1*v 1+v 2*v 2)=‖v‖^2 at hnorm
  nlinarith [hsq 0,hsq 1,hsq 2,Zz17 v]
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
namespace j19
lemma q467 {E B: Field} (F: j19 E B) {s: Solution}
    (hf: Zz0 ℝ ∞ s.f) (hV: j25 s E B) (t: ℝ) (z: Phase) :
    s.f (t,F.forward z t)=s.f (0,z) := by
  have hd (r: ℝ): Zz21 (fun r => s.f (r,F.forward z r)) (0:ℝ) r := by
    have hh := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id r).prodMk (F.ode z r))
    change Zz21 (fun r => s.f (r,F.forward z r))
      (fderiv ℝ s.f (r,F.forward z r) (1,j400 E B (r,F.forward z r))) r at hh
    rw [hV] at hh
    exact hh
  have he := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
    (fun r => (hd r).deriv) t 0
  simpa only [F.initial] using he
lemma q468 {E B: Field} (F: j19 E B) {s: Solution}
    (hf: Zz0 ℝ ∞ s.f) (hV: j25 s E B) (t: ℝ) (z: Phase) :
    s.f (t,z)=s.f (0,F.backward (t,z)) := by
  simpa only [F.right_inverse] using F.q467 hf hV t (F.backward (t,z))
end j19
end RVM
end
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
def j9 (T A R P: ℝ) (f: Particle): Prop :=
  ∀ t∈Icc 0 T,∀ x v: Vec,|f (t,x,v)|≤A ∧
    (f (t,x,v)≠0 → ‖x‖≤R ∧ ‖v‖≤P)
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open Set MeasureTheory Metric Filter ODE
open Set MeasureTheory Filter Metric ODE
open Set MeasureTheory Filter Metric
open scoped Topology NNReal ContDiff
open Set MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace NNReal
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal RealInnerProductSpace
open scoped Topology ContDiff NNReal ENNReal
open Set
open Set MeasureTheory
open scoped ENNReal
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace
open scoped Topology ContDiff
open scoped Topology ContDiff ENNReal
open scoped Topology ContDiff NNReal
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology ContDiff
namespace RVM
lemma q293 {W: Type*} [Zz1 W] [Zz6 ℝ W]
    {g: Vec→W} {R: ℝ} (hg: IntegrableOn g (ball (0:Vec) R)) :
    (∫z in ball (0:Vec) R,g z)=
      ∫n: Sphere,∫r in Ioo (0:ℝ) R,r^2 • g (-(r • n.1)) ∂volume ∂j575 := by
  classical
  let H := (ball (0:Vec) R).indicator g
  have hi: Integrable H := (integrable_indicator_iff measurableSet_ball).mpr hg
  rw [←integral_indicator measurableSet_ball]
  change (∫z,H z)=_
  rw [←integral_neg_eq_self H volume,q301 hi.comp_neg]
  apply integral_congr_ae
  exact ae_of_all _ (fun n=>by
    dsimp only
    have he: ∀r∈Ioi (0:ℝ),r^2 • H (-(r • n.1))=
        (Iio R).indicator (fun r=>r^2 • g (-(r • n.1))) r := by
      intro r hr
      have hnorm: ‖-(r • n.1)‖=r := by
        rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hr,sphere_norm,mul_one]
      by_cases h: r<R
      · rw [show H (-(r • n.1))=g (-(r • n.1)) from indicator_of_mem
          (show -(r • n.1)∈ball (0:Vec) R by simpa only [mem_ball_zero_iff,hnorm] using h) g,
          indicator_of_mem (show r∈Iio R from h)]
      · rw [show H (-(r • n.1))=0 from indicator_of_notMem
          (show -(r • n.1)∉ball (0:Vec) R by simpa only [mem_ball_zero_iff,hnorm] using h) g,
          smul_zero,indicator_of_notMem (show r∉Iio R from h)]
    rw [setIntegral_congr_fun measurableSet_Ioi he,setIntegral_indicator measurableSet_Iio]
    rfl)
lemma q37 (x: Vec) (n: Sphere) {r: ℝ} (hr: 0<r) :
    j71 x (x-r • n.1)=r := by
  simp only [j71,sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos hr,sphere_norm,mul_one]
lemma q33 (x: Vec) (n: Sphere) {r: ℝ} (hr: 0<r) :
    j64 x (x-r • n.1)=n.1 := by
  rw [j64,q37 x n hr,sub_sub_cancel,smul_smul,
    inv_mul_cancel₀ hr.ne',one_smul]
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
variable {E F G: Type*} [Zz1 E] [Zz6 ℝ E]
  [Zz1 F] [Zz6 ℝ F] [Zz1 G] [Zz6 ℝ G]
lemma q457 (n: ℕ) (hn: 1 ≤ n) (A: ℝ) (hA: 1 ≤ A) :
    ∃ C: ℝ,0 ≤ C ∧ ∀ (g: F → G) (f: E → F),Zz0 ℝ ∞ g  →  Zz0 ℝ ∞ f  →
      ∀ x,(∀ i: ℕ,1 ≤ i  →  i ≤ n  →  ‖Zz2 ℝ i g (f x)‖ ≤ A)  →
        (∀ i: ℕ,1 ≤ i  →  i ≤ n  →  ‖Zz2 ℝ i f x‖ ≤ A)  →
        ‖Zz2 ℝ (n+1) (g ∘ f) x‖ ≤
          C*(1+‖Zz2 ℝ (n+1) g (f x)‖+‖Zz2 ℝ (n+1) f x‖) := by
  let c: ℕ → ℝ := fun i => (n.choose i: ℝ)*i.factorial*A^(i+1)
  let S := ∑ i∈Finset.range (n+1),c i
  refine ⟨A+S*(A+1),by dsimp [S,c]; positivity,?_⟩
  intro g f hg hf x hgl hfl
  let Mg := ‖Zz2 ℝ (n+1) g (f x)‖
  let Mf := ‖Zz2 ℝ (n+1) f x‖
  have hMg: 0 ≤ Mg := Zz17 _
  have hMf: 0 ≤ Mf := Zz17 _
  have hA0: 0 ≤ A := zero_le_one.trans hA
  have hcn (i: ℕ): 0 ≤ c i := by dsimp [c]; positivity
  have hS: 0 ≤ S := Finset.sum_nonneg (fun i _ => hcn i)
  have hfg: fderiv ℝ (g ∘ f) =
      (fun y => ContinuousLinearMap.compL ℝ E F G (fderiv ℝ g (f y)) (fderiv ℝ f y)) := by
    funext y
    exact fderiv_comp y (hg.differentiable (by simp) (f y)) (hf.differentiable (by simp) y)
  have hcomp (i: ℕ) (hi: i ≤ n) :
      ‖Zz2 ℝ i (fderiv ℝ g ∘ f) x‖ ≤ i.factorial*(A+Mg)*A^i := by
    apply norm_iteratedFDeriv_comp_le (n:=i) (hg.fderiv_right (m:=∞) (by simp)) hf (by exact_mod_cast le_top) x
    · intro j hj
      rw [norm_iteratedFDeriv_fderiv]
      by_cases hjn: j+1 ≤ n
      · exact (hgl (j+1) (by omega) hjn).trans (le_add_of_nonneg_right hMg)
      · have he: j+1=n+1 := by omega
        rw [he]
        exact le_add_of_nonneg_left hA0
    · intro j hj hj'
      exact (hfl j hj (hj'.trans hi)).trans (le_self_pow₀ hA (by omega))
  have hh := (ContinuousLinearMap.compL ℝ E F G).norm_iteratedFDeriv_le_of_bilinear_of_le_one
    ((hg.fderiv_right (m:=∞) (by simp)).comp hf) (hf.fderiv_right (m:=∞) (by simp)) x (n:=n) (by exact_mod_cast le_top)
    (ContinuousLinearMap.norm_compL_le ℝ E F G)
  have hterm (i: ℕ) (hi: i∈Finset.range (n+1)) :
      (n.choose i: ℝ)*‖Zz2 ℝ i (fderiv ℝ g ∘ f) x‖*
        ‖Zz2 ℝ (n-i) (fderiv ℝ f) x‖  ≤
      c i*(A+Mg)+(if i=0 then A*Mf else 0) := by
    have hi': i ≤ n := Finset.mem_range_succ_iff.mp hi
    rw [norm_iteratedFDeriv_fderiv]
    by_cases hi0: i=0
    · subst i
      simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,norm_iteratedFDeriv_zero,Function.comp_apply,
        Nat.sub_zero,ite_true]
      have hg1: ‖fderiv ℝ g (f x)‖ ≤ A := by simpa only [norm_iteratedFDeriv_one] using hgl 1 le_rfl hn
      exact (Zz26 hg1 hMf).trans (le_add_of_nonneg_left (Zz27 (hcn 0) (add_nonneg hA0 hMg)))
    · rw [if_neg hi0,add_zero]
      have hlow := hfl (n-i+1) (by omega) (by omega)
      calc
        _  ≤  (n.choose i: ℝ)*(i.factorial*(A+Mg)*A^i)*A := by
          gcongr
          exact hcomp i hi'
        _ = c i*(A+Mg) := by dsimp [c]; rw [pow_succ]; ring
  rw [← norm_iteratedFDeriv_fderiv,hfg]
  refine hh.trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_add_distrib,← Finset.sum_mul]
  simp only [Finset.sum_ite_eq',Finset.mem_range,show 0<n+1 by omega,ite_true]
  change S*(A+Mg)+A*Mf ≤ (A+S*(A+1))*(1+Mg+Mf)
  nlinarith [Zz27 hS hMg,Zz27 hS hMf,Zz27 (Zz27 hS hA0) hMg,
    Zz27 (Zz27 hS hA0) hMf,Zz27 hA0 hMg]
end RVM
end
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
variable {U V W Z: Type*} [Zz1 U] [Zz6 ℝ U]
  [Zz1 V] [Zz6 ℝ V] [Zz1 W] [Zz6 ℝ W]
  [Zz1 Z] [Zz6 ℝ Z]
lemma q352 (f: V → W) (hf: Zz0 ℝ ∞ f)
    (L: U →L[ℝ] V) (hL: ‖L‖ ≤ 1) (n: ℕ) (x: U) :
    ‖Zz2 ℝ n (f ∘ L) x‖ ≤ ‖Zz2 ℝ n f (L x)‖ := by
  rw [L.iteratedFDeriv_comp_right hf x (by exact_mod_cast le_top)]
  exact ((Zz2 ℝ n f (L x)).norm_compContinuousLinearMap_le _).trans (by
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact (Zz7 (pow_le_one₀ (Zz17 _) hL) (Zz17 _)).trans_eq (mul_one _))
lemma q350 {f: U → V} {g: U → W}
    (hf: Zz0 ℝ ∞ f) (hg: Zz0 ℝ ∞ g) (n: ℕ) (x: U) {C: ℝ}
    (hb: ‖Zz2 ℝ n f x‖ ≤ C) (hc: ‖Zz2 ℝ n g x‖ ≤ C) :
    ‖Zz2 ℝ n (fun z => (f z,g z)) x‖ ≤ C := by
  rw [iteratedFDeriv_prodMk hf.contDiffAt hg.contDiffAt (by exact_mod_cast le_top)]
  apply ContinuousMultilinearMap.opNorm_le_bound ((Zz17 _).trans hb)
  intro m
  rw [ContinuousMultilinearMap.prod_apply,Prod.norm_mk]
  exact max_le ((ContinuousMultilinearMap.le_opNorm _ m).trans
    (Zz26 hb (Finset.prod_nonneg fun _ _ => Zz17 _)))
    ((ContinuousMultilinearMap.le_opNorm _ m).trans
    (Zz26 hc (Finset.prod_nonneg fun _ _ => Zz17 _)))
lemma q13 {g: V → W} (hg: Zz0 ℝ ∞ g) {K: Set V}
    (hK: IsCompact K) (n: ℕ) (A: ℝ) (hA: 1 ≤ A) :
    ∃ C: ℝ,0 ≤ C ∧ ∀ (f: U → V),Zz0 ℝ ∞ f → ∀ x,f x∈K →
      (∀ i: ℕ,1 ≤ i → i ≤ n → ‖Zz2 ℝ i f x‖ ≤ A) →
      ∀ i: ℕ,i ≤ n → ‖Zz2 ℝ i (g ∘ f) x‖ ≤ C := by
  have hb (i: Fin (n+1)): ∃ C: ℝ,0 ≤ C ∧ ∀ x∈K,‖Zz2 ℝ i g x‖ ≤ C := by
    obtain ⟨C,hC⟩ := (hK.image (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top))).isBounded.exists_norm_le
    exact ⟨max C 0,Zz22 _ _,fun x hx => (hC _ ⟨x,hx,rfl⟩).trans (le_max_left _ _)⟩
  choose B hB hbound using hb
  let D := ∑ i,B i
  have hD: 0 ≤ D := Finset.sum_nonneg (fun i _ => hB i)
  have hiD (i: Fin (n+1)): B i ≤ D := Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ i)
  let c: Fin (n+1) → ℝ := fun i => i.val.factorial*D*A^i.val
  have hc (i: Fin (n+1)): 0 ≤ c i := by dsimp [c]; positivity
  refine ⟨∑ i,c i,Finset.sum_nonneg (fun i _ => hc i),?_⟩
  intro f hf x hx hlow i hi
  have hcomp: ‖Zz2 ℝ i (g ∘ f) x‖ ≤ i.factorial*D*A^i := by
    apply norm_iteratedFDeriv_comp_le hg hf (by exact_mod_cast le_top)
    · intro j hj
      exact (hbound ⟨j,by omega⟩ _ hx).trans (hiD _)
    · intro j hj hj'
      exact (hlow j hj (hj'.trans hi)).trans (le_self_pow₀ hA (by omega))
  exact hcomp.trans (Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ (⟨i,by omega⟩: Fin (n+1))))
lemma q455 {g: V → W} (hg: Zz0 ℝ ∞ g) {K: Set V}
    (hK: IsCompact K) (n: ℕ) (hn: 1 ≤ n) (A: ℝ) (hA: 1 ≤ A) :
    ∃ C: ℝ,0 ≤ C ∧ ∀ (f: U → V),Zz0 ℝ ∞ f → ∀ x,f x∈K →
      (∀ i: ℕ,1 ≤ i → i ≤ n → ‖Zz2 ℝ i f x‖ ≤ A) →
      ‖Zz2 ℝ (n+1) (g ∘ f) x‖ ≤ C*(1+‖Zz2 ℝ (n+1) f x‖) := by
  have hb (i: Fin (n+2)): ∃ C: ℝ,0 ≤ C ∧ ∀ x∈K,‖Zz2 ℝ i g x‖ ≤ C := by
    obtain ⟨C,hC⟩ := (hK.image (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top))).isBounded.exists_norm_le
    exact ⟨max C 0,Zz22 _ _,fun x hx => (hC _ ⟨x,hx,rfl⟩).trans (le_max_left _ _)⟩
  choose B hB hbound using hb
  let D: ℝ := A+∑ i,B i
  have hAD: A ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => hB i))
  have hD: 1 ≤ D := hA.trans hAD
  have hBD (i: Fin (n+2)): B i ≤ D :=
    (Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (zero_le_one.trans hA))
  obtain ⟨C,hC,hcomp⟩ := q457 (E:=U) (F:=V) (G:=W) n hn D hD
  refine ⟨C*(1+D),Zz27 hC (by linarith),?_⟩
  intro f hf x hx hlow
  have hh := hcomp g f hg hf x
    (fun i hi hi' => (hbound ⟨i,by omega⟩ _ hx).trans (hBD _))
    (fun i hi hi' => (hlow i hi hi').trans hAD)
  have ht := (hbound ⟨n+1,by omega⟩ _ hx).trans (hBD _)
  refine hh.trans (Zz7 (by gcongr) hC |>.trans ?_)
  have hd := Zz27 (show 0 ≤ D by linarith) (Zz17 (Zz2 ℝ (n+1) f x))
  nlinarith
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
universe u v
section SpatialDerivatives
variable {A E W: Type*} [Zz1 A] [Zz6 ℝ A]
  [Zz1 E] [Zz6 ℝ E] [Zz1 W] [Zz6 ℝ W]
lemma q80 {F: A × E → W} (hF: Zz0 ℝ ∞ F) (n: ℕ) :
    Zz0 ℝ ∞ (fun p: A × E => Zz2 ℝ n (fun x => F (p.1,x)) p.2) := by
  induction n with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E W).symm.contDiff.comp hF
  | succ n ih =>
    let G: A × E → (E [×n]→L[ℝ] W) := fun p => Zz2 ℝ n (fun x => F (p.1,x)) p.2
    change Zz0 ℝ ∞ G at ih
    have he (p: A × E): fderiv ℝ (fun x => G (p.1,x)) p.2 =
        (fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ A E) := by
      have hin: Zz24 (fun x: E => (p.1,x)) (ContinuousLinearMap.inr ℝ A E) p.2 := by
        convert (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2) using 1 <;> rfl
      exact ((ih.differentiable (by simp) p).hasFDerivAt.comp p.2 hin).fderiv
    simp only [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply]
    change Zz0 ℝ ∞ (fun p: A × E =>
      (continuousMultilinearCurryLeftEquiv ℝ (fun _: Fin (n+1) => E) W).symm (fderiv ℝ (fun x => G (p.1,x)) p.2))
    simp_rw [he]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _: Fin (n+1) => E) W).symm.contDiff.comp
      ((ih.fderiv_right (m:=∞) (by simp)).clm_comp Zz5)
end SpatialDerivatives
section CompactFamily
variable {α: Type v} {E: Type u} [TopologicalSpace α]
  [Zz1 E] [Zz6 ℝ E]
variable {W: Type u} [Zz1 W] [Zz6 ℝ W]
def j18 (F: α → E → W): Prop :=
  (∀ a,Zz0 ℝ ∞ (F a)) ∧ ∀ n: ℕ,
    Zz9 (fun p: E × α => Zz2 ℝ n (F p.2) p.1)
lemma j18.ofJoint {A: Type*} [Zz1 A] [Zz6 ℝ A]
    {G: A × E → W} (hG: Zz0 ℝ ∞ G) {ι: α → A} (hι: Zz9 ι) :
    j18 (fun a x => G (ι a,x)) := by
  refine ⟨fun a => hG.comp (contDiff_const.prodMk Zz23),fun n => ?_⟩
  exact (q80 hG n).continuous.comp
    ((hι.comp Zz18).prodMk Zz13)
lemma j18.continuous {F: α → E → W} (hF: j18 F) :
    Zz9 (fun p: E × α => F p.2 p.1) := by
  have h := (continuousMultilinearCurryFin0 ℝ E W).continuous.comp (hF.2 0)
  simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_def,LinearIsometryEquiv.apply_symm_apply] using h
lemma j18.derivFamily {F: α → E → W} (hF: j18 F) :
    j18 (fun a => fderiv ℝ (F a)) := by
  refine ⟨fun a => (hF.1 a).fderiv_right (m:=∞) (by simp),fun n => ?_⟩
  have he (p: E × α): Zz2 ℝ n (fderiv ℝ (F p.2)) p.1 =
      continuousMultilinearCurryRightEquiv' ℝ n E W (Zz2 ℝ (n+1) (F p.2) p.1) := by
    rw [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,LinearIsometryEquiv.apply_symm_apply]
  simp_rw [he]
  exact (continuousMultilinearCurryRightEquiv' ℝ n E W).continuous.comp (hF.2 (n+1))
variable [MeasurableSpace α] [BorelSpace α] [CompactSpace α] [SecondCountableTopology α]
  [ProperSpace E] [CompleteSpace W]
omit [CompleteSpace W] in
lemma q262 (μ: Measure α) [IsFiniteMeasure μ]
    {F: α → E → W} (hF: j18 F) (x: E) :
    Zz24 (fun y => ∫ a,F a y ∂μ) (∫ a,fderiv ℝ (F a) x ∂μ) x := by
  have hD := hF.derivFamily.continuous
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod isCompact_univ).image hD |>.isBounded |>.exists_norm_le
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s:=closedBall x 1) (bound:=fun _ => C) (F':=fun y a => fderiv ℝ (F a) y)
    (closedBall_mem_nhds x (by norm_num))
  · exact Eventually.of_forall (fun y => (hF.continuous.comp
      (continuous_const.prodMk Zz20)).aestronglyMeasurable)
  · exact (hF.continuous.comp (continuous_const.prodMk Zz20)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (hD.comp (continuous_const.prodMk Zz20)).aestronglyMeasurable
  · exact ae_of_all _ (fun a y hy => hC _ ⟨(y,a),⟨hy,mem_univ a⟩,rfl⟩)
  · exact integrable_const _
  · exact ae_of_all _ (fun a y _ => ((hF.1 a).differentiable (by simp) y).hasFDerivAt)
lemma q75 (μ: Measure α) [IsFiniteMeasure μ] (n: ℕ) :
    ∀ {W: Type u} [Zz1 W] [Zz6 ℝ W] [CompleteSpace W]
      {F: α → E → W},j18 F → Zz0 ℝ n (fun x => ∫ a,F a x ∂μ) := by
  induction n with
  | zero =>
    intro W _ _ _ F hF
    apply contDiff_zero.mpr
    apply continuousOn_univ.mp
    apply continuousOn_integral_of_compact_support (k:=univ) isCompact_univ hF.continuous.continuousOn
    intro x a _ ha
    exact (ha (mem_univ a)).elim
  | succ n ih =>
    intro W _ _ _ F hF
    rw [show (↑(n+1): ℕ∞ω) = ↑n+1 by simp,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (q262 μ hF x).differentiableAt,by simp,?_⟩
    have he: fderiv ℝ (fun x => ∫ a,F a x ∂μ) = (fun x => ∫ a,fderiv ℝ (F a) x ∂μ) := by
      funext x
      exact (q262 μ hF x).fderiv
    rw [he]
    exact ih hF.derivFamily
lemma q74 (μ: Measure α) [IsFiniteMeasure μ]
    {F: α → E → W} (hF: j18 F): Zz0 ℝ ∞ (fun x => ∫ a,F a x ∂μ) := by
  rw [contDiff_infty]
  exact fun n => q75 μ n hF
lemma q348 (μ: Measure α) [IsFiniteMeasure μ] (n: ℕ) :
    ∀ {W: Type u} [Zz1 W] [Zz6 ℝ W] [CompleteSpace W]
      {F: α → E → W},j18 F → ∀ x,
      ‖Zz2 ℝ n (fun y => ∫ a,F a y ∂μ) x‖ ≤
        ∫ a,‖Zz2 ℝ n (F a) x‖ ∂μ := by
  induction n with
  | zero =>
    intro W _ _ _ F hF x
    simpa only [norm_iteratedFDeriv_zero] using norm_integral_le_integral_norm (fun a => F a x)
  | succ n ih =>
    intro W _ _ _ F hF x
    rw [← norm_iteratedFDeriv_fderiv]
    have he: fderiv ℝ (fun y => ∫ a,F a y ∂μ) = (fun y => ∫ a,fderiv ℝ (F a) y ∂μ) := by
      funext y
      exact (q262 μ hF y).fderiv
    rw [he]
    simpa only [norm_iteratedFDeriv_fderiv] using ih hF.derivFamily x
end CompactFamily
variable {E W: Type u} [Zz1 E] [Zz6 ℝ E] [ProperSpace E]
  [Zz1 W] [Zz6 ℝ W] [CompleteSpace W]
local instance {X: Type*} [MeasureSpace X] (p: X → Prop): MeasureSpace (Subtype p) := Measure.Subtype.measureSpace
lemma q349 {F: ℝ × E → W} (hF: Zz0 ℝ ∞ F)
    (n: ℕ) {a b: ℝ} (hab: a≤b) (x: E) :
    ‖Zz2 ℝ n (fun y => ∫ r in a..b,F (r,y)) x‖ ≤
      ∫ r in a..b,‖Zz2 ℝ n (fun y => F (r,y)) x‖ := by
  let: CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let: IsFiniteMeasure (volume: Measure (Icc a b)) := ⟨by
    rw [Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
    exact isCompact_Icc.measure_lt_top⟩
  have hh := q348
    (E:=E) (W:=W) (volume: Measure (Icc a b)) n
    (j18.ofJoint (α:=Icc a b) hF Zz11) x
  have he (y: E): (∫ r: Icc a b,F ((r:ℝ),y)) = ∫ r in a..b,F (r,y) := by
    rw [integral_subtype measurableSet_Icc (fun r => F (r,y)),integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le hab]
  have he': (∫ r: Icc a b,‖Zz2 ℝ n (fun y => F ((r:ℝ),y)) x‖) =
      ∫ r in a..b,‖Zz2 ℝ n (fun y => F (r,y)) x‖ := by
    rw [integral_subtype measurableSet_Icc (fun r => ‖Zz2 ℝ n (fun y => F (r,y)) x‖),
      integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hab]
  simp_rw [he] at hh
  rwa [he'] at hh
local instance {X: Type*} [MeasureSpace X] (p: X → Prop): MeasureSpace (Subtype p) := Measure.Subtype.measureSpace
lemma q94 {F: ℝ × E → W} (hF: Zz0 ℝ ∞ F)
    {a b: ℝ} (hab: a≤b): Zz0 ℝ ∞ (fun y => ∫ r in a..b,F (r,y)) := by
  let: CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let: IsFiniteMeasure (volume: Measure (Icc a b)) := ⟨by
    rw [Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
    exact isCompact_Icc.measure_lt_top⟩
  have hh := q74 (volume: Measure (Icc a b))
    (j18.ofJoint (α:=Icc a b) hF Zz11)
  have he (y: E): (∫ r: Icc a b,F ((r:ℝ),y)) = ∫ r in a..b,F (r,y) := by
    rw [integral_subtype measurableSet_Icc (fun r => F (r,y)),integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le hab]
  simpa only [he] using hh
lemma q298 {f: ℝ → ℝ} (hf: Zz9 f) {a b T: ℝ}
    (ha: 0≤a) (hb: 0≤b) (hn: ∀ t∈Icc 0 T,0≤f t)
    (hbound: ∀ t∈Icc 0 T,f t≤a+b*∫ r in 0..t,f r) :
    ∀ t∈Icc 0 T,f t≤a*Real.exp (b*t) := by
  let g := fun t => a+b*∫ r in 0..t,f r
  have hg: Zz9 g := continuous_const.add
    (continuous_const.mul (intervalIntegral.continuous_primitive hf.intervalIntegrable 0))
  have hnG (t: ℝ) (ht: t∈Icc 0 T): 0≤g t := by
    exact le_trans (hn t ht) (hbound t ht)
  have hd (t: ℝ): Zz21 g (b*f t) t := by
    convert ((intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).const_mul b).const_add a using 1
  have hh := norm_le_gronwallBound_of_norm_deriv_right_le hg.continuousOn
    (fun t _ => (hd t).hasDerivWithinAt) (a:=0) (b:=T) (δ:=a) (K:=b) (ε:=0)
    (by simp only [g,intervalIntegral.integral_same,mul_zero,add_zero,Real.norm_eq_abs,abs_of_nonneg ha]; exact le_rfl)
    (by
      intro t ht
      rw [Real.norm_eq_abs,abs_of_nonneg (Zz27 hb (hn t ⟨ht.1,ht.2.le⟩)),
        Real.norm_eq_abs,abs_of_nonneg (hnG t ⟨ht.1,ht.2.le⟩),add_zero]
      exact Zz7 (hbound t ⟨ht.1,ht.2.le⟩) hb)
  intro t ht
  exact (hbound t ht).trans ((le_abs_self (g t)).trans (by
    simpa only [Real.norm_eq_abs,gronwallBound_ε0,sub_zero] using hh t ht))
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
lemma q14
    {U W: Type*} [Zz1 U] [Zz6 ℝ U]
    [Zz1 W] [Zz6 ℝ W]
    {f: U → W} {g: W → (U →L[ℝ] W)} (hf: Zz0 ℝ ∞ f) (hg: Zz0 ℝ ∞ g)
    {K: Set W} (hK: IsCompact K) (himage: ∀ x,f x ∈ K) (he: fderiv ℝ f=g ∘ f) :
    ∀ n: ℕ,∃ C: ℝ,0 ≤ C ∧ ∀ x,‖Zz2 ℝ n f x‖ ≤ C := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      obtain ⟨C,hC⟩ := hK.isBounded.exists_norm_le
      exact ⟨max C 0,Zz22 _ _,fun x => by
        simpa only [norm_iteratedFDeriv_zero] using (hC (f x) (himage x)).trans (le_max_left _ _)⟩
    | succ n =>
      have hb (i: Fin (n+1)): ∃ C: ℝ,0 ≤ C ∧ ∀ x,‖Zz2 ℝ i f x‖ ≤ C :=
        ih i (by omega)
      choose B hB hbound using hb
      have hc (i: Fin (n+1)): ∃ C: ℝ,0 ≤ C ∧ ∀ x∈K,‖Zz2 ℝ i g x‖ ≤ C := by
        obtain ⟨C,hC⟩ := (hK.image ((hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)))).isBounded.exists_norm_le
        exact ⟨max C 0,Zz22 _ _,fun x hx => (hC _ ⟨x,hx,rfl⟩).trans (le_max_left _ _)⟩
      choose G hG hgbound using hc
      let D: ℝ := 1+∑ i,B i
      let C: ℝ := 1+∑ i,G i
      have hD: 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => hB i))
      have hC: 0 ≤ C := add_nonneg zero_le_one (Finset.sum_nonneg (fun i _ => hG i))
      have hBD (i: Fin (n+1)): B i ≤ D :=
        (Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
      have hGC (i: Fin (n+1)): G i ≤ C :=
        (Finset.single_le_sum (fun j _ => hG j) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
      refine ⟨n.factorial*C*D^n,by positivity,fun x => ?_⟩
      rw [← norm_iteratedFDeriv_fderiv,he]
      apply norm_iteratedFDeriv_comp_le (n:=n) hg hf (by exact_mod_cast le_top) x
      · intro i hi
        exact (hgbound ⟨i,by omega⟩ (f x) (himage x)).trans (hGC _)
      · intro i hi hi'
        exact (hbound ⟨i,by omega⟩ x).trans ((hBD _).trans (le_self_pow₀ hD (by omega)))
private def j626 (v: Vec): ℝ × Vec := ((q v)⁻¹,velocity v)
private def j629 (w: ℝ × Vec): Vec →L[ℝ] (ℝ × Vec) :=
  ((-w.1^2) • innerSL ℝ w.2).prod
    (w.1 • (ContinuousLinearMap.id ℝ Vec-(innerSL ℝ w.2).smulRight w.2))
private lemma q485: Zz0 ℝ ∞ j626 :=
  (contDiff_q.inv (fun v => (q_pos v).ne')).prodMk q96
private lemma q486: Zz0 ℝ ∞ j629 := by
  have hinner: Zz0 ℝ ∞ (fun w: ℝ × Vec => innerSL ℝ w.2) :=
    (innerSL ℝ (E:=Vec)).contDiff.comp Zz14
  exact (ContinuousLinearMap.prodₗᵢ ℝ (E:=Vec) (F:=ℝ) (G:=Vec)).contDiff.comp
    (((contDiff_fst.pow 2).neg.smul hinner).prodMk
      (contDiff_fst.smul (contDiff_const.sub (hinner.smulRight Zz14))))
private lemma q484: fderiv ℝ j626=j629 ∘ j626 := by
  funext v
  have hq := (hasFDerivAt_inv (q_pos v).ne').comp v
    ((contDiff_q.differentiable (by simp: (∞:ℕ∞ω)≠0) v).hasFDerivAt)
  have hu := (q96.differentiable (by simp: (∞:ℕ∞ω)≠0) v).hasFDerivAt
  have hh := (hq.prodMk hu).fderiv
  change fderiv ℝ j626 v=_ at hh
  rw [hh]
  ext h
  · simp only [ContinuousLinearMap.prod_apply,ContinuousLinearMap.coe_comp,Function.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply,Zz25,j629,j626,
      smul_apply,innerSL_apply_apply,← dot_eq_inner,q233]
    ring
  · simp only [ContinuousLinearMap.prod_apply,Function.comp_apply,j629,j626,
      smul_apply,sub_apply,ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,← dot_eq_inner,q237]
theorem q487 (n: ℕ) :
    ∃ C: ℝ,0 ≤ C ∧ ∀ v,‖Zz2 ℝ n velocity v‖ ≤ C := by
  have himage (v: Vec): j626 v∈closedBall (0:ℝ × Vec) 1 := by
    rw [mem_closedBall_zero_iff,Prod.norm_mk]
    refine max_le ?_ (q359 v).le
    change ‖(q v)⁻¹‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (q_pos v).le)]
    apply (inv_le_one₀ (q_pos v)).mpr
    nlinarith [q_sq v,q_pos v,sq_nonneg ‖v‖]
  obtain ⟨C,hC,hb⟩ := q14 q485 q486
    (isCompact_closedBall (0:ℝ × Vec) 1) himage q484 n
  refine ⟨C,hC,fun v => ?_⟩
  have hh := (ContinuousLinearMap.snd ℝ ℝ Vec).norm_iteratedFDeriv_comp_left
    q485.contDiffAt (x:=v) (n:=n) (by exact_mod_cast le_top)
  change ‖Zz2 ℝ n velocity v‖ ≤ _ at hh
  exact hh.trans ((Zz26 (ContinuousLinearMap.norm_snd_le ℝ ℝ Vec)
    (Zz17 _)).trans ((by simpa only [one_mul] using hb v)))
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal
namespace RVM
def j456 (p: (ℝ × Vec × Vec) × (ℝ × Vec × Vec)): Vec :=
  (p.2.1*(1-dot p.1.2.1 (velocity p.1.2.2))) •
    j454 p.1.1 p.1.2.1 (velocity p.1.2.2)
      (fderiv ℝ velocity p.1.2.2 (p.2.2.1+cross (velocity p.1.2.2) p.2.2.2))
lemma q361 {r: ℝ} (hr: r≠0) (n v: Vec) (a: ℝ) (E B: Vec) :
    j456 ((r,n,v),(a,E,B)) = r^2 •
      ((a*(1-dot n (velocity v))) • j472 r n (velocity v)
        (fderiv ℝ velocity v (E+cross (velocity v) B))) := by
  simp only [j456,q360 hr]
  exact smul_comm _ _ _
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
lemma q121 {F: Vec → Vec} (hF: Differentiable ℝ F)
    (x v: Vec) (i: Fin 3): fderiv ℝ (fun y => F y i) x v = (fderiv ℝ F x v) i := by
  exact congrArg (fun L: Vec →L[ℝ] ℝ => L v)
    (((PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) i).hasFDerivAt.comp x (hF x).hasFDerivAt).fderiv)
lemma q410 {U W: Type*} [Zz1 U] [Zz6 ℝ U]
    [Zz1 W] [Zz6 ℝ W] {f: U → W}
    (hf: Zz0 ℝ 1 f) (hc: Zz16 f) :
    ∃ C: ℝ,0≤C ∧ ∀ x y,‖f y-f x‖≤C*‖y-x‖ := by
  obtain ⟨D,hD⟩ := (hf.continuous_fderiv (by norm_num)).bounded_above_of_compact_support (hc.fderiv ℝ)
  refine ⟨max D 0,Zz22 _ _,?_⟩
  intro x y
  exact (convex_univ: Convex ℝ (univ: Set U)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.differentiable (by norm_num) z)
    (fun z _ => (hD z).trans (le_max_left _ _)) (mem_univ x) (mem_univ y)
lemma q140 (d: Datum) (i: Fin 3)
    {t: ℝ} (ht: 0<t) (x: Vec) (n: Sphere) :
    t^2*dot n.1 (j495 (j180 d) t x i (x+t • n.1))=
      t*dot n.1 (∫ v,d.f₀ (x+t • n.1,v) • j181 i (-n.1,v)) := by
  have hn: ‖t • n.1‖=t := by simp only [norm_smul,Real.norm_of_nonneg ht.le,mem_sphere_zero_iff_norm.mp n.2,mul_one]
  rw [q134,q36,q31,hn,inv_smul_smul₀ ht.ne',q194]
  field_simp
lemma q141 (d: Datum) (i: Fin 3)
    {t: ℝ} (ht: 0<t) (x: Vec) (n: Sphere) :
    t^2*dot n.1 (j503 (j180 d) t x i (x+t • n.1))=
      t*dot n.1 (∫ v,d.f₀ (x+t • n.1,v) • j183 i (-n.1,v)) := by
  have hn: ‖t • n.1‖=t := by simp only [norm_smul,Real.norm_of_nonneg ht.le,mem_sphere_zero_iff_norm.mp n.2,mul_one]
  rw [q135,q36,q31,hn,inv_smul_smul₀ ht.ne',q194]
  field_simp
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
lemma q488 (v w: Vec): ‖velocity w-velocity v‖≤‖w-v‖ := by
  have hh := (convex_univ: Convex ℝ (univ: Set Vec)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => (q96 (k:=1)).differentiable (by norm_num) x)
    (C:=1) (fun x _ => (q343 x).trans ((inv_le_one₀ (q_pos x)).mpr (by
      have hq := q_sq x
      nlinarith [q_pos x,sq_nonneg ‖x‖]))) (mem_univ v) (mem_univ w)
  simpa only [one_mul] using hh
lemma q320 {E B E' B': Field} {t L N D: ℝ}
    (hL: 0≤L) (hN: 0≤N) (hD: 0≤D)
    (hB: ∀ x,‖B (t,x)‖≤L)
    (hEx: ∀ x y,‖E (t,y)-E (t,x)‖≤N*‖y-x‖)
    (hBx: ∀ x y,‖B (t,y)-B (t,x)‖≤N*‖y-x‖)
    (hEd: ∀ x,‖E (t,x)-E' (t,x)‖≤D)
    (hBd: ∀ x,‖B (t,x)-B' (t,x)‖≤D) (z z': Phase) :
    ‖j400 E B (t,z)-j400 E' B' (t,z')‖≤(1+2*N+L)*‖z-z'‖+2*D := by
  have hpos: ‖z.1-z'.1‖≤‖z-z'‖ := by simpa only [Prod.fst_sub] using norm_fst_le (z-z')
  have hvel: ‖z.2-z'.2‖≤‖z-z'‖ := by simpa only [Prod.snd_sub] using norm_snd_le (z-z')
  have hu: ‖velocity z.2‖≤1 := (q359 _).le
  have hu': ‖velocity z'.2‖≤1 := (q359 _).le
  have hUd: ‖velocity z.2-velocity z'.2‖≤‖z-z'‖ := (q488 z'.2 z.2).trans hvel
  have hF: ‖E (t,z.1)+cross (velocity z.2) (B (t,z.1))-
      (E' (t,z'.1)+cross (velocity z'.2) (B' (t,z'.1)))‖≤(2*N+L)*‖z-z'‖+2*D := by
    have he: E (t,z.1)+cross (velocity z.2) (B (t,z.1))-
        (E' (t,z'.1)+cross (velocity z'.2) (B' (t,z'.1)))=
        (E (t,z.1)-E (t,z'.1))+(E (t,z'.1)-E' (t,z'.1))+
        cross (velocity z.2-velocity z'.2) (B (t,z.1))+
        cross (velocity z'.2) (B (t,z.1)-B (t,z'.1))+
        cross (velocity z'.2) (B (t,z'.1)-B' (t,z'.1)) := by
      rw [q127,q128,q128]
      abel
    rw [he]
    have h₁ := (hEx z'.1 z.1).trans (Zz7 hpos hN)
    have h₂ := hEd z'.1
    have h₃ := (q341 _ _).trans (mul_le_mul hUd (hB z.1) (Zz17 _) (Zz17 _))
    have h₄ := (q341 _ _).trans (mul_le_mul hu' ((hBx z'.1 z.1).trans
      (Zz7 hpos hN)) (Zz17 _) zero_le_one)
    have h₅ := (q341 _ _).trans (mul_le_mul hu' (hBd z'.1) (Zz17 _) zero_le_one)
    have hh := (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₄)) h₅)
    exact hh.trans_eq (by ring)
  simp only [j400]
  rw [Prod.norm_def]
  simp only [Prod.fst_sub,Prod.snd_sub]
  apply max_le
  · exact hUd.trans (by nlinarith [Zz17 (z-z')])
  · exact hF.trans (by nlinarith [Zz17 (z-z')])
lemma q251 {δ K ε t: ℝ} (hK: 0<K) (hε: 0≤ε) (_ht: 0≤t) :
    gronwallBound δ K ε t≤(δ+ε*t)*Real.exp (K*t) := by
  rw [gronwallBound_of_K_ne_0 hK.ne']
  have h := Real.add_one_le_exp (-(K*t))
  have hmul := Zz26 h (Real.exp_pos (K*t)).le
  rw [Real.exp_neg,inv_mul_cancel₀ (Real.exp_ne_zero (K*t))] at hmul
  have hx: Real.exp (K*t)-1≤K*t*Real.exp (K*t) := by nlinarith
  have hh := Zz7 hx (div_nonneg hε hK.le)
  have he: ε/K*(K*t*Real.exp (K*t))=ε*t*Real.exp (K*t) := by field_simp
  rw [he] at hh
  nlinarith
lemma j19.backward_stability {E B E' B': Field}
    (F: j19 E B) (G: j19 E' B') {T L N D: ℝ}
    (hL: 0≤L) (hN: 0≤N) (hD: 0≤D)
    (hB: ∀ t∈Icc 0 T,∀ x,‖B (t,x)‖≤L)
    (hEx: ∀ t∈Icc 0 T,∀ x y,‖E (t,y)-E (t,x)‖≤N*‖y-x‖)
    (hBx: ∀ t∈Icc 0 T,∀ x y,‖B (t,y)-B (t,x)‖≤N*‖y-x‖)
    (hEd: ∀ t∈Icc 0 T,∀ x,‖E (t,x)-E' (t,x)‖≤D)
    (hBd: ∀ t∈Icc 0 T,∀ x,‖B (t,x)-B' (t,x)‖≤D)
    {t: ℝ} (ht: t∈Icc 0 T) (z z': Phase) :
    ‖F.backward (t,z)-G.backward (t,z')‖≤
      (‖z-z'‖+2*D*t)*Real.exp ((1+2*N+L)*t) := by
  let α: ℝ → Phase := fun u => F.forward (F.backward (t,z)) (t-u)
  let β: ℝ → Phase := fun u => G.forward (G.backward (t,z')) (t-u)
  let K := 1+2*N+L
  have hK: 0<K := by dsimp [K]; linarith
  have hα (u: ℝ): Zz21 α (-j400 E B (t-u,α u)) u := by
    have hh := (F.ode (F.backward (t,z)) (t-u)).scomp u ((hasDerivAt_id u).const_sub t)
    simpa only [α,Function.comp_def,one_smul,neg_smul] using hh
  have hβ (u: ℝ): Zz21 β (-j400 E' B' (t-u,β u)) u := by
    have hh := (G.ode (G.backward (t,z')) (t-u)).scomp u ((hasDerivAt_id u).const_sub t)
    simpa only [β,Function.comp_def,one_smul,neg_smul] using hh
  have hfc: Zz19 (fun u => α u-β u) (Icc 0 t) :=
    (continuous_iff_continuousAt.mpr fun u => (hα u).continuousAt).continuousOn.sub
      (continuous_iff_continuousAt.mpr fun u => (hβ u).continuousAt).continuousOn
  have h₀: ‖α 0-β 0‖≤‖z-z'‖ := by simp [α,β,F.right_inverse,G.right_inverse]
  have hh := norm_le_gronwallBound_of_norm_deriv_right_le hfc
    (fun u _ => ((hα u).sub (hβ u)).hasDerivWithinAt) (K:=K) (ε:=2*D) h₀
    (fun u hu => by
      have htime: t-u∈Icc 0 T := ⟨by linarith [hu.2],by linarith [ht.2,hu.1]⟩
      simpa only [neg_sub_neg,norm_sub_rev] using
        q320 hL hN hD (hB _ htime) (hEx _ htime) (hBx _ htime)
          (hEd _ htime) (hBd _ htime) (α u) (β u)) t ⟨ht.1,le_rfl⟩
  simp only [α,β,sub_self,F.initial,G.initial,sub_zero] at hh
  exact hh.trans (q251 hK (by positivity) ht.1)
lemma q473 {d: Datum} {s s': Solution} {E B E' B': Field}
    (hf: Zz0 ℝ ∞ s.f) (hg: Zz0 ℝ ∞ s'.f)
    (hE: Zz0 ℝ ∞ E) (hB: Zz0 ℝ ∞ B)
    (hE': Zz0 ℝ ∞ E') (hB': Zz0 ℝ ∞ B')
    (hV: j25 s E B) (hV': j25 s' E' B')
    (h₀: ∀ z,s.f (0,z)=d.f₀ z) (h₀': ∀ z,s'.f (0,z)=d.f₀ z)
    {T A L N D: ℝ} (hA: 0≤A) (hL: 0≤L) (hN: 0≤N) (hD: 0≤D)
    (ha: ∀ z w,|d.f₀ z-d.f₀ w|≤A*‖z-w‖)
    (hBb: ∀ t∈Icc 0 T,∀ x,‖B (t,x)‖≤L)
    (hEx: ∀ t∈Icc 0 T,∀ x y,‖E (t,y)-E (t,x)‖≤N*‖y-x‖)
    (hBx: ∀ t∈Icc 0 T,∀ x y,‖B (t,y)-B (t,x)‖≤N*‖y-x‖)
    (hEd: ∀ t∈Icc 0 T,∀ x,‖E (t,x)-E' (t,x)‖≤D)
    (hBd: ∀ t∈Icc 0 T,∀ x,‖B (t,x)-B' (t,x)‖≤D)
    {t: ℝ} (ht: t∈Icc 0 T) (z z': Phase) :
    |s.f (t,z)-s'.f (t,z')|≤A*(‖z-z'‖+2*D*t)*Real.exp ((1+2*N+L)*t) := by
  obtain ⟨F⟩ := q219 hE hB
  obtain ⟨G⟩ := q219 hE' hB'
  rw [F.q468 hf hV,G.q468 hg hV',h₀,h₀']
  exact (ha _ _).trans ((Zz7
    (F.backward_stability G hL hN hD hBb hEx hBx hEd hBd ht z z') hA).trans_eq (by ring))
def j8 (T L: ℝ) (E B: Field): Prop :=
  ∀ t∈Icc 0 T,∀ x: Vec,‖E (t,x)‖≤L ∧ ‖B (t,x)‖≤L
def j20 (T N: ℝ) (E B: Field): Prop :=
  ∀ t∈Icc 0 T,∀ x y: Vec,
    ‖E (t,y)-E (t,x)‖≤N*‖y-x‖ ∧ ‖B (t,y)-B (t,x)‖≤N*‖y-x‖
def j6 (T L N: ℝ) (E B: Field): Prop :=
  j8 T L E B ∧ j20 T N E B
def j16 (T M: ℝ) (f: Particle): Prop :=
  ∀ t∈Icc 0 T,∀ z z': Phase,|f (t,z)-f (t,z')|≤M*‖z-z'‖
end RVM
end
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
namespace RVM
section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
def j19.reversePath {E B: Field} (F: j19 E B)
    (t: ℝ) (z: Phase) (u: ℝ): Phase := F.forward (F.backward (t,z)) (t-u)
lemma j19.reversePath_deriv {E B: Field} (F: j19 E B)
    (t u: ℝ) (z: Phase) :
    Zz21 (F.reversePath t z) (-j400 E B (t-u,F.reversePath t z u)) u := by
  change Zz21 (fun r => F.forward (F.backward (t,z)) (t-r))
    (-j400 E B (t-u,F.forward (F.backward (t,z)) (t-u))) u
  have hh := (F.ode (F.backward (t,z)) (t-u)).scomp u ((hasDerivAt_id u).const_sub t)
  simpa only [Function.comp_def,one_smul,neg_smul] using hh
@[simp] lemma j19.reversePath_zero {E B: Field} (F: j19 E B)
    (t: ℝ) (z: Phase): F.reversePath t z 0=z := by
  simp [j19.reversePath,F.right_inverse]
@[simp] lemma j19.reversePath_end {E B: Field} (F: j19 E B)
    (t: ℝ) (z: Phase): F.reversePath t z t=F.backward (t,z) := by
  simp [j19.reversePath,F.initial]
end
section
open Set Filter MeasureTheory
open scoped Topology
universe u
variable {E: Type u} [Zz1 E] [Zz6 ℝ E] [CompleteSpace E]
end
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
section
universe u
variable {E: Type u} [Zz1 E] [Zz6 ℝ E] [CompleteSpace E]
end
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
section
universe u
variable {E: Type u} [Zz1 E] [Zz6 ℝ E] [ProperSpace E] [CompleteSpace E]
omit [ProperSpace E] [CompleteSpace E] in
lemma q309 (n: ℕ) (hn: 1 ≤ n) (x: E) :
    Zz2 ℝ (n+1) (id: E → E) x=0 := by
  rw [iteratedFDeriv_succ_eq_comp_right]
  simp only [fderiv_id,iteratedFDeriv_const_of_ne (by omega: n≠0),Function.comp_apply,
    Pi.zero_apply,map_zero]
lemma q456 (n: ℕ) (hn: 1 ≤ n) (A: ℝ) (hA: 1 ≤ A) :
    ∃ C: ℝ,0 ≤ C ∧ ∀ (V Y: ℝ × E → E),Zz0 ℝ ∞ V → Zz0 ℝ ∞ Y →
      ∀ T ∈ Icc (0:ℝ) 1,∀ H: ℝ,0 ≤ H →
      (∀ t ∈ Icc 0 T,∀ x,Y (t,x)=x+∫ r in 0..t,V (r,Y (r,x))) →
      (∀ t ∈ Icc 0 T,∀ x,∀ i: ℕ,1 ≤ i → i ≤ n →
        ‖Zz2 ℝ i (fun z => V (t,z)) (Y (t,x))‖ ≤ A ∧
        ‖Zz2 ℝ i (fun z => Y (t,z)) x‖ ≤ A) →
      (∀ t ∈ Icc 0 T,∀ x,‖Zz2 ℝ (n+1) (fun z => V (t,z)) (Y (t,x))‖ ≤ H) →
      ∀ t ∈ Icc 0 T,∀ x,‖Zz2 ℝ (n+1) (fun z => Y (t,z)) x‖ ≤ C*(1+H) := by
  obtain ⟨K,hK,hcomp⟩ := q457 (E:=E) (F:=E) (G:=E) n hn A hA
  refine ⟨K*Real.exp K,by positivity,?_⟩
  intro V Y hV hY T hT H hH heq hlow htop t ht x
  let Z: ℝ × E → E := fun p => V (p.1,Y p)
  have hZ: Zz0 ℝ ∞ Z := hV.comp (contDiff_fst.prodMk hY)
  let f: ℝ → ℝ := fun r => ‖Zz2 ℝ (n+1) (fun z => Y (r,z)) x‖
  have hf: Zz9 f := ((q80 hY (n+1)).continuous.comp
    (continuous_id.prodMk Zz4)).norm
  have hb (r: ℝ) (hr: r ∈ Icc 0 T): f r ≤ K*(1+H)+K*∫ v in 0..r,f v := by
    have hfun: (fun z => Y (r,z)) = (fun z => z+∫ v in 0..r,Z (v,z)) := funext (heq r hr)
    have hint := (q94 hZ hr.1).of_le (by exact_mod_cast le_top: (n+1:ℕ) ≤ (∞:ℕ∞ω))
    have hder := fun_iteratedFDeriv_add (Zz23: Zz0 ℝ (n+1) (id: E → E)) hint
    have hid := q309 (E:=E) n hn x
    have hzbound (v: ℝ) (hv: v ∈ Icc 0 r) :
        ‖Zz2 ℝ (n+1) (fun z => Z (v,z)) x‖ ≤ K*(1+H+f v) := by
      have hvT: v ∈ Icc 0 T := ⟨hv.1,hv.2.trans hr.2⟩
      have hh := hcomp (fun z => V (v,z)) (fun z => Y (v,z))
        (hV.comp (contDiff_const.prodMk Zz23)) (hY.comp (contDiff_const.prodMk Zz23)) x
        (fun i hi hi' => (hlow v hvT x i hi hi').1)
        (fun i hi hi' => (hlow v hvT x i hi hi').2)
      exact hh.trans (Zz7 (by gcongr; exact htop v hvT x) hK)
    have hzi: Zz9 (fun v => ‖Zz2 ℝ (n+1) (fun z => Z (v,z)) x‖) :=
      ((q80 hZ (n+1)).continuous.comp
        (continuous_id.prodMk Zz4)).norm
    have hi := intervalIntegral.integral_mono_on (μ:=volume) hr.1 (hzi.intervalIntegrable 0 r)
      ((continuous_const.mul ((continuous_const.add Zz4).add hf)).intervalIntegrable 0 r) hzbound
    have hcint: (∫ v in 0..r,K*(1+H+f v))=K*(1+H)*r+K*∫ v in 0..r,f v := by
      simp_rw [mul_add]
      rw [intervalIntegral.integral_add (intervalIntegrable_const) ((hf.intervalIntegrable 0 r).const_mul K),
        intervalIntegral.integral_const,intervalIntegral.integral_const_mul]
      simp only [sub_zero,Zz25]
      ring
    calc
      f r = ‖Zz2 ℝ (n+1) (fun z => ∫ v in 0..r,Z (v,z)) x‖ := by
        dsimp [f]
        rw [hfun]
        have hd: Zz2 ℝ (n+1) (fun z => z+∫ v in 0..r,Z (v,z)) x =
            Zz2 ℝ (n+1) (id: E → E) x+
              Zz2 ℝ (n+1) (fun z => ∫ v in 0..r,Z (v,z)) x := congrFun hder x
        rw [hd,hid,zero_add]
      _  ≤  ∫ v in 0..r,‖Zz2 ℝ (n+1) (fun z => Z (v,z)) x‖ :=
        q349 hZ (n+1) hr.1 x
      _  ≤  K*(1+H)*r+K*∫ v in 0..r,f v := hi.trans_eq hcint
      _  ≤  K*(1+H)+K*∫ v in 0..r,f v := by
        have hh := Zz7 (hr.2.trans hT.2) (Zz27 hK (by linarith: 0≤1+H))
        nlinarith only [hh]
  have hg := q298 hf (Zz27 hK (by linarith)) hK
    (fun r _ => Zz17 _) hb t ht
  exact hg.trans (by
    calc
      K*(1+H)*Real.exp (K*t)  ≤  K*(1+H)*Real.exp K := by
        gcongr
        nlinarith [ht.2.trans hT.2]
      _ = K*Real.exp K*(1+H) := by ring)
end
def j21 (n: ℕ) (T A: ℝ) (E B: Field): Prop :=
  ∀ t∈Icc 0 T,∀ x,∀ i: ℕ,i ≤ n →
    ‖Zz2 ℝ i (fun y => E (t,y)) x‖ ≤ A ∧
    ‖Zz2 ℝ i (fun y => B (t,y)) x‖ ≤ A
private def j404 (w: Vec × (Vec × Vec)): Phase :=
  (w.1,w.2.1+cross w.1 w.2.2)
private lemma q321: Zz0 ℝ ∞ j404 :=
  contDiff_fst.prodMk ((contDiff_fst.comp Zz14).add
    (q63.comp (contDiff_fst.prodMk (contDiff_snd.comp Zz14))))
private def j396 (E B: Vec → Vec) (z: Phase): Vec × (Vec × Vec) :=
  (velocity z.2,(E z.1,B z.1))
private lemma q317 {E B: Vec → Vec}
    (hE: Zz0 ℝ ∞ E) (hB: Zz0 ℝ ∞ B): Zz0 ℝ ∞ (j396 E B) :=
  (q96.comp Zz14).prodMk ((hE.comp Zz12).prodMk (hB.comp Zz12))
private lemma q315 {E B: Vec → Vec}
    (hE: Zz0 ℝ ∞ E) (hB: Zz0 ℝ ∞ B) (i: ℕ) (z: Phase) {C: ℝ}
    (hv: ‖Zz2 ℝ i velocity z.2‖ ≤ C)
    (he: ‖Zz2 ℝ i E z.1‖ ≤ C) (hb: ‖Zz2 ℝ i B z.1‖ ≤ C) :
    ‖Zz2 ℝ i (j396 E B) z‖ ≤ C := by
  apply q350 (q96.comp Zz14)
    ((hE.comp Zz12).prodMk (hB.comp Zz12))
  · exact (q352 velocity q96
      (ContinuousLinearMap.snd ℝ Vec Vec) (ContinuousLinearMap.norm_snd_le ℝ Vec Vec) i z).trans hv
  · apply q350 (hE.comp Zz12) (hB.comp Zz12)
    · exact (q352 E hE
        (ContinuousLinearMap.fst ℝ Vec Vec) (ContinuousLinearMap.norm_fst_le ℝ Vec Vec) i z).trans he
    · exact (q352 B hB
        (ContinuousLinearMap.fst ℝ Vec Vec) (ContinuousLinearMap.norm_fst_le ℝ Vec Vec) i z).trans hb
private lemma q316 {E B: Vec → Vec} {A: ℝ} (hA: 1 ≤ A)
    (he: ∀ x,‖E x‖ ≤ A) (hb: ∀ x,‖B x‖ ≤ A) (z: Phase) :
    j396 E B z∈closedBall (0:Vec × (Vec × Vec)) A := by
  rw [mem_closedBall_zero_iff]
  exact max_le ((q359 z.2).le.trans hA) (max_le (he z.1) (hb z.1))
lemma q319 (n: ℕ) (A: ℝ) (hA: 1 ≤ A) :
    ∃ C: ℝ,0 ≤ C ∧ ∀ (E B: Field),Zz0 ℝ ∞ E → Zz0 ℝ ∞ B →
      ∀ T,j21 n T A E B → ∀ t∈Icc 0 T,∀ z,∀ i: ℕ,i ≤ n →
        ‖Zz2 ℝ i (fun w => j400 E B (t,w)) z‖ ≤ C := by
  have hv (i: Fin (n+1)) := q487 i
  choose V hV hbV using hv
  let D := A+∑ i,V i
  have hAD: A ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => hV i))
  have hVD (i: Fin (n+1)): V i ≤ D :=
    (Finset.single_le_sum (fun j _ => hV j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (zero_le_one.trans hA))
  obtain ⟨C,hC,hcomp⟩ := q13 (U:=Phase) q321
    (isCompact_closedBall (0:Vec × (Vec × Vec)) A) n D (hA.trans hAD)
  refine ⟨C,hC,?_⟩
  intro E B hE hB T hbound t ht z i hi
  have he: Zz0 ℝ ∞ (fun x => E (t,x)) := hE.comp (contDiff_const.prodMk Zz23)
  have hb: Zz0 ℝ ∞ (fun x => B (t,x)) := hB.comp (contDiff_const.prodMk Zz23)
  apply hcomp (j396 (fun x => E (t,x)) (fun x => B (t,x))) (q317 he hb) z
  · apply q316 hA
    · intro x; simpa only [norm_iteratedFDeriv_zero] using (hbound t ht x 0 (Nat.zero_le _)).1
    · intro x; simpa only [norm_iteratedFDeriv_zero] using (hbound t ht x 0 (Nat.zero_le _)).2
  · intro j hj hj'
    exact q315 he hb j z ((hbV ⟨j,by omega⟩ z.2).trans (hVD _))
      ((hbound t ht z.1 j hj').1.trans hAD) ((hbound t ht z.1 j hj').2.trans hAD)
  · exact hi
lemma q318 (n: ℕ) (hn: 1 ≤ n) (A: ℝ) (hA: 1 ≤ A) :
    ∃ C: ℝ,0 ≤ C ∧ ∀ (E B: Field),Zz0 ℝ ∞ E → Zz0 ℝ ∞ B →
      ∀ T,j21 n T A E B → ∀ H: ℝ,0 ≤ H →
      (∀ t∈Icc 0 T,∀ x,‖Zz2 ℝ (n+1) (fun y => E (t,y)) x‖ ≤ H ∧
        ‖Zz2 ℝ (n+1) (fun y => B (t,y)) x‖ ≤ H) →
      ∀ t∈Icc 0 T,∀ z,‖Zz2 ℝ (n+1) (fun w => j400 E B (t,w)) z‖ ≤ C*(1+H) := by
  have hv (i: Fin (n+2)) := q487 i
  choose V hV hbV using hv
  let D := A+∑ i,V i
  have hAD: A ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => hV i))
  have hD: 0 ≤ D := (zero_le_one.trans hA).trans hAD
  have hVD (i: Fin (n+2)): V i ≤ D :=
    (Finset.single_le_sum (fun j _ => hV j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (zero_le_one.trans hA))
  obtain ⟨C,hC,hcomp⟩ := q455 (U:=Phase) q321
    (isCompact_closedBall (0:Vec × (Vec × Vec)) A) n hn D (hA.trans hAD)
  refine ⟨C*(1+D),by positivity,?_⟩
  intro E B hE hB T hbound H hH htop t ht z
  have he: Zz0 ℝ ∞ (fun x => E (t,x)) := hE.comp (contDiff_const.prodMk Zz23)
  have hb: Zz0 ℝ ∞ (fun x => B (t,x)) := hB.comp (contDiff_const.prodMk Zz23)
  have harg := q317 he hb
  have hh := hcomp (j396 (fun x => E (t,x)) (fun x => B (t,x))) harg z
    (q316 hA
      (fun x => by simpa only [norm_iteratedFDeriv_zero] using (hbound t ht x 0 (Nat.zero_le _)).1)
      (fun x => by simpa only [norm_iteratedFDeriv_zero] using (hbound t ht x 0 (Nat.zero_le _)).2) z)
    (fun j hj hj' => q315 he hb j z ((hbV ⟨j,by omega⟩ z.2).trans (hVD _))
      ((hbound t ht z.1 j hj').1.trans hAD) ((hbound t ht z.1 j hj').2.trans hAD))
  have hargtop := q315 he hb (n+1) z
    (((hbV ⟨n+1,by omega⟩ z.2).trans (hVD _)).trans (le_add_of_nonneg_right hH))
    ((htop t ht z.1).1.trans (le_add_of_nonneg_left hD))
    ((htop t ht z.1).2.trans (le_add_of_nonneg_left hD))
  apply hh.trans
  have hi := Zz7 (add_le_add_left hargtop 1) hC
  nlinarith [Zz27 hD hH,Zz27 hC (Zz27 hD hH)]
universe u
variable {E: Type u} [Zz1 E] [Zz6 ℝ E] [ProperSpace E] [CompleteSpace E]
lemma q243 {V Y: ℝ × E → E}
    (hV: Zz0 ℝ ∞ V) (hY: Zz0 ℝ ∞ Y) {T: ℝ} (hT: T∈Icc (0:ℝ) 1)
    {A: ℝ} (hA: 0 ≤ A)
    (heq: ∀ t∈Icc 0 T,∀ x,Y (t,x)=x+∫ r in 0..t,V (r,Y (r,x)))
    (hbound: ∀ t∈Icc 0 T,∀ x,‖fderiv ℝ (fun z => V (t,z)) (Y (t,x))‖ ≤ A)
    {t: ℝ} (ht: t∈Icc 0 T) (x: E) :
    ‖Zz2 ℝ 1 (fun z => Y (t,z)) x‖ ≤ Real.exp A := by
  let Z: ℝ × E → E := fun p => V (p.1,Y p)
  have hZ: Zz0 ℝ ∞ Z := hV.comp (contDiff_fst.prodMk hY)
  let f: ℝ → ℝ := fun r => ‖Zz2 ℝ 1 (fun z => Y (r,z)) x‖
  have hf: Zz9 f := ((q80 hY 1).continuous.comp
    (continuous_id.prodMk Zz4)).norm
  have hb (r: ℝ) (hr: r∈Icc 0 T): f r ≤ 1+A*∫ v in 0..r,f v := by
    have hfun: (fun z => Y (r,z))=(fun z => z+∫ v in 0..r,Z (v,z)) := funext (heq r hr)
    have hint := (q94 hZ hr.1).of_le (by simp: (1:ℕ∞ω) ≤ ∞)
    have hder: Zz2 ℝ 1 (fun z => z+∫ v in 0..r,Z (v,z)) x =
        Zz2 ℝ 1 (id: E → E) x+Zz2 ℝ 1 (fun z => ∫ v in 0..r,Z (v,z)) x :=
      congrFun (fun_iteratedFDeriv_add (Zz23: Zz0 ℝ 1 (id: E → E)) hint) x
    have hzi: Zz9 (fun v => ‖Zz2 ℝ 1 (fun z => Z (v,z)) x‖) :=
      ((q80 hZ 1).continuous.comp (continuous_id.prodMk Zz4)).norm
    have hg (v: ℝ) (hv: v∈Icc 0 r): ‖Zz2 ℝ 1 (fun z => Z (v,z)) x‖ ≤ A*f v := by
      dsimp [Z,f]
      simp only [norm_iteratedFDeriv_one]
      have he: (fun z => V (v,Y (v,z)))=(fun z => V (v,z)) ∘ (fun z => Y (v,z)) := rfl
      have hvD: Differentiable ℝ (fun z => V (v,z)) :=
        (hV.comp (contDiff_const.prodMk Zz23)).differentiable (by simp)
      have hyD: Differentiable ℝ (fun z => Y (v,z)) :=
        (hY.comp (contDiff_const.prodMk Zz23)).differentiable (by simp)
      rw [he,fderiv_comp x (hvD _) (hyD _)]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (Zz26 (hbound v ⟨hv.1,hv.2.trans hr.2⟩ x) (Zz17 _))
    have hi := intervalIntegral.integral_mono_on (μ:=volume) hr.1 (hzi.intervalIntegrable 0 r)
      ((continuous_const.mul hf).intervalIntegrable 0 r) hg
    calc
      f r = ‖Zz2 ℝ 1 (fun z => z+∫ v in 0..r,Z (v,z)) x‖ := by dsimp [f]; rw [hfun]
      _ ≤ ‖Zz2 ℝ 1 (id: E → E) x‖+
          ‖Zz2 ℝ 1 (fun z => ∫ v in 0..r,Z (v,z)) x‖ := by rw [hder]; exact norm_add_le _ _
      _ ≤ 1+∫ v in 0..r,‖Zz2 ℝ 1 (fun z => Z (v,z)) x‖ := by
        apply add_le_add
        · simp only [norm_iteratedFDeriv_one,fderiv_id]; exact ContinuousLinearMap.norm_id_le
        · exact q349 hZ 1 hr.1 x
      _ ≤ 1+A*∫ v in 0..r,f v := by
        have hi': (∫ v in 0..r,‖Zz2 ℝ 1 (fun z => Z (v,z)) x‖) ≤ A*∫ v in 0..r,f v := by
          simpa only [Pi.mul_apply,intervalIntegral.integral_const_mul] using hi
        exact add_le_add le_rfl hi'
  have hh := q298 hf zero_le_one hA (fun r _ => Zz17 _) hb t ht
  apply hh.trans
  simp only [one_mul]
  apply Real.exp_le_exp.mpr
  exact (Zz7 (ht.2.trans hT.2) hA).trans_eq (mul_one _)
lemma q242 (n: ℕ) (A: ℝ) (hA: 1 ≤ A) :
    ∃ C: ℝ,0 ≤ C ∧ ∀ (V Y: ℝ × E → E),Zz0 ℝ ∞ V → Zz0 ℝ ∞ Y →
      ∀ T∈Icc (0:ℝ) 1,
      (∀ t∈Icc 0 T,∀ x,Y (t,x)=x+∫ r in 0..t,V (r,Y (r,x))) →
      (∀ t∈Icc 0 T,∀ x,∀ i: ℕ,1 ≤ i → i ≤ n →
        ‖Zz2 ℝ i (fun z => V (t,z)) (Y (t,x))‖ ≤ A) →
      ∀ t∈Icc 0 T,∀ x,∀ i: ℕ,1 ≤ i → i ≤ n →
        ‖Zz2 ℝ i (fun z => Y (t,z)) x‖ ≤ C := by
  induction n with
  | zero => exact ⟨0,le_rfl,fun V Y hV hY T hT heq hb t ht x i hi hin => by omega⟩
  | succ n ih =>
    by_cases hn: n=0
    · subst n
      refine ⟨Real.exp A,(Real.exp_pos _).le,?_⟩
      intro V Y hV hY T hT heq hb t ht x i hi hi'
      have he: i=1 := by omega
      subst i
      exact q243 hV hY hT (zero_le_one.trans hA) heq
        (fun r hr z => by simpa only [norm_iteratedFDeriv_one] using hb r hr z 1 le_rfl le_rfl) ht x
    · obtain ⟨D,hD,hd⟩ := ih
      obtain ⟨C,hC,hhigh⟩ := q456 (E:=E) n (by omega) (max A D) (hA.trans (le_max_left _ _))
      refine ⟨max D (C*(1+A)),le_max_of_le_left hD,?_⟩
      intro V Y hV hY T hT heq hb t ht x i hi hi'
      have hy := hd V Y hV hY T hT heq (fun r hr z j hj hj' => hb r hr z j hj (by omega))
      by_cases hin: i ≤ n
      · exact (hy t ht x i hi hin).trans (le_max_left _ _)
      · have he: i=n+1 := by omega
        subst i
        exact (hhigh V Y hV hY T hT A (zero_le_one.trans hA) heq
          (fun r hr z j hj hj' => ⟨(hb r hr z j hj (by omega)).trans (le_max_left _ _),
            (hy r hr z j hj hj').trans (Zz22 _ _)⟩)
          (fun r hr z => hb r hr z (n+1) (by omega) le_rfl) t ht x).trans (Zz22 _ _)
end RVM
end
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
lemma j19.reversePath_smooth {E B: Field} (F: j19 E B) (t: ℝ) :
    Zz0 ℝ ∞ (fun p: ℝ × Phase => F.reversePath t p.2 p.1) := by
  exact F.smooth_forward.comp ((contDiff_const.sub Zz12).prodMk
    (F.smooth_backward.comp (contDiff_const.prodMk Zz14)))
lemma j19.reversePath_integral {E B: Field} (F: j19 E B)
    (hE: Zz0 ℝ ∞ E) (hB: Zz0 ℝ ∞ B) (t u: ℝ) (z: Phase) :
    F.reversePath t z u=z+∫ r in 0..u,-j400 E B (t-r,F.reversePath t z r) := by
  have hc: Zz9 (fun r => -j400 E B (t-r,F.reversePath t z r)) :=
    ((q82 hE hB).continuous.comp ((continuous_const.sub Zz20).prodMk
      ((F.reversePath_smooth t).continuous.comp (continuous_id.prodMk Zz4)))).neg
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => F.reversePath_deriv t r z)
    (hc.intervalIntegrable 0 u)
  rw [F.reversePath_zero] at hh
  rw [hh]
  abel
lemma j19.reversePath_derivatives_bound (n: ℕ) (A: ℝ) (hA: 1 ≤ A) :
    ∃ C: ℝ,0 ≤ C ∧ ∀ (E B: Field),Zz0 ℝ ∞ E → Zz0 ℝ ∞ B →
      ∀ (F: j19 E B) (T: ℝ),T∈Icc (0:ℝ) 1 → j21 n T A E B →
      ∀ t∈Icc 0 T,∀ u∈Icc 0 t,∀ z,∀ i: ℕ,1 ≤ i → i ≤ n →
        ‖Zz2 ℝ i (fun w => F.reversePath t w u) z‖ ≤ C := by
  obtain ⟨L,hL,hLor⟩ := q319 n A hA
  obtain ⟨C,hC,hflow⟩ := q242 (E:=Phase) n (max 1 L) (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro E B hE hB F T hT hbound t ht u hu z i hi hi'
  let V: ℝ × Phase → Phase := fun p => -j400 E B (t-p.1,p.2)
  let Y: ℝ × Phase → Phase := fun p => F.reversePath t p.2 p.1
  have hV: Zz0 ℝ ∞ V := ((q82 hE hB).comp
    ((contDiff_const.sub Zz12).prodMk Zz14)).neg
  have hY: Zz0 ℝ ∞ Y := F.reversePath_smooth t
  apply hflow V Y hV hY t ⟨ht.1,ht.2.trans hT.2⟩
    (fun r hr x => F.reversePath_integral hE hB t r x) ?_ u hu z i hi hi'
  intro r hr x j hj hj'
  dsimp only [V]
  rw [show (fun z => -j400 E B (t-r,z)) = -(fun z => j400 E B (t-r,z)) from rfl,
      iteratedFDeriv_neg_apply,norm_neg]
  exact (hLor E B hE hB T hbound (t-r) ⟨by linarith [hr.2],by linarith [hr.1,ht.2]⟩ _ j hj').trans
    (Zz22 _ _)
lemma j19.backward_derivative_tame (n: ℕ) (hn: 1 ≤ n) (A: ℝ) (hA: 1 ≤ A) :
    ∃ C: ℝ,0 ≤ C ∧ ∀ (E B: Field),Zz0 ℝ ∞ E → Zz0 ℝ ∞ B →
      ∀ (F: j19 E B) (T: ℝ),T∈Icc (0:ℝ) 1 → j21 n T A E B →
      ∀ H: ℝ,0 ≤ H →
      (∀ t∈Icc 0 T,∀ x,‖Zz2 ℝ (n+1) (fun y => E (t,y)) x‖ ≤ H ∧
        ‖Zz2 ℝ (n+1) (fun y => B (t,y)) x‖ ≤ H) →
      ∀ t∈Icc 0 T,∀ z,‖Zz2 ℝ (n+1) (fun w => F.backward (t,w)) z‖ ≤ C*(1+H) := by
  obtain ⟨L,hL,hLor⟩ := q319 n A hA
  obtain ⟨D,hD,hlow⟩ := j19.reversePath_derivatives_bound n A hA
  obtain ⟨K,hK,hhigh⟩ := q318 n hn A hA
  obtain ⟨C,hC,hflow⟩ := q456 (E:=Phase) n hn (1+L+D) (by linarith)
  refine ⟨C*(1+K),by positivity,?_⟩
  intro E B hE hB F T hT hbound H hH htop t ht z
  let V: ℝ × Phase → Phase := fun p => -j400 E B (t-p.1,p.2)
  let Y: ℝ × Phase → Phase := fun p => F.reversePath t p.2 p.1
  have hV: Zz0 ℝ ∞ V := ((q82 hE hB).comp
    ((contDiff_const.sub Zz12).prodMk Zz14)).neg
  have hY: Zz0 ℝ ∞ Y := F.reversePath_smooth t
  have hh := hflow V Y hV hY t ⟨ht.1,ht.2.trans hT.2⟩ (K*(1+H)) (by positivity)
    (fun r hr x => F.reversePath_integral hE hB t r x)
    (by
      intro r hr x j hj hj'
      refine ⟨?_,?_⟩
      · dsimp only [V]
        rw [show (fun z => -j400 E B (t-r,z)) = -(fun z => j400 E B (t-r,z)) from rfl,
      iteratedFDeriv_neg_apply,norm_neg]
        exact (hLor E B hE hB T hbound (t-r) ⟨by linarith [hr.2],by linarith [hr.1,ht.2]⟩ _ j hj').trans (by linarith)
      · exact (hlow E B hE hB F T hT hbound t ht r hr x j hj hj').trans (by linarith))
    (by
      intro r hr x
      dsimp only [V]
      rw [show (fun z => -j400 E B (t-r,z)) = -(fun z => j400 E B (t-r,z)) from rfl,
      iteratedFDeriv_neg_apply,norm_neg]
      exact hhigh E B hE hB T hbound H hH htop (t-r) ⟨by linarith [hr.2],by linarith [hr.1,ht.2]⟩ _)
    t ⟨ht.1,le_rfl⟩ z
  have hrep: (fun w => Y (t,w))=(fun w => F.backward (t,w)) := by funext w; exact F.reversePath_end t w
  rw [hrep] at hh
  exact hh.trans (by nlinarith [Zz27 hC hH])
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
lemma q409 {U W: Type*} [Zz1 U] [Zz6 ℝ U]
    [Zz1 W] [Zz6 ℝ W] {f: U → W}
    (hf: Zz0 ℝ ∞ f) (hc: Zz16 f) (n: ℕ) :
    ∃ C: ℝ,0 ≤ C ∧ ∀ i: ℕ,i ≤ n → ∀ x,‖Zz2 ℝ i f x‖ ≤ C := by
  have hb (i: Fin (n+1)): ∃ C: ℝ,0 ≤ C ∧ ∀ x,‖Zz2 ℝ i f x‖ ≤ C := by
    obtain ⟨C,hC⟩ := (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hc.iteratedFDeriv (i:ℕ))
    exact ⟨max C 0,Zz22 _ _,fun x => (hC x).trans (le_max_left _ _)⟩
  choose C hC hbound using hb
  refine ⟨∑ i,C i,Finset.sum_nonneg (fun i _ => hC i),?_⟩
  intro i hi x
  exact (hbound ⟨i,by omega⟩ x).trans (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ _))
lemma q351 {f: Phase → ℝ} (hf: Zz0 ℝ ∞ f)
    (n: ℕ) (x v: Vec) :
    ‖Zz2 ℝ n (fun y => f (y,v)) x‖ ≤ ‖Zz2 ℝ n f (x,v)‖ := by
  let g: Phase → ℝ := fun z => f (z+(0,v))
  have hg: Zz0 ℝ ∞ g := hf.comp (contDiff_id.add Zz5)
  have hh := q352 g hg (ContinuousLinearMap.inl ℝ Vec Vec)
    (by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro w
      simp only [ContinuousLinearMap.inl_apply,Prod.norm_mk,norm_zero,max_eq_left (Zz17 w),one_mul]
      exact le_rfl) n x
  simpa only [g,Function.comp_def,ContinuousLinearMap.inl_apply,iteratedFDeriv_comp_add_right,
    Prod.mk_add_mk,add_zero,zero_add] using hh
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
section
def j529 (δ x: ℝ): ℝ := Real.smoothTransition (2*x/δ-1)/x
lemma q408 {δ: ℝ} (hδ: 0 < δ): Zz0 ℝ ∞ (j529 δ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx: x=0
  · subst x
    apply contDiffAt_const.congr_of_eventuallyEq (f:=fun _: ℝ => (0:ℝ))
    have hne: ∀ᶠ y: ℝ in 𝓝 0,y<δ/2 := Iio_mem_nhds (by positivity)
    filter_upwards [hne] with y hy
    dsimp only [j529]
    rw [Real.smoothTransition.zero_of_nonpos,zero_div]
    apply sub_nonpos.mpr
    exact (div_le_iff₀ hδ).2 (by linarith)
  · exact (Real.smoothTransition.contDiff.contDiffAt.comp x
      ((contDiffAt_const.mul contDiffAt_id).div_const δ |>.sub contDiffAt_const)).div contDiffAt_id hx
lemma q407 {δ x: ℝ} (hδ: 0 < δ) (hx: δ ≤ x) :
    j529 δ x=x⁻¹ := by
  unfold j529
  rw [Real.smoothTransition.one_of_one_le,one_div]
  apply le_sub_iff_add_le.mpr
  exact (le_div_iff₀ hδ).2 (by linarith)
lemma q477 (P: ℝ): ∃ δ: ℝ,0 < δ ∧ ∀ n v: Vec,
    ‖n‖=1 → ‖v‖ ≤ P → δ ≤ 1-dot n (velocity v) := by
  let K: Set (Vec × Vec) := sphere (0:Vec) 1 ×ˢ closedBall (0:Vec) P
  have hK: IsCompact K := (isCompact_sphere _ _).prod (isCompact_closedBall _ _)
  let D: Vec × Vec → ℝ := fun p => 1-dot p.1 (velocity p.2)
  have hD: Zz9 D := continuous_const.sub
    ((q66 (k:=∞)).continuous.comp (continuous_fst.prodMk ((q96 (k:=∞)).continuous.comp Zz18)))
  have hp (p: Vec × Vec) (hp: p∈K): 0<D p :=
    q38 p.2 p.1 (by simpa only [mem_sphere,dist_zero_right] using hp.1)
  have hi: Zz19 (fun p => (D p)⁻¹) K := hD.continuousOn.inv₀ (fun p hp' => (hp p hp').ne')
  obtain ⟨C,hC⟩ := (hK.image_of_continuousOn hi).isBounded.exists_norm_le
  refine ⟨(1+max C 0)⁻¹,by positivity,?_⟩
  intro n v hn hv
  have hm: (n,v)∈K := ⟨by simpa only [mem_sphere,dist_zero_right] using hn,
    by simpa only [mem_closedBall_zero_iff] using hv⟩
  have hpos := hp (n,v) hm
  have hb := hC _ ⟨(n,v),hm,rfl⟩
  rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos)] at hb
  exact (inv_le_comm₀ (by positivity) hpos).2 (hb.trans (by linarith [le_max_left C 0]))
def j526 (δ: ℝ) (p: (ℝ × Vec × Vec) × (ℝ × Vec × Vec)): Vec :=
  let r := p.1.1
  let n := p.1.2.1
  let u := velocity p.1.2.2
  let b := fderiv ℝ velocity p.1.2.2 (p.2.2.1+cross u p.2.2.2)
  let D := 1-dot n u
  let R := (j529 δ D)^3
  (p.2.1*D) • (((1-dot u u)*R) • (n-u)+(r*R) • ((dot n b) • (n-u)-D • b))
lemma q406 {δ: ℝ} (hδ: 0 < δ) :
    Zz0 ℝ ∞ (j526 δ) := by
  let v: ((ℝ × Vec × Vec) × (ℝ × Vec × Vec)) → Vec := fun p => p.1.2.2
  have hv: Zz0 ℝ ∞ v := contDiff_fst.snd.snd
  have hu: Zz0 ℝ ∞ (fun p => velocity (v p)) := q96.comp hv
  have hn: Zz0 ℝ ∞ (fun p: (ℝ × Vec × Vec) × (ℝ × Vec × Vec) => p.1.2.1) := contDiff_fst.snd.fst
  have hb: Zz0 ℝ ∞ (fun p => fderiv ℝ velocity (v p)
      (p.2.2.1+cross (velocity (v p)) p.2.2.2)) :=
    (((q96 (k:=∞)).fderiv_right (by simp)).comp hv).clm_apply
      (contDiff_snd.snd.fst.add (q63.comp (hu.prodMk contDiff_snd.snd.snd)))
  have hD: Zz0 ℝ ∞ (fun p => 1-dot p.1.2.1 (velocity (v p))) :=
    contDiff_const.sub (q66.comp (hn.prodMk hu))
  have hR := ((q408 hδ).comp hD).pow 3
  exact (contDiff_snd.fst.mul hD).smul
    ((((contDiff_const.sub (q66.comp (hu.prodMk hu))).mul hR).smul (hn.sub hu)).add
      ((contDiff_fst.fst.mul hR).smul
        (((q66.comp (hn.prodMk hb)).smul (hn.sub hu)).sub (hD.smul hb))))
lemma q405 {δ: ℝ} (hδ: 0 < δ)
    (p: (ℝ × Vec × Vec) × (ℝ × Vec × Vec)) (hp: δ ≤ 1-dot p.1.2.1 (velocity p.1.2.2)) :
    j526 δ p=j456 p := by
  simp only [j526,q407 hδ hp,j456,
    j454,div_eq_mul_inv,inv_pow]
lemma q479 (k: ℕ) (hk: 1 ≤ k) (P A: ℝ) (hA: 1 ≤ A) :
    ∃ C: ℝ,0 ≤ C ∧ ∀ r∈Icc (0:ℝ) 1,∀ n: Vec,‖n‖=1 → ∀ v: Vec,‖v‖ ≤ P →
      ∀ (f: Vec → ℝ) (E B: Vec → Vec),Zz0 ℝ ∞ f → Zz0 ℝ ∞ E → Zz0 ℝ ∞ B →
      ∀ x,(∀ i: ℕ,i ≤ k → ‖Zz2 ℝ i f x‖ ≤ A ∧
        ‖Zz2 ℝ i E x‖ ≤ A ∧ ‖Zz2 ℝ i B x‖ ≤ A) →
      ∀ H: ℝ,0 ≤ H → ‖Zz2 ℝ (k+1) f x‖ ≤ H →
        ‖Zz2 ℝ (k+1) E x‖ ≤ H → ‖Zz2 ℝ (k+1) B x‖ ≤ H →
      ‖Zz2 ℝ (k+1) (fun y => j456 ((r,n,v),(f y,E y,B y))) x‖ ≤ C*(1+H) := by
  obtain ⟨δ,hδ,hden⟩ := q477 P
  let K: Set ((ℝ × Vec × Vec) × (ℝ × Vec × Vec)) :=
    (Icc (0:ℝ) 1 ×ˢ sphere (0:Vec) 1 ×ˢ closedBall (0:Vec) P) ×ˢ closedBall 0 A
  have hK: IsCompact K := (isCompact_Icc.prod ((isCompact_sphere _ _).prod
    (isCompact_closedBall _ _))).prod (isCompact_closedBall _ _)
  obtain ⟨C,hC,hcomp⟩ := q455 (U:=Vec) (q406 hδ) hK k hk A hA
  refine ⟨C,hC,?_⟩
  intro r hr n hn v hv f E B hf hE hB x hlow H hH hft hEt hBt
  let a: Vec → (ℝ × Vec × Vec) × (ℝ × Vec × Vec) := fun y => ((r,n,v),(f y,E y,B y))
  have ha: Zz0 ℝ ∞ a := contDiff_const.prodMk (hf.prodMk (hE.prodMk hB))
  have harg (i: ℕ) (hi: 1 ≤ i) {D: ℝ} (hD: 0 ≤ D)
      (hfD: ‖Zz2 ℝ i f x‖ ≤ D) (hED: ‖Zz2 ℝ i E x‖ ≤ D)
      (hBD: ‖Zz2 ℝ i B x‖ ≤ D): ‖Zz2 ℝ i a x‖ ≤ D := by
    apply q350 Zz5 (hf.prodMk (hE.prodMk hB))
    · simpa only [iteratedFDeriv_const_of_ne (by omega: i≠0),Pi.zero_apply,norm_zero] using hD
    · exact q350 hf (hE.prodMk hB) i x hfD
        (q350 hE hB i x hED hBD)
  have hx: a x∈K := by
    refine ⟨⟨hr,by simpa only [mem_sphere,dist_zero_right] using hn,
      by simpa only [mem_closedBall_zero_iff] using hv⟩,?_⟩
    rw [mem_closedBall_zero_iff]
    exact max_le (by simpa only [norm_iteratedFDeriv_zero] using (hlow 0 (Nat.zero_le _)).1)
      (max_le (by simpa only [norm_iteratedFDeriv_zero] using (hlow 0 (Nat.zero_le _)).2.1)
        (by simpa only [norm_iteratedFDeriv_zero] using (hlow 0 (Nat.zero_le _)).2.2))
  have hh := hcomp a ha x hx (fun i hi hi' =>
    harg i hi (zero_le_one.trans hA) (hlow i hi').1 (hlow i hi').2.1 (hlow i hi').2.2)
  have he: j526 δ ∘ a =
      (fun y => j456 ((r,n,v),(f y,E y,B y))) := by
    funext y
    exact q405 hδ (a y) (hden n v hn hv)
  rw [he] at hh
  exact hh.trans (Zz7 (by linarith [harg (k+1) (by omega) hH hft hEt hBt]) hC)
local instance {X: Type*} [MeasureSpace X] (p: X → Prop): MeasureSpace (Subtype p) := Measure.Subtype.measureSpace
variable (t P: ℝ)
local instance: CompactSpace Sphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
local instance: CompactSpace (Icc (0:ℝ) t) := isCompact_iff_compactSpace.mp isCompact_Icc
local instance: CompactSpace (closedBall (0:Vec) P) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
local instance: IsFiniteMeasure (volume: Measure (Icc (0:ℝ) t)) := ⟨by
  rw [Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
  exact isCompact_Icc.measure_lt_top⟩
local instance: IsFiniteMeasure (volume: Measure (closedBall (0:Vec) P)) := ⟨by
  rw [Measure.Subtype.volume_univ measurableSet_closedBall.nullMeasurableSet]
  exact (isCompact_closedBall _ _).measure_lt_top⟩
abbrev j4 := Sphere × Icc (0:ℝ) t × closedBall (0:Vec) P
abbrev j68: Measure (j4 t P) := j575.prod (volume.prod volume)
def j49 (G: (ℝ × Vec × Vec) × Vec → Vec) (x: Vec): Vec :=
  ∫ p: j4 t P,G (((p.2.1:ℝ),(p.1:Vec),(p.2.2:Vec)),x) ∂j68 t P
lemma q20 (G: (ℝ × Vec × Vec) × Vec → Vec)
    (hG: Zz9 G) (x: Vec) :
    j49 t P G x = ∫ n: Sphere,∫ r in Icc (0:ℝ) t,
      ∫ v in closedBall (0:Vec) P,G ((r,n.1,v),x) ∂volume ∂volume ∂j575 := by
  have hcont: Zz9 (fun p: j4 t P => G (((p.2.1:ℝ),(p.1:Vec),(p.2.2:Vec)),x)) :=
    hG.comp (((continuous_subtype_val.comp (continuous_fst.comp Zz18)).prodMk
      ((continuous_subtype_val.comp Zz13).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp Zz18)))).prodMk Zz4)
  unfold j49 j68
  rw [integral_prod _ (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  apply integral_congr_ae
  exact ae_of_all _ (fun n => by
    have hc: Zz9 (fun p: Icc (0:ℝ) t × closedBall (0:Vec) P => G (((p.1:ℝ),n.1,(p.2:Vec)),x)) :=
      hG.comp (((continuous_subtype_val.comp Zz13).prodMk
        (continuous_const.prodMk (continuous_subtype_val.comp Zz18))).prodMk Zz4)
    try dsimp only at *
    rw [integral_prod _ (μ:=volume) (ν:=volume) (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    dsimp only
    have hv (r: ℝ): (∫ v: closedBall (0:Vec) P,G ((r,n.1,(v:Vec)),x)) =
        ∫ v in closedBall (0:Vec) P,G ((r,n.1,v),x) :=
      integral_subtype measurableSet_closedBall (fun v => G ((r,n.1,v),x))
    simp_rw [hv]
    exact integral_subtype measurableSet_Icc (fun r => ∫ v in closedBall (0:Vec) P,G ((r,n.1,v),x)))
lemma q21 (G: (ℝ × Vec × Vec) × Vec → Vec)
    (hG: Zz0 ℝ ∞ G): Zz0 ℝ ∞ (j49 t P G) := by
  apply q74
  exact j18.ofJoint hG
    ((continuous_subtype_val.comp (continuous_fst.comp Zz18)).prodMk
      ((continuous_subtype_val.comp Zz13).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp Zz18))))
lemma q19 (G: (ℝ × Vec × Vec) × Vec → Vec)
    (hG: Zz0 ℝ ∞ G) (n: ℕ) (H: ℝ → ℝ) (hH: Zz9 H)
    (hb: ∀ r∈Icc (0:ℝ) t,∀ a: Vec,‖a‖=1 → ∀ v: Vec,‖v‖≤P →
      ∀ x,‖Zz2 ℝ n (fun y => G ((r,a,v),y)) x‖ ≤ H r) (x: Vec) :
    ‖Zz2 ℝ n (j49 t P G) x‖ ≤
      (4*Real.pi)*volume.real (closedBall (0:Vec) P)*(∫ r in Icc (0:ℝ) t,H r) := by
  have hfamily: j18 (fun p: j4 t P => fun x =>
      G (((p.2.1:ℝ),(p.1:Vec),(p.2.2:Vec)),x)) :=
    j18.ofJoint hG
      ((continuous_subtype_val.comp (continuous_fst.comp Zz18)).prodMk
        ((continuous_subtype_val.comp Zz13).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp Zz18))))
  have hj := q348 (j68 t P) n hfamily x
  have hD: Zz9 (fun p: j4 t P =>
      ‖Zz2 ℝ n (fun y => G (((p.2.1:ℝ),(p.1:Vec),(p.2.2:Vec)),y)) x‖) :=
    ((hfamily.2 n).comp (continuous_const.prodMk Zz20)).norm
  have hhc: Zz9 (fun p: j4 t P => H (p.2.1:ℝ)) :=
    hH.comp (continuous_subtype_val.comp (continuous_fst.comp Zz18))
  refine hj.trans ((integral_mono (hD.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hhc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (fun p =>
      hb _ p.2.1.2 _ (sphere_norm p.1) _ (mem_closedBall_zero_iff.mp p.2.2.2) x)).trans_eq ?_)
  unfold j68
  rw [integral_prod _ (hhc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have he: (∫ p: Icc (0:ℝ) t × closedBall (0:Vec) P,H (p.1:ℝ) ∂volume.prod volume) =
      volume.real (closedBall (0:Vec) P)*(∫ r in Icc (0:ℝ) t,H r) := by
    have hc: Zz9 (fun p: Icc (0:ℝ) t × closedBall (0:Vec) P => H (p.1:ℝ)) :=
      hH.comp (continuous_subtype_val.comp Zz13)
    try dsimp only at *
    rw [integral_prod _ (μ:=volume) (ν:=volume) (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    dsimp only
    simp_rw [integral_const,Zz25]
    rw [integral_const_mul,integral_subtype measurableSet_Icc H]
    congr 1
    exact congrArg ENNReal.toReal (Measure.Subtype.volume_univ measurableSet_closedBall.nullMeasurableSet)
  dsimp only
  simp_rw [he,integral_const,Zz25,sphere_area]
  ring
end
def j458 (δ: ℝ) (s: Solution) (t: ℝ)
    (p: (ℝ × Vec × Vec) × Vec): Vec :=
  j526 δ (p.1,
    (s.f (t-p.1.1,(p.2-p.1.1 • p.1.2.1,p.1.2.2)),
      s.E (t-p.1.1,p.2-p.1.1 • p.1.2.1),s.B (t-p.1.1,p.2-p.1.1 • p.1.2.1)))
lemma q362 {δ: ℝ} (hδ: 0<δ) {s: Solution}
    (hf: Zz0 ℝ ∞ s.f) (hE: Zz0 ℝ ∞ s.E) (hB: Zz0 ℝ ∞ s.B) (t: ℝ) :
    Zz0 ℝ ∞ (j458 δ s t) := by
  have hr: Zz0 ℝ ∞ (fun p: (ℝ × Vec × Vec) × Vec => p.1.1) := contDiff_fst.fst
  have hn: Zz0 ℝ ∞ (fun p: (ℝ × Vec × Vec) × Vec => p.1.2.1) := contDiff_fst.snd.fst
  have hv: Zz0 ℝ ∞ (fun p: (ℝ × Vec × Vec) × Vec => p.1.2.2) := contDiff_fst.snd.snd
  have hx := contDiff_snd.sub (hr.smul hn)
  have htime := (Zz5 (c:=t)).sub hr
  exact (q406 hδ).comp (contDiff_fst.prodMk
    ((hf.comp (htime.prodMk (hx.prodMk hv))).prodMk
      ((hE.comp (htime.prodMk hx)).prodMk (hB.comp (htime.prodMk hx)))))
lemma q381 {s: Solution} {t P δ r: ℝ}
    (hδ: 0<δ) (hr: 0<r) (hrt: r≤t)
    (hden: ∀ a v: Vec,‖a‖=1 → ‖v‖≤P → δ≤1-dot a (velocity v))
    (hsupport: ∀ u∈Icc (0:ℝ) t,∀ y v,P<‖v‖ → s.f (u,(y,v))=0)
    (x: Vec) (n: Sphere) :
    r^2 • j491 s t x (x-r • n.1) =
      ∫ v in closedBall (0:Vec) P,j458 δ s t ((r,n.1,v),x) := by
  rw [j491,q37 x n hr,q33 x n hr,
    ← integral_smul]
  have hrest: (∫ v in closedBall (0:Vec) P,
      r^2 • ((s.f (t-r,(x-r • n.1,v))*(1-dot n.1 (velocity v))) •
        j472 r n.1 (velocity v)
          (fderiv ℝ velocity v (s.E (t-r,x-r • n.1)+cross (velocity v) (s.B (t-r,x-r • n.1)))))) =
      ∫ v: Vec,r^2 • ((s.f (t-r,(x-r • n.1,v))*(1-dot n.1 (velocity v))) •
        j472 r n.1 (velocity v)
          (fderiv ℝ velocity v (s.E (t-r,x-r • n.1)+cross (velocity v) (s.B (t-r,x-r • n.1))))) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro v hv
    rw [hsupport (t-r) ⟨by linarith,by linarith⟩ _ v
      (by simpa only [mem_closedBall_zero_iff,not_le] using hv),zero_mul,zero_smul,smul_zero]
  rw [← hrest]
  apply setIntegral_congr_fun measurableSet_closedBall
  intro v hv
  dsimp only [j458]
  rw [q405 hδ _ (hden n.1 v (sphere_norm n) (mem_closedBall_zero_iff.mp hv)),
    q361 hr.ne']
lemma q380 {s: Solution} (hf: Zz0 ℝ ∞ s.f)
    (hE: Zz0 ℝ ∞ s.E) (hB: Zz0 ℝ ∞ s.B) (hc: CompactOnFiniteHorizons s)
    {t P δ: ℝ} (ht: 0≤t) (hδ: 0<δ)
    (hden: ∀ a v: Vec,‖a‖=1 → ‖v‖≤P → δ≤1-dot a (velocity v))
    (hsupport: ∀ r∈Icc (0:ℝ) t,∀ x v,P<‖v‖ → s.f (r,(x,v))=0) :
    (fun x => ∫ z in ball (0:Vec) t,j491 s t x (x+z)) =
      j49 t P (j458 δ s t) := by
  funext x
  rw [q293 (q279
    (hf.of_le (by simp)).contDiffOn (hE.of_le (by simp)).contDiffOn
    (hB.of_le (by simp)).contDiffOn hc ht le_rfl x),
    q20 t P _ (q362 hδ hf hE hB t).continuous]
  apply integral_congr_ae
  exact ae_of_all _ (fun n => by
    dsimp only
    rw [integral_Icc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    have he: x+-(r • n.1)=x-r • n.1 := by module
    dsimp only
    rw [he]
    exact q381 hδ hr.1 hr.2.le hden hsupport x n)
lemma q123 (a: Vec): ‖crossCLM a‖≤‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Zz17 a)
  exact q341 a
lemma q385 {s: Solution} (hf: Zz0 ℝ ∞ s.f)
    (hE: Zz0 ℝ ∞ s.E) (hB: Zz0 ℝ ∞ s.B) (hc: CompactOnFiniteHorizons s)
    {t P δ: ℝ} (ht: 0≤t) (hδ: 0<δ)
    (hden: ∀ a v: Vec,‖a‖=1 → ‖v‖≤P → δ≤1-dot a (velocity v))
    (hsupport: ∀ r∈Icc (0:ℝ) t,∀ x v,P<‖v‖ → s.f (r,(x,v))=0) :
    (fun x => ∫ z in ball (0:Vec) t,j500 s t x (x+z)) =
      j49 t P (fun p => cross p.1.2.1 (j458 δ s t p)) := by
  have hG := q362 hδ hf hE hB t
  have hGB: Zz0 ℝ ∞ (fun p: (ℝ × Vec × Vec) × Vec =>
      cross p.1.2.1 (j458 δ s t p)) := q63.comp (contDiff_fst.snd.fst.prodMk hG)
  funext x
  rw [q293 (q280
    (hf.of_le (by simp)).contDiffOn (hE.of_le (by simp)).contDiffOn
    (hB.of_le (by simp)).contDiffOn hc ht le_rfl x),q20 t P _ hGB.continuous]
  apply integral_congr_ae
  exact ae_of_all _ (fun n => by
    dsimp only
    rw [integral_Icc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    have he: x+-(r • n.1)=x-r • n.1 := by module
    dsimp only
    rw [he,j500,q33 x n hr.1,←q126,
      q381 hδ hr.1 hr.2.le hden hsupport x n]
    have hint: IntegrableOn (fun v: Vec => j458 δ s t ((r,n.1,v),x))
        (closedBall (0:Vec) P) :=
      (hG.continuous.comp ((continuous_const.prodMk (continuous_const.prodMk Zz20)).prodMk
        Zz4)).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    exact ((crossCLM n.1).integral_comp_comm hint).symm)
def j13 (n: ℕ) (T A: ℝ) (f: Particle): Prop :=
  ∀ t∈Icc (0:ℝ) T,∀ i: ℕ,i≤n → ∀ z,‖Zz2 ℝ i (fun w => f (t,w)) z‖≤A
lemma q481 (k: ℕ) (hk: 1≤k) (P A: ℝ) (hA: 1≤A) :
    ∃ C: ℝ,0≤C ∧ ∀ (s: Solution),Zz0 ℝ ∞ s.f → Zz0 ℝ ∞ s.E → Zz0 ℝ ∞ s.B →
      ∀ δ: ℝ,0<δ → (∀ a v: Vec,‖a‖=1 → ‖v‖≤P → δ≤1-dot a (velocity v)) →
      ∀ T: ℝ,T≤1 → j13 k T A s.f → j21 k T A s.E s.B →
      ∀ H: ℝ → ℝ,(∀ u∈Icc (0:ℝ) T,0≤H u) →
      (∀ u∈Icc (0:ℝ) T,∀ z,‖Zz2 ℝ (k+1) (fun w => s.f (u,w)) z‖≤H u) →
      (∀ u∈Icc (0:ℝ) T,∀ x,‖Zz2 ℝ (k+1) (fun y => s.E (u,y)) x‖≤H u ∧
        ‖Zz2 ℝ (k+1) (fun y => s.B (u,y)) x‖≤H u) →
      ∀ t∈Icc (0:ℝ) T,∀ r∈Icc (0:ℝ) t,∀ a: Vec,‖a‖=1 → ∀ v: Vec,‖v‖≤P →
      ∀ x,‖Zz2 ℝ (k+1) (fun y => j458 δ s t ((r,a,v),y)) x‖ ≤
          C*(1+H (t-r)) := by
  obtain ⟨C,hC,hkernel⟩ := q479 k hk P A hA
  refine ⟨C,hC,?_⟩
  intro s hf hE hB δ hδ hden T hT hfj hEBj H hH hft hEBt t ht r hr a ha v hv x
  have htr: t-r∈Icc (0:ℝ) T := ⟨by linarith [hr.2],by linarith [ht.2,hr.1]⟩
  have hfs: Zz0 ℝ ∞ (fun y => s.f (t-r,(y,v))) :=
    hf.comp (contDiff_const.prodMk (contDiff_id.prodMk Zz5))
  have hEs := hE.comp ((Zz5 (c:=t-r)).prodMk Zz23)
  have hBs := hB.comp ((Zz5 (c:=t-r)).prodMk Zz23)
  have he: (fun y => j458 δ s t ((r,a,v),y)) =
      (fun y => j456 ((r,a,v),(s.f (t-r,(y-r • a,v)),
        s.E (t-r,y-r • a),s.B (t-r,y-r • a)))) := by
    funext y
    exact q405 hδ _ (hden a v ha hv)
  rw [he]
  change ‖Zz2 ℝ (k+1) (fun y => (fun z => j456
    ((r,a,v),(s.f (t-r,(z,v)),s.E (t-r,z),s.B (t-r,z)))) (y-r • a)) x‖ ≤ _
  rw [iteratedFDeriv_comp_sub (f:=fun z => j456
    ((r,a,v),(s.f (t-r,(z,v)),s.E (t-r,z),s.B (t-r,z)))) (k+1) (r • a) x]
  apply hkernel r ⟨hr.1,hr.2.trans (ht.2.trans hT)⟩ a ha v hv _ _ _ hfs hEs hBs (x-r • a)
  · intro i hi
    refine ⟨(q351 (hf.comp (contDiff_const.prodMk Zz23)) i _ v).trans
      (hfj _ htr i hi _),(hEBj _ htr _ i hi).1,(hEBj _ htr _ i hi).2⟩
  · exact hH _ htr
  · exact (q351 (hf.comp (contDiff_const.prodMk Zz23)) (k+1) _ v).trans
      (hft _ htr _)
  · exact (hEBt _ htr _).1
  · exact (hEBt _ htr _).2
end RVM
end
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
lemma q290 (H: ℝ → ℝ) {t: ℝ} (ht: 0≤t) :
    (∫ r in Icc (0:ℝ) t,H (t-r))=∫ r in Icc (0:ℝ) t,H r := by
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht,← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_comp_sub_left]
  simp only [sub_self,sub_zero]
lemma q370 (k: ℕ) (hk: 1≤k) (P A: ℝ) (hA: 1≤A) :
    ∃ C: ℝ,0≤C ∧ ∀ (s: Solution),Zz0 ℝ ∞ s.f → Zz0 ℝ ∞ s.E → Zz0 ℝ ∞ s.B →
      CompactOnFiniteHorizons s → ∀ T: ℝ,T≤1 →
      (∀ u∈Icc (0:ℝ) T,∀ y v,P<‖v‖ → s.f (u,(y,v))=0) →
      j13 k T A s.f → j21 k T A s.E s.B →
      ∀ H: ℝ → ℝ,Zz9 H → (∀ u∈Icc (0:ℝ) T,0≤H u) →
      (∀ u∈Icc (0:ℝ) T,∀ z,‖Zz2 ℝ (k+1) (fun w => s.f (u,w)) z‖≤H u) →
      (∀ u∈Icc (0:ℝ) T,∀ x,‖Zz2 ℝ (k+1) (fun y => s.E (u,y)) x‖≤H u ∧
        ‖Zz2 ℝ (k+1) (fun y => s.B (u,y)) x‖≤H u) →
      ∀ t∈Icc (0:ℝ) T,∀ x,
        ‖Zz2 ℝ (k+1) (fun y => ∫ z in ball (0:Vec) t,
          j491 s t y (y+z)) x‖ ≤ C*(∫ u in Icc (0:ℝ) t,1+H u) ∧
        ‖Zz2 ℝ (k+1) (fun y => ∫ z in ball (0:Vec) t,
          j500 s t y (y+z)) x‖ ≤ C*(∫ u in Icc (0:ℝ) t,1+H u) := by
  obtain ⟨K,hK,hkernel⟩ := q481 k hk P A hA
  obtain ⟨δ,hδ,hden⟩ := q477 P
  refine ⟨(4*Real.pi)*volume.real (closedBall (0:Vec) P)*K,by positivity,?_⟩
  intro s hf hE hB hc T hT hsupport hfj hEBj H hH hHpos hft hEBt t ht x
  let G := j458 δ s t
  have hG: Zz0 ℝ ∞ G := q362 hδ hf hE hB t
  have hsupport': ∀ u∈Icc (0:ℝ) t,∀ y v,P<‖v‖ → s.f (u,(y,v))=0 :=
    fun u hu => hsupport u ⟨hu.1,hu.2.trans ht.2⟩
  have hGb: ∀ r∈Icc (0:ℝ) t,∀ a: Vec,‖a‖=1 → ∀ v: Vec,‖v‖≤P →
      ∀ y,‖Zz2 ℝ (k+1) (fun w => G ((r,a,v),w)) y‖≤K*(1+H (t-r)) :=
    hkernel s hf hE hB δ hδ hden T hT hfj hEBj H hHpos hft hEBt t ht
  have hHc: Zz9 (fun r => K*(1+H (t-r))) :=
    continuous_const.mul (continuous_const.add (hH.comp (continuous_const.sub Zz20)))
  have hint: (4*Real.pi)*volume.real (closedBall (0:Vec) P)*
      (∫ r in Icc (0:ℝ) t,K*(1+H (t-r))) =
      (4*Real.pi)*volume.real (closedBall (0:Vec) P)*K*(∫ u in Icc (0:ℝ) t,1+H u) := by
    rw [integral_const_mul,q290 (fun r => 1+H r) ht.1]
    ring
  constructor
  · rw [q380 hf hE hB hc ht.1 hδ hden hsupport']
    exact (q19 t P G hG (k+1) _ hHc hGb x).trans_eq hint
  · rw [q385 hf hE hB hc ht.1 hδ hden hsupport']
    have hGB: Zz0 ℝ ∞ (fun p: (ℝ × Vec × Vec) × Vec => cross p.1.2.1 (G p)) :=
      q63.comp (contDiff_fst.snd.fst.prodMk hG)
    apply (q19 t P _ hGB (k+1) _ hHc ?_ x).trans_eq hint
    intro r hr a ha v hv y
    have hs: Zz0 ℝ ∞ (fun w => G ((r,a,v),w)) := hG.comp (contDiff_const.prodMk Zz23)
    have hb := (crossCLM a).norm_iteratedFDeriv_comp_left (x:=y) hs.contDiffAt (by exact_mod_cast le_top: ((k+1:ℕ):ℕ∞ω)≤∞)
    change ‖Zz2 ℝ (k+1) ((crossCLM a) ∘ (fun w => G ((r,a,v),w))) y‖ ≤ _
    refine hb.trans ((Zz26 (q123 a) (Zz17 _)).trans ?_)
    rw [ha,one_mul]
    exact hGb r hr a ha v hv y
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
section
universe u v
lemma j18.const_smul {α: Type v} {E W: Type u} [TopologicalSpace α]
    [Zz1 E] [Zz6 ℝ E] [Zz1 W] [Zz6 ℝ W]
    {F: α → E → W} (hF: j18 F) {c: α → ℝ} (hc: Zz9 c) :
    j18 (fun a x => c a • F a x) := by
  refine ⟨fun a => (hF.1 a).const_smul _,fun n => ?_⟩
  have he (p: E × α): Zz2 ℝ n (fun x => c p.2 • F p.2 x) p.1 =
      c p.2 • Zz2 ℝ n (F p.2) p.1 :=
    iteratedFDeriv_const_smul_apply' ((hF.1 p.2).of_le (by exact_mod_cast le_top)).contDiffAt
  simp_rw [he]
  exact (hc.comp Zz18).smul (hF.2 n)
lemma q344 {U W: Type*} [Zz1 U] [Zz6 ℝ U]
    [Zz1 W] [Zz6 ℝ W] {f g: U → W}
    (hf: Zz0 ℝ ∞ f) (hg: Zz0 ℝ ∞ g) (n: ℕ) (x: U) :
    ‖Zz2 ℝ n (fun y => f y+g y) x‖ ≤
      ‖Zz2 ℝ n f x‖+‖Zz2 ℝ n g x‖ := by
  change ‖Zz2 ℝ n (f+g) x‖ ≤ _
  rw [iteratedFDeriv_add_apply (i:=n) (x:=x) ((hf.of_le (by exact_mod_cast le_top)).contDiffAt)
    ((hg.of_le (by exact_mod_cast le_top)).contDiffAt)]
  exact norm_add_le _ _
lemma q353 {U W: Type*} [Zz1 U] [Zz6 ℝ U]
    [Zz1 W] [Zz6 ℝ W] {f g: U → W}
    (hf: Zz0 ℝ ∞ f) (hg: Zz0 ℝ ∞ g) (n: ℕ) (x: U) :
    ‖Zz2 ℝ n (fun y => f y-g y) x‖ ≤
      ‖Zz2 ℝ n f x‖+‖Zz2 ℝ n g x‖ := by
  change ‖Zz2 ℝ n (f-g) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply (i:=n) (x:=x) ((hf.of_le (by exact_mod_cast le_top)).contDiffAt)
    ((hg.of_le (by exact_mod_cast le_top)).contDiffAt)]
  exact norm_sub_le _ _
lemma q452 {W: Type} [Zz1 W] [Zz6 ℝ W]
    [CompleteSpace W] {F: Sphere → Vec → W} (hF: j18 F) (n: ℕ) {C: ℝ}
    (hC: ∀ a x,‖Zz2 ℝ n (F a) x‖≤C) (x: Vec) :
    ‖Zz2 ℝ n (fun y => (4*Real.pi)⁻¹ • ∫ a,F a y ∂j575) x‖ ≤ C := by
  have hI := q74 j575 hF
  rw [iteratedFDeriv_const_smul_apply' ((hI.of_le (by exact_mod_cast le_top)).contDiffAt),norm_smul,
    Real.norm_of_nonneg (by positivity: 0≤(4*Real.pi)⁻¹)]
  have hi := q348 j575 n hF x
  have hint: Integrable (fun a => ‖Zz2 ℝ n (F a) x‖) j575 :=
    ((hF.2 n).comp (continuous_const.prodMk Zz20)).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hb := integral_mono hint (integrable_const C) (fun a => hC a x)
  simp only [integral_const,Zz25,sphere_area] at hb
  exact (Zz7 (hi.trans hb) (by positivity)).trans_eq (by field_simp)
lemma q245 {g h: Vec → ℝ} (hg: Zz0 ℝ ∞ g) (hh: Zz0 ℝ ∞ h)
    (n: ℕ) {C: ℝ} (hC: 0≤C)
    (hg0: ∀ x,‖Zz2 ℝ n g x‖≤C)
    (hg1: ∀ x,‖Zz2 ℝ (n+1) g x‖≤C)
    (hh0: ∀ x,‖Zz2 ℝ n h x‖≤C)
    {t: ℝ} (ht: t∈Icc (0:ℝ) 1) (x: Vec) :
    ‖Zz2 ℝ n (fun y => freeWave g h (t,y)) x‖≤3*C := by
  let A: Sphere → Vec → ℝ := fun a y => g (y+t • a.1)
  let B: Sphere → Vec → ℝ := fun a y => fderiv ℝ g (y+t • a.1) a.1
  let D: Sphere → Vec → ℝ := fun a y => h (y+t • a.1)
  have hA: j18 A := j18.ofJoint
    (hg.comp (contDiff_snd.add ((Zz5 (c:=t)).smul Zz12))) Zz11
  have hB: j18 B := j18.ofJoint
    (((hg.fderiv_right (m:=∞) (by simp)).comp (contDiff_snd.add ((Zz5 (c:=t)).smul Zz12))).clm_apply
      Zz12) Zz11
  have hD: j18 D := j18.ofJoint
    (hh.comp (contDiff_snd.add ((Zz5 (c:=t)).smul Zz12))) Zz11
  have ha := q452 hA n (fun a y => by
    dsimp only [A]; rw [iteratedFDeriv_comp_add_right]; exact hg0 _) x
  have hd := q452 hD n (fun a y => by
    dsimp only [D]; rw [iteratedFDeriv_comp_add_right]; exact hh0 _) x
  have hb := q452 hB n (fun a y => by
    change ‖Zz2 ℝ n (fun z => (fun w => fderiv ℝ g w a.1) (z+t • a.1)) y‖≤C
    rw [iteratedFDeriv_comp_add_right (f:=fun w => fderiv ℝ g w a.1) n (t • a.1) y]
    have hh' := norm_iteratedFDeriv_clm_apply_const (x:=y+t • a.1)
      (hg.fderiv_right (m:=∞) (by simp)).contDiffAt (by exact_mod_cast le_top: (n:ℕ∞ω)≤∞)
      (c:=a.1)
    rw [sphere_norm a,one_mul,norm_iteratedFDeriv_fderiv] at hh'
    exact hh'.trans (hg1 _)) x
  let a: Vec → ℝ := fun y => (4*Real.pi)⁻¹ • ∫ u,A u y ∂j575
  let b: Vec → ℝ := fun y => (4*Real.pi)⁻¹ • ∫ u,B u y ∂j575
  let c: Vec → ℝ := fun y => (4*Real.pi)⁻¹ • ∫ u,D u y ∂j575
  have has: Zz0 ℝ ∞ a := (q74 j575 hA).const_smul _
  have hbs: Zz0 ℝ ∞ b := (q74 j575 hB).const_smul _
  have hcs: Zz0 ℝ ∞ c := (q74 j575 hD).const_smul _
  have he: (fun y => freeWave g h (t,y))=(fun y => a y+t • b y+t • c y) := by
    funext y
    rw [q248 hg]
    simp only [a,b,c,A,B,D,Zz25]
    ring
  rw [he]
  have hb': ‖Zz2 ℝ n (fun y => t • b y) x‖≤t*C := by
    rw [iteratedFDeriv_const_smul_apply' ((hbs.of_le (by exact_mod_cast le_top)).contDiffAt),norm_smul,
      Real.norm_of_nonneg ht.1]
    exact Zz7 hb ht.1
  have hc': ‖Zz2 ℝ n (fun y => t • c y) x‖≤t*C := by
    rw [iteratedFDeriv_const_smul_apply' ((hcs.of_le (by exact_mod_cast le_top)).contDiffAt),norm_smul,
      Real.norm_of_nonneg ht.1]
    exact Zz7 hd ht.1
  exact (q344 (has.add (hbs.const_smul t)) (hcs.const_smul t) n x).trans
    ((add_le_add ((q344 has (hbs.const_smul t) n x).trans
      (add_le_add ha hb')) hc').trans (by nlinarith [ht.2]))
end
section
local instance {X: Type*} [MeasureSpace X] (p: X → Prop): MeasureSpace (Subtype p) := Measure.Subtype.measureSpace
def j185 (f: Phase → ℝ) (H: Vec × Vec → ℝ) (p: ℝ × Vec): ℝ :=
  (4*Real.pi)⁻¹*(∫ a: Sphere,p.1*(∫ v: Vec,f (p.2+p.1 • a.1,v)*H (a.1,v)) ∂j575)
lemma q138 {f: Phase → ℝ} (hf: Zz0 ℝ ∞ f)
    (hc: Zz16 f) {H: Vec × Vec → ℝ}
    (hH: Zz19 H (sphere (0:Vec) 1 ×ˢ univ)) (n: ℕ) :
    Zz0 ℝ ∞ (j185 f H) ∧ ∃ C: ℝ,0≤C ∧ ∀ t∈Icc (0:ℝ) 1,∀ x,
      ‖Zz2 ℝ n (fun y => j185 f H (t,y)) x‖≤C := by
  obtain ⟨P,hP⟩ := (hc.image Zz18).isBounded.exists_norm_le
  have hzero (x v: Vec) (hv: v∉closedBall (0:Vec) P): f (x,v)=0 := by
    by_contra hne
    exact hv (mem_closedBall_zero_iff.mpr (hP v ⟨(x,v),subset_tsupport _ hne,rfl⟩))
  let: CompactSpace Sphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let: CompactSpace (closedBall (0:Vec) P) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let: IsFiniteMeasure (volume: Measure (closedBall (0:Vec) P)) := ⟨by
    rw [Measure.Subtype.volume_univ measurableSet_closedBall.nullMeasurableSet]
    exact (isCompact_closedBall _ _).measure_lt_top⟩
  let α := Sphere × closedBall (0:Vec) P
  let μ: Measure α := j575.prod volume
  let c: α → ℝ := fun a => H (a.1.1,a.2.1)
  let F: α → (ℝ × Vec) → ℝ := fun a p => f (p.2+p.1 • a.1.1,a.2.1)
  have hcc: Zz9 c := hH.comp_continuous
    ((continuous_subtype_val.comp Zz13).prodMk (continuous_subtype_val.comp Zz18))
    (fun a => ⟨a.1.2,mem_univ _⟩)
  have hF: j18 F := j18.ofJoint
    (hf.comp ((contDiff_snd.snd.add (contDiff_snd.fst.smul contDiff_fst.fst)).prodMk contDiff_fst.snd))
    ((continuous_subtype_val.comp Zz13).prodMk (continuous_subtype_val.comp Zz18))
  have hG := hF.const_smul hcc
  have he: j185 f H=(fun p: ℝ × Vec => (4*Real.pi)⁻¹*p.1*(∫ a,c a*F a p ∂μ)) := by
    funext p
    have hint: Integrable (fun a: α => c a*F a p) μ :=
      (hcc.mul (hF.continuous.comp (continuous_const.prodMk Zz20))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi: (∫ a: α,c a*F a p ∂μ)=
        ∫ a: Sphere,∫ v: Vec,f (p.2+p.1 • a.1,v)*H (a.1,v) ∂volume ∂j575 := by
      rw [show μ=j575.prod volume from rfl,integral_prod _ hint]
      apply integral_congr_ae
      exact ae_of_all _ (fun a => by
        dsimp only [c,F]
        rw [integral_subtype measurableSet_closedBall (fun v => H (a.1,v)*f (p.2+p.1 • a.1,v))]
        have hz: (∫ v in closedBall (0:Vec) P,H (a.1,v)*f (p.2+p.1 • a.1,v))=
            ∫ v: Vec,H (a.1,v)*f (p.2+p.1 • a.1,v) := by
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro v hv
          rw [hzero _ _ hv,mul_zero]
        rw [hz]
        apply integral_congr_ae
        exact ae_of_all _ (fun v => mul_comm _ _))
    rw [hi]
    simp only [j185,integral_const_mul]
    ring
  have hs: Zz0 ℝ ∞ (j185 f H) := by
    rw [he]
    exact (contDiff_const.mul Zz12).mul (q74 μ hG)
  refine ⟨hs,?_⟩
  obtain ⟨D,hD,hd⟩ := q409 hf hc n
  obtain ⟨L,hL⟩ := hcc.bounded_above_of_compact_support (HasCompactSupport.of_compactSpace _)
  let C := max L 0
  have hC: 0≤C := Zz22 _ _
  have hcB (a: α): |c a|≤C := (hL a).trans (le_max_left _ _)
  refine ⟨(4*Real.pi)⁻¹*(μ.real univ*(C*D)),by positivity,?_⟩
  intro t ht x
  have hFt: j18 (fun a: α => fun y: Vec => f (y+t • a.1.1,a.2.1)) :=
    j18.ofJoint
      (hf.comp ((contDiff_snd.add ((Zz5 (c:=t)).smul contDiff_fst.fst)).prodMk contDiff_fst.snd))
      ((continuous_subtype_val.comp Zz13).prodMk (continuous_subtype_val.comp Zz18))
  have hGt := hFt.const_smul hcc
  have hj := q348 μ n hGt x
  have hb (a: α): ‖Zz2 ℝ n (fun y => c a*f (y+t • a.1.1,a.2.1)) x‖≤C*D := by
    rw [show (fun y => c a*f (y+t • a.1.1,a.2.1))=(fun y => c a • (fun z => f (z,a.2.1)) (y+t • a.1.1)) from rfl,
      iteratedFDeriv_const_smul_apply' (((hFt.1 a).of_le (by exact_mod_cast le_top)).contDiffAt),norm_smul,
      Real.norm_eq_abs,iteratedFDeriv_comp_add_right (f:=fun z => f (z,a.2.1)) n (t • a.1.1) x]
    exact mul_le_mul (hcB a) ((q351 hf n _ _).trans (hd n le_rfl _))
      (Zz17 _) hC
  have hint: Integrable (fun a => ‖Zz2 ℝ n (fun y => c a • f (y+t • a.1.1,a.2.1)) x‖) μ :=
    ((hGt.2 n).comp (continuous_const.prodMk Zz20)).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hij := hj.trans (integral_mono hint (integrable_const (C*D)) hb)
  simp only [integral_const,Zz25] at hij
  have hej: (fun y => j185 f H (t,y))=
      (fun y => ((4*Real.pi)⁻¹*t) • (∫ a,c a • f (y+t • a.1.1,a.2.1) ∂μ)) := by
    funext y
    rw [he]
    rfl
  rw [hej,iteratedFDeriv_const_smul_apply' (((q74 μ hGt).of_le
    (by exact_mod_cast le_top)).contDiffAt),norm_smul,Real.norm_of_nonneg (Zz27 (by positivity) ht.1: 0≤(4*Real.pi)⁻¹*t)]
  exact (Zz7 hij (Zz27 (by positivity) ht.1)).trans (by
    have hn: 0≤μ.real univ*(C*D) := by positivity
    calc
      _ = (4*Real.pi)⁻¹*(t*(μ.real univ*(C*D))) := by ring
      _ ≤ (4*Real.pi)⁻¹*(μ.real univ*(C*D)) :=
        Zz7 (mul_le_of_le_one_left hn ht.2) (by positivity))
end
lemma q346 {U: Type*} [Zz1 U] [Zz6 ℝ U]
    {F: U → Vec} (hF: Zz0 ℝ ∞ F) (n: ℕ) (x: U) (i: Fin 3) :
    ‖Zz2 ℝ n (fun y => F y i) x‖≤‖Zz2 ℝ n F x‖ := by
  let L := PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) i
  have hL: ‖L‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simpa only [L,PiLp.proj_apply,one_mul,Real.norm_eq_abs] using q340 v i
  have hh := L.norm_iteratedFDeriv_comp_left (x:=x) hF.contDiffAt (by exact_mod_cast le_top: (n:ℕ∞ω)≤∞)
  exact hh.trans ((Zz26 hL (Zz17 _)).trans_eq (one_mul _))
lemma q347 {F: Vec → Vec} (hF: Zz0 ℝ ∞ F)
    (n: ℕ) (x: Vec) (i: Fin 3) :
    ‖Zz2 ℝ n (fun y => curl F y i) x‖≤2*‖Zz2 ℝ (n+1) F x‖ := by
  have he: (fun y => curl F y i)=(fun y => (fderiv ℝ F y (basis (curlA i))) (curlB i)-
      (fderiv ℝ F y (basis (curlB i))) (curlA i)) := by
    funext y
    fin_cases i <;> simp [curl,curlA,curlB,j565,q121 (hF.differentiable (by simp))]
  have hd := hF.fderiv_right (m:=∞) (by simp)
  have ha (a b: Fin 3): ‖Zz2 ℝ n (fun y => fderiv ℝ F y (basis a) b) x‖≤
      ‖Zz2 ℝ (n+1) F x‖ := by
    have hb := norm_iteratedFDeriv_clm_apply_const hd.contDiffAt
      (by exact_mod_cast le_top: (n:ℕ∞ω)≤∞) (x:=x) (c:=basis a)
    have hba: ‖basis a‖=1 := by
      change ‖(PiLp.single 2 a (1:ℝ): Vec)‖=1
      simp
    rw [hba,one_mul,norm_iteratedFDeriv_fderiv] at hb
    exact (q346 (hd.clm_apply Zz5) n x b).trans hb
  rw [he]
  have haS := (PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) (curlB i)).contDiff.comp (hd.clm_apply (Zz5 (c:=basis (curlA i))))
  have hbS := (PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) (curlA i)).contDiff.comp (hd.clm_apply (Zz5 (c:=basis (curlB i))))
  exact (q353 haS hbS n x).trans ((add_le_add (ha _ _) (ha _ _)).trans_eq (by ring))
lemma j2.freeWave_coordinate_jets {E B: Vec → Vec}
    (hE: j2 E) (hB: j2 B) (n: ℕ) (i: Fin 3) :
    ∃ C: ℝ,0≤C ∧ ∀ t∈Icc (0:ℝ) 1,∀ x,
      ‖Zz2 ℝ n (fun y => freeWave (fun z => E z i) (fun z => curl B z i) (t,y)) x‖≤C ∧
      ‖Zz2 ℝ n (fun y => freeWave (fun z => B z i) (fun z => -curl E z i) (t,y)) x‖≤C := by
  obtain ⟨A,hA⟩ := hE.2 n
  obtain ⟨D,hD⟩ := hE.2 (n+1)
  obtain ⟨K,hK⟩ := hB.2 n
  obtain ⟨L,hL⟩ := hB.2 (n+1)
  let C := max A 0+2*max D 0+max K 0+2*max L 0
  have hC: 0≤C := by dsimp [C]; positivity
  have hAC: A≤C := by dsimp [C]; linarith [le_max_left A 0,Zz22 D 0,Zz22 K 0,Zz22 L 0]
  have hDC: 2*D≤C := by dsimp [C]; linarith [le_max_left D 0,Zz22 A 0,Zz22 K 0,Zz22 L 0]
  have hKC: K≤C := by dsimp [C]; linarith [le_max_left K 0,Zz22 D 0,Zz22 A 0,Zz22 L 0]
  have hLC: 2*L≤C := by dsimp [C]; linarith [le_max_left L 0,Zz22 D 0,Zz22 K 0,Zz22 A 0]
  have hD0: 0≤D := (Zz17 _).trans (hD 0)
  have hL0: 0≤L := (Zz17 _).trans (hL 0)
  have hp: Zz0 ℝ ∞ (PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) i).contDiff
  refine ⟨3*C,by positivity,?_⟩
  intro t ht x
  constructor
  · apply q245 (hp.comp hE.1) (hp.comp (q64 hB.1)) n hC
      (fun y => (q346 hE.1 n y i).trans ((hA y).trans hAC))
      (fun y => (q346 hE.1 (n+1) y i).trans ((hD y).trans (by linarith)))
      (fun y => (q347 hB.1 n y i).trans
        ((Zz7 (hL y) (by norm_num)).trans hLC)) ht x
  · apply q245 (hp.comp hB.1) (hp.comp (q64 hE.1) |>.neg) n hC
      (fun y => (q346 hB.1 n y i).trans ((hK y).trans hKC))
      (fun y => (q346 hB.1 (n+1) y i).trans ((hL y).trans (by linarith))) _ ht x
    intro y
    change ‖Zz2 ℝ n (-(fun z => curl E z i)) y‖≤C
    rw [iteratedFDeriv_neg_apply,norm_neg]
    exact (q347 hE.1 n y i).trans
      ((Zz7 (hD y) (by norm_num)).trans hDC)
end RVM
end
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace
namespace RVM
lemma q142 {W: Type*} [Zz1 W] [Zz6 ℝ W]
    [CompleteSpace W] {f: Phase → ℝ} (hf: Zz9 f) (hc: Zz16 f)
    {H: Vec × Vec → W} (hH: Zz19 H (sphere (0:Vec) 1 ×ˢ univ))
    (x n: Vec) (hn: ‖n‖=1): Integrable (fun v => f (x,v) • H (n,v)) := by
  obtain ⟨K,hK,hz⟩ := q143 hc
  apply Continuous.integrable_of_hasCompactSupport
  · exact (hf.comp (continuous_const.prodMk Zz20)).smul
      (hH.comp_continuous (continuous_const.prodMk Zz20)
        (fun v => ⟨mem_sphere_zero_iff_norm.mpr hn,mem_univ v⟩))
  · exact HasCompactSupport.intro hK (fun v hv => by rw [hz x v hv,zero_smul])
lemma q136 {f: Phase → ℝ} (hf: Zz9 f) (hc: Zz16 f)
    {H: Vec × Vec → Vec} (hH: Zz19 H (sphere (0:Vec) 1 ×ˢ univ)) (t: ℝ) (x: Vec) :
    j185 f (fun p => dot p.1 (H (-p.1,p.2))) (t,x)=
      (4*Real.pi)⁻¹*(∫ a: Sphere,t*dot a.1 (∫ v,f (x+t • a.1,v) • H (-a.1,v)) ∂j575) := by
  unfold j185
  congr 1
  apply integral_congr_ae
  filter_upwards [] with a
  have hi := q142 hf hc hH (x+t • a.1) (-a.1) (by rw [norm_neg,sphere_norm a])
  have he := (innerSL ℝ a.1).integral_comp_comm hi
  simp only [innerSL_apply_apply,←dot_eq_inner,q194] at he
  rw [←he]
lemma q106 {H: Vec × Vec → Vec}
    (hH: Zz19 H (sphere (0:Vec) 1 ×ˢ univ)) :
    Zz19 (fun p: Vec × Vec => dot p.1 (H (-p.1,p.2))) (sphere (0:Vec) 1 ×ˢ univ) := by
  exact (q66 (k:=1)).continuous.comp_continuousOn
    (continuous_fst.continuousOn.prodMk (hH.comp
    (continuous_fst.neg.prodMk Zz18).continuousOn (by
      intro p hp
      exact ⟨by simpa only [mem_sphere_zero_iff_norm,Pi.neg_apply,norm_neg] using hp.1,mem_univ _⟩)))
lemma q137 (d: Datum) (t: ℝ) (x: Vec) (i: Fin 3) :
    j185 d.f₀ (fun p => p.1 i) (t,x)=
      (4*Real.pi)⁻¹*(∫ a: Sphere,t*a.1 i*rho d.f₀ (x+t • a.1) ∂j575) := by
  unfold j185 rho
  congr 1
  apply integral_congr_ae
  filter_upwards [] with a
  rw [integral_mul_const]
  ring
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
lemma q113 (i: Fin 3) :
    Zz9 (fun p: Vec × Vec => p.1 (curlA i)*velocity p.2 (curlB i)-
      p.1 (curlB i)*velocity p.2 (curlA i)) := by
  have hp (j: Fin 3): Zz9 (fun v: Vec => v j) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) j).continuous
  exact ((hp _).comp Zz13 |>.mul ((hp _).comp ((q96 (k:=1)).continuous.comp Zz18))).sub
    ((hp _).comp Zz13 |>.mul ((hp _).comp ((q96 (k:=1)).continuous.comp Zz18)))
lemma q354 {U: Type*} [Zz1 U] [Zz6 ℝ U]
    {F: U → Vec} (hF: Zz0 ℝ ∞ F) (n: ℕ) {C: ℝ} (hC: 0≤C)
    (h: ∀ i: Fin 3,∀ x,‖Zz2 ℝ n (fun y => F y i) x‖≤C) (x: U) :
    ‖Zz2 ℝ n F x‖≤3*C := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  have hb (i: Fin 3): |(Zz2 ℝ n F x v) i|≤C*(∏ j,‖v j‖) := by
    have he := (PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) i).iteratedFDeriv_comp_left (x:=x)
      hF.contDiffAt (by exact_mod_cast le_top: (n:ℕ∞ω)≤∞)
    have ha := ((Zz2 ℝ n (fun y => F y i) x).le_opNorm v).trans
      (Zz26 (h i x) (Finset.prod_nonneg (fun _ _ => Zz17 _)))
    change ‖Zz2 ℝ n ((PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) i) ∘ F) x v‖≤_ at ha
    rw [he] at ha
    exact ha
  exact (q357 (Zz27 hC (Finset.prod_nonneg (fun _ _ => Zz17 _))) hb).trans_eq (by ring)
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
lemma q387 {s: Solution} (hf: Zz0 ℝ ∞ s.f)
    (hE: Zz0 ℝ ∞ s.E) (hB: Zz0 ℝ ∞ s.B) (hc: CompactOnFiniteHorizons s)
    {t P: ℝ} (ht: 0≤t)
    (hsupport: ∀ u∈Icc (0:ℝ) t,∀ y v,P<‖v‖ → s.f (u,(y,v))=0) :
    Zz0 ℝ ∞ (fun x => ∫ z in ball (0:Vec) t,j491 s t x (x+z)) ∧
    Zz0 ℝ ∞ (fun x => ∫ z in ball (0:Vec) t,j500 s t x (x+z)) := by
  obtain ⟨δ,hδ,hden⟩ := q477 P
  have hG := q362 hδ hf hE hB t
  rw [q380 hf hE hB hc ht hδ hden hsupport,
    q385 hf hE hB hc ht hδ hden hsupport]
  exact ⟨q21 t P _ hG,q21 t P _
    (q63.comp (contDiff_fst.snd.fst.prodMk hG))⟩
lemma q345 {U W: Type*} [Zz1 U] [Zz6 ℝ U]
    [Zz1 W] [Zz6 ℝ W] {f: U → W}
    (hf: Zz0 ℝ ∞ f) (n: ℕ) (c: ℝ) (x: U) :
    ‖Zz2 ℝ n (fun y => c • f y) x‖=‖c‖*‖Zz2 ℝ n f x‖ := by
  rw [iteratedFDeriv_const_smul_apply' ((hf.of_le (by exact_mod_cast le_top)).contDiffAt),norm_smul]
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
lemma q221 {D C F: ℝ} (hD: 0≤D) (hC: 0≤C) (hF: 0≤F) :
    ∃ H: ℝ → ℝ,Zz9 H ∧ Monotone H ∧ (∀ t,0≤t → 1≤H t) ∧
      ∀ t,0≤t → D+C*(∫ u in Icc (0:ℝ) t,1+(F+1)*(1+H u))≤H t := by
  let ell := 2*C*(F+2)+1
  let H: ℝ → ℝ := fun t => (D+1)*Real.exp (ell*t)
  have hell: 0≤ell := by dsimp [ell]; positivity
  have hH: Zz9 H := continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul Zz20))
  have hmon: Monotone H := fun a b hab => Zz7
    (Real.exp_le_exp.mpr (Zz7 hab hell)) (by positivity)
  have hH1 (t: ℝ) (ht: 0≤t): 1≤H t := by
    have h0: H 0=D+1 := by simp [H]
    have hh := hmon ht
    rw [h0] at hh
    linarith
  have hd (t: ℝ): Zz21 H (ell*H t) t := by
    have h := (((Real.hasDerivAt_exp (ell*t)).comp t ((hasDerivAt_id t).const_mul ell)).const_mul (D+1))
    have h2: (D+1)*(Real.exp (ell*t)*(ell*1)) = ell*H t := by simp only [H]; ring
    rw [h2] at h
    exact h
  refine ⟨H,hH,hmon,hH1,?_⟩
  intro t ht
  have hb (u: ℝ) (hu: 0≤u): C*(1+(F+1)*(1+H u))≤ell*H u := by
    have h1 := hH1 u hu
    have hfirst: 1+(F+1)*(1+H u)≤(F+2)*(1+H u) := by linarith
    have hsecond: (F+2)*(1+H u)≤2*(F+2)*H u := by nlinarith [Zz27 (by linarith: 0≤F+2) (by linarith: 0≤H u-1)]
    calc
      C*(1+(F+1)*(1+H u))≤C*(2*(F+2)*H u) := Zz7 (hfirst.trans hsecond) hC
      _ ≤ ell*H u := by dsimp [ell]; nlinarith
  have hleft: Zz9 (fun u => C*(1+(F+1)*(1+H u))) := by fun_prop
  have hright: Zz9 (fun u => ell*H u) := continuous_const.mul hH
  have hi := setIntegral_mono_on (μ:=volume) (hleft.continuousOn.integrableOn_compact isCompact_Icc)
    (hright.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc
    (fun u (hu: u∈Icc (0:ℝ) t) => hb u hu.1)
  have he: (∫ u in Icc (0:ℝ) t,ell*H u)=H t-(D+1) := by
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hright.intervalIntegrable 0 t)]
    simp [H]
  rw [integral_const_mul,he] at hi
  linarith
end RVM
end
end OAI
end
section
namespace OAI
noncomputable section
section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
lemma j6.spatialJetBound_one {E B: Field} {T L N: ℝ}
    (hc: j6 T L N E B) (hN: 0≤N) :
    j21 1 T (max L N) E B := by
  intro t ht x i hi
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
  · simpa only [norm_iteratedFDeriv_zero] using
      And.intro ((hc.1 t ht x).1.trans (le_max_left _ _)) ((hc.1 t ht x).2.trans (le_max_left _ _))
  · simp only [norm_iteratedFDeriv_one]
    have he: ‖fderiv ℝ (fun y => E (t,y)) x‖≤N := by
      apply norm_fderiv_le_of_lip' ℝ hN
      exact Eventually.of_forall fun y => (hc.2 t ht x y).1
    have hb: ‖fderiv ℝ (fun y => B (t,y)) x‖≤N := by
      apply norm_fderiv_le_of_lip' ℝ hN
      exact Eventually.of_forall fun y => (hc.2 t ht x y).2
    exact ⟨he.trans (Zz22 _ _),hb.trans (Zz22 _ _)⟩
lemma q365 {f: Particle} {T A R P M: ℝ}
    (hb: j9 T A R P f) (hl: j16 T M f) (hM: 0≤M) :
    j13 1 T (max A M) f := by
  intro t ht i hi z
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
  · simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using (hb t ht z.1 z.2).1.trans (le_max_left _ _)
  · rw [norm_iteratedFDeriv_one]
    apply le_trans _ (Zz22 A M)
    apply norm_fderiv_le_of_lip' ℝ hM
    exact Eventually.of_forall fun w => by simpa only [Real.norm_eq_abs] using hl t ht w z
end RVM
end
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RVM
end RVM
end
end OAI
end
section
namespace OAI.RVMS
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
variable {ι: Type} [Fintype ι]
def j536 (s: Solution ι) (b: ι): RVM.Solution := ⟨s.f b,s.E,s.B⟩
omit [Fintype ι] in
lemma q413 {s: Solution ι} (hc: CompactOnFiniteHorizons s) (b: ι) :
    RVM.CompactOnFiniteHorizons (j536 s b) := by
  intro T ht
  obtain ⟨K,hK,h⟩ := hc T ht
  exact ⟨K,hK,h b⟩
end
end OAI.RVMS
end
section
namespace OAI.RVMS
noncomputable section
open Set MeasureTheory
variable {ι: Type} [Fintype ι] {σ: Species ι} {s: Solution ι} {d: Datum ι}
def j389 (σ: Species ι) (s: Solution ι) (b: ι): RVM.Solution :=
  ⟨s.f b,fun p => σ.kappa b • s.E p,fun p => σ.kappa b • s.B p⟩
end
end OAI.RVMS
end
section
namespace OAI.RVMS
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology
open scoped ContDiff
variable {ι: Type} [Fintype ι] {σ: Species ι} {s: Solution ι} {d: Datum ι}
lemma dirD_finsum {F: ι → ℝ × Vec → ℝ} (c: ι → ℝ) (hF: ∀ b,Differentiable ℝ (F b))
    (e p: ℝ × Vec) :
    RVM.dirD (fun q => ∑ b,c b * F b q) e p = ∑ b,c b * RVM.dirD (F b) e p := by
  have h: Zz24 (fun q => ∑ b,c b * F b q) (∑ b,c b • fderiv ℝ (F b) p) p :=
    HasFDerivAt.fun_sum (fun b _ => ((hF b p).hasFDerivAt.const_mul (c b)))
  simp only [RVM.dirD,h.fderiv,ContinuousLinearMap.coe_sum',Finset.sum_apply,ContinuousLinearMap.coe_smul',Pi.smul_apply,
    Zz25]
lemma q483 (c: ι → ℝ) (j: ι → Vec) (k: Fin 3) :
    (∑ b,c b • j b) k = ∑ b,c b * j b k := by
  simp
def totalRho (σ: Species ι) (s: Solution ι): ℝ × Vec → ℝ :=
  fun p => ∑ b,σ.weight b * RVM.rho (fun z => s.f b (p.1,z)) p.2
def j598 (σ: Species ι) (s: Solution ι): RVM.Field :=
  fun p => ∑ b,σ.weight b • RVM.current (fun z => s.f b (p.1,z)) p.2
lemma q198 {ρ: ι → ℝ × Vec → ℝ} {j: ι → RVM.Field} (c: ι → ℝ)
    (hρ: ∀ b,Zz0 ℝ ∞ (ρ b)) (hj: ∀ b,Zz0 ℝ ∞ (j b)) (T: ℝ) (x: Vec) (i: Fin 3) (z: Vec) :
    RVM.j264 (fun p => ∑ b,c b * ρ b p) (fun p => ∑ b,c b • j b p) T x i z =
      ∑ b,c b * RVM.j264 (ρ b) (j b) T x i z := by
  unfold RVM.j264
  have hji: (fun p => (∑ b,c b • j b p) i) = fun p => ∑ b,c b * j b p i := by
    funext p; exact q483 c (fun b => j b p) i
  rw [hji,dirD_finsum c (fun b => (hρ b).differentiable (by simp)),
    dirD_finsum c (fun b => (RVM.q60 (hj b) i).differentiable (by simp))]
  rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_div,← Finset.sum_neg_distrib,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  ring
lemma q323 {j: ι → RVM.Field} (c: ι → ℝ)
    (hj: ∀ b,Zz0 ℝ ∞ (j b)) (T: ℝ) (x: Vec) (i: Fin 3) (z: Vec) :
    RVM.j408 (fun p => ∑ b,c b • j b p) T x i z =
      ∑ b,c b * RVM.j408 (j b) T x i z := by
  unfold RVM.j408
  have hji: ∀ k: Fin 3,(fun p => (∑ b,c b • j b p) k) = fun p => ∑ b,c b * j b p k := by
    intro k; funext p; exact q483 c (fun b => j b p) k
  rw [hji,hji,dirD_finsum c (fun b => (RVM.q60 (hj b) _).differentiable (by simp)),
    dirD_finsum c (fun b => (RVM.q60 (hj b) _).differentiable (by simp))]
  simp only [q483,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  ring
def j427 (σ: Species ι) (s: Solution ι) (T: ℝ) (x: Vec) (i: Fin 3) (a: ℝ): ℝ :=
  RVM.freeWave (fun y => s.E (a,y) i) (fun y => RVM.curl (fun z => s.B (a,z)) y i) (T-a,x) -
    (4*Real.pi)⁻¹ * ∑ b,σ.weight b * (∫ n: RVM.Sphere,(T-a)^2*RVM.dot n.1
      (RVM.j495 (j389 σ s b) T x i (x+(T-a) • n.1)) ∂(RVM.j575)) -
    (4*Real.pi)⁻¹ * (∫ n: RVM.Sphere,(T-a)*n.1 i*totalRho σ s (a,x+(T-a) • n.1) ∂(RVM.j575)) -
    RVM.waveK (fun y => j598 σ s (a,y) i) (T-a,x)
def j430 (σ: Species ι) (s: Solution ι) (T: ℝ) (x: Vec) (i: Fin 3) (a: ℝ): ℝ :=
  RVM.freeWave (fun y => s.B (a,y) i) (fun y => -RVM.curl (fun z => s.E (a,z)) y i) (T-a,x) -
    (4*Real.pi)⁻¹ * ∑ b,σ.weight b * (∫ n: RVM.Sphere,(T-a)^2*RVM.dot n.1
      (RVM.j503 (j389 σ s b) T x i (x+(T-a) • n.1)) ∂(RVM.j575)) +
    (4*Real.pi)⁻¹ * (∫ n: RVM.Sphere,
      (T-a)*n.1 (RVM.curlA i)*j598 σ s (a,x+(T-a) • n.1) (RVM.curlB i) -
      (T-a)*n.1 (RVM.curlB i)*j598 σ s (a,x+(T-a) • n.1) (RVM.curlA i) ∂(RVM.j575))
def j428 (σ: Species ι) (s: Solution ι) (t: ℝ) (x: Vec): Vec :=
  WithLp.toLp 2 (fun i => j427 σ s t x i 0)
def j431 (σ: Species ι) (s: Solution ι) (t: ℝ) (x: Vec): Vec :=
  WithLp.toLp 2 (fun i => j430 σ s t x i 0)
lemma q338 {s s': Solution ι}
    (hf: ∀ b z,s.f b (0,z)=s'.f b (0,z)) (hE: ∀ x,s.E (0,x)=s'.E (0,x))
    (hB: ∀ x,s.B (0,x)=s'.B (0,x)) {t: ℝ} (ht: 0<t) (x: Vec) (i: Fin 3) :
    j427 σ s t x i 0 = j427 σ s' t x i 0 := by
  have hflux (b: ι) (n: RVM.Sphere): RVM.j495 (j389 σ s b) t x i (x+t • n.1)=
      RVM.j495 (j389 σ s' b) t x i (x+t • n.1) := by
    have hr: RVM.j71 x (x+t • n.1)=t := by
      simpa only [sub_zero] using RVM.q28 ht
        (show (0:ℝ)∈Icc 0 (t/2) from ⟨le_rfl,by linarith⟩) n.2 x
    unfold RVM.j495 RVM.j490
    dsimp only
    rw [hr,sub_self]
    simp only [j389]
    simp_rw [hf b]
  unfold j427
  simp only [sub_zero]
  simp_rw [hE,hB,hflux]
  simp only [totalRho,j598,RVM.rho,RVM.current,hf]
lemma q339 {s s': Solution ι}
    (hf: ∀ b z,s.f b (0,z)=s'.f b (0,z)) (hE: ∀ x,s.E (0,x)=s'.E (0,x))
    (hB: ∀ x,s.B (0,x)=s'.B (0,x)) {t: ℝ} (ht: 0<t) (x: Vec) (i: Fin 3) :
    j430 σ s t x i 0 = j430 σ s' t x i 0 := by
  have hflux (b: ι) (n: RVM.Sphere): RVM.j503 (j389 σ s b) t x i (x+t • n.1)=
      RVM.j503 (j389 σ s' b) t x i (x+t • n.1) := by
    have hr: RVM.j71 x (x+t • n.1)=t := by
      simpa only [sub_zero] using RVM.q28 ht
        (show (0:ℝ)∈Icc 0 (t/2) from ⟨le_rfl,by linarith⟩) n.2 x
    unfold RVM.j503 RVM.j490
    dsimp only
    rw [hr,sub_self]
    simp only [j389]
    simp_rw [hf b]
  unfold j430
  simp only [sub_zero]
  simp_rw [hE,hB,hflux]
  simp only [j598,RVM.current,hf]
def j426 (d: Datum ι): Solution ι :=
  ⟨fun b p => d.f₀ b p.2,fun p => d.E₀ p.2,fun p => d.B₀ p.2⟩
end
end OAI.RVMS
end
section
namespace OAI.RVMS
noncomputable section
open Set MeasureTheory Metric
open scoped ContDiff
variable {ι: Type} [Fintype ι] {σ: Species ι} {s: Solution ι} {E B: Field}
private lemma q249 (hV: j25 σ s E B) (b: ι) :
    RVM.j25 (j389 σ {s with E:=E,B:=B} b) (j389 σ {s with E:=E,B:=B} b).E (j389 σ {s with E:=E,B:=B} b).B := by
  intro t z
  change fderiv ℝ (s.f b) (t,z) (1,velocity z.2,σ.kappa b • E (t,z.1)+RVM.cross (velocity z.2) (σ.kappa b • B (t,z.1))) = 0
  rw [RVM.q126,← smul_add]; exact hV b t z
theorem q335 (hf: ∀ b,Zz0 ℝ ∞ (s.f b)) (hE: Zz0 ℝ ∞ E) (hB: Zz0 ℝ ∞ B)
    (he: Zz0 ℝ ∞ s.E) (hb: Zz0 ℝ ∞ s.B) (hc: CompactOnFiniteHorizons s)
    (hV: j25 σ s E B) (hM: j10 σ s)
    (hr: ∀ b,Zz0 ℝ ∞ (fun p: ℝ × Vec => RVM.rho (fun q => s.f b (p.1,q)) p.2))
    (hj: ∀ b,Zz0 ℝ ∞ (fun p: ℝ × Vec => RVM.current (fun q => s.f b (p.1,q)) p.2)) {t: ℝ} (ht: 0<t) (x: Vec) (i: Fin 3) :
    s.E (t,x) i = j427 σ s t x i 0 + (4*Real.pi)⁻¹ *
      ∑ b,σ.weight b * (∫ z in ball (0:Vec) t,RVM.j491 (j389 σ {s with E:=E,B:=B} b) t x (x+z) i) := by
    have hR: Zz0 ℝ ∞ (totalRho σ s) := ContDiff.sum fun b _ => (Zz5 (c:=σ.weight b)).mul (hr b)
    have hJ: Zz0 ℝ ∞ (j598 σ s) := ContDiff.sum fun b _ => (Zz5 (c:=σ.weight b)).smul (hj b)
    have hz := RVM.q331 he hb hJ hR ht.le
      (fun r h y => (hM r h.1 y).1) (fun r h y => (hM r h.1.le y).2.1)
      (fun r h y => by rw [← RVM.q435 (he.differentiable (by simp))]; exact (hM r h.1.le y).2.2.1) x i
    rw [RVM.q200 hR hJ ht] at hz
    change _ = _ + ((4*Real.pi)⁻¹ * (∫ z in ball (0:Vec) t,RVM.j264 (totalRho σ s) (j598 σ s) t x i z) - _ - _) at hz
    have H (b: ι) := RVM.q304 (s:=j389 σ {s with E:=E,B:=B} b)
      (((hf b).of_le (by simp)).contDiffOn) (((Zz5 (c:=σ.kappa b)).smul hE).of_le (by simp)).contDiffOn
      (((Zz5 (c:=σ.kappa b)).smul hB).of_le (by simp)).contDiffOn (q413 hc b) (q249 hV b) (hr b) (hj b) ht x i
    unfold totalRho j598 at hz
    simp_rw [q198 σ.weight (fun b => hr b) hj] at hz
    rw [integral_finset_sum _ (fun b _ => (RVM.q276 (hr b) (hj b) ht.le x i).const_mul _)] at hz
    dsimp only [j389] at H
    simp_rw [integral_const_mul,H] at hz
    simp_rw [RVM.q432 (hb.differentiable (by simp))] at hz
    simp only [j427,j598,totalRho,sub_zero,mul_sub,Finset.sum_sub_distrib] at hz ⊢
    rw [hz]; simp only [j389,RVM.j495,RVM.j503]; ring
theorem q337 (hf: ∀ b,Zz0 ℝ ∞ (s.f b)) (hE: Zz0 ℝ ∞ E) (hB: Zz0 ℝ ∞ B)
    (he: Zz0 ℝ ∞ s.E) (hb: Zz0 ℝ ∞ s.B) (hc: CompactOnFiniteHorizons s)
    (hV: j25 σ s E B) (hM: j10 σ s)
    (hr: ∀ b,Zz0 ℝ ∞ (fun p: ℝ × Vec => RVM.rho (fun q => s.f b (p.1,q)) p.2))
    (hj: ∀ b,Zz0 ℝ ∞ (fun p: ℝ × Vec => RVM.current (fun q => s.f b (p.1,q)) p.2)) {t: ℝ} (ht: 0<t) (x: Vec) (i: Fin 3) :
    s.B (t,x) i = j430 σ s t x i 0 + (4*Real.pi)⁻¹ *
      ∑ b,σ.weight b * (∫ z in ball (0:Vec) t,RVM.j500 (j389 σ {s with E:=E,B:=B} b) t x (x+z) i) := by
    have hR: Zz0 ℝ ∞ (totalRho σ s) := ContDiff.sum fun b _ => (Zz5 (c:=σ.weight b)).mul (hr b)
    have hJ: Zz0 ℝ ∞ (j598 σ s) := ContDiff.sum fun b _ => (Zz5 (c:=σ.weight b)).smul (hj b)
    have hz := RVM.q333 he hb hJ ht.le
      (fun r h y => (hM r h.1.le y).1) (fun r h y => (hM r h.1 y).2.1)
      (fun r h y => by rw [← RVM.q435 (hb.differentiable (by simp))]; exact (hM r h.1.le y).2.2.2) x i
    rw [RVM.q325 hJ ht] at hz
    change _ = _ + ((4*Real.pi)⁻¹ * (∫ z in ball (0:Vec) t,RVM.j408 (j598 σ s) t x i z) + _) at hz
    have H (b: ι) := RVM.q305 (s:=j389 σ {s with E:=E,B:=B} b)
      (((hf b).of_le (by simp)).contDiffOn) (((Zz5 (c:=σ.kappa b)).smul hE).of_le (by simp)).contDiffOn
      (((Zz5 (c:=σ.kappa b)).smul hB).of_le (by simp)).contDiffOn (q413 hc b) (q249 hV b) (hj b) ht x i
    unfold j598 at hz
    simp_rw [q323 σ.weight hj] at hz
    rw [integral_finset_sum _ (fun b _ => (RVM.q277 (hj b) t x i).const_mul _)] at hz
    dsimp only [j389] at H
    simp_rw [integral_const_mul,H] at hz
    simp_rw [RVM.q432 (he.differentiable (by simp))] at hz
    simp only [j430,j598,totalRho,sub_zero,mul_sub,Finset.sum_sub_distrib] at hz ⊢
    rw [hz]; simp only [j389,RVM.j495,RVM.j503]; ring
end
end OAI.RVMS
end
section
namespace OAI.RVMS
noncomputable section
open Set MeasureTheory Metric
open scoped ContDiff
variable {ι: Type} [Fintype ι] {σ: Species ι} {s: Solution ι} {E B: Field}
structure PicardStepRegular (σ: Species ι) (s: Solution ι) (E B: Field): Prop where
  hf: ∀ b,Zz0 ℝ ∞ (s.f b)
  hE: Zz0 ℝ ∞ E
  hB: Zz0 ℝ ∞ B
  he: Zz0 ℝ ∞ s.E
  hb: Zz0 ℝ ∞ s.B
  hc: CompactOnFiniteHorizons s
  hv: j25 σ s E B
  hm: j10 σ s
  hr: ∀ b,Zz0 ℝ ∞ (fun p: ℝ × Vec => RVM.rho (fun q => s.f b (p.1,q)) p.2)
  hj: ∀ b,Zz0 ℝ ∞ (fun p: ℝ × Vec => RVM.current (fun q => s.f b (p.1,q)) p.2)
end
end OAI.RVMS
end
section
namespace OAI.RVMS
noncomputable section
open Set
open scoped ContDiff
variable {ι: Type} [Fintype ι] {σ: Species ι} {d: Datum ι}
def j7 (T N: ℝ) (E B: Field) := ∀ t ∈ Icc 0 T,∀ x y: Vec,
  ‖E (t,y)-E (t,x)‖ ≤ N*‖y-x‖ ∧ ‖B (t,y)-B (t,x)‖ ≤ N*‖y-x‖
end
end OAI.RVMS
end
section
namespace OAI.RVMS
noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff
variable {ι: Type} [Fintype ι] {σ: Species ι} {d: Datum ι}
private lemma j324 {s: Solution ι} {E B: Field} (h: j25 σ s E B) (b: ι) :
    RVM.j25 (j389 σ {s with E:=E,B:=B} b) (fun p => σ.kappa b • E p) (fun p => σ.kappa b • B p) := by
  intro t z
  change fderiv ℝ (s.f b) (t,z) (1,velocity z.2,σ.kappa b • E (t,z.1)+RVM.cross (velocity z.2) (σ.kappa b • B (t,z.1))) = 0
  rw [RVM.q126,← smul_add]; exact h b t z
theorem q476 (hd: Admissible σ d) {L N: ℝ} (hL: 0≤L) (hN: 0≤N) :
    ∃ G: ℝ,0≤G ∧ ∀ {s: Solution ι} {E B: Field},PicardStepRegular σ s E B →
    (∀ b z,s.f b (0,z)=d.f₀ b z) → ∀ {T: ℝ},T≤1 → RVM.j8 T L E B →
    j7 T N E B → ∀ b t,t∈Icc 0 T → ∀ z w,|s.f b (t,z)-s.f b (t,w)|≤G*‖z-w‖ := by
  choose a ha hlip using fun b => RVM.q410 ((hd.1 b).of_le (by simp)) (hd.2.1 b)
  let k := fun b => |σ.kappa b|
  let M := fun b => 1+2*(k b*N)+k b*L
  let g := fun b => a b*Real.exp (M b)
  have hg b: 0≤g b := by dsimp [g,k]; have := ha b; positivity
  refine ⟨∑ b,g b,Finset.sum_nonneg (fun b _ => hg b),?_⟩
  intro s E B h h0 T hT hEB hx b t ht z w
  have scale {u: Vec} {l: ℝ} (hu: ‖u‖≤l): ‖σ.kappa b • u‖≤k b*l := by
    rw [norm_smul,Real.norm_eq_abs]; exact Zz7 hu (abs_nonneg _)
  have sc {u v: Vec} {l: ℝ} (hu: ‖u-v‖≤l): ‖σ.kappa b • u-σ.kappa b • v‖≤k b*l := by rw [← smul_sub]; exact scale hu
  have hk: 0≤k b := abs_nonneg _
  have hh := RVM.q473 (d:=⟨d.f₀ b,d.E₀,d.B₀⟩) (h.hf b) (h.hf b)
    ((Zz5 (c:=σ.kappa b)).smul h.hE) ((Zz5 (c:=σ.kappa b)).smul h.hB)
    ((Zz5 (c:=σ.kappa b)).smul h.hE) ((Zz5 (c:=σ.kappa b)).smul h.hB)
    (j324 h.hv b) (j324 h.hv b) (h0 b) (h0 b) (ha b)
    (Zz27 hk hL) (Zz27 hk hN) (D:=0) le_rfl (fun u v => hlip b v u)
    (fun r hr y => scale (hEB r hr y).2)
    (fun r hr x y => by rw [mul_assoc]; exact sc (hx r hr x y).1)
    (fun r hr x y => by rw [mul_assoc]; exact sc (hx r hr x y).2)
    (by intros; simp) (by intros; simp) ht z w
  simp only [mul_zero,zero_mul,add_zero] at hh
  have hm: 0≤M b := by dsimp [M]; positivity
  have he: Real.exp (M b*t)≤Real.exp (M b) := Real.exp_le_exp.mpr (by simpa using Zz7 (ht.2.trans hT) hm)
  have hsum := Finset.single_le_sum (fun j (_: j∈Finset.univ) => hg j) (Finset.mem_univ b)
  apply hh.trans
  calc
    _ ≤ a b*‖z-w‖*Real.exp (M b) := Zz7 he (Zz27 (ha b) (Zz17 _))
    _ = g b*‖z-w‖ := by dsimp [g]; ring
    _ ≤ _ := Zz26 hsum (Zz17 _)
end
end OAI.RVMS
end
section
namespace OAI.RVMS
noncomputable section
open Set MeasureTheory
open scoped ContDiff
variable {ι: Type} [Fintype ι]
structure IteratedStep (σ: Species ι) (d: Datum ι) (T A R P: ℝ) (s prev: Solution ι): Prop where
  reg: PicardStepRegular σ s prev.E prev.B
  nonneg: ∀ b p,0 ≤ s.f b p
  eL: TimeContinuousL2 s.E
  bL: TimeContinuousL2 s.B
  f0: ∀ b z,s.f b (0,z)=d.f₀ b z
  e0: ∀ x,s.E (0,x)=d.E₀ x
  b0: ∀ x,s.B (0,x)=d.B₀ x
  particles: ∀ b,RVM.j9 T A R P (s.f b)
variable {σ: Species ι} {d: Datum ι}
end
end OAI.RVMS
end
section
namespace OAI.RVMS
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ContDiff
variable {ι: Type} [Fintype ι] {σ: Species ι} {d: Datum ι}
omit [Fintype ι] in
lemma q356 {U: Type*} [Zz1 U] [Zz6 ℝ U] [Fintype ι]
    (w: ι → ℝ) {g: ι → U → ℝ} (hg: ∀ b,Zz0 ℝ ∞ (g b)) (k: ℕ) (x: U) :
    ‖Zz2 ℝ k (fun y => ∑ b,w b * g b y) x‖ ≤ ∑ b,|w b| * ‖Zz2 ℝ k (g b) x‖ := by
  have h: ∀ b ∈ (Finset.univ: Finset ι),Zz0 ℝ k (fun y => w b * g b y) :=
    fun b _ => (contDiff_const.mul (hg b)).of_le (by exact_mod_cast le_top)
  rw [iteratedFDeriv_sum h,Finset.sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  have hh := RVM.q345 (hg b) k (w b) x
  simp only [Zz25,Real.norm_eq_abs] at hh
  rw [hh]
def j519 (σ: Species ι) (d: Datum ι): Phase → ℝ := fun z => ∑ b,σ.weight b * d.f₀ b z
lemma q400 (hd: Admissible σ d): Zz0 ℝ ∞ (j519 σ d) :=
  ContDiff.sum fun b _ => contDiff_const.mul (hd.1 b)
lemma q399 (hd: Admissible σ d): Zz16 (j519 σ d) := by
  refine HasCompactSupport.intro (isCompact_iUnion fun b => hd.2.1 b) ?_
  intro z hz
  simp only [mem_iUnion,not_exists] at hz
  exact Finset.sum_eq_zero fun b _ => by
    rw [image_eq_zero_of_notMem_tsupport (hz b),mul_zero]
lemma q404 (hd: Admissible σ d) (b: ι) (y: Vec) {W: Type*} [Zz1 W]
    [Zz6 ℝ W] [CompleteSpace W] {w: Vec → W} (hw: Zz9 w) :
    Integrable (fun v => d.f₀ b (y,v) • w v) :=
  RVM.q142 (hd.1 b).continuous (hd.2.1 b) (H:=fun p => w p.2)
    (hw.comp Zz18).continuousOn y (RVM.basis 0)
    (by change ‖(PiLp.single 2 0 (1:ℝ): Vec)‖=1; simp)
lemma q462 (hd: Admissible σ d) (y: Vec) :
    totalRho σ (j426 d) (0,y) = RVM.rho (j519 σ d) y := by
  have hi (b: ι): Integrable (fun v => σ.weight b * d.f₀ b (y,v)) := by
    simpa only [Zz25,mul_one] using (q404 hd b y (w:=fun _ => (1:ℝ)) Zz4).const_mul (σ.weight b)
  simp only [totalRho,j426,RVM.rho,j519]
  rw [integral_finset_sum _ (fun b _ => hi b)]
  exact Finset.sum_congr rfl fun b _ => (integral_const_mul _ _).symm
lemma q461 (hd: Admissible σ d) (y: Vec) :
    j598 σ (j426 d) (0,y) = RVM.current (j519 σ d) y := by
  have hi (b: ι): Integrable (fun v => (σ.weight b * d.f₀ b (y,v)) • RVM.velocity v) := by
    refine ((q404 hd b y (RVM.q96 (k:=1)).continuous).smul (σ.weight b)).congr (Eventually.of_forall fun v => ?_)
    simp [smul_smul]
  simp only [j598,j426,RVM.current,j519,Finset.sum_smul]
  rw [integral_finset_sum _ (fun b _ => hi b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← integral_smul]; congr 1; funext v; rw [smul_smul]
lemma q401 (hd: Admissible σ d) (x: Vec) (j: Fin 3) :
    RVM.current (j519 σ d) x j = ∫ v,j519 σ d (x,v) * velocity v j := by
  have hi := RVM.q142 (q400 hd).continuous (q399 hd)
    (((RVM.q96 (k:=1)).continuous.comp Zz18).continuousOn)
    x (RVM.basis 0) (by change ‖(PiLp.single 2 0 (1:ℝ): Vec)‖=1; simp)
  exact RVM.q303 hi j
lemma q403 (hd: Admissible σ d) (t: ℝ) (x: Vec) (i: Fin 3) :
    RVM.j185 (j519 σ d) (fun p => velocity p.2 i) (t,x) =
      RVM.waveK (fun y => RVM.current (j519 σ d) y i) (t,x) := by
  simp only [RVM.j185,RVM.waveK,RVM.j576,integral_const_mul,
    q401 hd]
lemma q402 (hd: Admissible σ d) (t: ℝ) (x: Vec) (i: Fin 3) :
    RVM.j185 (j519 σ d) (fun p => p.1 (RVM.curlA i)*velocity p.2 (RVM.curlB i)-
      p.1 (RVM.curlB i)*velocity p.2 (RVM.curlA i)) (t,x)=
      (4*Real.pi)⁻¹*(∫ a: RVM.Sphere,
        t*a.1 (RVM.curlA i)*RVM.current (j519 σ d) (x+t • a.1) (RVM.curlB i)-
        t*a.1 (RVM.curlB i)*RVM.current (j519 σ d) (x+t • a.1) (RVM.curlA i) ∂(RVM.j575)) := by
  unfold RVM.j185
  congr 1
  apply integral_congr_ae
  filter_upwards [] with a
  have hi (j: Fin 3): Integrable (fun v => j519 σ d (x+t • a.1,v)*velocity v j) := by
    exact RVM.q142 (q400 hd).continuous (q399 hd)
      (((PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) j).continuous.comp
        ((RVM.q96 (k:=1)).continuous.comp Zz18)).continuousOn)
      (x+t • a.1) a.1 (RVM.sphere_norm a)
  simp_rw [mul_sub,show ∀ j k: Fin 3,∀ v: Vec,j519 σ d (x+t • a.1,v)*(a.1 j*velocity v k)=
    a.1 j*(j519 σ d (x+t • a.1,v)*velocity v k) by intros; ring]
  rw [integral_sub ((hi _).const_mul _) ((hi _).const_mul _),integral_const_mul,integral_const_mul,
    q401 hd,q401 hd]
  ring
lemma q205 (hd: Admissible σ d) (t: ℝ) (ht: 0<t) (x: Vec) (i: Fin 3) :
    (4*Real.pi)⁻¹ * ∑ b,σ.weight b * (∫ n: RVM.Sphere,t^2*RVM.dot n.1
      (RVM.j495 (j389 σ (j426 d) b) t x i (x+t • n.1)) ∂(RVM.j575)) =
    ∑ b,σ.weight b * RVM.j185 (d.f₀ b)
      (fun p => RVM.dot p.1 (RVM.j181 i (-p.1,p.2))) (t,x) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  let ds: RVM.Datum := ⟨d.f₀ b,d.E₀,d.B₀⟩
  have hb: (4*Real.pi)⁻¹ * (∫ n: RVM.Sphere,t^2*RVM.dot n.1
      (RVM.j495 (j389 σ (j426 d) b) t x i (x+t • n.1)) ∂(RVM.j575)) =
      RVM.j185 (d.f₀ b) (fun p => RVM.dot p.1 (RVM.j181 i (-p.1,p.2))) (t,x) := by
    change (4*Real.pi)⁻¹ * (∫ n: RVM.Sphere,t^2*RVM.dot n.1
      (RVM.j495 (RVM.j180 ds) t x i (x+t • n.1)) ∂(RVM.j575)) = _
    simp_rw [RVM.q140 ds i ht]
    rw [RVM.q136 (hd.1 b).continuous (hd.2.1 b) (RVM.q103 i)]
  rw [← hb]; ring
lemma q330 (hd: Admissible σ d) (t: ℝ) (ht: 0<t) (x: Vec) (i: Fin 3) :
    (4*Real.pi)⁻¹ * ∑ b,σ.weight b * (∫ n: RVM.Sphere,t^2*RVM.dot n.1
      (RVM.j503 (j389 σ (j426 d) b) t x i (x+t • n.1)) ∂(RVM.j575)) =
    ∑ b,σ.weight b * RVM.j185 (d.f₀ b)
      (fun p => RVM.dot p.1 (RVM.j183 i (-p.1,p.2))) (t,x) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  let ds: RVM.Datum := ⟨d.f₀ b,d.E₀,d.B₀⟩
  have hb: (4*Real.pi)⁻¹ * (∫ n: RVM.Sphere,t^2*RVM.dot n.1
      (RVM.j503 (j389 σ (j426 d) b) t x i (x+t • n.1)) ∂(RVM.j575)) =
      RVM.j185 (d.f₀ b) (fun p => RVM.dot p.1 (RVM.j183 i (-p.1,p.2))) (t,x) := by
    change (4*Real.pi)⁻¹ * (∫ n: RVM.Sphere,t^2*RVM.dot n.1
      (RVM.j503 (RVM.j180 ds) t x i (x+t • n.1)) ∂(RVM.j575)) = _
    simp_rw [RVM.q141 ds i ht]
    rw [RVM.q136 (hd.1 b).continuous (hd.2.1 b) (RVM.q104 i)]
  rw [← hb]; ring
lemma q197 (hd: Admissible σ d) (k: ℕ) (i: Fin 3) :
    ∃ C: ℝ,0≤C ∧ ∀ t∈Ioc (0:ℝ) 1,
      Zz0 ℝ ∞ (fun x => j427 σ (j426 d) t x i 0) ∧
      ∀ x,‖Zz2 ℝ k (fun y => j427 σ (j426 d) t y i 0) x‖≤C := by
  have hp (j: Fin 3): Zz0 ℝ ∞ (fun v: Vec => v j) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) j).contDiff
  obtain ⟨A,hA,hfree⟩ := RVM.j2.freeWave_coordinate_jets hd.2.2.2.1 hd.2.2.2.2.1 k i
  choose hFs B hB hflux using fun b => RVM.q138 (hd.1 b) (hd.2.1 b)
    (RVM.q106 (RVM.q103 i)) k
  obtain ⟨hRs,D,hD,hrho⟩ := RVM.q138 (q400 hd) (q399 hd)
    (((hp i).continuous.comp Zz13).continuousOn) k
  obtain ⟨hJs,L,hL,hcurrent⟩ := RVM.q138 (q400 hd) (q399 hd)
    (((hp i).continuous.comp ((RVM.q96 (k:=1)).continuous.comp Zz18)).continuousOn) k
  let a := RVM.freeWave (fun y => d.E₀ y i) (fun y => RVM.curl d.B₀ y i)
  let F := fun b => RVM.j185 (d.f₀ b) (fun p => RVM.dot p.1 (RVM.j181 i (-p.1,p.2)))
  let c := RVM.j185 (j519 σ d) (fun p => p.1 i)
  let e := RVM.j185 (j519 σ d) (fun p => velocity p.2 i)
  let ds: RVM.Datum := ⟨j519 σ d,d.E₀,d.B₀⟩
  have has: Zz0 ℝ ∞ a := RVM.q70 ((hp i).comp hd.2.2.2.1.1)
    ((hp i).comp (RVM.q64 hd.2.2.2.2.1.1))
  refine ⟨A+∑ b,|σ.weight b| * B b+D+L,by have := Finset.sum_nonneg fun b (_: b∈Finset.univ) => Zz27 (abs_nonneg (σ.weight b)) (hB b); positivity,?_⟩
  intro t ht
  have heq: (fun x => j427 σ (j426 d) t x i 0)=
      (fun x => a (t,x)-(∑ b,σ.weight b * F b (t,x))-c (t,x)-e (t,x)) := by
    funext x
    simp only [j427,sub_zero]
    rw [q205 hd t ht.1 x i]
    simp_rw [q462 hd,q461 hd]
    rw [← RVM.q137 ds,← q403 hd]
    rfl
  rw [heq]
  have ha := has.comp ((Zz5 (c:=t)).prodMk Zz23)
  have hb (b: ι) := (hFs b).comp ((Zz5 (c:=t)).prodMk Zz23)
  have hs: Zz0 ℝ ∞ (fun y => ∑ b,σ.weight b * F b (t,y)) := ContDiff.sum fun b _ => contDiff_const.mul (hb b)
  have hc := hRs.comp ((Zz5 (c:=t)).prodMk Zz23)
  have he := hJs.comp ((Zz5 (c:=t)).prodMk Zz23)
  refine ⟨((ha.sub hs).sub hc).sub he,?_⟩
  intro x
  have hsum := (q356 σ.weight hb k x).trans
    (Finset.sum_le_sum fun b _ => Zz7 (hflux b t ⟨ht.1.le,ht.2⟩ x) (abs_nonneg _))
  exact (RVM.q353 ((ha.sub hs).sub hc) he k x).trans (add_le_add
    ((RVM.q353 (ha.sub hs) hc k x).trans (add_le_add
      ((RVM.q353 ha hs k x).trans (add_le_add (hfree t ⟨ht.1.le,ht.2⟩ x).1 hsum))
        (hrho t ⟨ht.1.le,ht.2⟩ x))) (hcurrent t ⟨ht.1.le,ht.2⟩ x))
lemma q322 (hd: Admissible σ d) (k: ℕ) (i: Fin 3) :
    ∃ C: ℝ,0≤C ∧ ∀ t∈Ioc (0:ℝ) 1,
      Zz0 ℝ ∞ (fun x => j430 σ (j426 d) t x i 0) ∧
      ∀ x,‖Zz2 ℝ k (fun y => j430 σ (j426 d) t y i 0) x‖≤C := by
  have hp (j: Fin 3): Zz0 ℝ ∞ (fun v: Vec => v j) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) j).contDiff
  obtain ⟨A,hA,hfree⟩ := RVM.j2.freeWave_coordinate_jets hd.2.2.2.1 hd.2.2.2.2.1 k i
  choose hFs B hB hflux using fun b => RVM.q138 (hd.1 b) (hd.2.1 b)
    (RVM.q106 (RVM.q104 i)) k
  obtain ⟨hRs,D,hD,hmoment⟩ := RVM.q138 (q400 hd) (q399 hd)
    ((RVM.q113 i).continuousOn) k
  let a := RVM.freeWave (fun y => d.B₀ y i) (fun y => -RVM.curl d.E₀ y i)
  let F := fun b => RVM.j185 (d.f₀ b) (fun p => RVM.dot p.1 (RVM.j183 i (-p.1,p.2)))
  let c := RVM.j185 (j519 σ d) (fun p => p.1 (RVM.curlA i)*velocity p.2 (RVM.curlB i)-
    p.1 (RVM.curlB i)*velocity p.2 (RVM.curlA i))
  have has: Zz0 ℝ ∞ a := RVM.q70 ((hp i).comp hd.2.2.2.2.1.1)
    (((hp i).comp (RVM.q64 hd.2.2.2.1.1)).neg)
  refine ⟨A+∑ b,|σ.weight b| * B b+D,by have := Finset.sum_nonneg fun b (_: b∈Finset.univ) => Zz27 (abs_nonneg (σ.weight b)) (hB b); positivity,?_⟩
  intro t ht
  have heq: (fun x => j430 σ (j426 d) t x i 0)=
      (fun x => a (t,x)-(∑ b,σ.weight b * F b (t,x))+c (t,x)) := by
    funext x
    simp only [j430,sub_zero]
    rw [q330 hd t ht.1 x i]
    simp_rw [q461 hd]
    rw [← q402 hd]
    rfl
  rw [heq]
  have ha := has.comp ((Zz5 (c:=t)).prodMk Zz23)
  have hb (b: ι) := (hFs b).comp ((Zz5 (c:=t)).prodMk Zz23)
  have hs: Zz0 ℝ ∞ (fun y => ∑ b,σ.weight b * F b (t,y)) := ContDiff.sum fun b _ => contDiff_const.mul (hb b)
  have hc := hRs.comp ((Zz5 (c:=t)).prodMk Zz23)
  refine ⟨(ha.sub hs).add hc,?_⟩
  intro x
  have hsum := (q356 σ.weight hb k x).trans
    (Finset.sum_le_sum fun b _ => Zz7 (hflux b t ⟨ht.1.le,ht.2⟩ x) (abs_nonneg _))
  exact (RVM.q344 (ha.sub hs) hc k x).trans (add_le_add
    ((RVM.q353 ha hs k x).trans (add_le_add (hfree t ⟨ht.1.le,ht.2⟩ x).2 hsum))
    (hmoment t ⟨ht.1.le,ht.2⟩ x))
lemma q139 (hd: Admissible σ d) (k: ℕ) :
    ∃ C: ℝ,0≤C ∧
      (∀ x,‖Zz2 ℝ k d.E₀ x‖≤C ∧ ‖Zz2 ℝ k d.B₀ x‖≤C) ∧
      ∀ t∈Ioc (0:ℝ) 1,
        (Zz0 ℝ ∞ (j428 σ (j426 d) t) ∧
          Zz0 ℝ ∞ (j431 σ (j426 d) t)) ∧
        ∀ x,‖Zz2 ℝ k (j428 σ (j426 d) t) x‖≤C ∧
          ‖Zz2 ℝ k (j431 σ (j426 d) t) x‖≤C := by
  choose CE hCE he using q197 hd k
  choose CB hCB hb using q322 hd k
  obtain ⟨D,hD⟩ := hd.2.2.2.1.2 k
  obtain ⟨L,hL⟩ := hd.2.2.2.2.1.2 k
  let C := max D 0+max L 0+∑ i,(CE i+CB i)
  have hC: 0≤C := add_nonneg (add_nonneg (Zz22 _ _) (Zz22 _ _))
    (Finset.sum_nonneg (fun i _ => add_nonneg (hCE i) (hCB i)))
  have hEC (i): CE i≤C := by
    have hh := Finset.single_le_sum (fun j (_: j∈Finset.univ) => add_nonneg (hCE j) (hCB j)) (Finset.mem_univ i)
    dsimp [C]; linarith [Zz22 D 0,Zz22 L 0,hCB i]
  have hBC (i): CB i≤C := by
    have hh := Finset.single_le_sum (fun j (_: j∈Finset.univ) => add_nonneg (hCE j) (hCB j)) (Finset.mem_univ i)
    dsimp [C]; linarith [Zz22 D 0,Zz22 L 0,hCE i]
  refine ⟨3*C,by positivity,?_,?_⟩
  · intro x
    have hS: 0≤∑ i,(CE i+CB i) := Finset.sum_nonneg (fun i _ => add_nonneg (hCE i) (hCB i))
    constructor
    · exact (hD x).trans (by dsimp [C]; linarith [le_max_left D 0,Zz22 L 0])
    · exact (hL x).trans (by dsimp [C]; linarith [le_max_left L 0,Zz22 D 0])
  · intro t ht
    have hes: Zz0 ℝ ∞ (j428 σ (j426 d) t) :=
      contDiff_euclidean.mpr (fun i => (he i t ht).1)
    have hbs: Zz0 ℝ ∞ (j431 σ (j426 d) t) :=
      contDiff_euclidean.mpr (fun i => (hb i t ht).1)
    refine ⟨⟨hes,hbs⟩,fun x => ⟨?_,?_⟩⟩
    · exact RVM.q354 hes k hC (fun i y => ((he i t ht).2 y).trans (hEC i)) x
    · exact RVM.q354 hbs k hC (fun i y => ((hb i t ht).2 y).trans (hBC i)) x
end
end OAI.RVMS
end
section
namespace OAI.RVMS
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ContDiff
variable {ι: Type} [Fintype ι] {σ: Species ι} {d: Datum ι}
omit [Fintype ι] in
lemma q355 {U W: Type*} [Zz1 U] [Zz6 ℝ U]
    [Zz1 W] [Zz6 ℝ W] [Fintype ι]
    (w: ι → ℝ) {g: ι → U → W} (hg: ∀ b,Zz0 ℝ ∞ (g b)) (k: ℕ) (x: U) :
    ‖Zz2 ℝ k (fun y => ∑ b,w b • g b y) x‖ ≤ ∑ b,|w b| * ‖Zz2 ℝ k (g b) x‖ := by
  have h: ∀ b ∈ (Finset.univ: Finset ι),Zz0 ℝ k (fun y => w b • g b y) :=
    fun b _ => (contDiff_const.smul (hg b)).of_le (by exact_mod_cast le_top)
  rw [iteratedFDeriv_sum h,Finset.sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [RVM.q345 (hg b) k (w b) x,Real.norm_eq_abs]
private lemma field_rep {F U: Vec → Vec} {g: ι → Vec → Vec → Vec} {c: ι → ℝ} {t: ℝ}
    (hi: ∀ b x,IntegrableOn (g b x) (ball (0:Vec) t))
    (he: ∀ x (i: Fin 3),F x i = U x i + (4*Real.pi)⁻¹ * ∑ b,c b * ∫ z in ball (0:Vec) t,g b x z i) :
    F = fun x => U x + ∑ b,c b • ((4*Real.pi)⁻¹ • ∫ z in ball (0:Vec) t,g b x z) := by
  funext x; ext i
  rw [he,PiLp.add_apply,q483,Finset.mul_sum]
  congr 1; apply Finset.sum_congr rfl; intro b _
  have hp: (∫ z in ball (0:Vec) t,g b x z) i = ∫ z in ball (0:Vec) t,g b x z i :=
    ((PiLp.proj 2 (𝕜:=ℝ) (fun _: Fin 3 => ℝ) i).integral_comp_comm (hi b x)).symm
  simp only [PiLp.smul_apply,Zz25,hp]; ring
theorem q336 (hd: Admissible σ d) (k: ℕ) (hk: 1≤k) (P A: ℝ) (hA: 1≤A) :
    ∃ D C: ℝ,0≤D ∧ 0≤C ∧
      (∀ x,‖Zz2 ℝ (k+1) d.E₀ x‖≤D ∧ ‖Zz2 ℝ (k+1) d.B₀ x‖≤D) ∧
      ∀ {s: Solution ι} {E B: Field},PicardStepRegular σ s E B →
      (∀ b z,s.f b (0,z)=d.f₀ b z) → (∀ x,s.E (0,x)=d.E₀ x) → (∀ x,s.B (0,x)=d.B₀ x) →
      ∀ T: ℝ,T≤1 →
      (∀ b,∀ u∈Icc (0:ℝ) T,∀ y v,P<‖v‖ → s.f b (u,(y,v))=0) →
      (∀ b,RVM.j13 k T A (s.f b)) → RVM.j21 k T A E B →
      ∀ H: ℝ → ℝ,Zz9 H → (∀ u∈Icc (0:ℝ) T,0≤H u) →
      (∀ b,∀ u∈Icc (0:ℝ) T,∀ z,‖Zz2 ℝ (k+1) (fun w => s.f b (u,w)) z‖≤H u) →
      (∀ u∈Icc (0:ℝ) T,∀ x,‖Zz2 ℝ (k+1) (fun y => E (u,y)) x‖≤H u ∧
        ‖Zz2 ℝ (k+1) (fun y => B (u,y)) x‖≤H u) →
      ∀ t∈Icc (0:ℝ) T,∀ x,
        ‖Zz2 ℝ (k+1) (fun y => s.E (t,y)) x‖≤D+C*(∫ u in Icc (0:ℝ) t,1+H u) ∧
        ‖Zz2 ℝ (k+1) (fun y => s.B (t,y)) x‖≤D+C*(∫ u in Icc (0:ℝ) t,1+H u) := by
  obtain ⟨D,hD,hinit,hbd⟩ := q139 hd (k+1)
  let κ := fun b => |σ.kappa b|
  have hκ b: 0≤κ b := abs_nonneg _
  have hA0: 0≤A := by linarith
  choose K hK hcone using fun b => RVM.q370 k hk P ((1+κ b)*A)
    (by nlinarith [Zz27 (hκ b) hA0])
  let C := ∑ b,|σ.weight b| * ((4*Real.pi)⁻¹*(K b*(1+κ b)))
  have hCb b: 0≤(4*Real.pi)⁻¹*(K b*(1+κ b)) := by have := hK b; have := hκ b; positivity
  have hC: 0≤C := Finset.sum_nonneg fun b _ => Zz27 (abs_nonneg _) (hCb b)
  refine ⟨D,C,hD,hC,hinit,?_⟩
  intro s E B h hf0 he0 hb0 T hT hsupport hfj hEBj H hH hHpos hft hEBt t ht x
  by_cases ht0: t=0
  · subst t
    have hEs: (fun y => s.E (0,y))=d.E₀ := funext he0
    have hBs: (fun y => s.B (0,y))=d.B₀ := funext hb0
    have hI: (∫ u in Icc (0:ℝ) 0,1+H u)=0 := by simp
    rw [hEs,hBs,hI,mul_zero,add_zero]; exact hinit x
  have htpos: 0<t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  let q := fun b => j389 σ {s with E:=E,B:=B} b
  have hqE b: Zz0 ℝ ∞ (q b).E := (Zz5 (c:=σ.kappa b)).smul h.hE
  have hqB b: Zz0 ℝ ∞ (q b).B := (Zz5 (c:=σ.kappa b)).smul h.hB
  have hqc b: RVM.CompactOnFiniteHorizons (q b) := q413 h.hc b
  have sc (F: Field) (hF: Zz0 ℝ ∞ F) (b: ι) (i: ℕ) (u: ℝ) (y: Vec) :
      ‖Zz2 ℝ i (fun z => σ.kappa b • F (u,z)) y‖=κ b*‖Zz2 ℝ i (fun z => F (u,z)) y‖ :=
    RVM.q345 (hF.comp (contDiff_const.prodMk Zz23)) i _ y
  have hbound (b: ι) := hcone b (q b) (h.hf b) (hqE b) (hqB b) (hqc b) T hT (hsupport b)
    (fun u hu i hi z => ((hfj b) u hu i hi z).trans (by nlinarith [Zz27 (hκ b) hA0]))
    (by
      intro u hu y i hi
      change ‖Zz2 ℝ i (fun z => σ.kappa b • E (u,z)) y‖ ≤ _ ∧ ‖Zz2 ℝ i (fun z => σ.kappa b • B (u,z)) y‖ ≤ _
      rw [sc E h.hE,sc B h.hB]
      constructor <;> nlinarith [Zz7 (hEBj u hu y i hi).1 (hκ b),
        Zz7 (hEBj u hu y i hi).2 (hκ b),hκ b])
    (fun u => (1+κ b)*H u) (continuous_const.mul hH) (fun u hu => Zz27 (by linarith [hκ b]) (hHpos u hu))
    (fun u hu z => (hft b u hu z).trans (by nlinarith [Zz27 (hκ b) (hHpos u hu)]))
    (by
      intro u hu y
      change ‖Zz2 ℝ (k+1) (fun z => σ.kappa b • E (u,z)) y‖ ≤ _ ∧ ‖Zz2 ℝ (k+1) (fun z => σ.kappa b • B (u,z)) y‖ ≤ _
      rw [sc E h.hE,sc B h.hB]
      constructor <;> nlinarith [Zz7 (hEBt u hu y).1 (hκ b),
        Zz7 (hEBt u hu y).2 (hκ b),hκ b,hHpos u hu]) t ht x
  have hsmooth (b: ι) := RVM.q387 (s:=q b) (h.hf b) (hqE b) (hqB b) (hqc b) ht.1
    (fun u hu => hsupport b u ⟨hu.1,hu.2.trans ht.2⟩)
  have hint: IntegrableOn (fun u => 1+H u) (Icc (0:ℝ) t) :=
    (continuous_const.add hH).integrableOn_Icc
  have hmono (b: ι): (∫ u in Icc (0:ℝ) t,1+(1+κ b)*H u) ≤ (1+κ b)*∫ u in Icc (0:ℝ) t,1+H u := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on ((continuous_const.add (continuous_const.mul hH)).integrableOn_Icc)
      (hint.const_mul _) measurableSet_Icc
    intro u hu
    have h1 := hHpos u ⟨hu.1,hu.2.trans ht.2⟩
    have h2 := hκ b
    simp only [Pi.add_apply,Pi.mul_apply]
    nlinarith [Zz27 h1 h2]
  have hIpos: 0≤∫ u in Icc (0:ℝ) t,1+H u :=
    setIntegral_nonneg measurableSet_Icc fun u hu => by linarith [hHpos u ⟨hu.1,hu.2.trans ht.2⟩]
  have hbdry := hbd t ⟨htpos,ht.2.trans hT⟩
  have hEb (y: Vec): j428 σ s t y = j428 σ (j426 d) t y := by
    ext i; exact q338 (s':=j426 d) hf0 he0 hb0 htpos y i
  have hBb (y: Vec): j431 σ s t y = j431 σ (j426 d) t y := by
    ext i; exact q339 (s':=j426 d) hf0 he0 hb0 htpos y i
  have hEi (b: ι) (y: Vec): IntegrableOn (fun z => RVM.j491 (q b) t y (y+z)) (ball (0:Vec) t) :=
    RVM.q279 (s:=q b)
      (((h.hf b).of_le (by simp)).contDiffOn) (((hqE b).of_le (by simp)).contDiffOn)
      (((hqB b).of_le (by simp)).contDiffOn) (hqc b) htpos.le le_rfl y
  have hBi (b: ι) (y: Vec): IntegrableOn (fun z => RVM.j500 (q b) t y (y+z)) (ball (0:Vec) t) :=
    RVM.q280 (s:=q b)
      (((h.hf b).of_le (by simp)).contDiffOn) (((hqE b).of_le (by simp)).contDiffOn)
      (((hqB b).of_le (by simp)).contDiffOn) (hqc b) htpos.le le_rfl y
  have repE := field_rep (F:=fun y => s.E (t,y)) (U:=fun y => j428 σ s t y) (c:=σ.weight) hEi
    (fun y i => q335 h.hf h.hE h.hB h.he h.hb h.hc h.hv h.hm h.hr h.hj htpos y i)
  have repB := field_rep (F:=fun y => s.B (t,y)) (U:=fun y => j431 σ s t y) (c:=σ.weight) hBi
    (fun y i => q337 h.hf h.hE h.hB h.he h.hb h.hc h.hv h.hm h.hr h.hj htpos y i)
  simp only [hEb] at repE; simp only [hBb] at repB
  have key (G: ι → Vec → Vec → Vec) (U: Vec → Vec) (hU: Zz0 ℝ ∞ U)
      (hUb: ‖Zz2 ℝ (k+1) U x‖≤D)
      (hG: ∀ b,Zz0 ℝ ∞ (fun y => ∫ z in ball (0:Vec) t,G b y z))
      (hGb: ∀ b,‖Zz2 ℝ (k+1) (fun y => ∫ z in ball (0:Vec) t,G b y z) x‖ ≤
        K b*(∫ u in Icc (0:ℝ) t,1+(1+κ b)*H u)) :
      ‖Zz2 ℝ (k+1) (fun y => U y + ∑ b,σ.weight b • ((4*Real.pi)⁻¹ • ∫ z in ball (0:Vec) t,G b y z)) x‖ ≤
        D+C*(∫ u in Icc (0:ℝ) t,1+H u) := by
    have hG' b: Zz0 ℝ ∞ (fun y => (4*Real.pi)⁻¹ • ∫ z in ball (0:Vec) t,G b y z) := (hG b).const_smul _
    have hS: Zz0 ℝ ∞ (fun y => ∑ b,σ.weight b • ((4*Real.pi)⁻¹ • ∫ z in ball (0:Vec) t,G b y z)) :=
      ContDiff.sum fun b _ => (Zz5 (c:=σ.weight b)).smul (hG' b)
    refine (RVM.q344 hU hS (k+1) x).trans (add_le_add hUb ?_)
    refine (q355 σ.weight hG' (k+1) x).trans ?_
    simp only [C,Finset.sum_mul]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [RVM.q345 (hG b),Real.norm_of_nonneg (by positivity: 0≤(4*Real.pi)⁻¹),mul_assoc]
    refine Zz7 ?_ (abs_nonneg _)
    rw [mul_assoc]
    refine Zz7 ?_ (by positivity)
    refine (hGb b).trans ?_
    rw [mul_assoc]
    exact Zz7 (hmono b) (hK b)
  rw [repE,repB]
  exact ⟨key _ _ hbdry.1.1 (hbdry.2 x).1 (fun b => (hsmooth b).1) (fun b => (hbound b).1),
    key _ _ hbdry.1.2 (hbdry.2 x).2 (fun b => (hsmooth b).2) (fun b => (hbound b).2)⟩
end
end OAI.RVMS
end
section
namespace OAI.RVM
noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff
lemma q475 {f: Phase → ℝ} (hf: Zz0 ℝ ∞ f) (hc: Zz16 f)
    (n: ℕ) (hn: 1 ≤ n) (A: ℝ) (hA: 1 ≤ A) :
    ∃ C: ℝ,0 ≤ C ∧ ∀ (E B: Field),Zz0 ℝ ∞ E → Zz0 ℝ ∞ B →
      ∀ (s: Solution),Zz0 ℝ ∞ s.f → (∀ z,s.f (0,z)=f z) → j25 s E B →
      ∀ T: ℝ,T∈Icc (0:ℝ) 1 → j21 n T A E B →
      ∀ H: ℝ,0 ≤ H →
      (∀ t∈Icc 0 T,∀ x,‖Zz2 ℝ (n+1) (fun y => E (t,y)) x‖ ≤ H ∧
        ‖Zz2 ℝ (n+1) (fun y => B (t,y)) x‖ ≤ H) →
      ∀ t∈Icc 0 T,∀ z,‖Zz2 ℝ (n+1) (fun w => s.f (t,w)) z‖ ≤ C*(1+H) := by
  obtain ⟨D,hD,hdjet⟩ := q409 hf hc (n+1)
  obtain ⟨L,hL,hlow⟩ := j19.reversePath_derivatives_bound n A hA
  obtain ⟨K,hK,htop⟩ := j19.backward_derivative_tame n hn A hA
  obtain ⟨C,hC,hcomp⟩ := q457 (E:=Phase) (F:=Phase) (G:=ℝ) n hn (1+D+L) (by linarith)
  refine ⟨C*(1+D+K),by positivity,?_⟩
  intro E B hE hB s hs h0 hV T hT hb H hH hh t ht z
  obtain ⟨F⟩ := q219 hE hB
  have hback: Zz0 ℝ ∞ (fun z => F.backward (t,z)) :=
    F.smooth_backward.comp (contDiff_const.prodMk Zz23)
  have hrep: (fun z => s.f (t,z))=f ∘ (fun z => F.backward (t,z)) := by
    funext z
    rw [F.q468 hs hV,h0]
    rfl
  rw [hrep]
  have hj := hcomp f (fun z => F.backward (t,z)) hf hback z
    (fun i hi hi' => (hdjet i (by omega) _).trans (by linarith)) (by
      intro i hi hi'
      have he: (fun w => F.reversePath t w t)=(fun w => F.backward (t,w)) := by
        funext w; exact F.reversePath_end t w
      have hl := hlow E B hE hB F T hT hb t ht t ⟨ht.1,le_rfl⟩ z i hi hi'
      rw [he] at hl
      exact hl.trans (by linarith))
  have hf := hdjet (n+1) le_rfl (F.backward (t,z))
  have hg := htop E B hE hB F T hT hb H hH hh t ht z
  refine hj.trans (Zz7 (by gcongr) hC |>.trans ?_)
  nlinarith [Zz27 hC hH,Zz27 (Zz27 hC hD) hH]
end
end OAI.RVM
namespace OAI.RVMS
noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff
variable {ι: Type} [Fintype ι] {σ: Species ι} {d: Datum ι}
private lemma j323 {s: Solution ι} {E B: Field} (h: j25 σ s E B) (b: ι) :
    RVM.j25 (j389 σ {s with E:=E,B:=B} b) (fun p => σ.kappa b • E p) (fun p => σ.kappa b • B p) := by
  intro t z
  change fderiv ℝ (s.f b) (t,z) (1,velocity z.2,σ.kappa b • E (t,z.1)+RVM.cross (velocity z.2) (σ.kappa b • B (t,z.1))) = 0
  rw [RVM.q126,← smul_add]; exact h b t z
theorem q474 (hd: Admissible σ d) (n: ℕ) (hn: 1≤n) (A: ℝ) (hA: 1≤A) :
    ∃ C: ℝ,0≤C ∧ ∀ {s: Solution ι} {E B: Field},PicardStepRegular σ s E B →
      (∀ b z,s.f b (0,z)=d.f₀ b z) → ∀ T∈Icc (0:ℝ) 1,RVM.j21 n T A E B →
      ∀ H: ℝ,0≤H → (∀ t∈Icc 0 T,∀ x,‖Zz2 ℝ (n+1) (fun y => E (t,y)) x‖≤H ∧
      ‖Zz2 ℝ (n+1) (fun y => B (t,y)) x‖≤H) → ∀ b t,t∈Icc 0 T → ∀ z,
      ‖Zz2 ℝ (n+1) (fun w => s.f b (t,w)) z‖≤C*(1+H) := by
  let k := fun b => |σ.kappa b|
  have hk b: 0≤k b := abs_nonneg _
  choose C hC hc using fun b => RVM.q475 (hd.1 b) (hd.2.1 b) n hn
    (1+k b*A) (by have := Zz27 (hk b) (show 0≤A by linarith); linarith: 1≤1+k b*A)
  let D := fun b => C b*(1+k b)
  have hD b: 0≤D b := Zz27 (hC b) (by linarith [hk b])
  refine ⟨∑ b,D b,Finset.sum_nonneg (fun b _ => hD b),?_⟩
  intro s E B hs h0 T hT hl H hH hh b t ht z
  have sc (F: Field) (hF: Zz0 ℝ ∞ F) (i: ℕ) (u: ℝ) (x: Vec) :
      ‖Zz2 ℝ i (fun y => σ.kappa b • F (u,y)) x‖=k b*‖Zz2 ℝ i (fun y => F (u,y)) x‖ :=
    RVM.q345 (hF.comp (contDiff_const.prodMk Zz23)) i _ x
  have hb := hc b (fun p => σ.kappa b • E p) (fun p => σ.kappa b • B p) ((Zz5 (c:=σ.kappa b)).smul hs.hE) ((Zz5 (c:=σ.kappa b)).smul hs.hB) (j389 σ {s with E:=E,B:=B} b) (hs.hf b) (h0 b)
    (j323 hs.hv b) T hT (by
      intro u hu x i hi; rw [sc E hs.hE,sc B hs.hB]; constructor <;> nlinarith only [hk b,
        Zz7 (hl u hu x i hi).1 (hk b),Zz7 (hl u hu x i hi).2 (hk b)])
    (k b*H) (Zz27 (hk b) hH) (by
      intro u hu x; rw [sc E hs.hE,sc B hs.hB]; exact ⟨Zz7 (hh u hu x).1 (hk b),
        Zz7 (hh u hu x).2 (hk b)⟩) t ht z
  apply hb.trans
  apply le_trans _ (Zz26 (Finset.single_le_sum (fun j (_: j∈Finset.univ) => hD j) (Finset.mem_univ b)) (by linarith: 0≤1+H))
  dsimp only [D]; nlinarith only [Zz27 (hC b) hH,Zz27 (hC b) (hk b)]
end
end OAI.RVMS
end
section
namespace OAI.RVMS
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ContDiff
variable {ι: Type} [Fintype ι] {σ: Species ι} {d: Datum ι}
lemma q241 {E B: Field} {T L N: ℝ} (hb: RVM.j8 T L E B)
    (hl: j7 T N E B) (hN: 0≤N): RVM.j21 1 T (max L N) E B :=
  RVM.j6.spatialJetBound_one ⟨hb,fun t ht x y => hl t ht x y⟩ hN
theorem q480 (hd: Admissible σ d) {T A R P L N: ℝ}
    (hT1: T≤1) (hL: 0≤L) (hN: 0≤N) {u: ℕ → Solution ι}
    (e0: (u 0).E = fun p => d.E₀ p.2) (b0: (u 0).B = fun p => d.B₀ p.2)
    (step: ∀ n,IteratedStep σ d T A R P (u (n+1)) (u n))
    (ctrl: ∀ n,RVM.j8 T L (u n).E (u n).B ∧ j7 T N (u n).E (u n).B) :
    ∀ k: ℕ,∃ Q: ℝ,1≤Q ∧
      (∀ n,RVM.j21 (k+1) T Q (u n).E (u n).B) ∧
      ∀ n b,RVM.j13 (k+1) T Q ((u (n+1)).f b) := by
  have hsm: ∀ n,Zz0 ℝ ∞ (u n).E ∧ Zz0 ℝ ∞ (u n).B := by
    intro n; cases n with
    | zero => rw [e0,b0]; exact ⟨hd.2.2.2.1.1.comp Zz14,hd.2.2.2.2.1.1.comp Zz14⟩
    | succ n => exact ⟨(step n).reg.he,(step n).reg.hb⟩
  obtain ⟨M,hM,lip⟩ := q476 hd hL hN
  have hsupp (n: ℕ) (b: ι): ∀ r∈Icc (0:ℝ) T,∀ y v,P<‖v‖ → (u (n+1)).f b (r,(y,v))=0 := by
    intro r hr y v hv
    by_contra hn
    exact (not_le_of_gt hv) ((((step n).particles b) r hr y v).2 hn).2
  intro k
  induction k with
  | zero =>
    let Q := max (max L N) (max (max A M) 1)
    have he: max L N≤Q := le_max_left _ _
    have hf: max A M≤Q := (le_max_left _ _).trans (Zz22 _ _)
    refine ⟨Q,(Zz22 _ _).trans (Zz22 _ _),?_,?_⟩
    · intro n t ht x i hi
      have h1 := q241 (ctrl n).1 (ctrl n).2 hN t ht x i hi
      exact ⟨h1.1.trans he,h1.2.trans he⟩
    · intro n b t ht i hi z
      have hl: RVM.j16 T M ((u (n+1)).f b) := fun r hr z z' =>
        lip (step n).reg (step n).f0 hT1 (ctrl n).1 (ctrl n).2 b r hr z z'
      exact (RVM.q365 ((step n).particles b) hl hM t ht i hi z).trans hf
  | succ k ih =>
    obtain ⟨Q,hQ,hfields,hparticles⟩ := ih
    obtain ⟨F,hF,htransport⟩ := q474 hd (k+1) (by omega) Q hQ
    obtain ⟨D,C,hD,hC,hinit,hstep⟩ := q336 hd (k+1) (by omega) P Q hQ
    obtain ⟨H,hH,hHmon,hH1,hHstep⟩ := RVM.q221 hD hC hF
    have hHpos (t: ℝ) (ht: 0≤t): 0≤H t := zero_le_one.trans (hH1 t ht)
    have hH0: D≤H 0 := by simpa using hHstep 0 le_rfl
    let J: ℝ → ℝ := fun u => (F+1)*(1+H u)
    have hJ: Zz9 J := continuous_const.mul (continuous_const.add hH)
    have hHJ (u: ℝ) (hu: 0≤u): H u≤J u := by
      dsimp [J]
      nlinarith [Zz27 hF (hHpos u hu)]
    have hparticle (n: ℕ)
        (hold: ∀ t∈Icc (0:ℝ) T,∀ x,
          ‖Zz2 ℝ (k+1+1) (fun y => (u n).E (t,y)) x‖≤H t ∧
          ‖Zz2 ℝ (k+1+1) (fun y => (u n).B (t,y)) x‖≤H t) :
        ∀ b,∀ t∈Icc (0:ℝ) T,∀ z,
          ‖Zz2 ℝ (k+1+1) (fun w => (u (n+1)).f b (t,w)) z‖≤F*(1+H t) := by
      intro b t ht z
      exact htransport (step n).reg (step n).f0 t ⟨ht.1,ht.2.trans hT1⟩
        (fun r hr => hfields n r ⟨hr.1,hr.2.trans ht.2⟩)
        (H t) (hHpos t ht.1) (fun r hr x => ⟨(hold r ⟨hr.1,hr.2.trans ht.2⟩ x).1.trans (hHmon hr.2),
          (hold r ⟨hr.1,hr.2.trans ht.2⟩ x).2.trans (hHmon hr.2)⟩) b t ⟨ht.1,le_rfl⟩ z
    have htop: ∀ n,∀ t∈Icc (0:ℝ) T,∀ x,
        ‖Zz2 ℝ (k+1+1) (fun y => (u n).E (t,y)) x‖≤H t ∧
        ‖Zz2 ℝ (k+1+1) (fun y => (u n).B (t,y)) x‖≤H t := by
      intro n
      induction n with
      | zero =>
        intro t ht x
        rw [e0,b0]
        exact ⟨(hinit x).1.trans (hH0.trans (hHmon ht.1)),(hinit x).2.trans (hH0.trans (hHmon ht.1))⟩
      | succ n ihn =>
        have hf := hparticle n ihn
        intro t ht x
        have hh := hstep (step n).reg (step n).f0 (step n).e0 (step n).b0 T hT1 (hsupp n)
          (fun b => hparticles n b) (hfields n) J hJ (fun r hr => (hHpos r hr.1).trans (hHJ r hr.1))
          (fun b r hr z => (hf b r hr z).trans (by dsimp [J]; nlinarith [hHpos r hr.1]))
          (fun r hr y => ⟨(ihn r hr y).1.trans (hHJ r hr.1),(ihn r hr y).2.trans (hHJ r hr.1)⟩) t ht x
        exact ⟨hh.1.trans (hHstep t ht.1),hh.2.trans (hHstep t ht.1)⟩
    let B := Q+H 1+F*(1+H 1)
    have hHB: H 1≤B := by dsimp [B]; nlinarith [hHpos 1 zero_le_one]
    have hQB: Q≤B := by dsimp [B]; nlinarith [hHpos 1 zero_le_one]
    have hFB: F*(1+H 1)≤B := by dsimp [B]; linarith [hHpos 1 zero_le_one]
    refine ⟨B,hQ.trans hQB,?_,?_⟩
    · intro n t ht x i hi
      by_cases hik: i≤k+1
      · exact ⟨(hfields n t ht x i hik).1.trans hQB,(hfields n t ht x i hik).2.trans hQB⟩
      · have he: i=k+1+1 := by omega
        subst i
        exact ⟨(htop n t ht x).1.trans ((hHmon (ht.2.trans hT1)).trans hHB),
          (htop n t ht x).2.trans ((hHmon (ht.2.trans hT1)).trans hHB)⟩
    · intro n b t ht i hi z
      by_cases hik: i≤k+1
      · exact (hparticles n b t ht i hik z).trans hQB
      · have he: i=k+1+1 := by omega
        subst i
        exact (hparticle n (htop n) b t ht z).trans
          ((Zz7 (add_le_add_right (hHmon (ht.2.trans hT1)) 1) hF).trans hFB)
end
end OAI.RVMS
end
namespace SlabSource
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set
open scoped ContDiff
noncomputable section
variable {ι: Type} [Fintype ι] (P: Plasma ι)
def moment (a: ι) := P.mass a * P.c
def kappa (a: ι) := P.charge a / (P.mass a * P.c^2)
def weight (a: ι) := P.charge a / P.ε₀
theorem ratio (a: ι): weight P a / kappa P a = P.mass a * P.c^2 / P.ε₀ := by
  unfold weight kappa
  field_simp [P.charge_ne a,P.mass_pos a |>.ne',P.c_pos.ne',P.ε₀_pos.ne']
theorem ratio_pos (a: ι): 0 < weight P a / kappa P a := by
  rw [ratio]; exact div_pos (mul_pos (P.mass_pos a) (sq_pos_of_pos P.c_pos)) P.ε₀_pos
def species: OAI.RVMS.Species ι := ⟨kappa P,weight P,fun a => div_ne_zero (P.charge_ne a) (mul_ne_zero (P.mass_pos a).ne' (pow_ne_zero _ P.c_pos.ne')),fun a => div_ne_zero (P.charge_ne a) P.ε₀_pos.ne',ratio_pos P⟩

def conv (d: Datum ι): OAI.RVMS.Datum ι := ⟨d.f₀,d.E₀,d.B₀⟩
theorem adm' (d: Datum ι) (h: Admissible P d): OAI.RVMS.Admissible (species P) (conv d) := by
  obtain ⟨f,e,b,el,bl,ed,bd⟩ := h
  refine ⟨fun i => (f i).1,fun i => (f i).2.1,fun i => (f i).2.2,e,b,el,bl,?_,bd⟩
  intro x; change divergence d.E₀ x = _; rw [ed,chargeDensity,Finset.sum_div]; apply Finset.sum_congr rfl
  intro i _; change _ = (P.charge i / P.ε₀) * (∫ p: Vec,d.f₀ i (x,p)); ring

theorem physicalJets: OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro ι _ P v d hd T J L N hT hT1 hL hN I S G u eu bu st cap ctrl
  let w (n: ℕ): OAI.RVMS.Solution ι := ⟨(u n).f,(u n).E,(u n).B⟩
  have sm (n: ℕ): Zz0 ℝ ∞ (u n).E ∧ Zz0 ℝ ∞ (u n).B := by
    cases n with
    | zero => rw [eu,bu]; exact ⟨hd.2.1.1.comp Zz14,hd.2.2.1.1.comp Zz14⟩
    | succ n => exact ⟨(st n).2.1,(st n).2.2.1⟩
  have step (n: ℕ): OAI.RVMS.IteratedStep (species P) (conv d) T J (J+1) (J+1) (w (n+1)) (w n) := by
    obtain ⟨hf,he,hb,hn,hK,hel,hbl,hf0,he0,hb0,hr,hj,hm,ht⟩ := st n
    refine ⟨⟨hf,(sm n).1,(sm n).2,he,hb,hK,ht,?_,hr,hj⟩,hn,hel,hbl,hf0,he0,hb0,?_⟩
    · intro t h x
      dsimp only [w]
      rw [OAI.RVM.q432 (hb.differentiable (by simp)),OAI.RVM.q432 (he.differentiable (by simp)),OAI.RVM.q435 (he.differentiable (by simp)),OAI.RVM.q435 (hb.differentiable (by simp))]
      exact hm t h x
    · intro i t ht x v
      have hh := cap n i t ht (x,v)
      exact ⟨hh.1,fun hn => ⟨(le_max_left _ _).trans (hh.2 hn),(Zz22 _ _).trans (hh.2 hn)⟩⟩
  have ctl (n: ℕ): OAI.RVM.j8 T L (w n).E (w n).B ∧ OAI.RVMS.j7 T N (w n).E (w n).B :=
    ⟨fun t ht x => ⟨(ctrl.1 n t ht x x).1,(ctrl.2 n t ht x x).1⟩,fun t ht x y => ⟨(ctrl.1 n t ht y x).2.1,(ctrl.2 n t ht y x).2.1⟩⟩
  have jets := OAI.RVMS.q480 (adm' P d hd) hT1 hL hN eu bu step ctl
  refine ⟨?_,?_,?_⟩
  · intro i k; obtain ⟨Q,_,_,f⟩ := jets k
    exact ⟨Q,fun n t ht x => f n i t ht k (by omega) x⟩
  · intro k; obtain ⟨Q,_,g,_⟩ := jets k
    exact ⟨Q,fun n t ht x => (g (n+1) t ht x k (by omega)).1⟩
  · intro k; obtain ⟨Q,_,g,_⟩ := jets k
    exact ⟨Q,fun n t ht x => (g (n+1) t ht x k (by omega)).2⟩
end
end SlabSource
theorem OMA.solution: OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := SlabSource.physicalJets
